"""Shutdown regressions use real sockets and a controllably blocked worker."""

from __future__ import annotations

import asyncio
import signal
import socket
import subprocess
import sys
from collections.abc import Set as AbstractSet
from contextlib import suppress
from pathlib import Path
from threading import Event
from threading import enumerate as threads
from typing import Any, Literal, cast
from urllib.parse import urlsplit

import pytest
from aiohttp import ClientSession, ClientWebSocketResponse, WSMsgType, web
from aiohttp.test_utils import TestClient, TestServer
from microsimulator import Founder, Model, Session, Strain
from microsimulator.checkpoint import JSONValue
from microsimulator.viewer_server import (
    _CONTROLLER_KEY,  # pyright: ignore[reportPrivateUsage]
    LiveCommand,
    LiveController,
    LiveViewerError,
    create_live_app,
    parse_command,
)


def _factory() -> tuple[Model, dict[str, JSONValue]]:
    return Model.builder("shutdown-test").inoculate(Strain("cell"), [Founder()]).build(), {}


def _dist(path: Path) -> Path:
    dist = path / "dist"
    (dist / "assets").mkdir(parents=True)
    (dist / "index.html").write_text("<!doctype html><title>shutdown test</title>")
    return dist


def _session() -> Session:
    return Session(_factory()[0].run_definition, time_step=0.1)


class _BlockedSession:
    """A session whose step batches, or whose saves, wait until the test releases them.

    A blocked batch has taken its first step and waits before the rest, as a
    batch does that is stopped while a step is running.
    """

    def __init__(self, blocks: Literal["step", "save"] = "step") -> None:
        self._session = _session()
        self._blocks = blocks
        self.entered = Event()
        self.release = Event()

    @property
    def live(self) -> Session:
        """This session, as a live controller takes it."""

        return cast(Session, self)

    @property
    def completed_steps(self) -> int:
        return self._session.completed_steps

    @property
    def time_step(self) -> float:
        return self._session.time_step

    def _wait(self, operation: str) -> None:
        if operation == self._blocks:
            self.entered.set()
            assert self.release.wait(10), f"test did not release blocked {operation}"

    def step(self, steps: int = 1) -> int:
        taken = self._session.step(1)
        self._wait("step")
        return taken + self._session.step(steps - 1)

    def interrupt(self) -> None:
        self._session.interrupt()

    def reset(self) -> None:
        self._session.reset()

    def frame(
        self, *, playing: bool = False, checkpoint_enabled: bool = False, velocity: bool = False
    ) -> tuple[str, bytes | None]:
        return self._session.frame(
            playing=playing, checkpoint_enabled=checkpoint_enabled, velocity=velocity
        )

    def save(
        self,
        path: Path,
        *,
        overwrite: bool = False,
        provenance: dict[str, JSONValue] | None = None,
    ) -> None:
        self._wait("save")
        self._session.save(path, overwrite=overwrite, provenance=provenance)


async def _entered(event: Event) -> None:
    assert await asyncio.to_thread(event.wait, 5), "worker never reached blocking point"


@pytest.mark.parametrize("playing", [False, True])
def test_stop_preempts_same_socket_batch_and_rejects_new_commands(
    tmp_path: Path,
    playing: bool,
) -> None:
    async def exercise() -> None:
        model = _BlockedSession()
        session = model.live
        app, token = create_live_app(session, _dist(tmp_path), frame_steps=10_000)
        client = TestClient(TestServer(app))
        try:
            await client.start_server()
            origin = str(client.make_url("/")).rstrip("/")
            ws = await client.ws_connect(
                f"/api/v2/session?token={token}",
                headers={"Origin": origin},
            )
            await ws.receive_json(timeout=5)
            await ws.send_json({"type": "play"} if playing else {"type": "step", "steps": 10_000})
            await _entered(model.entered)
            await ws.send_json({"type": "stop"})
            await ws.send_json({"type": "stop"})
            # Read until admission is closed while the current step is blocked.
            while (await ws.receive_json(timeout=5)).get("type") != "session":
                pass
            for name in ("play", "step", "reset", "checkpoint"):
                await ws.send_json({"type": name})
                rejected = await ws.receive_json(timeout=5)
                assert rejected["type"] == "error"
                assert "stopping" in rejected["message"]
            model.release.set()
            while True:
                message = await ws.receive_json(timeout=5)
                if message == {"type": "session", "state": "stopped"}:
                    break
            assert session.completed_steps == 1
            assert (await ws.receive(timeout=5)).type == WSMsgType.CLOSE
            assert ws.close_code == 1000
        finally:
            model.release.set()
            await client.close()
        assert not any(t.name.startswith("microsimulator-live") for t in threads())

    asyncio.run(exercise())


def test_stop_waits_for_checkpoint_save(
    tmp_path: Path,
) -> None:
    async def exercise() -> None:
        output = tmp_path / "run.json"
        model = _BlockedSession("save")
        entered, release = model.entered, model.release
        session = model.live
        controller = LiveController(session, checkpoint_output=output)
        # The first save passes straight through; the next one waits.
        release.set()
        controller.checkpoint()
        original = output.read_bytes()
        session.step()
        entered.clear()
        release.clear()
        save = asyncio.create_task(controller.command(LiveCommand("checkpoint")))
        try:
            await _entered(entered)
            await controller.command(LiveCommand("stop"))
            assert not controller.stopped.is_set()
            assert output.read_bytes() == original
            for name in ("play", "step", "reset", "checkpoint"):
                with pytest.raises(LiveViewerError, match="stopping"):
                    await controller.command(parse_command('{"type":"' + name + '"}'))
            release.set()
            assert await save == str(output.resolve())
            await asyncio.wait_for(controller.close(), 5)
            assert abs(Model.load(output).time - 0.1) < 1e-7
            assert list(tmp_path.iterdir()) == [output]
        finally:
            release.set()
            await controller.close()

    asyncio.run(exercise())


def test_cancelled_waiter_does_not_release_worker_early() -> None:
    async def exercise() -> None:
        model = _BlockedSession()
        session = model.live
        controller = LiveController(session)
        operation = asyncio.create_task(controller.command(LiveCommand("step", 10_000)))
        try:
            await _entered(model.entered)
            operation.cancel()
            controller.request_stop()
            await asyncio.sleep(0)
            assert not operation.done()
            assert not controller.stopped.is_set()
            model.release.set()
            with pytest.raises(asyncio.CancelledError):
                await operation
            await asyncio.wait_for(controller.close(), 5)
            assert session.completed_steps == 1
        finally:
            model.release.set()
            await controller.close()

    asyncio.run(exercise())


@pytest.mark.parametrize("_attempt", range(10))
def test_disconnect_pauses_without_stopping_and_close_is_idempotent(
    tmp_path: Path,
    _attempt: int,
) -> None:
    async def exercise() -> None:
        app, token = create_live_app(_session(), _dist(tmp_path))
        client = TestClient(TestServer(app))
        await client.start_server()
        origin = str(client.make_url("/")).rstrip("/")
        try:
            ws = await client.ws_connect(
                f"/api/v2/session?token={token}",
                headers={"Origin": origin},
            )
            await ws.receive_json(timeout=5)
            await ws.send_json({"type": "play"})
            await ws.receive_json(timeout=5)
            await ws.close()
            ws2 = await client.ws_connect(
                f"/api/v2/session?token={token}",
                headers={"Origin": origin},
            )
            assert (await ws2.receive_json(timeout=5))["playing"] is False
            await ws2.send_json({"type": "stop"})
            await asyncio.gather(ws2.close(), client.close())
            await client.close()
        finally:
            await client.close()

    asyncio.run(exercise())


def test_stop_command_is_closed() -> None:
    assert parse_command('{"type":"stop"}') == LiveCommand("stop")
    with pytest.raises(LiveViewerError, match="unknown fields"):
        parse_command('{"type":"stop","force":true}')


def test_reconnect_observes_pause_before_disconnected_command_drains(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    async def exercise() -> None:
        entered, release = Event(), Event()
        reconnect_started = asyncio.Event()
        frames_of = LiveController.frames
        connect = LiveController.connect
        frames, connections = 0, 0

        def blocked_frame(
            controller: LiveController, formats: AbstractSet[bool]
        ) -> dict[bool, tuple[str, bytes | None]]:
            nonlocal frames
            frames += 1
            if frames == 2:
                entered.set()
                assert release.wait(10), "test did not release frame capture"
            return frames_of(controller, formats)

        async def observe_connect(
            controller: LiveController,
            ws: web.WebSocketResponse,
            transport: asyncio.Transport | None = None,
        ) -> None:
            nonlocal connections
            connections += 1
            if connections == 2:
                reconnect_started.set()
            await connect(controller, ws, transport)

        monkeypatch.setattr(LiveController, "frames", blocked_frame)
        monkeypatch.setattr(LiveController, "connect", observe_connect)
        app, token = create_live_app(_session(), _dist(tmp_path))
        client = TestClient(TestServer(app))
        try:
            await client.start_server()
            origin = str(client.make_url("/")).rstrip("/")

            async def open_socket() -> ClientWebSocketResponse:
                return await client.ws_connect(
                    f"/api/v2/session?token={token}",
                    headers={"Origin": origin},
                )

            ws = await open_socket()
            await ws.receive_json(timeout=5)
            await ws.send_json({"type": "play"})
            await _entered(entered)
            # close() finishes the network handshake while the server's canceled
            # frame capture is still holding its worker/serialization lock.
            await ws.close()
            reconnect = asyncio.create_task(open_socket())
            await asyncio.wait_for(reconnect_started.wait(), 5)
            release.set()
            ws2 = await reconnect
            assert (await ws2.receive_json(timeout=5))["playing"] is False
            await ws2.close()
        finally:
            release.set()
            await client.close()

    asyncio.run(exercise())


def test_stop_is_not_blocked_by_a_stalled_frame_send(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    async def exercise() -> None:
        entered = asyncio.Event()
        send = web.WebSocketResponse.send_str
        frame_count = 0

        async def stalled_send(
            ws: web.WebSocketResponse,
            data: str,
            compress: int | None = None,
        ) -> None:
            nonlocal frame_count
            if data.startswith('{"type":"frame"'):
                frame_count += 1
                if frame_count > 1:
                    entered.set()
                    await asyncio.Event().wait()
            await send(ws, data, compress=compress)

        monkeypatch.setattr(web.WebSocketResponse, "send_str", stalled_send)
        app, token = create_live_app(_session(), _dist(tmp_path))
        client = TestClient(TestServer(app))
        try:
            await client.start_server()
            origin = str(client.make_url("/")).rstrip("/")
            ws = await client.ws_connect(
                f"/api/v2/session?token={token}",
                headers={"Origin": origin},
            )
            await ws.receive_json(timeout=5)
            await ws.send_json({"type": "play"})
            await asyncio.wait_for(entered.wait(), 5)
            await ws.send_json({"type": "stop"})
            assert await ws.receive_json(timeout=5) == {"type": "session", "state": "stopping"}
            assert await ws.receive_json(timeout=5) == {"type": "session", "state": "stopped"}
            await ws.close()
        finally:
            await client.close()

    asyncio.run(exercise())


@pytest.mark.parametrize("termination", ["stop", "runner_cleanup"])
def test_real_tcp_backpressure_releases_connections_and_reuses_port(
    tmp_path: Path, termination: str
) -> None:
    def large_factory() -> tuple[Model, dict[str, JSONValue]]:
        founders = [
            Founder(position=(index * 3.0, 0.0, 0.0), length=1.0) for index in range(40_000)
        ]
        model = (
            Model.builder("large").inoculate(Strain("cell"), founders).without_mechanics().build()
        )
        return model, {}

    async def exercise() -> None:
        dist = _dist(tmp_path)
        large = Session(large_factory()[0].run_definition, time_step=0.1)
        app, token = create_live_app(large, dist)
        controller = app[_CONTROLLER_KEY]
        probe_transport: asyncio.Transport | None = None
        probe_prepared = asyncio.Event()

        async def limit_probe_send_buffer(
            request: web.Request, response: web.StreamResponse
        ) -> None:
            nonlocal probe_transport
            if request.headers.get("X-Backpressure-Probe") == "1":
                assert response.status == 101
                probe_transport = request.transport
                assert probe_transport is not None
                peer = cast(socket.socket, probe_transport.get_extra_info("socket"))
                # Bound kernel buffering too: Windows overlapped writes may
                # otherwise accept the whole scene before the peer consumes it.
                peer.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 16_384)
                probe_prepared.set()

        app.on_response_prepare.append(limit_probe_send_buffer)
        server = TestServer(app, host="127.0.0.1")
        await server.start_server()
        port = server.make_url("/").port
        assert port is not None
        origin = f"http://127.0.0.1:{port}"
        stalled: asyncio.StreamWriter | None = None
        cleanup: asyncio.Task[None] | None = None
        receiver: asyncio.Task[None] | None = None
        pump: asyncio.Task[None] | None = None
        try:
            async with ClientSession() as client:
                healthy = await client.ws_connect(
                    f"{origin}/api/v2/session?token={token}",
                    headers={"Origin": origin},
                    max_msg_size=128 * 1024 * 1024,
                )
                initial = cast(dict[str, Any], await healthy.receive_json(timeout=15))
                assert len(initial["scene"]["frame"]["cells"]) == 40_000
                notices: asyncio.Queue[dict[str, Any]] = asyncio.Queue()
                frames: asyncio.Queue[None] = asyncio.Queue()

                async def drain_healthy() -> None:
                    async for message in healthy:
                        assert message.type is WSMsgType.TEXT
                        body = cast(dict[str, Any], message.json())
                        if body.get("type") == "frame":
                            frames.put_nowait(None)
                        else:
                            notices.put_nowait(body)

                receiver = asyncio.create_task(drain_healthy())
                # Limit the receive window before TCP negotiation, then stop
                # reading before sending the authenticated WebSocket upgrade.
                # No send/close implementation or timeout is mocked.
                raw = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                try:
                    raw.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
                    raw.setblocking(False)
                    await asyncio.get_running_loop().sock_connect(raw, ("127.0.0.1", port))
                    reader, stalled = await asyncio.open_connection(sock=raw)
                except BaseException:
                    raw.close()
                    raise
                cast(asyncio.Transport, stalled.transport).pause_reading()
                stalled.write(
                    (
                        f"GET /api/v2/session?token={token} HTTP/1.1\r\n"
                        f"Host: 127.0.0.1:{port}\r\nOrigin: {origin}\r\n"
                        "Upgrade: websocket\r\nConnection: Upgrade\r\n"
                        "Sec-WebSocket-Key: MTIzNDU2Nzg5MDEyMzQ1Ng==\r\n"
                        "Sec-WebSocket-Version: 13\r\nX-Backpressure-Probe: 1\r\n\r\n"
                    ).encode("ascii")
                )
                await stalled.drain()
                # Observe the server's authenticated 101 response without
                # allowing the client to prefetch any scene payload first.
                await asyncio.wait_for(probe_prepared.wait(), 5)
                # Synchronize on observed backpressure instead of assuming that
                # a delay was long enough for the initial send to fill the queue.
                assert probe_transport is not None
                blocked = probe_transport
                requests_sent = 0

                async def fill_windows_loopback() -> None:
                    nonlocal requests_sent
                    # Windows can accept the entire initial scene below the
                    # Proactor transport while the receiver is already paused.
                    # Exercise sustained real broadcasts on that platform;
                    # POSIX retains the stalled-initial-delivery scenario.
                    for _ in range(8):
                        if blocked.get_write_buffer_size() > 1_000_000:
                            return
                        await healthy.send_json({"type": "frame"})
                        requests_sent += 1
                        # The enclosing 15-second setup budget owns this wait;
                        # native capture is not part of the network deadline.
                        await frames.get()

                if sys.platform == "win32":
                    pump = asyncio.create_task(fill_windows_loopback())
                try:
                    async with asyncio.timeout(15):
                        while blocked.get_write_buffer_size() <= 1_000_000:
                            assert not blocked.is_closing(), (
                                "probe closed before backpressure observed"
                            )
                            if pump is not None and pump.done():
                                await pump
                                raise AssertionError(
                                    "8 real Frame requests did not cause backpressure"
                                )
                            await asyncio.sleep(0.01)
                except TimeoutError as error:
                    peer = cast(socket.socket, blocked.get_extra_info("socket"))
                    buffered = len(reader._buffer)  # pyright: ignore[reportPrivateUsage]
                    chains: list[str] = []
                    for task in list(asyncio.all_tasks())[:16]:
                        current = cast(Any, task.get_coro())
                        chain: list[str] = []
                        for _ in range(16):
                            if current is None:
                                break
                            code = getattr(current, "cr_code", None)
                            chain.append(code.co_name if code else type(current).__name__)
                            current = getattr(current, "cr_await", None)
                        chains.append(" -> ".join(chain))
                    registered = len(controller._sockets)  # pyright: ignore[reportPrivateUsage]
                    raise AssertionError(
                        f"no backpressure: transport={type(blocked).__name__}, "
                        f"queued={blocked.get_write_buffer_size()}, reader_bytes={buffered}, "
                        f"send_buffer={peer.getsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF)}, "
                        f"receive_buffer={raw.getsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF)}, "
                        f"registered={registered}, frame_requests={requests_sent}, "
                        f"await_chains={chains}"
                    ) from error
                assert blocked.get_write_buffer_size() > 1_000_000
                if pump is not None:
                    # Only the test's request pump is canceled. Already-running
                    # server work is still drained by cooperative shutdown.
                    pump.cancel()
                    with suppress(asyncio.CancelledError):
                        await pump
                if termination == "stop":
                    await healthy.send_json({"type": "stop"})
                else:
                    cleanup = asyncio.create_task(server.close())
                assert await asyncio.wait_for(notices.get(), 5) == {
                    "type": "session",
                    "state": "stopping",
                }
                assert await asyncio.wait_for(notices.get(), 5) == {
                    "type": "session",
                    "state": "stopped",
                }
                await asyncio.wait_for(receiver, 5)
                assert healthy.close_code == 1000
                await asyncio.wait_for(controller.stopped.wait(), 5)
                await asyncio.wait_for(cleanup or server.close(), 5)
                # close() alone may still flush indefinitely; abort() releases
                # queued bytes without resuming the paused receiver.
                assert blocked.is_closing()
                assert blocked.get_write_buffer_size() == 0
                assert not any(t.name.startswith("microsimulator-live") for t in threads())
                replacement, next_token = create_live_app(_session(), dist)
                next_server = TestServer(replacement, host="127.0.0.1", port=port)
                await next_server.start_server()
                try:
                    async with client.ws_connect(
                        f"{origin}/api/v2/session?token={next_token}",
                        headers={"Origin": origin},
                    ) as next_ws:
                        frame = cast(dict[str, Any], await next_ws.receive_json(timeout=5))
                        assert len(frame["scene"]["frame"]["cells"]) == 1
                finally:
                    await asyncio.wait_for(next_server.close(), 5)
        finally:
            tasks = [task for task in (pump, receiver) if task is not None]
            for task in tasks:
                task.cancel()
            # Verification awaits failures above. Cleanup must still release
            # real sockets if either helper had already failed.
            await asyncio.gather(*tasks, return_exceptions=True)
            if stalled is not None:
                stalled.transport.abort()
                await asyncio.wait_for(stalled.wait_closed(), 5)
            if cleanup is not None:
                await asyncio.wait_for(asyncio.shield(cleanup), 5)
            await asyncio.wait_for(server.close(), 5)

    asyncio.run(exercise())


@pytest.mark.parametrize("termination", ["stop", "interrupt"])
def test_cli_process_exits_and_reuses_port_for_another_model(
    tmp_path: Path,
    termination: str,
) -> None:
    async def exercise() -> None:
        dist = _dist(tmp_path)
        with socket.socket() as reservation:
            reservation.bind(("127.0.0.1", 0))
            port = reservation.getsockname()[1]
        for index in range(3):
            model = tmp_path / f"model {index}.py"
            model.write_text(
                "import microsimulator as ms\n"
                "def build(context):\n"
                f"    founder = ms.Founder(length={2 + index})\n"
                "    builder = ms.Model.builder('shutdown').on(context.on)\n"
                "    return builder.inoculate(ms.Strain('cell'), [founder]).build()\n"
            )
            process = await asyncio.create_subprocess_exec(
                sys.executable,
                "-m",
                "microsimulator",
                "view",
                "--model",
                str(model),
                "--backend",
                "cpu",
                "--dt",
                "0.1",
                "--viewer-dist",
                str(dist),
                "--port",
                str(port),
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE,
                # Keep the test runner outside the console receiving Ctrl+C.
                # CREATE_NEW_PROCESS_GROUP would disable Ctrl+C in the child.
                creationflags=(
                    getattr(subprocess, "CREATE_NEW_CONSOLE", 0)
                    if termination == "interrupt" and sys.platform == "win32"
                    else 0
                ),
            )
            try:
                assert process.stdout is not None
                line = (await asyncio.wait_for(process.stdout.readline(), 10)).decode().strip()
                if not line.startswith("MicroSimulator live viewer: "):
                    _, error = await asyncio.wait_for(process.communicate(), 5)
                    pytest.fail(f"viewer did not start: {line} {error.decode()}")
                url = urlsplit(line.split(": ", 1)[1])
                async with (
                    ClientSession() as client,
                    client.ws_connect(
                        f"http://{url.netloc}/api/v2/session?{url.query}",
                        headers={"Origin": f"http://{url.netloc}"},
                    ) as ws,
                ):
                    frame = cast(dict[str, Any], await ws.receive_json(timeout=5))
                    assert frame["scene"]["frame"]["cells"][0]["length"] == 2 + index
                    if termination == "interrupt":
                        if sys.platform == "win32":
                            # A separate sender attaches to the isolated viewer
                            # console. Ignore the event in the sender only; the
                            # viewer receives the real Windows CTRL_C_EVENT.
                            sender = await asyncio.create_subprocess_exec(
                                sys.executable,
                                "-c",
                                "import ctypes, sys\n"
                                "kernel = ctypes.WinDLL('kernel32', use_last_error=True)\n"
                                "kernel.FreeConsole()\n"
                                "for operation, arguments in (\n"
                                "    (kernel.AttachConsole, (int(sys.argv[1]),)),\n"
                                "    (kernel.SetConsoleCtrlHandler, (None, True)),\n"
                                "    (kernel.GenerateConsoleCtrlEvent, (0, 0)),\n"
                                "):\n"
                                "    if not operation(*arguments):\n"
                                "        raise ctypes.WinError(ctypes.get_last_error())\n",
                                str(process.pid),
                                stdout=asyncio.subprocess.PIPE,
                                stderr=asyncio.subprocess.PIPE,
                            )
                            try:
                                _, sender_error = await asyncio.wait_for(sender.communicate(), 10)
                                assert sender.returncode == 0, sender_error.decode()
                            finally:
                                if sender.returncode is None:
                                    sender.kill()
                                    await sender.wait()
                        else:
                            process.send_signal(signal.SIGINT)
                    else:
                        await ws.send_json({"type": "stop"})
                    assert await ws.receive_json(timeout=5) == {
                        "type": "session",
                        "state": "stopping",
                    }
                    assert await ws.receive_json(timeout=5) == {
                        "type": "session",
                        "state": "stopped",
                    }
                    assert (await ws.receive(timeout=5)).type == WSMsgType.CLOSE
                _, error = await asyncio.wait_for(process.communicate(), 10)
                assert process.returncode == 0, error.decode()
                assert not error, error.decode()
            finally:
                if process.returncode is None:
                    process.kill()
                    await process.wait()

    asyncio.run(exercise())
