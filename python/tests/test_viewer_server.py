from __future__ import annotations

import asyncio
import hashlib
import json
import struct
from pathlib import Path
from typing import Any, cast

import pytest
from aiohttp import WSServerHandshakeError
from aiohttp.test_utils import TestClient, TestServer
from microsimulator import (
    MODEL_CONTROLLER_KIND,
    Chamber,
    Founder,
    Lattice,
    Medium,
    Model,
    Signal,
    Strain,
    load_checkpoint_bundle,
    parse_scene,
    viewer_server,
)
from microsimulator.checkpoint import JSONValue
from microsimulator.cli import main
from microsimulator.viewer_server import (
    LiveSession,
    LiveViewerError,
    create_live_app,
    parse_command,
)


def _factory() -> tuple[Model, dict[str, JSONValue]]:
    cell = Strain("cell").grows(0.5)
    model = Model.builder("viewer-test").inoculate(cell, [Founder(length=2.0)]).build()
    return model, {"model": {"name": "viewer-test"}}


def _dist(path: Path) -> Path:
    dist = path / "dist"
    assets = dist / "assets"
    assets.mkdir(parents=True)
    (dist / "index.html").write_text("<!doctype html><title>test</title>", encoding="utf-8")
    (assets / "app.js").write_text("", encoding="utf-8")
    return dist


def test_live_session_steps_resets_and_writes_only_configured_checkpoint(
    tmp_path: Path,
) -> None:
    output = tmp_path / "live.json"
    session = LiveSession(_factory, dt=0.25, checkpoint_output=output)
    initial, _ = session.frame_message(playing=False)
    assert initial["revision"] == 0
    assert cast(dict[str, Any], initial["scene"])["frame"]["time"] == 0.0

    session.step(2)
    stepped, _ = session.frame_message(playing=False)
    assert stepped["completed_steps"] == 2
    assert cast(dict[str, Any], stepped["scene"])["frame"]["time"] == 0.5
    assert session.checkpoint() == output.resolve()
    assert Model.load(output).time == 0.5

    session.reset()
    reset, _ = session.frame_message(playing=False)
    assert reset["revision"] == 2
    assert reset["completed_steps"] == 0
    assert cast(dict[str, Any], reset["scene"])["frame"]["time"] == 0.0

    disabled = LiveSession(_factory, dt=0.25)
    with pytest.raises(LiveViewerError, match="not configured"):
        disabled.checkpoint()


def test_live_session_refuses_an_existing_checkpoint_output(tmp_path: Path) -> None:
    output = tmp_path / "live.json"
    output.write_text("earlier results", encoding="utf-8")

    with pytest.raises(LiveViewerError, match="already exists"):
        LiveSession(_factory, dt=0.25, checkpoint_output=output)
    assert output.read_text(encoding="utf-8") == "earlier results"

    with pytest.raises(LiveViewerError, match="not a file"):
        LiveSession(_factory, dt=0.25, checkpoint_output=tmp_path, overwrite=True)

    session = LiveSession(_factory, dt=0.25, checkpoint_output=output, overwrite=True)
    session.step()
    session.checkpoint()
    assert Model.load(output).time == 0.25


def test_live_session_replaces_its_own_checkpoint(tmp_path: Path) -> None:
    output = tmp_path / "live.json"
    session = LiveSession(_factory, dt=0.25, checkpoint_output=output)
    session.step()
    session.checkpoint()
    session.step()
    session.checkpoint()
    assert Model.load(output).time == 0.5


def test_view_refuses_to_checkpoint_over_the_resumed_file(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    checkpoint = tmp_path / "start.json"
    checkpoint.write_text("starting state", encoding="utf-8")

    status = main(
        [
            "view",
            "--resume",
            str(checkpoint),
            "--dt",
            "0.2",
            "--checkpoint-output",
            str(tmp_path / "." / "start.json"),
            "--overwrite",
        ]
    )

    assert status == 2
    assert "must not be the --resume checkpoint" in capsys.readouterr().err
    assert checkpoint.read_text(encoding="utf-8") == "starting state"


def test_live_checkpoint_holds_the_model_and_resumes_it(tmp_path: Path) -> None:
    output = tmp_path / "model.json"
    session = LiveSession(_factory, dt=0.2, checkpoint_output=output)
    session.step(3)
    session.checkpoint()

    bundle = load_checkpoint_bundle(output)
    controller = cast(dict[str, Any], bundle.controller)
    assert controller["kind"] == MODEL_CONTROLLER_KIND
    assert controller["completed_steps"] == 3
    assert controller["definition"]["spec"]["model"]["spec"]["title"] == "viewer-test"
    assert bundle.provenance == {
        "model": {"name": "viewer-test"},
        "live_session": {"completed_steps": 3, "dt": 0.2},
    }

    # A session resumed from the checkpoint starts at its state and resets to it.
    resumed = LiveSession(lambda: (Model.load(output), {}), dt=0.2)
    started = cast(dict[str, Any], resumed.frame_message(playing=False)[0]["scene"])["frame"]
    assert (
        started == cast(dict[str, Any], session.frame_message(playing=False)[0]["scene"])["frame"]
    )
    resumed.step()
    resumed.reset()
    assert (
        cast(dict[str, Any], resumed.frame_message(playing=False)[0]["scene"])["frame"] == started
    )


@pytest.mark.parametrize(
    ("encoded", "message"),
    [
        ('{"type":"step","steps":0}', "step count"),
        ('{"type":"step","path":"elsewhere"}', "unknown fields"),
        ('{"type":"reset","extra":true}', "unknown fields"),
        ('{"type":"eval"}', "unknown command"),
        ('["step"]', "JSON object"),
    ],
)
def test_command_protocol_is_closed(encoded: str, message: str) -> None:
    with pytest.raises(LiveViewerError, match=message):
        parse_command(encoded)


def test_live_websocket_requires_same_origin_token_and_controls_session(tmp_path: Path) -> None:
    async def exercise() -> None:
        checkpoint = tmp_path / "socket.json"
        application, token = create_live_app(
            LiveSession(_factory, dt=0.1, checkpoint_output=checkpoint),
            _dist(tmp_path),
            token="a" * 32,
            fps=60.0,
        )
        client = TestClient(TestServer(application))
        await client.start_server()
        origin = str(client.make_url("/")).rstrip("/")
        try:
            with pytest.raises(WSServerHandshakeError) as wrong_token:
                await client.ws_connect(
                    "/api/v2/session?token=wrong",
                    headers={"Origin": origin},
                )
            assert wrong_token.value.status == 403
            with pytest.raises(WSServerHandshakeError) as wrong_origin:
                await client.ws_connect(
                    f"/api/v2/session?token={token}",
                    headers={"Origin": "https://attacker.invalid"},
                )
            assert wrong_origin.value.status == 403

            socket = await client.ws_connect(
                f"/api/v2/session?token={token}",
                headers={"Origin": origin},
            )
            initial = cast(dict[str, Any], await socket.receive_json())
            assert initial["type"] == "frame"
            assert initial["playing"] is False

            await socket.send_str(json.dumps({"type": "step", "steps": 2}))
            stepped = cast(dict[str, Any], await socket.receive_json())
            assert stepped["completed_steps"] == 2
            assert abs(cast(float, stepped["scene"]["frame"]["time"]) - 0.2) < 1.0e-7

            await socket.send_json({"type": "checkpoint"})
            saved = cast(dict[str, Any], await socket.receive_json())
            assert saved == {"type": "checkpoint", "path": str(checkpoint.resolve())}
            assert checkpoint.exists()

            await socket.send_json({"type": "reset"})
            reset = cast(dict[str, Any], await socket.receive_json())
            assert reset["completed_steps"] == 0
            assert reset["scene"]["frame"]["time"] == 0.0

            await socket.send_json({"type": "eval", "source": "malicious()"})
            error = cast(dict[str, Any], await socket.receive_json())
            assert error["type"] == "error"
            assert "unknown command" in error["message"]
            await socket.close()
        finally:
            await client.close()

    asyncio.run(exercise())


def _grid_factory(flow_speed: float = 0.0) -> tuple[Model, dict[str, JSONValue]]:
    """A model with two signals on a 3 by 2 by 2 lattice that media enters along y."""

    nutrient = Signal("Nutrient")
    cue = Signal("Cue")
    lattice = Lattice(origin=(-1.0, 0.5, 0.0), shape=(3, 2, 2), spacing=(1.0, 2.0, 0.5))
    bath = (
        Chamber(lattice=lattice, y_flow_faces=True)
        .carrying(nutrient, Medium(diffusion=0.05, inlet=1.5, initial=0.5))
        .carrying(cue, Medium(inlet=0.25, outlet=0.125))
    )
    if flow_speed != 0.0:
        bath = bath.flowing(flow_speed)
    model = (
        Model.builder("viewer-grid-test")
        .inside(bath)
        .inoculate(Strain("cell"), [Founder(position=(0.5, 2.5, 0.5), length=1.0)])
        .without_mechanics()
        .build()
    )
    return model, {"model": {"name": "viewer-grid-test"}}


def test_velocity_viewer_and_levels_only_client_share_the_same_step(tmp_path: Path) -> None:
    async def exercise() -> None:
        app, token = create_live_app(
            LiveSession(lambda: _grid_factory(1.0), dt=0.1), _dist(tmp_path)
        )
        async with TestClient(TestServer(app)) as client:
            path = f"/api/v2/session?token={token}"
            headers = {"Origin": str(client.make_url("/")).rstrip("/")}
            async with (
                client.ws_connect(path, headers=headers) as plain,
                client.ws_connect(path + "&velocity=1", headers=headers) as flowing,
            ):
                # Drain initial frames before testing the shared broadcast.
                for socket in (plain, flowing):
                    await socket.receive_json()
                    await socket.receive_bytes()
                await flowing.send_json({"type": "step", "steps": 1})
                levels_only = await plain.receive_json()
                levels = await plain.receive_bytes()
                with_flow = await flowing.receive_json()
                payload = await flowing.receive_bytes()
                block = with_flow["signal_grid"].pop("velocity_faces")
                assert levels_only == with_flow
                assert payload[: len(levels)] == levels
                faces = payload[len(levels) :]
                assert len(faces) == block["byte_length"] == 52 * 4
                assert hashlib.sha256(faces).hexdigest() == block["sha256"]
                # The media moves along y alone: 16 x faces, 18 y faces, 18 z faces.
                # The field is a solved flow, so the cross faces are zero to
                # rounding and not exactly.
                expected = (0.0,) * 16 + (1.0,) * 18 + (0.0,) * 18
                actual = struct.unpack("<52f", faces)
                assert all(abs(a - b) < 1.0e-5 for a, b in zip(actual, expected, strict=True))

    asyncio.run(exercise())


def test_live_frames_carry_signal_levels_as_binary(tmp_path: Path) -> None:
    session = LiveSession(_grid_factory, dt=0.1)
    header, levels = session.frame_message(playing=False)
    assert levels is not None
    scene = cast(dict[str, Any], header["scene"])
    assert scene["frame"]["signal_grid"] is None
    assert scene["frame"]["channel_metadata"]["signals"] == []
    assert parse_scene(json.dumps(scene)).signal_grid is None
    described = cast(dict[str, Any], header["signal_grid"])
    assert (described["signal_count"], described["shape"]) == (2, [3, 2, 2])
    assert (described["origin"], described["spacing"]) == ([-1.0, 0.5, 0.0], [1.0, 2.0, 0.5])
    assert described["boundaries"]["y_lower"] == {"kind": "fixed", "values": [1.5, 0.25]}
    assert described["boundaries"]["y_upper"] == {"kind": "fixed", "values": [0.0, 0.125]}
    assert described["boundaries"]["z_upper"] == {"kind": "no_flux", "values": []}
    assert described["labels"] == ["Nutrient", "Cue"]
    assert described["levels"] == {
        "encoding": "float32-le",
        "byte_length": 24 * 4,
        "sha256": hashlib.sha256(levels).hexdigest(),
    }
    # The bytes are the engine's own float32 levels, in the scene's order.
    assert list(struct.unpack("<24f", levels)) == [0.5] * 12 + [0.0] * 12

    # A model without a grid describes none and sends no levels.
    plain, nothing = LiveSession(_factory, dt=0.1).frame_message(playing=False)
    assert plain["signal_grid"] is None and nothing is None

    async def exercise() -> None:
        application, token = create_live_app(
            LiveSession(_grid_factory, dt=0.1), _dist(tmp_path), token="b" * 32, fps=60.0
        )
        client = TestClient(TestServer(application))
        await client.start_server()
        origin = str(client.make_url("/")).rstrip("/")
        try:
            # Only the protocol's own version of the path accepts a session.
            with pytest.raises(WSServerHandshakeError):
                await client.ws_connect(
                    f"/api/v1/session?token={token}", headers={"Origin": origin}
                )
            socket = await client.ws_connect(
                f"/api/v2/session?token={token}", headers={"Origin": origin}
            )
            # Every frame is its header and then its levels.
            first = cast(dict[str, Any], await socket.receive_json())
            payload = await socket.receive_bytes()
            assert first["type"] == "frame"
            assert hashlib.sha256(payload).hexdigest() == first["signal_grid"]["levels"]["sha256"]
            await socket.send_json({"type": "step", "steps": 3})
            stepped = cast(dict[str, Any], await socket.receive_json())
            moved = await socket.receive_bytes()
            assert stepped["completed_steps"] == 3
            assert len(moved) == stepped["signal_grid"]["levels"]["byte_length"] == 96
            assert hashlib.sha256(moved).hexdigest() == stepped["signal_grid"]["levels"]["sha256"]
            assert moved != payload
            await socket.close()
        finally:
            await client.close()

    asyncio.run(exercise())


def test_cli_constructs_a_resettable_live_model(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    model = tmp_path / "model.py"
    model.write_text(
        """import microsimulator as ms

def build(context):
    founder = ms.Founder(length=float(context.parameters["length"]))
    return (
        ms.Model.builder("live")
        .on(context.on)
        .seed(context.seed)
        .inoculate(ms.Strain("cell").grows(0.5), [founder])
        .build()
    )
""",
        encoding="utf-8",
    )
    dist = _dist(tmp_path)
    captured: dict[str, Any] = {}

    def fake_serve(
        session: LiveSession,
        viewer_dist: str | Path,
        **options: object,
    ) -> None:
        session.step()
        captured["stepped"] = session.frame_message(playing=False)[0]
        if session.checkpoint_enabled:
            session.checkpoint()
        session.reset()
        captured["reset"] = session.frame_message(playing=False)[0]
        captured["dist"] = Path(viewer_dist)
        captured["options"] = options

    monkeypatch.setattr(viewer_server, "serve_live", fake_serve)
    status = main(
        [
            "view",
            "--model",
            str(model),
            "--parameter",
            "length=4.25",
            "--seed",
            "17",
            "--dt",
            "0.2",
            "--viewer-dist",
            str(dist),
            "--port",
            "9001",
            "--frame-steps",
            "3",
            "--fps",
            "24",
            "--checkpoint-output",
            str(tmp_path / "live.json"),
        ]
    )

    assert status == 0
    assert captured["dist"] == dist.resolve()
    assert cast(dict[str, object], captured["options"])["port"] == 9001
    stepped = cast(dict[str, Any], captured["stepped"])
    reset = cast(dict[str, Any], captured["reset"])
    assert stepped["scene"]["frame"]["cells"][0]["length"] > 4.25
    assert stepped["scene"]["frame"]["time"] > 0.0
    assert reset["scene"]["frame"]["time"] == 0.0
    assert reset["scene"]["frame"]["cells"][0]["length"] == 4.25

    # A checkpoint opens live alone, and resetting returns to the checkpoint.
    resume = ["view", "--resume", str(tmp_path / "live.json"), "--dt", "0.2"]
    assert main([*resume, "--viewer-dist", str(dist)]) == 0
    resumed = cast(dict[str, Any], captured["reset"])
    assert resumed["completed_steps"] == 0
    assert resumed["scene"]["frame"] == stepped["scene"]["frame"]
    assert cast(dict[str, Any], captured["stepped"])["scene"]["frame"]["time"] > 0.3
    assert main([*resume, "--viewer-dist", str(dist), "--model", str(model)]) == 2
