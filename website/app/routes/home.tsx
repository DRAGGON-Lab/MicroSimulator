// The home page: what MicroSimulator is, what the app looks like, and what a
// model holds.

import { buttonClass, Chip, Wordmark } from "@microsimulator/ui";
import { BookOpen, Download } from "lucide-react";
import { Link } from "react-router";

import { modelExamples } from "../site/model-examples.ts";
import { AppWindow } from "../site/AppWindow.tsx";
import { DeviceStage } from "../site/DeviceStage.tsx";
import { Mathematics } from "../site/Mathematics.tsx";
import { mathematics } from "../site/mathematics.ts";
import { ModelApi } from "../site/ModelApi.tsx";
import { pageMeta } from "../site/meta.ts";
import { recordedRun } from "../site/recorded-run.ts";
import { repository } from "../site/repository.ts";
import type { Route } from "./+types/home";

const description =
  "MicroSimulator simulates microbial colonies in microfluidic devices, cell by cell: growth, division, contact, flow, and signaling, on CPU, Apple Metal, or NVIDIA CUDA.";

export const meta = () => pageMeta(undefined, description);

export async function loader() {
  return {
    examples: await modelExamples(),
    mathematics: mathematics(),
    run: recordedRun(),
  };
}

const backends = [
  {
    name: "CPU",
    role: "Runs anywhere, and is the numerical reference",
    ready: true,
  },
  { name: "Apple Metal", role: "Native on Apple GPUs", ready: true },
  { name: "NVIDIA CUDA", role: "Native on NVIDIA GPUs", ready: false },
] as const;

const verification = [
  {
    name: "Proved",
    detail:
      "Properties of the discrete equations, such as that a flow has one solution and that transport keeps concentrations from falling below zero, under stated conditions.",
  },
  {
    name: "Specified",
    detail:
      "Twenty-one kernels of the flow solvers, each as a definition that Lean evaluates exactly.",
  },
  {
    name: "Tested",
    detail:
      "The engine's own kernels, against those exact values. The only difference allowed is what rounding, or the tolerance of a solve, can account for.",
  },
] as const;

const heading =
  "font-display text-[30px] leading-[1.15] font-semibold tracking-[-0.02em] sm:text-[36px]";

export default function Home({ loaderData }: Route.ComponentProps) {
  return (
    <>
      <section className="relative overflow-hidden">
        {/* The brand's blue, as light from the corner the page is read from. */}
        <div
          aria-hidden
          className="pointer-events-none absolute -top-56 -left-48 size-[46rem] rounded-full bg-[radial-gradient(closest-side,rgb(10_80_255/0.16),transparent)]"
        />
        <div className="relative mx-auto grid max-w-[76rem] items-center gap-x-14 gap-y-12 px-5 pt-16 pb-20 sm:px-8 lg:grid-cols-[minmax(0,5fr)_minmax(0,6fr)] lg:pt-24 lg:pb-28">
          <div>
            <Wordmark size={64} className="max-sm:!text-[40px]" />
            <h1 className="mt-7 font-display text-[34px] leading-[1.08] font-semibold tracking-[-0.03em] text-balance sm:text-[40px]">
              Simulate microbial colonies in microfluidic devices.
            </h1>
            <p className="mt-6 max-w-[34rem] text-[18px] leading-[1.55] text-muted">
              Every cell is simulated on its own: it grows, divides, pushes on
              its neighbours and is carried by the flow. Compose a model in the
              desktop app, or write it in Python or C++.
            </p>
            <div className="mt-9 flex flex-wrap gap-3">
              <Link
                to="/download"
                className={buttonClass({ variant: "primary", size: "lg" })}
              >
                <Download /> Get the app
              </Link>
              <Link to="/docs" className={buttonClass({ size: "lg" })}>
                <BookOpen /> Read the docs
              </Link>
            </div>
            <p className="mt-5 text-[14px] text-quiet">
              Free and open source, for macOS, Windows, and Linux.
            </p>
          </div>
          <figure>
            <DeviceStage />
            <figcaption className="mt-3 text-[13px] text-quiet">
              A recording of the{" "}
              <a
                href={`${repository}/blob/master/${loaderData.run.source}`}
                className="text-muted underline underline-offset-3 hover:text-ink"
              >
                microfluidic trap example
              </a>
              , run by the engine on {loaderData.run.backend}. Medium flows from
              left to right, and the warm colors show where the colony has
              changed the flow.
            </figcaption>
          </figure>
        </div>
      </section>

      <section className="border-t border-line">
        <div className="mx-auto max-w-[76rem] px-5 py-20 sm:px-8 lg:py-24">
          <div className="max-w-[40rem]">
            <h2 className={heading}>Compose a model, then watch it run</h2>
            <p className="mt-4 text-[17px] leading-[1.6] text-muted">
              The app needs no Python and no server. The engine is linked into
              it, and a library of models comes with it to begin from.
            </p>
          </div>
          <div className="mt-12">
            <AppWindow alt="The app's welcome screen: how to begin on the left, and the library of models on the right" />
          </div>
          <dl className="mt-12 grid gap-x-14 gap-y-8 md:grid-cols-2">
            <div>
              <dt className="font-display text-[19px] font-semibold">Model</dt>
              <dd className="mt-2 leading-[1.65] text-muted">
                The composer. An outline lists the model's parts: each strain,
                the environment, the mechanics, the numerics. Rules are written
                as formulas, every edit can be undone, and what stops a model
                from running is shown at the field at fault.
              </dd>
            </div>
            <div>
              <dt className="font-display text-[19px] font-semibold">Run</dt>
              <dd className="mt-2 leading-[1.65] text-muted">
                The stage. Cells are colored by strain, growth rate, or the
                level of a species, over a slice of a signal and the flow around
                them. Click a cell to read its values, and open a saved scene or
                recording to move through it frame by frame.
              </dd>
            </div>
          </dl>
        </div>
      </section>

      <section className="border-t border-line bg-surface">
        <div className="mx-auto grid max-w-[76rem] gap-x-14 gap-y-10 px-5 py-20 sm:px-8 lg:grid-cols-[minmax(0,4fr)_minmax(0,7fr)] lg:py-24">
          <div>
            <h2 className={heading}>
              Flow, transport, and growth, solved together
            </h2>
            <p className="mt-4 leading-[1.65] text-muted">
              The walls of a device bound its flow, its solutes, and its cells
              alike. The flow carries the solutes, the solutes set how fast
              cells grow, and growing cells draw the solutes down.
            </p>
          </div>
          <Mathematics calculations={loaderData.mathematics} />
        </div>
      </section>

      <section className="border-t border-line">
        <div className="mx-auto grid max-w-[76rem] items-start gap-x-14 gap-y-10 px-5 py-20 sm:px-8 lg:grid-cols-[minmax(0,4fr)_minmax(0,7fr)] lg:py-24">
          <div>
            <h2 className={heading}>The Model API</h2>
            <p className="mt-4 leading-[1.65] text-muted">
              A strain says what a kind of cell does. A device says where the
              cells live and what its medium carries. The verbs are the same in
              Python, C++, Rust, and TypeScript, so a model reads the same in
              each.
            </p>
            <p className="mt-4 leading-[1.65] text-muted">
              Rates are ordinary expressions that the library evaluates natively
              for every cell, so no Python runs per step. Every language runs
              the model on the same engine.
            </p>
            <Link
              to="/docs/writing-models"
              className={`${buttonClass({ size: "lg" })} mt-7`}
            >
              Write a model
            </Link>
          </div>
          <ModelApi examples={loaderData.examples} />
        </div>
      </section>

      <section className="border-t border-line bg-surface">
        <div className="mx-auto grid max-w-[76rem] gap-x-14 gap-y-10 px-5 py-20 sm:px-8 lg:grid-cols-[minmax(0,4fr)_minmax(0,7fr)] lg:py-24">
          <div>
            <h2 className={heading}>Three native backends</h2>
            <p className="mt-4 leading-[1.65] text-muted">
              Each backend is its own implementation of the engine, held to the
              same numerical contract. A run names its backend, and none falls
              back to another silently.
            </p>
          </div>
          <ul className="divide-y divide-line border-y border-line">
            {backends.map((backend) => (
              <li
                key={backend.name}
                className="flex flex-wrap items-center gap-x-6 gap-y-1 py-5"
              >
                <span className="w-40 font-display text-[17px] font-semibold">
                  {backend.name}
                </span>
                <span className="mr-auto text-muted">{backend.role}</span>
                {backend.ready ? (
                  <Chip tone="live" dot>
                    Feature complete
                  </Chip>
                ) : (
                  <Chip tone="warning">In development</Chip>
                )}
              </li>
            ))}
          </ul>
        </div>
      </section>

      <section className="border-t border-line">
        <div className="mx-auto grid max-w-[76rem] items-start gap-x-14 gap-y-10 px-5 py-20 sm:px-8 lg:grid-cols-[minmax(0,4fr)_minmax(0,7fr)] lg:py-24">
          <div>
            <h2 className={heading}>Mathematics you can check</h2>
            <p className="mt-4 leading-[1.65] text-muted">
              The equations behind the engine are written in Lean, a language
              whose compiler checks proofs, and the code of the flow solvers is
              tested against them.
            </p>
            <Link
              to="/docs/engine/verification"
              className={`${buttonClass({ size: "lg" })} mt-7`}
            >
              How it is verified
            </Link>
          </div>
          <dl className="divide-y divide-line border-y border-line">
            {verification.map((item) => (
              <div
                key={item.name}
                className="grid gap-x-6 gap-y-1 py-5 sm:grid-cols-[10rem_minmax(0,1fr)]"
              >
                <dt className="font-display text-[17px] font-semibold">
                  {item.name}
                </dt>
                <dd className="leading-[1.65] text-muted">{item.detail}</dd>
              </div>
            ))}
          </dl>
        </div>
      </section>
    </>
  );
}
