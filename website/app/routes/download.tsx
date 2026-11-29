// The download page. No version of the app has been released, so it says
// so for each platform and shows how to build the app from its source.

import { buttonClass, Chip } from "@microsimulator/ui";

import { repository } from "../site/repository.ts";
import { highlight } from "../docs/markdown.ts";
import { pageMeta } from "../site/meta.ts";
import type { Route } from "./+types/download";

export const meta = () =>
  pageMeta(
    "Download",
    "Get the MicroSimulator desktop app for macOS, Windows, or Linux, or build it from source.",
  );

// What a platform's download is. A release fills in `href`.
interface Platform {
  name: string;
  needs: string;
  href?: string;
}

const platforms: readonly Platform[] = [
  { name: "macOS", needs: "macOS 14 or newer. Runs models on Apple Metal." },
  { name: "Windows", needs: "Runs models on the CPU, or on NVIDIA CUDA." },
  { name: "Linux", needs: "Runs models on the CPU, or on NVIDIA CUDA." },
];

const steps = `git clone https://github.com/DRAGGON-Lab/MicroSimulator.git
cd MicroSimulator
pnpm install
pnpm tauri dev`;

export async function loader() {
  return { steps: await highlight(steps, "sh") };
}

export default function DownloadPage({ loaderData }: Route.ComponentProps) {
  return (
    <div className="mx-auto max-w-[52rem] px-5 py-16 sm:px-8 lg:py-24">
      <h1 className="font-display text-[40px] leading-[1.08] font-semibold tracking-[-0.03em] sm:text-[52px]">
        Get the app
      </h1>
      <p className="mt-5 max-w-[38rem] text-[18px] leading-[1.55] text-muted">
        No version has been released yet. Until one is, the app builds from
        source in a few minutes.
      </p>

      <ul className="mt-12 divide-y divide-line border-y border-line">
        {platforms.map((platform) => (
          <li
            key={platform.name}
            className="flex flex-wrap items-center gap-x-6 gap-y-2 py-5"
          >
            <span className="w-32 font-display text-[19px] font-semibold">
              {platform.name}
            </span>
            <span className="mr-auto text-muted">{platform.needs}</span>
            {platform.href === undefined ? (
              <Chip>Not released yet</Chip>
            ) : (
              <a
                href={platform.href}
                className={buttonClass({ variant: "solid", size: "lg" })}
              >
                Download for {platform.name}
              </a>
            )}
          </li>
        ))}
      </ul>

      <h2 className="mt-16 font-display text-[26px] font-semibold tracking-[-0.02em]">
        Build it from source
      </h2>
      <p className="mt-3 max-w-[38rem] leading-[1.65] text-muted">
        You need Node.js 24, pnpm, Rust, CMake 3.25 or newer, and a C++23
        compiler. On Linux, the window also needs WebKitGTK.
      </p>
      <div
        className="mt-6"
        dangerouslySetInnerHTML={{ __html: loaderData.steps }}
      />
      <p className="mt-4 max-w-[38rem] leading-[1.65] text-muted">
        The first start builds the engine, which takes a few minutes. To make a
        bundle to install, run{" "}
        <code className="font-mono text-[14px] text-ink">
          pnpm desktop:build
        </code>
        .
      </p>
      <div className="mt-8 flex flex-wrap gap-3">
        <a href={repository} className={buttonClass({ size: "lg" })}>
          See the source on GitHub
        </a>
        <a
          href={`${repository}/releases`}
          className={buttonClass({ variant: "ghost", size: "lg" })}
        >
          Watch for releases
        </a>
      </div>
    </div>
  );
}
