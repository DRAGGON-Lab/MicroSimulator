// One document of the repository, as a page.

import "katex/dist/katex.min.css";
import { data } from "react-router";

import { repository } from "../site/repository.ts";
import { renderPage } from "../docs/markdown.ts";
import { pathOfRoute, readDocument } from "../docs/pages.ts";
import { pageMeta } from "../site/meta.ts";
import type { Route } from "./+types/docs.page";

export async function loader({ params }: Route.LoaderArgs) {
  const rest = params["*"];
  const route = rest === undefined || rest === "" ? "/docs" : `/docs/${rest}`;
  const path = pathOfRoute(route.replace(/\/$/, ""));
  if (path === undefined) {
    throw data(null, { status: 404 });
  }
  return { path, ...(await renderPage(path, readDocument(path))) };
}

export function meta({ loaderData: page }: Route.MetaArgs) {
  return pageMeta(
    page?.title.replace(/^MicroSimulator /, "") ?? "Documentation",
    "MicroSimulator documentation.",
  );
}

export default function DocsPage({ loaderData: page }: Route.ComponentProps) {
  return (
    <div className="grid min-w-0 gap-x-10 xl:grid-cols-[minmax(0,1fr)_13rem]">
      <article className="min-w-0 py-10 lg:py-12">
        <h1 className="max-w-[44rem] font-display text-[34px] leading-[1.12] font-semibold tracking-[-0.025em] text-balance sm:text-[42px]">
          {page.title}
        </h1>
        <div
          className="prose mt-8"
          dangerouslySetInnerHTML={{ __html: page.html }}
        />
        <p className="mt-14 max-w-[44rem] border-t border-line pt-5 text-[14px] text-quiet">
          This page is{" "}
          <a
            href={`${repository}/blob/master/${page.path}`}
            className="text-muted underline underline-offset-3 hover:text-ink"
          >
            {page.path}
          </a>{" "}
          in the repository.
        </p>
      </article>
      {page.headings.length < 2 ? null : (
        <nav
          aria-label="On this page"
          className="hidden text-[13.5px] xl:sticky xl:top-14 xl:block xl:max-h-[calc(100vh-3.5rem)] xl:self-start xl:overflow-y-auto xl:py-12"
        >
          <h2 className="font-display font-semibold">On this page</h2>
          <ul className="mt-2 border-l border-line">
            {page.headings.map((heading) => (
              <li key={heading.id}>
                <a
                  href={`#${heading.id}`}
                  className={
                    heading.depth === 2
                      ? "block py-1 pl-3 leading-snug text-muted transition-colors duration-150 hover:text-ink"
                      : "block py-1 pl-6 leading-snug text-quiet transition-colors duration-150 hover:text-ink"
                  }
                >
                  {heading.text}
                </a>
              </li>
            ))}
          </ul>
        </nav>
      )}
    </div>
  );
}
