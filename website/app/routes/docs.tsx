// The frame of the documentation: the documents in order on the left, and
// the one that is open beside them.

import { cx } from "@microsimulator/ui";
import { NavLink, Outlet } from "react-router";

import { routeOf } from "../docs/links.ts";
import { navigation } from "../docs/manifest.ts";
import { renderPage } from "../docs/markdown.ts";
import { readDocument } from "../docs/pages.ts";
import type { Route } from "./+types/docs";

export async function loader() {
  return {
    sections: await Promise.all(
      navigation.map(async (section) => ({
        title: section.title,
        pages: await Promise.all(
          section.pages.map(async (path) => ({
            to: routeOf(path),
            title:
              path === "docs/README.md"
                ? "Overview"
                : (await renderPage(path, readDocument(path))).title,
          })),
        ),
      })),
    ),
  };
}

export default function Docs({ loaderData }: Route.ComponentProps) {
  return (
    <div className="mx-auto grid max-w-[76rem] gap-x-10 px-5 sm:px-8 lg:grid-cols-[15rem_minmax(0,1fr)]">
      <nav
        aria-label="Documentation"
        className="border-b border-line py-6 text-[14px] lg:sticky lg:top-14 lg:max-h-[calc(100vh-3.5rem)] lg:overflow-y-auto lg:border-b-0 lg:py-10"
      >
        <details className="group lg:hidden">
          <summary className="cursor-pointer font-medium">
            All documentation
          </summary>
          <Sections sections={loaderData.sections} />
        </details>
        <div className="hidden lg:block">
          <Sections sections={loaderData.sections} />
        </div>
      </nav>
      <Outlet />
    </div>
  );
}

function Sections({
  sections,
}: {
  sections: Route.ComponentProps["loaderData"]["sections"];
}) {
  return (
    <div className="flex flex-col gap-6 pt-4 lg:pt-0">
      {sections.map((section) => (
        <section key={section.title}>
          <h2 className="px-2.5 font-display font-semibold">{section.title}</h2>
          <ul className="mt-1.5">
            {section.pages.map((page) => (
              <li key={page.to}>
                <NavLink
                  to={page.to}
                  end
                  className={({ isActive }) =>
                    cx(
                      "block rounded-control px-2.5 py-1.5 leading-snug transition-colors duration-150",
                      isActive
                        ? "bg-accent-soft font-medium text-accent"
                        : "text-muted hover:bg-hover hover:text-ink",
                    )
                  }
                >
                  {page.title}
                </NavLink>
              </li>
            ))}
          </ul>
        </section>
      ))}
    </div>
  );
}
