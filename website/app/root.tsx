// The frame of every page: the document, the theme it wears before its code
// runs, the header and the footer.

import { KitProvider, themeScript } from "@microsimulator/ui";
import type { ReactNode } from "react";
import {
  isRouteErrorResponse,
  Links,
  Meta,
  Outlet,
  Scripts,
  ScrollRestoration,
} from "react-router";

import type { Route } from "./+types/root";
import { Footer } from "./site/Footer.tsx";
import { Header } from "./site/Header.tsx";
import { NotFound } from "./site/NotFound.tsx";
import stylesheet from "./site.css?url";

export const links: Route.LinksFunction = () => [
  { rel: "stylesheet", href: stylesheet },
  { rel: "icon", href: "/favicon.svg", type: "image/svg+xml" },
];

export function Layout({ children }: { children: ReactNode }) {
  return (
    // The theme is set by the script below before the page's own code runs,
    // so the attribute differs from what was drawn ahead of time.
    <html lang="en" data-theme="dark" suppressHydrationWarning>
      <head>
        <meta charSet="utf-8" />
        <meta name="viewport" content="width=device-width, initial-scale=1" />
        <script dangerouslySetInnerHTML={{ __html: themeScript }} />
        <Meta />
        <Links />
      </head>
      <body>
        <KitProvider>
          <div className="flex min-h-screen flex-col">
            <Header />
            <main className="flex-1">{children}</main>
            <Footer />
          </div>
        </KitProvider>
        <ScrollRestoration />
        <Scripts />
      </body>
    </html>
  );
}

export default function Root() {
  return <Outlet />;
}

export function ErrorBoundary({ error }: Route.ErrorBoundaryProps) {
  if (isRouteErrorResponse(error) && error.status === 404) {
    return <NotFound />;
  }
  return (
    <div className="mx-auto max-w-[44rem] px-6 py-24">
      <h1 className="font-display text-[32px] font-semibold tracking-[-0.02em]">
        This page could not be shown
      </h1>
      <p className="mt-3 text-muted">
        Something went wrong while drawing it. Reload the page to try again.
      </p>
    </div>
  );
}
