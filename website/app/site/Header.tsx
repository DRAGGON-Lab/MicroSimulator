import { cx, IconButton, useTheme, Wordmark } from "@microsimulator/ui";
import { Moon, Sun } from "lucide-react";
import { Link, NavLink } from "react-router";

import { repository } from "./repository.ts";

function Place({ to, children }: { to: string; children: string }) {
  return (
    <NavLink
      to={to}
      className={({ isActive }) =>
        cx(
          "rounded-control px-2.5 py-1.5 text-[14px] font-medium transition-colors duration-150 hover:text-ink",
          isActive ? "text-ink" : "text-muted",
        )
      }
    >
      {children}
    </NavLink>
  );
}

export function Header() {
  const { theme, choose } = useTheme();
  return (
    <header className="sticky top-0 z-20 border-b border-line bg-canvas/85 backdrop-blur-md">
      <div className="mx-auto flex h-14 max-w-[76rem] items-center gap-2 px-5 sm:px-8">
        <Link to="/" className="mr-auto rounded-control" aria-label="Home">
          <Wordmark size={19} />
        </Link>
        <nav aria-label="Site" className="flex items-center">
          <Place to="/docs">Docs</Place>
          <Place to="/download">Download</Place>
          <a
            href={repository}
            className="hidden rounded-control px-2.5 py-1.5 text-[14px] font-medium text-muted transition-colors duration-150 hover:text-ink sm:block"
          >
            GitHub
          </a>
        </nav>
        {/* Both icons are drawn and the theme shows one, so the page drawn
            ahead of time is right in either theme. */}
        <IconButton
          label={
            theme === "dark" ? "Use the light theme" : "Use the dark theme"
          }
          tooltipSide="bottom"
          onClick={() => choose(theme === "dark" ? "light" : "dark")}
        >
          <Sun className="hidden dark:block" />
          <Moon className="dark:hidden" />
        </IconButton>
      </div>
    </header>
  );
}
