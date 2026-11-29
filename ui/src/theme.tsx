// Which theme the window wears: the system's, unless a person chose one.

import {
  createContext,
  useCallback,
  useContext,
  useEffect,
  useMemo,
  useState,
  type ReactNode,
} from "react";

export type Theme = "light" | "dark";
export type ThemeChoice = Theme | "system";

interface ThemeState {
  // What a person chose.
  choice: ThemeChoice;
  // What the window wears as a result.
  theme: Theme;
  choose(choice: ThemeChoice): void;
}

const ThemeContext = createContext<ThemeState | null>(null);
const storageKey = "microsimulator.theme";

/**
 * A script for a page's head, for a page that is drawn before its code
 * runs: it sets the theme a person chose, or the system's, before the first
 * paint, as `ThemeProvider` does once it mounts.
 */
export const themeScript =
  `(function(){var t;try{t=localStorage.getItem(${JSON.stringify(storageKey)})}catch(e){}` +
  `if(t!=="light"&&t!=="dark"){t=window.matchMedia&&matchMedia("(prefers-color-scheme: light)").matches?"light":"dark"}` +
  `document.documentElement.dataset.theme=t})()`;

// Where a page is drawn ahead of time there is no window, and the theme is
// the dark one until the page's script sets it.
function systemTheme(): Theme {
  return typeof window !== "undefined" &&
    typeof window.matchMedia === "function" &&
    window.matchMedia("(prefers-color-scheme: light)").matches
    ? "light"
    : "dark";
}

function stored(): ThemeChoice {
  if (typeof window === "undefined") {
    return "system";
  }
  try {
    const value = window.localStorage.getItem(storageKey);
    return value === "light" || value === "dark" ? value : "system";
  } catch {
    return "system";
  }
}

export function ThemeProvider({
  children,
  initial,
}: {
  children: ReactNode;
  // A theme to start in, in place of what a person chose before.
  initial?: ThemeChoice;
}) {
  const [choice, setChoice] = useState<ThemeChoice>(() => initial ?? stored());
  const [system, setSystem] = useState<Theme>(systemTheme);

  useEffect(() => {
    if (typeof window.matchMedia !== "function") {
      return;
    }
    const query = window.matchMedia("(prefers-color-scheme: light)");
    const follow = () => setSystem(query.matches ? "light" : "dark");
    query.addEventListener("change", follow);
    return () => query.removeEventListener("change", follow);
  }, []);

  const theme = choice === "system" ? system : choice;
  useEffect(() => {
    document.documentElement.dataset["theme"] = theme;
  }, [theme]);

  const choose = useCallback((next: ThemeChoice) => {
    setChoice(next);
    try {
      if (next === "system") {
        window.localStorage.removeItem(storageKey);
      } else {
        window.localStorage.setItem(storageKey, next);
      }
    } catch {
      // A window with no storage keeps the choice until it closes.
    }
  }, []);

  const state = useMemo(
    () => ({ choice, theme, choose }),
    [choice, theme, choose],
  );
  return (
    <ThemeContext.Provider value={state}>{children}</ThemeContext.Provider>
  );
}

export function useTheme(): ThemeState {
  const state = useContext(ThemeContext);
  if (state === null) {
    throw new Error("useTheme is used inside a ThemeProvider");
  }
  return state;
}
