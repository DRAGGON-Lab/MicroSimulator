import type { ReactNode } from "react";

import { OverlayProvider } from "./overlays.tsx";
import { ThemeProvider, type ThemeChoice } from "./theme.tsx";

// What every screen drawn with the kit stands inside.
export function KitProvider({
  children,
  theme,
}: {
  children: ReactNode;
  theme?: ThemeChoice;
}) {
  return (
    <ThemeProvider {...(theme === undefined ? {} : { initial: theme })}>
      <OverlayProvider>{children}</OverlayProvider>
    </ThemeProvider>
  );
}
