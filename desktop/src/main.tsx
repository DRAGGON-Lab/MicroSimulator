import { StrictMode } from "react";
import { createRoot } from "react-dom/client";

import { App } from "./app/App.tsx";
import { KitProvider } from "@microsimulator/ui";

import "./app/window.css";

createRoot(document.querySelector("#root") as HTMLElement).render(
  <StrictMode>
    <KitProvider>
      <App />
    </KitProvider>
  </StrictMode>,
);
