import { reactRouter } from "@react-router/dev/vite";
import tailwindcss from "@tailwindcss/vite";
import { defineConfig } from "vitest/config";

export default defineConfig({
  plugins: [tailwindcss(), ...(process.env["VITEST"] ? [] : [reactRouter()])],
  clearScreen: false,
  server: { host: "127.0.0.1", port: 1432, strictPort: true },
  test: { include: ["tests/**/*.test.ts"] },
});
