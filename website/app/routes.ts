import { index, route, type RouteConfig } from "@react-router/dev/routes";

export default [
  index("routes/home.tsx"),
  route("download", "routes/download.tsx"),
  route("docs", "routes/docs.tsx", [
    index("routes/docs.page.tsx", { id: "docs-index" }),
    route("*", "routes/docs.page.tsx"),
  ]),
  route("*", "routes/not-found.tsx"),
] satisfies RouteConfig;
