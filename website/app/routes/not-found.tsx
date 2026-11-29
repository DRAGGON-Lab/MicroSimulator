import { pageMeta } from "../site/meta.ts";
import { NotFound } from "../site/NotFound.tsx";

export const meta = () =>
  pageMeta("Page not found", "There is no page at this address.");

export default NotFound;
