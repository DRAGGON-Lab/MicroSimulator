// The coupled model, one law to a row, and what is proved of it, one theorem
// to a panel. Each name leads to its page of the docs.

import "katex/dist/katex.min.css";

import { Link } from "react-router";

import type { Relation, Theorem } from "./mathematics.ts";

export function Relations({ relations }: { relations: Relation[] }) {
  return (
    <dl className="min-w-0 divide-y divide-line self-start border-y border-line">
      {relations.map((relation) => (
        <div key={relation.name} className="py-6">
          <dt className="flex flex-wrap items-baseline justify-between gap-x-6">
            <Link
              to={relation.page}
              className="font-display text-[17px] font-semibold decoration-line-strong underline-offset-3 hover:underline"
            >
              {relation.name}
            </Link>
            <span className="text-[14px] leading-[1.45] text-quiet">
              {relation.kind}
            </span>
          </dt>
          <dd
            className="math-display mt-4 overflow-x-auto text-[26px] max-sm:text-[19px]"
            dangerouslySetInnerHTML={{ __html: relation.equation }}
          />
        </div>
      ))}
    </dl>
  );
}

export function Theorems({ theorems }: { theorems: Theorem[] }) {
  return (
    <div className="grid gap-5 lg:grid-cols-2">
      {theorems.map((theorem) => (
        <article
          key={theorem.name}
          className="flex min-w-0 flex-col rounded-panel border border-line-strong bg-raised p-5 sm:p-6"
        >
          <h3 className="font-display text-[17px] font-semibold">
            <Link
              to={theorem.page}
              className="decoration-line-strong underline-offset-4 hover:underline"
            >
              {theorem.name}
            </Link>
          </h3>
          <p className="mt-1.5 text-[15px] leading-[1.55] text-muted">
            {theorem.text}
          </p>
          <div
            className="math-display my-4 overflow-x-auto text-[16px] max-sm:text-[14px]"
            dangerouslySetInnerHTML={{ __html: theorem.equation }}
          />
          <p className="mt-auto text-[13px] text-quiet">{theorem.scope}</p>
        </article>
      ))}
    </div>
  );
}
