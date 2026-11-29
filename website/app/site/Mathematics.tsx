// The relations a run solves, one calculation to a row: its name and what it
// does, the relation, and the symbols the relation uses.

import "katex/dist/katex.min.css";

import type { Calculation } from "./mathematics.ts";

export function Mathematics({ calculations }: { calculations: Calculation[] }) {
  return (
    <dl className="divide-y divide-line border-y border-line">
      {calculations.map((calculation) => (
        <div
          key={calculation.name}
          className="grid gap-x-8 gap-y-4 py-7 sm:grid-cols-[12rem_minmax(0,1fr)]"
        >
          <dt>
            <span className="block font-display text-[17px] font-semibold">
              {calculation.name}
            </span>
            <span className="mt-1 block text-[14px] leading-[1.45] text-quiet">
              {calculation.relation}
            </span>
          </dt>
          <dd className="min-w-0">
            <div
              className="math-display overflow-x-auto text-[19px]"
              dangerouslySetInnerHTML={{ __html: calculation.equation }}
            />
            <p className="mt-4 leading-[1.6] text-muted">{calculation.text}</p>
            <ul className="mt-4 grid grid-cols-2 gap-x-6 gap-y-1.5 text-[14px] text-quiet">
              {calculation.symbols.map((entry) => (
                <li key={entry.meaning} className="flex items-baseline gap-2">
                  <span
                    className="w-6 shrink-0 text-ink"
                    dangerouslySetInnerHTML={{ __html: entry.symbol }}
                  />
                  {entry.meaning}
                </li>
              ))}
            </ul>
          </dd>
        </div>
      ))}
    </dl>
  );
}
