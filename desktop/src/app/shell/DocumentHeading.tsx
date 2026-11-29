// What is open, at the head of the page that shows it: its title, the file
// it is kept in, and whether that file has what the page shows.

import { Chip } from "@microsimulator/ui";
import type { Controller } from "../controller.ts";
import { fileName, formatCount, titleCase } from "../format.ts";

export function DocumentHeading({ app }: { app: Controller }) {
  const { open, viewing } = app;
  if (viewing !== null) {
    return (
      <Heading
        title={viewing.name}
        detail={viewing.recording === undefined ? "Scene" : "Recording"}
      />
    );
  }
  if (open === null) {
    return null;
  }
  return (
    <Heading
      title={titleCase(open.effective.spec?.title ?? "Untitled")}
      detail={
        open.path === null ? (
          "Not saved to a file"
        ) : (
          <span className="font-mono">{fileName(open.path)}</span>
        )
      }
    >
      {open.dirty && open.path !== null ? (
        <Chip tone="warning">Edited</Chip>
      ) : null}
      {open.issues.length === 0 ? null : (
        <Chip tone="danger">
          {formatCount(open.issues.length, "issue", "issues")}
        </Chip>
      )}
    </Heading>
  );
}

function Heading({
  title,
  detail,
  children,
}: {
  title: string;
  detail: React.ReactNode;
  children?: React.ReactNode;
}) {
  return (
    <header className="shrink-0 border-b border-line px-4 pt-3.5 pb-3">
      <h1 className="truncate font-display text-[15px] leading-tight font-semibold tracking-[-0.01em]">
        {title}
      </h1>
      <div className="mt-1 flex min-w-0 items-center gap-2 text-[12px] text-quiet">
        <span className="truncate">{detail}</span>
        {children}
      </div>
    </header>
  );
}
