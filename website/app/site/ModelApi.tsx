// One model, in each language of the model API.

import { Tabs } from "@microsimulator/ui";
import { useState } from "react";

import type { Language } from "./model-examples.ts";

const languages = [
  { value: "python", label: "Python" },
  { value: "cpp", label: "C++" },
  { value: "rust", label: "Rust" },
  { value: "typescript", label: "TypeScript" },
] as const;

export function ModelApi({ examples }: { examples: Record<Language, string> }) {
  const [language, setLanguage] = useState<Language>("python");
  return (
    <div className="min-w-0 overflow-hidden rounded-panel border border-line bg-sunken text-[14px]">
      <Tabs
        aria-label="Language"
        value={language}
        tabs={languages}
        onChange={setLanguage}
      />
      {/* The code brings its own frame elsewhere. Here the tabs' is its. */}
      <div
        className="code-framed"
        dangerouslySetInnerHTML={{ __html: examples[language] }}
      />
    </div>
  );
}
