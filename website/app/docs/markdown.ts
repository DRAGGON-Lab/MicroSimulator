// Turns a document of the repository into a page: its HTML, its title, and
// the headings a reader moves between.

import rehypeShiki from "@shikijs/rehype";
import type { Element, Root } from "hast";
import { toString } from "hast-util-to-string";
import rehypeKatex from "rehype-katex";
import rehypeSlug from "rehype-slug";
import rehypeStringify from "rehype-stringify";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import remarkParse from "remark-parse";
import remarkRehype from "remark-rehype";
import { codeTheme, codeTransformer } from "@microsimulator/ui";
import type {
  BundledLanguage,
  ShikiTransformer,
  ThemeRegistration,
} from "shiki";
import { unified } from "unified";
import { visit } from "unist-util-visit";

import { rewriteImage, rewriteLink } from "./links.ts";

export interface Heading {
  id: string;
  text: string;
  depth: 2 | 3;
}

export interface Page {
  title: string;
  html: string;
  headings: Heading[];
}

// Code is colored by the design kit's theme, as it is in the app, so that
// it follows the theme of the page.
const coloring = {
  theme: codeTheme as ThemeRegistration,
  transformers: [codeTransformer as ShikiTransformer],
};

const languages: BundledLanguage[] = [
  "c",
  "cmake",
  "console",
  "cpp",
  "json",
  "lean",
  "powershell",
  "python",
  "rust",
  "sh",
  "toml",
  "typescript",
  "yaml",
];

export async function highlight(code: string, lang: string): Promise<string> {
  const file = await unified()
    .use(remarkParse)
    .use(remarkRehype)
    .use(rehypeShiki, { ...coloring, langs: languages })
    .use(rehypeStringify)
    .process("```" + lang + "\n" + code.trimEnd() + "\n```");
  return String(file);
}

export async function renderPage(from: string, source: string): Promise<Page> {
  let title = "";
  const headings: Heading[] = [];

  const file = await unified()
    .use(remarkParse)
    .use(remarkGfm)
    .use(remarkMath)
    .use(remarkRehype)
    .use(rehypeKatex)
    .use(rehypeSlug)
    .use(() => (tree: Root) => {
      visit(tree, "element", (node: Element, index, parent) => {
        if (node.tagName === "h1" && title === "") {
          // The page draws its title itself.
          title = toString(node);
          if (parent !== undefined && index !== undefined) {
            parent.children.splice(index, 1);
            return index;
          }
        }
        if (node.tagName === "h2" || node.tagName === "h3") {
          headings.push({
            id: String(node.properties["id"]),
            text: toString(node),
            depth: node.tagName === "h2" ? 2 : 3,
          });
        }
        if (
          node.tagName === "a" &&
          typeof node.properties["href"] === "string"
        ) {
          const link = rewriteLink(from, node.properties["href"]);
          node.properties["href"] = link.href;
          if (link.external) {
            node.properties["rel"] = ["noreferrer"];
          }
        }
        if (
          node.tagName === "img" &&
          typeof node.properties["src"] === "string"
        ) {
          node.properties["src"] = rewriteImage(from, node.properties["src"]);
          node.properties["loading"] = "lazy";
        }
        // A table scrolls inside itself where the page is narrower than it.
        if (
          node.tagName === "table" &&
          parent !== undefined &&
          index !== undefined &&
          !(parent.type === "element" && parent.tagName === "div")
        ) {
          parent.children[index] = {
            type: "element",
            tagName: "div",
            properties: { className: ["table-scroll"] },
            children: [node],
          };
        }
        return undefined;
      });
    })
    .use(rehypeShiki, {
      ...coloring,
      langs: languages,
      fallbackLanguage: "text",
      defaultLanguage: "text",
    })
    .use(rehypeStringify)
    .process(source);

  return { title, html: String(file), headings };
}
