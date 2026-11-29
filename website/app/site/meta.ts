// What a page says of itself to a browser tab, a search engine, and a link
// preview.

const site = "MicroSimulator";

export function pageMeta(title: string | undefined, description: string) {
  const full = title === undefined ? site : `${title} · ${site}`;
  return [
    { title: full },
    { name: "description", content: description },
    { property: "og:title", content: full },
    { property: "og:description", content: description },
    { property: "og:site_name", content: site },
    { property: "og:type", content: "website" },
  ];
}
