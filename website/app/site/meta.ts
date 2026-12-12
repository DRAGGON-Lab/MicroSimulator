// What a page says of itself to a browser tab, a search engine, and a link
// preview.

const site = "MicroSimulator";
// The host Vercel serves; the bare domain redirects to it.
const origin = "https://www.microsimulator.org";

// The picture a link preview shows, in the 1.91:1 shape that Slack, X, and
// LinkedIn draw at full width. Previews fetch it from another server, so its
// address is absolute.
const card = {
  url: `${origin}/social-card.png`,
  width: "1200",
  height: "630",
  alt: "The MicroSimulator home page: a colony growing in a microfluidic trap.",
};

export function pageMeta(title: string | undefined, description: string) {
  const full = title === undefined ? site : `${title} · ${site}`;
  return [
    { title: full },
    { name: "description", content: description },
    { property: "og:title", content: full },
    { property: "og:description", content: description },
    { property: "og:site_name", content: site },
    { property: "og:type", content: "website" },
    { property: "og:image", content: card.url },
    { property: "og:image:width", content: card.width },
    { property: "og:image:height", content: card.height },
    { property: "og:image:alt", content: card.alt },
    { name: "twitter:card", content: "summary_large_image" },
  ];
}
