// The models that come with the app: those of the specification's fixtures
// that the example and tutorial programs declare.

const sources = import.meta.glob<string>(
  "../../../spec/v1alpha1/examples/{example,tutorial}-*.model.json",
  { query: "?raw", import: "default", eager: true },
);

export interface Example {
  name: string;
  title: string;
  group: "Examples" | "Tutorials";
  text: string;
}

export const examples: Example[] = Object.entries(sources)
  .map(([path, text]): Example => {
    const name = path.replace(/^.*\/|\.model\.json$/g, "");
    const document = JSON.parse(text) as { spec?: { title?: string } };
    const title = document.spec?.title ?? name;
    return {
      name,
      title: title.charAt(0).toUpperCase() + title.slice(1),
      group: name.startsWith("tutorial-") ? "Tutorials" : "Examples",
      text,
    };
  })
  .sort((first, second) => first.title.localeCompare(second.title));
