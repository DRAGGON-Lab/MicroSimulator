import dark from "../../../docs/assets/desktop-app.png";
import light from "../../../docs/assets/desktop-app-light.png";

// A picture of the app's window, and where the window lies in it, in the
// picture's own pixels.
interface Picture {
  source: string;
  width: number;
  height: number;
  window: { left: number; top: number; width: number; height: number };
  // Shown in the theme the picture was taken in.
  shown: string;
}

const pictures: Picture[] = [
  {
    source: dark,
    width: 2000,
    height: 1304,
    window: { left: 73, top: 50, width: 1854, height: 1158 },
    shown: "hidden dark:block",
  },
  {
    source: light,
    width: 2000,
    height: 1250,
    window: { left: 0, top: 0, width: 2000, height: 1250 },
    shown: "dark:hidden",
  },
];

// The app's window in the page's theme, cut to the window's own edge.
export function AppWindow({ alt }: { alt: string }) {
  return pictures.map(({ source, width, height, window, shown }) => (
    <div
      key={source}
      className={`overflow-hidden rounded-[1.1%/1.75%] shadow-float ${shown}`}
      style={{ aspectRatio: `${window.width} / ${window.height}` }}
    >
      <img
        src={source}
        alt={alt}
        width={width}
        height={height}
        loading="lazy"
        className="block h-auto max-w-none"
        style={{
          width: `${(width / window.width) * 100}%`,
          marginLeft: `${(-window.left / window.width) * 100}%`,
          marginTop: `${(-window.top / window.width) * 100}%`,
        }}
      />
    </div>
  ));
}
