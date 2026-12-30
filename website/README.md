# MicroSimulator website

The site at [microsimulator.org](https://microsimulator.org): what MicroSimulator is, where to get the desktop app, and the documentation.

![The home page: the product's name and what it does beside a recorded run of a trap, above the app's welcome screen](../docs/assets/website-home.png)

It is drawn with the [design kit](../ui/README.md) that the desktop app is drawn with, so the two look alike because they share their tokens and controls.

## Pages

| Address     | Shows                                                                                                                                   |
| ----------- | --------------------------------------------------------------------------------------------------------------------------------------- |
| `/`         | An introduction: a recorded run of a trap on the stage, the app, the equations and what is proved of them, the model API, the backends. |
| `/download` | The app for each platform. No version is released, so it shows how to build from source.                                                |
| `/docs/...` | Every Markdown document under [`docs/`](../docs), but for the notes kept for contributors.                                              |

The documentation is read from the repository's `docs/` when the site is built, and is not copied. `docs/guides/signaling.md` is the page `/docs/guides/signaling`, and a directory's `README.md` is the page of the directory. A link to another published document leads to its page; a link to anything else in the repository leads to it on GitHub. `app/docs/manifest.ts` states the order of the documents beside the page.

## The run on the home page

The stage on the home page plays a recording of [`examples/microfluidic_trap.py`](../examples/microfluidic_trap.py) that the engine made: every cell's place, length, and growth rate at every other step, and the flow through the device's mid-plane at every tenth. Nothing in it is drawn by a rule of the site's own. The page colors cells by growth rate over the range of the run, and paints the flow's change since the run began in the app's disturbance colors, on the scale the app gives it. The specks in the channel are carried by the recorded flow.

`scripts/record_trap.py` writes the recording to `public/recordings/trap.bin`, and its own comment states the file's layout. A run with one seed on one backend writes the same bytes again. Record it anew when the example or the engine changes what the run does:

```console
uv sync --group dev
uv run python website/scripts/record_trap.py
```

Adding `?frame=450` to the home page's address holds the stage at that frame of the recording, to look at one moment of it.

## Run it

```console
pnpm install
pnpm website:dev
```

and open `http://127.0.0.1:1432`.

## How it is built

React, Tailwind, and React Router on Vite. No server runs behind the site: `react-router.config.ts` lists every page, and the build draws each to an HTML file under `build/client`, which then starts as a React app in the browser.

| Part          | Where            | What it does                                                                                               |
| ------------- | ---------------- | ---------------------------------------------------------------------------------------------------------- |
| Frame         | `app/root.tsx`   | The document, the theme set before first paint, the header and the footer.                                 |
| Pages         | `app/routes/`    | The home page, the download page, and the documentation's frame and page.                                  |
| Site parts    | `app/site/`      | The header, the footer, the app's window, the stage that plays the recorded run, the model API's examples. |
| Documentation | `app/docs/`      | Which documents are published, where links lead, and Markdown made into a page.                            |
| Styles        | `app/site.css`   | The kit's `theme.css`, and over it the type of a page that is read at length.                              |
| Hosting       | `wrangler.jsonc` | Cloudflare serves `build/client` as files.                                                                 |

### Styles

`app/site.css` imports `@microsimulator/ui/theme.css` and adds only what a page needs that an app's window does not: a reading size, the prose of a rendered document, and the colors of code. All of it is written in the kit's tokens, so both themes follow. A color, radius, shadow, or typeface that the site needs and the kit lacks is added to the kit.

## Develop

```console
pnpm --filter @microsimulator/website format:check
pnpm --filter @microsimulator/website check
pnpm --filter @microsimulator/website test
pnpm website:build
```

The tests render every published document and fail on a link to a page or a heading that does not exist.

`pnpm --filter @microsimulator/website preview` serves the built site as Cloudflare will.

## Deploy

The `Website` workflow builds the site on every pull request that touches it and on every push to `master`. It deploys with `wrangler deploy` only when it is started by hand on `master`, from the Actions tab or with `gh workflow run website.yml`. A deploy needs two repository secrets: `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID`. The address microsimulator.org is attached to the `microsimulator-website` Worker as a custom domain in Cloudflare.
