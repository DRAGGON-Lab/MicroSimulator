# The design kit

Everything the [desktop app](../desktop/README.md) and the [website](../website/README.md) draw comes from here. A screen imports its controls from `@microsimulator/ui` and from nowhere else: no native form control, no class written for one place, and nothing straight from `@base-ui/react`, which the kit wraps.

## Using it

The kit is a package of the workspace, used as its source. It has two entries:

| Entry                          | Holds                                                                     |
| ------------------------------ | ------------------------------------------------------------------------- |
| `@microsimulator/ui`           | Every control, the logo, and `KitProvider`, which a screen stands inside. |
| `@microsimulator/ui/theme.css` | Every token of both themes, mapped into Tailwind, and the base styles.    |

An app has one stylesheet, which imports `theme.css` and adds what is the app's alone. The desktop app's is [`desktop/src/app/window.css`](../desktop/src/app/window.css), which makes the page a window: fixed, unselectable, and set at the size of a desktop control. The website's is [`website/app/site.css`](../website/app/site.css), which sets type to be read at length. Neither states a color, radius, shadow, or typeface of its own: one that is missing is added here, for both.

`theme.css` tells Tailwind to scan the kit's own source, so the classes of its controls are built wherever it is imported.

`themeScript` is a script for the head of a page that is drawn before its code runs, as the website's pages are. It sets the theme before the first paint.

## The brand

The palette is the logo's ([`docs/assets/microsimulator-logo.png`](../docs/assets/microsimulator-logo.png)): "μSimulator" in deep navy, with the μ in a gradient from electric blue to cyan.

- **Surfaces are navy**, in both themes' terms: the window is the wordmark's own color, and never a neutral black.
- **The gradient is kept for three things**: the brand (the mark, and the "Micro" of the name), the one primary action on a screen, and the progress of a run. A screen has at most one primary button.
- **The stage takes the theme**, and a cell's color is the same in both: only the ground, the walls and the inks of the flow change. What floats over it uses the `stage-*` tokens.
- **The name written out** is `Wordmark`: "MicroSimulator" with "Micro" in the gradient. Use it wherever the product's name is meant to be read, such as the title bar and the welcome screen. `Logo` (μSimulator) and `LogoMark` are for where the brand is a sign, such as the app icon and an empty stage.
- **Type**: Outfit for the wordmark, headings and large numerals; Inter for interface text, with tabular figures; JetBrains Mono for formulas and document paths only. All three are bundled.
- **Motion** answers an action, in 120 to 200 ms on a strong ease-out. The one motion that runs by itself is the progress line of a run that is playing.

`src/theme.css` holds every token, for the dark and the light theme, and maps them into Tailwind, so `bg-surface`, `text-muted`, `border-line` and the rest are the vocabulary of every screen. `ThemeProvider` follows the system's theme until a person chooses one.

## What is in it

| File           | Holds                                                                                                                                                                    |
| -------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `button.tsx`   | `Button` (primary, solid, subtle, ghost, danger; three sizes; loading), `IconButton`, whose label is its tooltip, and `buttonClass`, for a link that is a call to action |
| `fields.tsx`   | `Field` (label, hint, error), `TextField`, `NumberField`, `TextArea`                                                                                                     |
| `choice.tsx`   | `Switch`, `Checkbox`, `Select`, `Slider`, `Segmented`, `Tabs`                                                                                                            |
| `overlays.tsx` | `Tooltip`, `Popover`, `Menu`, `Dialog`, `toast`                                                                                                                          |
| `layout.tsx`   | `PanelSection`, `PropertyList`, `Stat`, `ColorRamp`, `ListRow`, `Separator`                                                                                              |
| `feedback.tsx` | `Banner`, `Chip`, `EmptyState`, `Kbd`, `Spinner`                                                                                                                         |
| `logo.tsx`     | `Logo`, `LogoMark`, `Wordmark`                                                                                                                                           |

A text or number field reports its value when a person leaves it or presses Enter, and Escape takes back what they typed, so a half-typed number is never taken for a value. A control inside a `Field` takes its id, its description, and its error state from the field.

## Code

Code is colored the same wherever it is shown: in the website's pages and in the desktop app's Code tab. [`src/code.ts`](src/code.ts) holds how.

- `codeTheme` is a theme for a highlighter that reads TextMate grammars, such as [Shiki](https://shiki.style). Each rule gives a kind of token one of the `--ms-code-*` tokens of `theme.css`, so code follows the theme of the page.
- `codeTransformer` colors what a grammar cannot know: a name that begins with a capital is a type, and `ms` is the library's namespace. A grammar takes `Strain` in `ms.Strain("E. coli")` for a call.
- `codeInks` names the inks, for a caller that colors text itself.

The words of a language take the accent, text the green, and numbers the amber. Types, functions, and members take quieter inks of their own, and punctuation recedes.

The kit does not depend on a highlighter. The website runs one when it is built, and the app runs one as the code is typed.

## The gallery

`gallery/main.tsx` shows every part of the kit in every state. It is what is looked at when the kit changes:

```console
pnpm kit:dev
```

and open `http://127.0.0.1:1431`. Add `?theme=light` or `?theme=dark` to start in a theme.

## Adding to it

- A new control gets every state: rest, hover, pressed, focus-visible, disabled, and invalid where it takes a value.
- It works from the keyboard and has an accessible name.
- It is styled with the tokens of `theme.css` only.
- It appears in the gallery in each state.
