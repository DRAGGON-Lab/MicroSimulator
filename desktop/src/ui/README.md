# The design kit

Everything the app draws comes from here. A screen imports its controls from `src/ui` and from nowhere else: no native form control, no class written for one place, and nothing straight from `@base-ui/react`, which the kit wraps.

## The brand

The palette is the logo's ([`docs/assets/microsimulator-logo.png`](../../../docs/assets/microsimulator-logo.png)): "μSimulator" in deep navy, with the μ in a gradient from electric blue to cyan.

- **Surfaces are navy**, in both themes' terms: the window is the wordmark's own color, and never a neutral black.
- **The gradient is kept for three things**: the brand (the mark, and the "Micro" of the name), the one primary action on a screen, and the progress of a run. A screen has at most one primary button.
- **The stage takes the theme**, and a cell's color is the same in both: only the ground, the walls and the inks of the flow change. What floats over it uses the `stage-*` tokens.
- **The name written out** is `Wordmark`: "MicroSimulator" with "Micro" in the gradient. Use it wherever the product's name is meant to be read, such as the title bar and the welcome screen. `Logo` (μSimulator) and `LogoMark` are for where the brand is a sign, such as the app icon and an empty stage.
- **Type**: Outfit for the wordmark, headings and large numerals; Inter for interface text, with tabular figures; JetBrains Mono for formulas and document paths only. All three are bundled.
- **Motion** answers an action, in 120 to 200 ms on a strong ease-out. The one motion that runs by itself is the progress line of a run that is playing.

`theme.css` holds every token, for the dark and the light theme, and maps them into Tailwind, so `bg-surface`, `text-muted`, `border-line` and the rest are the vocabulary of every screen. `ThemeProvider` follows the system's theme until a person chooses one.

## What is in it

| File           | Holds                                                                                                             |
| -------------- | ----------------------------------------------------------------------------------------------------------------- |
| `button.tsx`   | `Button` (primary, solid, subtle, ghost, danger; two sizes; loading) and `IconButton`, whose label is its tooltip |
| `fields.tsx`   | `Field` (label, hint, error), `TextField`, `NumberField`, `TextArea`                                              |
| `choice.tsx`   | `Switch`, `Checkbox`, `Select`, `Slider`, `Segmented`, `Tabs`                                                     |
| `overlays.tsx` | `Tooltip`, `Popover`, `Menu`, `Dialog`, `toast`                                                                   |
| `layout.tsx`   | `PanelSection`, `PropertyList`, `Stat`, `ColorRamp`, `ListRow`, `Separator`                                       |
| `feedback.tsx` | `Banner`, `Chip`, `EmptyState`, `Kbd`, `Spinner`                                                                  |
| `logo.tsx`     | `Logo`, `LogoMark`, `Wordmark`                                                                                    |

A text or number field reports its value when a person leaves it or presses Enter, and Escape takes back what they typed, so a half-typed number is never taken for a value. A control inside a `Field` takes its id, its description, and its error state from the field.

## The gallery

`kit.html` shows every part of the kit in every state. It is what is looked at when the kit changes:

```console
pnpm --filter @microsimulator/desktop dev
```

and open `http://127.0.0.1:1430/kit.html`. Add `?theme=light` or `?theme=dark` to start in a theme.

## Adding to it

- A new control gets every state: rest, hover, pressed, focus-visible, disabled, and invalid where it takes a value.
- It works from the keyboard and has an accessible name.
- It is styled with the tokens of `theme.css` only.
- It appears in the gallery in each state.
