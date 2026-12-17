# Slides

The slide decks about MicroSimulator, written in LaTeX with Beamer. They share one theme, which sets a deck in the palette, faces and gradient of the desktop app and the website, so a talk looks like the software it is about.

## Building

The decks build with `latexmk` and `lualatex`, from a TeX Live installation (2024 or later). Code is highlighted with Node 24 and the packages that `pnpm install` puts in this folder. Run `make` from this folder:

```sh
make                              # list the series and their decks
make template/template            # build one deck to build/template/template.pdf
make template/template/watch      # rebuild it whenever its .tex changes
make template                     # build every deck in a series
make all                          # build every deck
make clean                        # remove intermediate files and keep the PDFs
make distclean                    # remove build/
```

Code is highlighted as the website and the app highlight it: by Shiki, with the app's theme and refinements from `ui/src/code.ts`. `scripts/highlight.ts` turns each file in a series's `code/` folder into `build/<series>/code/<file>.tex`, which `make` does before it builds the series's decks. A watch reads the highlighted code but does not make it again, so after changing a code file, run `make` for the deck.

`latexmk` reads `.latexmkrc` from this folder. That file selects `lualatex` and puts `theme/` on TeX's search paths, so any deck can load the theme with `\usetheme{microsimulator}` whichever series folder it lives in. A deck built some other way, for example by an editor's LaTeX plugin, needs the same `TEXINPUTS` and `OPENTYPEFONTS` that `.latexmkrc` sets, and the series's highlighted code on `TEXINPUTS` as the `Makefile` puts it.

## Layout

- `theme/beamerthememicrosimulator.sty` is the theme.
- `theme/fonts/` holds Outfit, the face for titles, and Inconsolata LGC, the face for code, each with its license. Inconsolata LGC is the fork of Inconsolata that adds Greek and the mathematical symbols Lean uses. Inter comes with TeX Live.
- `theme/logo/` holds the wordmark and the μ mark as PDFs. The wordmarks are made from `docs/assets/microsimulator-wordmark-{light,dark}.svg` and the mark from `theme/logo/mark.svg`, which copies the mark drawn in `ui/src/logo.tsx`, with `rsvg-convert` and `pdfcrop`.
- `scripts/highlight.ts` highlights code for the decks.
- Each other folder is a series. Every `.tex` file directly inside a series folder is a deck, except `series.tex`, which holds the preamble that a series's decks share. A series keeps the figures only its own decks use in a `figures/` folder, and the code they show in a `code/` folder.
- `template/template.tex` is a deck that shows every kind of frame the theme sets. Start a new deck by copying the frames you need from it.

## The theme

Content frames are light by default, because a light frame projects well. `\usetheme[dark]{microsimulator}` sets them on the app's navy instead. Title, section and standout frames are always on the navy stage, as the website's hero is, and any frame can join them with the `stage` option.

Text is set in Inter, titles in Outfit, code in Inconsolata LGC and mathematics in Libertinus Math. Quantities with units are written with siunitx (`\qty{2}{\micro\metre}`), which sets their digits and units in the math face too. The logo's gradient appears in three places only: the mark, the progress bar along the top of each frame, and the rule under a deck's title.

Beyond what Beamer provides, the theme adds:

- `\deckseries{...}`, the name of the series, which is set above the title on the title page;
- `\maketitle`, which makes the title frame;
- the frame options `stage` and `standout`;
- `\sourcefile{<file>}`, which shows a file from the series's `code/` folder in a panel, highlighted by its extension (`.lean`, `.py`, `.cpp`, `.rs`, `.ts` and others);
- `\code{...}` for a name from the source in running text, set in a small chip as the website sets it, and `\source{...}` for a credit under a figure or a table;
- the TikZ styles `ms box`, `ms accent box`, `ms arrow` and `ms label`, and a pgfplots style with the kit's line colors and the viewer's color ramp as the colormap `ms ramp`.
