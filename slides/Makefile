# Builds the slide decks. Each folder beside theme/ and scripts/ is a series,
# and each .tex file directly inside a series is a deck, except series.tex,
# which holds the preamble the decks of a series share. A deck builds to
# build/<series>/<deck>.pdf.
#
#   make                          list the series and their decks
#   make all                      build every deck
#   make <series>                 build every deck in a series
#   make <series>/<deck>          build one deck
#   make <series>/<deck>/watch    rebuild one deck whenever its .tex changes
#   make clean                    remove intermediate files and keep the PDFs
#   make distclean                remove build/
#
# The files in a series's code/ folder are highlighted with Shiki, by
# scripts/highlight.ts, into build/<series>/code/<file>.tex, which a deck shows
# with \sourcefile{<file>}. That needs Node and the packages pnpm installs
# here. A watch does not highlight again; run make for the deck after
# changing a code file.
#
# Run make from this folder: .latexmkrc, which latexmk reads from here, selects
# lualatex and puts theme/ on TeX's search paths.

LATEXMK   := latexmk -cd -interaction=nonstopmode -halt-on-error -file-line-error
HIGHLIGHT := node --no-warnings scripts/highlight.ts
BUILD     := $(CURDIR)/build

DECKS  := $(sort $(basename $(filter-out %/series.tex,$(wildcard */*.tex))))
SERIES := $(sort $(patsubst %/,%,$(dir $(DECKS))))
CODE   := $(addprefix $(BUILD)/,$(addsuffix .tex,$(wildcard $(addsuffix /code/*,$(SERIES)))))

.DEFAULT_GOAL := list

.PHONY: list all clean distclean $(SERIES)

list:
	@for s in $(SERIES); do \
		echo "$$s"; \
		for d in $(DECKS); do case $$d in $$s/*) echo "  $$d";; esac; done; \
	done

all: $(DECKS)

clean:
	@if [ -d build ]; then find build -type f ! -name '*.pdf' -delete; fi

distclean:
	rm -rf build

$(BUILD)/%.tex: % scripts/highlight.ts ../ui/src/code.ts
	@mkdir -p $(@D)
	$(HIGHLIGHT) $< $@

define SERIES_RULE
$(1): $(filter $(1)/%,$(DECKS))
endef

# A deck finds its series's highlighted code on TEXINPUTS.
define DECK_RULES
.PHONY: $(1) $(1)/watch
$(1) $(1)/watch: $(filter $(BUILD)/$(dir $(1))code/%,$(CODE))
$(1):
	TEXINPUTS=$(BUILD)/$(dir $(1))code//: $(LATEXMK) -outdir=$(BUILD)/$(patsubst %/,%,$(dir $(1))) $(1).tex
$(1)/watch:
	TEXINPUTS=$(BUILD)/$(dir $(1))code//: $(LATEXMK) -pvc -outdir=$(BUILD)/$(patsubst %/,%,$(dir $(1))) $(1).tex
endef

$(foreach s,$(SERIES),$(eval $(call SERIES_RULE,$(s))))
$(foreach d,$(DECKS),$(eval $(call DECK_RULES,$(d))))
