# The decks build with lualatex, because the theme sets its fonts with fontspec.
$pdf_mode = 4;

# latexmk reads this file from slides/, before -cd moves it into a deck's
# folder, so the working directory here is the root of the slides. The theme
# and its logos are found through TEXINPUTS and Outfit through OPENTYPEFONTS,
# which lets a deck in any series load \usetheme{microsimulator}. The trailing
# separator keeps TeX's own search path after these.
use Cwd;
my $slides = getcwd();
ensure_path('TEXINPUTS', "$slides/theme//");
ensure_path('OPENTYPEFONTS', "$slides/theme/fonts//");
