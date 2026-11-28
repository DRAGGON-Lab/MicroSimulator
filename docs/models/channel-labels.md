# Species and signal labels

Numerical channel indices determine rate-plan inputs, storage order, and viewer preferences. Labels only describe those indices. They are never inferred from Python variable names.

## Models

A model's labels are the names of its symbols. Each `Species` and `Signal` is declared with a name, and a model's channels take those names in channel order:

```python
green = ms.Species("Green reporter")
red = ms.Species("Red reporter")
nutrient = ms.Signal("Nutrient")
cue = ms.Signal("Extracellular cue")

cell = ms.Strain("cell").starting_with(green, 0.25).starting_with(red, 0.75)
medium = (
    ms.Chamber(lattice=ms.Lattice(origin=(0.0, 0.0, 0.0), shape=(4, 4, 1)))
    .carrying(nutrient, ms.Medium(diffusion=0.1, initial=0.25))
    .carrying(cue, ms.Medium(diffusion=0.2, initial=0.75))
)
```

Species take the order the strains first name them in, and signals the order the device carries them in. `model.species_names` and `model.signal_names` list them, and `model.channel_metadata` is the same labels as a `ChannelMetadata`. Checkpoints, scenes, and the live viewer of a model carry these labels.

`ChannelMetadata(species=..., signals=...)` states labels for a bare `Simulation`. Each supplied tuple must contain exactly one entry per corresponding numerical channel. Use `None` for an unnamed entry, or omit a whole group to leave all its channels unnamed. Exporters validate the counts against the current state. Empty strings and whitespace-only strings display the same fallback as `None`, while retaining their exact supplied text in files. Labels must be Unicode scalar strings; unpaired surrogates are rejected. Presentation collapses and trims ASCII whitespace like an HTML option label before checking for duplicates; serialized metadata retains the original text. Duplicate names are valid and display their numerical indices for disambiguation. If a supplied name imitates one of those generated labels (for example, `GFP`, `GFP`, and `GFP [0]`), all labels in that species or signal group receive their indices so every displayed name remains distinct. Labels, including HTML-like strings, render as text.

The complete [named-channel model](../../examples/named_channels.py) declares two species and two signals:

```sh
uv run microsimulator run --model examples/named_channels.py --backend cpu --seed 17 --steps 2 --dt 0.01 --output named.json
uv run microsimulator view --resume named.json --backend cpu --dt 0.01
```

A checkpoint of a model holds its whole definition, so `--resume` restores the labels with everything else and needs no model file. `ms.Model.load("named.json", ms.cpu())` does the same from Python.

## Data-only export and low-level APIs

Labels are stored in the checkpoint's own `channel_metadata` member, beside the model definition in its `controller` member, so reading them never requires building a model. Scene version 3 carries the same ordered arrays. Use the bundle's labels explicitly when exporting or saving native state directly:

```python
from microsimulator import capture_scene, load_checkpoint_bundle, save_checkpoint, save_scene

bundle = load_checkpoint_bundle("named.json")
frame = capture_scene(bundle.simulation, channel_metadata=bundle.channel_metadata)
save_scene(frame, "named.scene.json")
save_checkpoint(
    bundle.simulation,
    "copy.json",
    provenance=bundle.provenance,
    controller=bundle.controller,
    channel_metadata=bundle.channel_metadata,
)
```

`capture_scene` and `save_checkpoint` also accept `channel_metadata` for a bare `Simulation`, with `controller` left as `None`. A bare `Simulation` does not own labels. Therefore `load_checkpoint` refuses a file with non-null labels, just as it refuses a non-null controller payload: use `load_checkpoint_bundle` to avoid silently losing labels. Such a named, bare checkpoint is exported or continued through the bundle API; `run --resume` and `view --resume` accept only a checkpoint that holds a model. Named models use the resume command above.

Scenes support at most 4096 species and 4096 signals per frame, independently, including unnamed channels and empty colonies. `MAX_SCENE_CHANNELS` exposes this presentation budget; oversized export fails with `SceneError` before copying native state or expanding labels. Native simulation and checkpoint counts are not limited by this budget. `CheckpointBundle.channel_metadata` always holds one entry per channel, with `None` for an unnamed channel. A `ChannelMetadata` built with an omitted group leaves that group as `None`; `.resolved(species_count, signal_count)` expands it to explicit unnamed entries.

Within a live dataset, channel choices stay keyed by kind and index. Renaming a channel does not change its concentration or select another channel. Frames, reset, and replay retain the same labels through the shared scene parser. Opening another dataset establishes a new presentation identity.

## SBML labels

`SBMLRateModel.channel_metadata` explicitly maps nonempty species names to labels and falls back to SBML species identifiers when names are missing. It preserves the imported species order. `SBMLRateModel.species` gives the same species as `Species` symbols, named by those labels, and `apply` has a strain express every one of them at its imported rate from its initial level:

```python
import microsimulator as ms

def build(context: ms.ModelContext) -> ms.Model:
    rates = ms.load_sbml("model.xml")
    cell = rates.apply(ms.Strain("cell"))
    return (
        ms.Model.builder("my-sbml-model")
        .on(context.on)
        .seed(context.seed)
        .inoculate(cell, [ms.Founder()])
        .build()
    )
```

The [SBML repressilator model](../../examples/sbml_repressilator.py) is a complete example: it reads its reactions, parameters, and initial levels from [`sbml_repressilator.xml`](../../examples/sbml_repressilator.xml) and grows a colony whose cells each run the circuit.

SBML species identifiers remain authoritative for compilation, and where two species share a label the symbols take the identifiers as their names. If the model also has extracellular signals, declare each as a `Signal` with its own name. The SBML importer does not infer extracellular signal identities.
