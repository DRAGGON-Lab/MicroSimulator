module

public import MicroSimulator.Cells.Rod
public import MicroSimulator.Cells.Cell
public import MicroSimulator.Cells.Kernel
public import MicroSimulator.Cells.Tent
public import MicroSimulator.Cells.TentBound
public import MicroSimulator.Cells.TentToWalls
public import MicroSimulator.Cells.Division
public import MicroSimulator.Cells.Reactions
public import MicroSimulator.Cells.Reading
public import MicroSimulator.Cells.Dealing
public import MicroSimulator.Cells.Shedding
public import MicroSimulator.Cells.Tumbling

/-!
# Cells

A cell: a rod with a full length and a biomass, its division into two daughters, the runs and
tumbles of one that swims, the reactions among the few molecules it holds and how a division deals
them out, and the matrix it sheds.
-/
