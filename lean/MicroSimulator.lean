module

public import MicroSimulator.Notation
public import MicroSimulator.Model.Calculus

/-!
# MicroSimulator

The mathematics of the engine, imported in reading order: the notation, then rods and their
division, growth and its response to load, the contact problem that joins the two, the device and
the flow through it, the motion of a rod in that flow, the transport of solutes, and the coupled
model. The modules under `Model` state what is modeled. The modules under `Scheme` state what a
kernel computes.
-/
