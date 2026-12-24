module

public import MicroSimulator.Device.Basic
public import MicroSimulator.Device.Fields
public import MicroSimulator.Device.Box
public import MicroSimulator.Device.Boundless
public import MicroSimulator.Device.Dish
public import MicroSimulator.Device.Channel
public import MicroSimulator.Device.Cut
public import MicroSimulator.Device.Uniform
public import MicroSimulator.Device.Glue

/-!
# Device

The device a model runs in: a region with walls and ports, its boundary and outward normal, and the
divergence theorem for it. `Box` is a box, `Dish` a cylinder, and `Boundless` a floor and all of
space. `Channel` is a box with ports on two opposite sides, and `Uniform` the flow through it, which
has one velocity everywhere. `Cut` puts walls inside a device, which take a part of its fluid away.
-/
