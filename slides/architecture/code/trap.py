import microsimulator as ms

nutrient = ms.Signal("nutrient")
ecoli = (ms.Strain("E. coli")
    .grows(ms.monod(nutrient, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8)))
chip = (ms.TrapChannel(trap=(40, 20, 1.5), channel_width=20)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10)))
model = (ms.Model.builder("trap").inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(35, 0, 0))])
    .resolving_flow_every(5, ms.FlowFeedback()).build())
