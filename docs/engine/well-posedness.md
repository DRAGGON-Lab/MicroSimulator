# Well-posedness

A model is well-posed if its equations have exactly one solution and that solution varies continuously with the starting state. Every model that passes MicroSimulator's validation has this property, by a theorem proved in [Lean](formalization.md).

## A model without a solution

Suppose a species activates its own production at a rate equal to the square of its level $q$, while growth dilutes it at rate 1. In a cell that starts with a level of 2,

$$
\frac{dq}{dt} = q^2 - q, \quad q(0) = 2 \qquad\Rightarrow\qquad q(t) = \frac{1}{1 - e^{t}/2} .
$$

The denominator reaches zero at $t = \ln 2 \approx 0.69$, where the level becomes infinite. A simulation gives no sign of this. At time 0.8, Euler's method reports a level of 13 with a step of 0.1, 34 with half that step, and 348 with half again. None of these numbers approximates anything, because the model has no solution at that time.

A better numerical method would not help, since the fault is in the model. No promoter speeds up without limit. With a rate that levels off, such as $8q^2/(4 + q^2)$, the solution exists for all time, and MicroSimulator accepts the model. It refuses the first one with an error that explains the problem.

## What the theorem says

Chance plays a part in a colony: daughters turn by a random angle, and swimming cells tumble at random times. The theorem therefore fixes the random draws, written $\omega$, and considers the state $X_T(x_0, \omega)$ that a colony reaches at time $T$ from the starting state $x_0$. For every valid model and almost every $\omega$, this state exists and is unique, and it is reached through finitely many events. It also has a probability distribution, which is what the statistics of repeated runs estimate.

The last part of the theorem is that nearby starts lead to nearby states:

$$
X_T(x, \omega) \to X_T(x_0, \omega) \qquad \text{as } x \to x_0 .
$$

This holds when the thresholds of events are crossed cleanly. A cell that stopped growing at exactly its division length would divide, while one that started slightly shorter never would, however small the difference. The precise statement is in [`Statement.lean`](../../lean/MicroSimulator/WellPosedness/Statement.lean).

## How validation recognizes these models

Validation does not solve the equations. It examines the expressions in a model for the ways in which a solution can break down.

The example above fails because a quantity feeds its own growth too strongly. Validation finds every such loop, including those that pass through other species, signals, or the growth of the colony, and requires production to rise no faster than in proportion to the quantities in the loop.

A solution can also break down where a rate jumps. If cells consume a nutrient faster than it arrives whenever its level is at least 1, and stop below that, the level falls to 1 and can neither stay there nor go lower. Rates must therefore be continuous, and a switch is written as a Hill function, as steep as needed. Uptake must fall to zero as a signal runs out, and two strains may not have conditions that turn a cell back and forth at the same instant.

The full set of conditions is defined in [`Valid.lean`](../../lean/MicroSimulator/Document/Check/Valid.lean). They are cautious, so [some harmless models](../development/well-posedness.md) are refused as well. The theorem is about the check as written in Lean, and tests compare the engine's own version with it.
