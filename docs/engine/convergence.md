# Convergence

A simulation replaces continuous space with a grid and continuous time with steps, so its result differs from the solution of the model. The numerical method converges if this difference goes to zero as the grid and the steps are refined. For MicroSimulator's method this is proved in [Lean](formalization.md), with cells, flow, and signals coupled together, for every [valid model](well-posedness.md) whose events are crossed cleanly. This page measures the convergence of each part on a small problem, and then states the theorem and refines a whole model. The measurements were made with the engine's CPU backend, those of the parts by [`draw_convergence_figures.py`](../../scripts/draw_convergence_figures.py).

## Steps in time

A cell that grows freely at rate 1 lengthens in proportion to its length $L$. From a length of 2 it follows $L(t) = 2e^{t}$, which is 3.29744 at time 0.5. The engine adds $\Delta t\,L$ at each step and falls a little short, because the cell should have sped up during the step. Halving the step halves the error:

| Step $\Delta t$ | Length at time 0.5 | Error | Ratio |
| --- | --- | --- | --- |
| 0.1 | 3.22102 | 0.0764 | |
| 0.05 | 3.25779 | 0.0397 | 1.93 |
| 0.025 | 3.27723 | 0.0202 | 1.96 |
| 0.0125 | 3.28724 | 0.0102 | 1.98 |

The reason is that each step makes a small new error, $\tau\,\Delta t$, and enlarges the one already there, because a cell that is too short also grows too slowly. If $K$ measures how strongly the rate responds to the state, the error $e_n$ after $n$ steps, up to time $T$, satisfies

$$
e_{n+1} \le (1 + K\,\Delta t)\,e_n + \tau\,\Delta t
\qquad\Rightarrow\qquad
e_n \le e^{KT}\,(e_0 + T\,\tau) .
$$

The factor $e^{KT}$ does not depend on the step, while $\tau$ shrinks in proportion to it. An error that behaves like $\Delta t^{\,p}$ is said to be of order $p$, and halving the step divides it by $2^p$. Growth is of first order.

## Flow on a grid

The [resolved flow solver](flow.md#resolved-flow) uses differences of second order in the grid spacing. In a straight channel the exact flow is a parabola, and each halving of the spacing divides the error by four, from 0.0039 with 16 sites across the channel to 0.00006 with 128.

![Error in the velocity against the number of sites across the channel, on logarithmic axes. In a straight channel the error is divided by four each time the number of sites doubles. Past a square block it is halved.](../assets/convergence/flow.svg)

The other line is for the same channel with a square block that closes half of it. The exact flow is not known there, so the figure shows how much the velocity changes, in the mean square, when the spacing is halved. At the corners of the block the gradient of the velocity has no bound: the largest gradient on the grid grows from 21 to 52 over the same refinement. The velocity converges all the same, but at first order. Every trap has such corners at its mouth, so the theorem below does not assume that the flow is smooth, and it gives no rate.

## Signals carried by the flow

A pulse carried along a channel without diffusion should keep its shape. The left panel shows a pulse with a standard deviation of 0.1 after it has traveled a distance of 1, under each of the two [advection schemes](transport.md#advection-schemes).

![Left: a pulse carried along a channel. The upwind scheme lowers its peak from 1 to 0.60 and widens it, and van_leer keeps the peak at 0.88. Right: the error of each scheme against the number of sites per unit length, on logarithmic axes. The error of van_leer falls faster.](../assets/convergence/advection.svg)

The right panel shows the error as the grid is refined, relative to the amount in the pulse, with the time step divided by four at each halving of the spacing. `upwind` approaches first order slowly, and `van_leer` is close to second order. With 256 sites the error of `van_leer` is 26 times smaller.

## The whole model

In a colony these errors feed one another. An error in the flow moves the cells, which then take up nutrient in the wrong place, grow at the wrong rate, and hold back the fluid differently. The proof bounds all of them together, as in the estimate for one cell, with a constant that does not grow as the grid is refined.

Events are found only once per step. If the cell above divides at a length of 3.5, it should do so at time 0.560, but with a step of 0.1 it divides at 0.6. The delay is at most one step, and it does little harm as long as the threshold is crossed [cleanly](well-posedness.md#what-the-theorem-says), which means that the cell goes past it and does not come to rest there.

Let $X_T$ be the state of the model at time $T$, and $X_T^{d}$ that of a run with the same random draws, whose grid spacing, time step, and solver errors are all at most $d$. For every valid model whose events are crossed cleanly, and almost all random draws,

$$
X_T^{d} \to X_T \qquad \text{as } d \to 0 .
$$

Random events are proved to be clean, and so are divisions at lengths drawn at random, as long as cells meet no other thresholds. If cells also die below some level of a nutrient, for example, one of them could settle at exactly that level, and the theorem assumes that this does not happen.

The shape of the device needs no condition of its own, because validation already refuses the shapes that a grid cannot approach. If a round pillar just touches a side wall, the smallest change to either one opens a gap for the fluid, and a grid may show the gap at one spacing and not at the next. The pillar has to overlap the wall or stand clear of it.

The engine can be refined on a whole model too. [`run_convergence_study.py`](../../scripts/run_convergence_study.py) follows one founder in a small trap for 1.6 minutes, through three divisions, while its descendants push on each other, stir the flow, and take up a nutrient supplied at a concentration of 10. The spacing, the time step, and the solver tolerances are halved together, and each run is compared with the next finer one:

| Spacing (µm) | Largest change in a cell | Largest change in what a cell senses | Change in the nutrient |
| --- | --- | --- | --- |
| 1 to 0.5 | 0.115 | 0.0029 | 0.67% |
| 0.5 to 0.25 | 0.062 | 0.0010 | 0.45% |
| 0.25 to 0.125 | 0.025 | 0.0004 | 0.26% |

The first column of changes covers the position and length of a cell, in micrometers, and its direction. The last is the total difference in the nutrient over the trap and its channel, as a share of all of it. It falls most slowly because nearly all of it lies in a thin layer at the outlet, where the concentration drops to zero.

## Where refinement stops

The theorem is about the method as written in Lean, in exact arithmetic, while the engine is a separate program that stores its state in single precision. For the growing cell, the difference appears at very short steps:

![Error in the length of the growing cell against the time step, on logarithmic axes. The error falls in proportion to the step down to about 0.00002 at a step of 0.00001, and rises to 0.001 at a step of 0.000001.](../assets/convergence/rounding.svg)

Near a length of 3, neighboring single-precision numbers are about $2 \times 10^{-7}$ apart. A step of $10^{-6}$ adds only $3 \times 10^{-6}$ to the length, so rounding changes each step by a few percent, and half a million steps add up to more than the shorter step has gained. Solver tolerances have a similar effect, since each step leaves an error of about their size, so tighten them along with the step. To judge whether a particular run is fine enough, [refine it and compare](numerics.md#judging-accuracy).
