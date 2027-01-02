"""Relative viscosity laws for mobile EPS on the experimental CPU backend.

Pass a function to Signal.with_viscosity. It receives a symbolic concentration
in µM of polymer chains and returns viscosity divided by solvent viscosity.
See docs/engine/eps-viscosity.md for data, units and fitting methods.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Sequence
from itertools import pairwise

from ._core import Expr, exp, select  # pyright: ignore[reportMissingModuleSource]

# A signal whose amount counts molecules stores molecules per cubic micrometer.
MOLECULES_PER_UM3_PER_MICROMOLAR = 602.214076


def _bounded(c: Expr, limit: float, ratio: Expr) -> Expr:
    # Zero is outside the engine's valid range [1, infinity). Reject queries
    # outside the fitted domain instead of extrapolating a polymer curve.
    return select(c <= limit, ratio, 0)


def xanthan_jaafar_dilute(c: Expr) -> Expr:
    """Zero-shear xanthan ratio for 0 to 1 µM of chains, Japper-Jaafar et al. (2010).

    Table 1, doi:10.1016/j.jnnfm.2010.07.001. Assume 10⁶ g/mol per chain,
    solution density 1 kg/L and water at 0.001 Pa·s. The supplier reported
    >10⁶ g/mol, not a measured number average. The shifted exponential
    minimizes worst relative error over the first seven nonzero concentrations.
    Below 0.1 µM only the solvent anchor constrains the curve.
    """
    return _bounded(c, 1, 1 + 1.65790348 * (exp(5.10942076 * c) - 1))


def xanthan_mrokowska(c: Expr) -> Expr:
    """Zero-shear xanthan ratio for 0 to 1.4 µM, Mrokowska & Krztoń-Maziopa (2019).

    Supplementary Table T1, doi:10.1038/s41598-019-44233-z. Assume a chain
    molar mass of 10⁶ g/mol (unspecified in the study) and water at 0.001 Pa·s.
    The shifted exponential minimizes worst relative error over six plateaus.
    The interval between water and 0.25 µM has no positive measurements.
    """
    return _bounded(c, 1.4, 1 + 176.174418 * (exp(2.27960855 * c) - 1))


def _endpoint(h: float, k: float, slope: float, neighbor: float) -> float:
    # One-sided PCHIP slope, limited to preserve the shape of the first interval.
    d = ((2 * h + k) * slope - h * neighbor) / (h + k)
    if d * slope <= 0:
        return 0.0
    return math.copysign(min(abs(d), 3 * abs(slope)), slope)


def interpolate(
    law: Callable[[float], float], concentrations: Sequence[float]
) -> Callable[[Expr], Expr]:
    """Sample a numerical viscosity ratio at explicit µM knots, starting at zero.

    The result builds a shape-preserving cubic Hermite interpolant of log
    relative viscosity. The CPU rejects concentrations above the final knot.
    The numerical function runs only while sampling, never in the simulation.
    """
    x = tuple(concentrations)
    h = [b - a for a, b in pairwise(x)]
    if len(x) < 2 or x[0] != 0 or not all(math.isfinite(v) and v > 0 for v in h):
        raise ValueError("provide increasing finite µM concentrations starting at zero")
    ratios = [law(v) for v in x]
    if ratios[0] != 1 or not all(math.isfinite(v) and v >= 1 for v in ratios):
        raise ValueError(
            "relative viscosity must be one at zero and finite and at least one elsewhere"
        )
    y = [math.log(v) for v in ratios]
    slopes = [(y[i + 1] - y[i]) / width for i, width in enumerate(h)]
    d = [slopes[0]]
    for i in range(1, len(slopes)):
        left, right = slopes[i - 1], slopes[i]
        a, b = 2 * h[i] + h[i - 1], h[i] + 2 * h[i - 1]
        d.append((a + b) / (a / left + b / right) if left * right > 0 else 0.0)
    d.append(slopes[-1])
    if len(h) > 1:
        d[0] = _endpoint(h[0], h[1], slopes[0], slopes[1])
        d[-1] = _endpoint(h[-1], h[-2], slopes[-1], slopes[-2])

    def expression(c: Expr) -> Expr:
        result = Expr(0.0)
        for i in reversed(range(len(h))):
            t = (c - x[i]) / h[i]
            delta = y[i + 1] - y[i]
            a = h[i] * d[i]
            b = h[i] * d[i + 1]
            segment = y[i] + t * (a + t * (3 * delta - 2 * a - b + t * (a + b - 2 * delta)))
            result = select(c <= x[i + 1], segment, result)
        return _bounded(c, x[-1], exp(result))

    return expression


# Table 1 with an added water anchor. At the assumed molar mass and density,
# 0.01 wt% gives 0.1 µM. The reported mPa·s values equal ratios to 1 mPa·s.
_JAAFAR = {
    0.0: 1.0,
    0.1: 1.73,
    0.124: 3.15,
    0.25: 6.02,
    0.375: 9.67,
    0.5: 19.7,
    0.7: 53.3,
    1.0: 225.0,
    1.5: 2160.0,
    2.0: 3680.0,
    2.5: 9830.0,
    3.75: 285000.0,
    5.0: 841000.0,
    7.5: 1550000.0,
}


def xanthan_jaafar(c: Expr) -> Expr:
    """Zero-shear xanthan ratio for 0 to 7.5 µM of chains, Japper-Jaafar et al. (2010).

    Log-PCHIP through Table 1, doi:10.1016/j.jnnfm.2010.07.001, and an assumed
    water anchor of 0.001 Pa·s. Assume density 1 kg/L and 10⁶ g/mol per chain
    (the supplier reports >10⁶ g/mol). Below 0.1 µM the curve bridges to water.
    This interpolates fitted plateaus, including their measurement uncertainty.
    """
    return interpolate(_JAAFAR.__getitem__, tuple(_JAAFAR))(c)
