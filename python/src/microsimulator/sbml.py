"""Compile a bounded SBML Core subset into species rates a strain can express.

The native core reads SBML Level 3 Version 2 Core models with one compartment
of constant size one, and compiles their reactions to a rate plan that every
backend runs. It refuses what it does not take, so a model is either compiled
as written or not at all.
"""

from __future__ import annotations

from ._core import (  # pyright: ignore[reportMissingModuleSource]
    SBMLImportError,
    SBMLRateModel,
    load_sbml,
    parse_sbml,
)

__all__ = ["SBMLImportError", "SBMLRateModel", "load_sbml", "parse_sbml"]
