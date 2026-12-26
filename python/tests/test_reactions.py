"""Reactions among a few molecules, against the distributions they are known to have."""

from __future__ import annotations

import math

import microsimulator as ms
import numpy as np
import pytest
from numpy.typing import NDArray

BACKENDS = [backend for backend in ms.BackendKind if ms.backend_available(backend)]

CELLS = 4000


def _model(
    strain: ms.Strain, backend: ms.BackendKind, cells: int = CELLS, length: float = 2.0
) -> ms.Model:
    founders = [
        ms.Founder(position=(10.0 * (index % 64), 10.0 * (index // 64), 0.5), length=length)
        for index in range(cells)
    ]
    return (
        ms.Model.builder("reactions")
        .on(ms.Backend(backend))
        .seed(11)
        .without_mechanics()
        .inoculate(strain, founders)
        .build()
    )


def _assert_moments(counts: NDArray[np.float32], mean: float, variance: float) -> None:
    """Holds a sample to a mean and a variance within five standard errors.

    The error of the variance is that of a normal sample, widened by what a Poisson distribution
    of a small mean adds to it.
    """
    assert abs(float(counts.mean()) - mean) < 5.0 * math.sqrt(variance / counts.size)
    error = variance * math.sqrt((2.0 + 1.0 / mean) / counts.size)
    assert abs(float(counts.var()) - variance) < 5.0 * error


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("steps", [1, 200])
def test_making_and_losing_gives_a_poisson_distribution(
    backend: ms.BackendKind, steps: int
) -> None:
    molecule = ms.Property("n")
    strain = ms.Strain("cell").reacts({molecule: 1}, 6.0).reacts({molecule: -1}, 0.5 * molecule)
    model = _model(strain, backend)
    for _ in range(steps):
        model.step(30.0 / steps)
    counts = model.levels(molecule)
    _assert_moments(counts, 12.0, 12.0)
    # The share of cells at each count from 6 to 18.
    for count in range(6, 19):
        chance = math.exp(-12.0) * 12.0**count / math.factorial(count)
        share = float((counts == count).mean())
        assert abs(share - chance) < 5.0 * math.sqrt(chance * (1.0 - chance) / CELLS)


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_molecule_does_not_pair_with_itself(backend: ms.BackendKind) -> None:
    single, pair = ms.Property("A"), ms.Property("AA")
    total, pairing, parting = 7, 0.3, 0.8
    strain = (
        ms.Strain("cell")
        .starting_with(single, float(total))
        .reacts({single: -2, pair: 1}, pairing * single * (single - 1.0) / 2.0)
        .reacts({single: 2, pair: -1}, parting * pair)
    )
    model = _model(strain, backend)
    model.step(20.0)
    singles, pairs = model.levels(single), model.levels(pair)
    np.testing.assert_array_equal(singles + 2.0 * pairs, total)
    # Pairing and parting balance between every two neighboring states.
    weights = [1.0]
    for held in range(total // 2):
        free = total - 2 * held
        weights.append(weights[-1] * pairing * free * (free - 1) / 2 / (parting * (held + 1)))
    for held, weight in enumerate(weights):
        chance = weight / sum(weights)
        share = float((pairs == held).mean())
        assert abs(share - chance) < 5.0 * math.sqrt(chance * (1.0 - chance) / CELLS)


@pytest.mark.parametrize("backend", BACKENDS)
def test_proteins_come_in_bursts_from_their_messages(backend: ms.BackendKind) -> None:
    """The noise of a gene's protein, by Thattai and van Oudenaarden (2001)."""
    message, protein = ms.Property("mRNA"), ms.Property("protein")
    made, lost, translated, decayed = 0.5, 1.0, 10.0, 0.2
    strain = (
        ms.Strain("cell")
        .reacts({message: 1}, made)
        .reacts({message: -1}, lost * message)
        .reacts({protein: 1}, translated * message)
        .reacts({protein: -1}, decayed * protein)
    )
    model = _model(strain, backend)
    model.step(50.0)
    mean = made * translated / (lost * decayed)
    noise = 1.0 + (translated / lost) / (1.0 + decayed / lost)
    counts = model.levels(protein)
    assert abs(float(counts.mean()) - mean) < 5.0 * math.sqrt(noise * mean / CELLS)
    assert abs(float(counts.var() / counts.mean()) / noise - 1.0) < 0.15


@pytest.mark.parametrize("backend", BACKENDS)
def test_daughters_share_molecules_by_their_biomass(backend: ms.BackendKind) -> None:
    molecule, gene = ms.Property("n"), ms.Property("gene")
    strain = (
        ms.Strain("cell")
        .divides_when(ms.cell.length > 4.0)
        .splitting_at(ms.uniform(0.2, 0.4))
        .starting_with(molecule, 50.0)
        .starting_with(gene, 1.0)
        .sharing([molecule])
        .reacts({gene: 1}, 0.0)
    )
    model = _model(strain, backend, cells=1000, length=5.0)
    model.step(0.0)
    assert model.cell_count == 2000
    ids = np.array([cell.id for cell in model.cells()])
    order = np.argsort(ids)
    counts = model.levels(molecule)[order].reshape(-1, 2)
    biomass = (model.lengths() + 2.0 * model.radii())[order].reshape(-1, 2)
    np.testing.assert_array_equal(counts.sum(axis=1), 50.0)
    share = biomass[:, 0] / biomass.sum(axis=1)
    assert np.ptp(share) > 0.1
    # Each daughter's count is binomial with its own share.
    score = (counts[:, 0] - 50.0 * share) / np.sqrt(50.0 * share * (1.0 - share))
    assert abs(float(score.mean())) < 5.0 / math.sqrt(1000)
    assert abs(float(score.var()) - 1.0) < 5.0 * math.sqrt(2.0 / 1000)
    # What is not shared out, each daughter has whole.
    np.testing.assert_array_equal(model.levels(gene), 1.0)


@pytest.mark.parametrize("backend", BACKENDS)
def test_rates_read_the_molecules_a_cell_holds(backend: ms.BackendKind) -> None:
    molecule, species = ms.Property("n"), ms.Species("made")
    strain = (
        ms.Strain("cell")
        .starting_with(molecule, ms.uniform(0.0, 9.0))
        .reacts({molecule: 1}, 0.0)
        .expresses(species, 2.0 * molecule)
    )
    model = _model(strain, backend, cells=50)
    counts = model.levels(molecule)
    assert len(set(counts)) > 3
    np.testing.assert_array_equal(counts, np.round(counts))
    model.step(0.5)
    np.testing.assert_allclose(model.levels(species), counts, rtol=1e-6)


def test_a_model_repeats_its_reactions() -> None:
    molecule = ms.Property("n")
    strain = ms.Strain("cell").reacts({molecule: 1}, 6.0).reacts({molecule: -1}, 0.5 * molecule)
    runs: list[NDArray[np.float32]] = []
    for _ in range(2):
        model = _model(strain, ms.BackendKind.CPU, cells=100)
        for _ in range(5):
            model.step(0.5)
        runs.append(model.levels(molecule))
    np.testing.assert_array_equal(runs[0], runs[1])


def test_a_step_with_too_many_reactions_fails_and_changes_nothing() -> None:
    molecule = ms.Property("n")
    strain = ms.Strain("cell").starting_with(molecule, 3.0).reacts({molecule: 1}, 1.0e8)
    model = _model(strain, ms.BackendKind.CPU, cells=4)
    with pytest.raises(ValueError, match="too many reactions"):
        model.step(1.0)
    np.testing.assert_array_equal(model.levels(molecule), 3.0)
    model.step(0.0)
