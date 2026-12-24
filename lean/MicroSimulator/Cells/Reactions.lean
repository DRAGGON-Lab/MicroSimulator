module

public import MicroSimulator.Example /- Example -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_exp -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series /- hasSum_cosh -/
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Reactions among a few molecules

A cell holds a few copies of a gene, some tens of its messages, and whole numbers of each. A
reaction `j` changes the counts `n` by `ν_j`, and while the cell holds `n` it happens at the rate
`a_j(n)`, its *propensity*: the probability per unit time that it happens next. The propensities add
to `a`. Gillespie's direct method (1977) plays the reactions out one at a time, without any error of
discretization:

* the cell waits a time drawn from the exponential distribution of rate `a`;
* the reaction that ends the wait is `j` with the probability `a_j / a`;
* the counts become `n + ν_j`, and the cell waits again.

Over a step `Δt` everything but the counts holds still. A wait that the end of the step cuts short
is thrown away and drawn anew in the next step. Nothing is lost by this, because a wait that has
gone on for a while is still to last as long as a new one (`exp_wait_add`).

## Propensities

A molecule that decays alone at the rate `γ` gives `γ n`. Two molecules of one kind meet in
`n (n - 1) / 2` ways and not in `n² / 2`, since a molecule does not meet itself. A reaction that the
counts do not allow, because one of them would fall below zero, does not happen.

## Waiting without a logarithm

The unit exponential is drawn by comparing uniform numbers alone (von Neumann 1951). Draw `x`, and
then numbers for as long as each is below the last. The run of numbers, with `x` in it, is longer
than `m` with the probability `x^m / m!`, so its length is odd with the probability

  `Σ_j (x^{2 j} / (2 j)! - x^{2 j + 1} / (2 j + 1)!) = exp (-x)`.

If it is odd the draw is `x`. If not, one is added and the drawing begins anew, which happens with
the probability `1 - ∫₀¹ exp (-x) dx = exp (-1)`. So the draw is `k + x` with the density
`exp (-k) exp (-x)`.

Uniform numbers are words of 32 bits, read as `(u + 1/2) / 2³²`. They come from SplitMix64 (Steele,
Lea and Flood 2014), whose `n`th word is a function of the stream and of `n`, so that each cell has
its own stream in each step.

## Two checks

A molecule made at the rate `k` that decays at the rate `γ` comes to the Poisson distribution of
mean `k / γ`: there, making and losing balance between every two neighboring counts
(`poisson_balance`).

A division deals each molecule to a daughter at random, with the probability `p` of the daughter's
share of the biomass. The daughters hold between them what the parent held, and the first holds
`p n` on average (`sum_binomial`, `mean_binomial`).
-/

@[expose] public section

open Finset

namespace MicroSimulator

/-! ## The mathematics of a step -/

/-- **A wait that has gone on for `s` is still to last as long as a new one.** -/
theorem exp_wait_add (a s t : ℝ) :
    Real.exp (-(a * (s + t))) = Real.exp (-(a * s)) * Real.exp (-(a * t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- **A run that begins with `x` has an odd length with the probability `exp (-x)`.** -/
theorem hasSum_odd_run (x : ℝ) :
    HasSum (fun j : ℕ => x ^ (2 * j) / (2 * j).factorial
      - x ^ (2 * j + 1) / (2 * j + 1).factorial) (Real.exp (-x)) := by
  rw [← Real.cosh_sub_sinh]
  exact (Real.hasSum_cosh x).sub (Real.hasSum_sinh x)

/-- **One is added with the probability `exp (-1)`.** -/
theorem one_sub_integral_exp_neg : 1 - ∫ x in (0 : ℝ)..1, Real.exp (-x) = Real.exp (-1) := by
  rw [intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]
  simp

/-- **Making and losing balance** at the Poisson distribution of mean `k / γ`, between the counts
`n` and `n + 1`. -/
theorem poisson_balance {k γ : ℝ} (γ_pos : 0 < γ) (n : ℕ) :
    k * ((k / γ) ^ n / n.factorial) =
      γ * (n + 1) * ((k / γ) ^ (n + 1) / (n + 1).factorial) := by
  rw [Nat.factorial_succ]
  push_cast
  have n_pos : (0 : ℝ) < n + 1 := by positivity
  rw [pow_succ]
  field_simp

/-- **The share of a division** holds some number of the molecules. -/
theorem sum_binomial (p : ℝ) (n : ℕ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) = 1 := by
  have whole := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at whole
  exact (sum_congr rfl fun m _ => by ring).trans whole.symm

/-- **The first daughter holds `p n` molecules on average.** -/
theorem mean_binomial (p : ℝ) (n : ℕ) :
    ∑ m ∈ range (n + 1), (m : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) = p * n := by
  rcases n with _ | n
  · simp
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have each (m : ℕ) : ((m + 1 : ℕ) : ℝ) *
      (((n + 1).choose (m + 1) : ℝ) * p ^ (m + 1) * (1 - p) ^ (n + 1 - (m + 1))) =
      p * (n + 1) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) := by
    have chosen : ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) =
        ((n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    rw [Nat.add_sub_add_right]
    push_cast at chosen ⊢
    linear_combination p ^ (m + 1) * (1 - p) ^ (n - m) * -chosen
  rw [sum_congr rfl fun m _ => each m, ← mul_sum, sum_binomial]
  push_cast
  ring

/-! ## Playing the reactions out -/

namespace Reactions

/-- The step of SplitMix64's stream. -/
def golden : UInt64 := 0x9E3779B97F4A7C15

/-- **The mixing of SplitMix64.** -/
def mix (value : UInt64) : UInt64 :=
  let a := value + golden
  let b := (a ^^^ (a >>> 30)) * 0xBF58476D1CE4E5B9
  let c := (b ^^^ (b >>> 27)) * 0x94D049BB133111EB
  c ^^^ (c >>> 31)

/-- **The `n`th word of a stream**: the upper 32 bits of its `n`th number. -/
def word (stream : UInt64) (n : ℕ) : ℕ :=
  ((mix (stream + UInt64.ofNat n * golden)) >>> 32).toNat

/-- **The length of the run that goes on from `last`**, the word before the `n`th: how many words
from the `n`th on are each below the one before, up to `fuel`. -/
def descent (stream : UInt64) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, last, n =>
    if word stream n < last then descent stream fuel (word stream n) (n + 1) + 1 else 0

/-- **A draw from the unit exponential**, from the `n`th word on, with the number of the word after
those it takes. -/
def wait (stream : UInt64) : ℕ → ℕ → ℚ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    let first := word stream n
    let further := descent stream 64 first (n + 1)
    let after := n + further + 2
    if further % 2 = 0 then ((first + 1 / 2) / 2 ^ 32, after)
    else
      let (rest, last) := wait stream fuel after
      (rest + 1, last)

/-- **A reaction** among counts held in a list. -/
structure Reaction where
  /-- the propensity, at given counts -/
  propensity : List ℤ → ℚ
  /-- the change of each count -/
  change : List ℤ

/-- The counts after a reaction. -/
def Reaction.after (reaction : Reaction) (counts : List ℤ) : List ℤ :=
  List.zipWith (· + ·) counts reaction.change

/-- **The propensity where the counts allow the reaction**, and nothing where one would fall below
zero or the propensity itself is negative. -/
def Reaction.rate (reaction : Reaction) (counts : List ℤ) : ℚ :=
  if (reaction.after counts).all (0 ≤ ·) then max 0 (reaction.propensity counts) else 0

/-- **The reaction that a number falls to**: the first whose propensity, added to those before it,
exceeds `r`. -/
def chosen (counts : List ℤ) (r : ℚ) : List Reaction → Option Reaction
  | [] => none
  | reaction :: others =>
    if r < reaction.rate counts then some reaction
    else chosen counts (r - reaction.rate counts) others

/-- **The counts at the end of a step**, with `left` of it to go, from the `n`th word of the stream
on, over at most `fuel` reactions. -/
def play (reactions : List Reaction) (stream : UInt64) : ℕ → ℕ → ℚ → List ℤ → List ℤ
  | 0, _, _, counts => counts
  | fuel + 1, n, left, counts =>
    let total := (reactions.map (·.rate counts)).sum
    if total = 0 then counts
    else
      let (drawn, next) := wait stream 64 n
      let remaining := left - drawn / total
      if remaining ≤ 0 then counts
      else
        match chosen counts ((word stream next : ℚ) / 2 ^ 32 * total) reactions with
        | none => counts
        | some reaction => play reactions stream fuel (next + 1) remaining (reaction.after counts)

/-- **The ways in which a reaction's molecules meet**: `n` for one molecule of a kind and
`n (n - 1) / 2` for two, multiplied over the kinds. -/
def meetings (counts order : List ℤ) : ℚ :=
  (List.zipWith (fun n o => if o = 1 then (n : ℚ) else if o = 2 then n * (n - 1) / 2 else 1)
    counts order).prod

/-! ### Worked examples -/

/-- **A network of an example**, whose propensities are constants times the ways its molecules
meet. -/
structure Network where
  /-- the length of the step -/
  Δt : ℚ
  /-- the counts of each cell -/
  cells : List (List ℤ)
  /-- the stream of each cell -/
  streams : List UInt64
  /-- of each reaction, its constant, the molecules it takes, and the change it makes -/
  reactions : List (ℚ × List ℤ × List ℤ)

/-- **The worked example of a network**: the counts of each cell at the end of the step. The stream
of a cell is written in four parts of 16 bits, the highest first. -/
def Network.worked (network : Network) (name : String) : Example :=
  let reactions := network.reactions.map fun (k, order, change) =>
    { propensity := fun counts => k * meetings counts order, change := change : Reaction }
  let parts (stream : UInt64) := ([48, 32, 16, 0] : List UInt64).map fun shift =>
    (((stream >>> shift) &&& 0xFFFF).toNat : ℚ)
  let whole (a : List ℤ) := a.map (Int.cast : ℤ → ℚ)
  { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
    inputs := [
      ("step", .number network.Δt),
      ("counts", .list (network.cells.flatMap whole)),
      ("streams", .list (network.streams.flatMap parts)),
      ("constants", .list (network.reactions.map (·.1))),
      ("molecules", .list (network.reactions.flatMap (whole ·.2.1))),
      ("changes", .list (network.reactions.flatMap (whole ·.2.2)))]
    answers := [("counts after", .known (.list
      ((network.cells.zip network.streams).flatMap fun (counts, stream) =>
        whole (play reactions stream 4096 0 network.Δt counts))))] }

/-- **The worked examples of reactions.** -/
def examples : List Example := [
  { Δt := 4, cells := [[0], [0], [7], [40]], streams := [1, 2, 3, 0xFFFFFFFFFFFFFFFF]
    reactions := [(5, [0], [1]), (1 / 2, [1], [-1])] : Network }.worked "made and lost",
  { Δt := 2, cells := [[1, 0, 0, 0], [0, 1, 3, 20], [2, 1, 10, 100]]
    streams := [0x0123456789ABCDEF, 0xFEDCBA9876543210, 42]
    reactions := [
      (1, [1, 0, 0, 0], [-1, 1, 0, 0]), (1 / 4, [0, 1, 0, 0], [1, -1, 0, 0]),
      (8, [0, 1, 0, 0], [0, 0, 1, 0]), (1, [0, 0, 1, 0], [0, 0, -1, 0]),
      (4, [0, 0, 1, 0], [0, 0, 0, 1]), (1 / 8, [0, 0, 0, 1], [0, 0, 0, -1])]
    : Network }.worked "a gene that turns on and off",
  { Δt := 1, cells := [[1, 0], [2, 0], [9, 0], [50, 4]], streams := [5, 6, 7, 8]
    reactions := [(1 / 8, [2, 0], [-2, 1]), (1 / 4, [0, 1], [2, -1])] : Network }.worked
    "pairs that form and part",
  { Δt := 8, cells := [[5, 0], [0, 2]], streams := [9, 10]
    reactions := [(3, [0, 0], [-2, 1])] : Network }.worked "a supply that runs out",
  { Δt := 1, cells := [[3]], streams := [11]
    reactions := [(0, [1], [1]), (-2, [1], [1])] : Network }.worked "nothing happens"]

/-! ## Sharing at division -/

/-- **How many molecules go to a daughter** that holds the fraction `share` of the biomass, from one
number drawn evenly between zero and one for each. -/
def dealt {R : Type*} [LT R] [DecidableLT R] (share : R) (draws : List R) : ℕ :=
  draws.countP (· < share)

/-- **The other daughter holds the rest**: the molecules whose numbers are not below the share. -/
theorem dealt_add_rest (share : ℚ) (draws : List ℚ) :
    dealt share draws + draws.countP (fun u => ¬ u < share) = draws.length := by
  simpa [dealt] using (List.length_eq_countP_add_countP (p := (· < share)) (l := draws)).symm

/-- **The worked examples of sharing**, for daughters of given biomass. -/
def sharingExamples : List Example :=
  let worked (name : String) (biomass : ℚ × ℚ) (draws : List ℚ) : Example :=
    let first := dealt (biomass.1 / (biomass.1 + biomass.2)) draws
    { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
      inputs := [("biomass", .list [biomass.1, biomass.2]), ("draws", .list draws)]
      answers := [("first", .known (.number first)),
        ("second", .known (.number (draws.length - first)))] }
  [worked "equal daughters" (3, 3) [1 / 8, 7 / 8, 3 / 8, 5 / 8, 1 / 4],
    worked "a small daughter" (1, 3) [1 / 8, 1 / 4, 3 / 8, 15 / 64, 0, 3 / 4],
    worked "nothing to share" (1, 2) []]

end Reactions

end MicroSimulator
