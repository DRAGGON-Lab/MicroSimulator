module

public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_Ico_consecutive -/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset /- Finset.sum_le_sum_of_subset -/
public import Mathlib.Data.Nat.Log /- Nat.clog -/
public import Mathlib.Tactic.Ring /- ring -/

/-!
# Prefix sums

The engine builds its variable-length lists in three passes: every element *counts* what it
will write, a *scan* turns the counts into running totals, and every element *fills* its own
range of the output. The scan is the *inclusive prefix sum*

  `ends k = values 0 + values 1 + ⋯ + values k`

of unsigned counts. Element `k` then owns the slots from `ends (k - 1)`, or from zero for the
first element, up to but not including `ends k`, and the last entry is the length of the whole
list. This module states the scan as each backend computes it and proves that the three
computations agree with the sum above, and that the ranges it hands out are of the right
length, do not overlap, and lie below the total.

The counts are natural numbers and nothing here is rounded. The engine's counts are 32-bit and
its hosts check a total against the capacity of the list it indexes; overflow is not modeled.

Three algorithms that compute the scan are stated here. A fourth is not: in the contact step
the Metal and CUDA backends scan within one group of threads, each thread summing a run of the
input and the runs' totals scanned by doubling.

* *In order.* The CPU backend calls `std::inclusive_scan`, in `inclusive_scan` of
  `cpp/cpu/cpu_scan.hpp` and in `scan` of `cpp/cpu/cpu_contact_step.cpp`. This is
  `inclusiveScan`. The CUDA cell kernels call the library routine `cub::DeviceScan::InclusiveSum`
  in `encode_scan` of `cpp/cuda/cuda_cell_kernels.cu`, which is taken to compute the same sum.
* *By doubling.* The kernel `inclusive_scan_step`, in `cpp/cuda/kernels/scan.cu` and in
  `cpp/metal/kernels/coupled_rates.metal`, adds to every entry the entry `offset` places before
  it. The hosts, `encode_inclusive_scan` in `cpp/metal/metal_backend.mm` and the loop in
  `cpp/cuda/kernels/coupled_rates.cu`, apply it with the offsets `1, 2, 4, …` while the offset is
  below the element count. After `p` passes entry `i` holds the sum of the `2 ^ p` values that
  end at `i`, so once `2 ^ p` reaches the count it holds them all. These are `scanStep` and
  `doublingScan`.
* *By blocks.* The kernels `scan_blocks` and `scan_add` of `cpp/metal/kernels/scan.metal` split
  the values into blocks of one threadgroup's width. `scan_blocks` scans each block on its own
  and records the block's total; the host, `encode_scan` in `cpp/metal/metal_cell_kernels.mm`,
  scans the totals the same way, level by level until one block is left; and `scan_add` adds to
  every entry the scanned total of the blocks before its own. These are `blockScan`,
  `blockTotal`, `scanAdd`, and `blockedScan`. Inside a block the kernel scans each SIMD group and
  then the SIMD groups' totals, which is the same construction one level down and is stated here
  as the block's sum.

Where the counts are flags, zero or one, the scan *compacts*: the kept element `k` is written to
slot `ends k - 1`, as `step_append` of `cpp/cpu/kernels/contact_step.hpp` does, and those slots
are distinct and below the number kept.
-/

@[expose] public section

namespace MicroSimulator

variable {values : ℕ → ℕ} {i j k n width : ℕ}

/-- **The inclusive prefix sum**, `values 0 + ⋯ + values k`, which `std::inclusive_scan` computes
in `inclusive_scan` of `cpp/cpu/cpu_scan.hpp`. The CUDA cell kernels take it from
`cub::DeviceScan::InclusiveSum` in `cpp/cuda/cuda_cell_kernels.cu`, and the Metal backend
computes it with `blockedScan`. -/
def inclusiveScan (values : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), values j

/-- **The start of an element's range**: zero for the first element and the entry before its own
otherwise, as in `cell_candidate_fill` and `cell_pair_fill` of
`cpp/cpu/kernels/cell_contacts.hpp`, `cpp/cuda/kernels/cell_contacts.cuh`, and
`cpp/metal/kernels/cell_contacts.metal`. -/
def scanStart (ends : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else ends (k - 1)

/-- **One pass of the doubling scan**: every entry gains the entry `offset` places before it,
where there is one. It is `inclusive_scan_step` of `cpp/cuda/kernels/scan.cu` and of
`cpp/metal/kernels/coupled_rates.metal`; the CPU backend has no counterpart and scans in
order. -/
def scanStep (offset : ℕ) (input : ℕ → ℕ) (index : ℕ) : ℕ :=
  if offset ≤ index then input index + input (index - offset) else input index

/-- **The doubling scan** after the passes with offsets `1, 2, …, 2 ^ (passes - 1)`, as the hosts
`encode_inclusive_scan` of `cpp/metal/metal_backend.mm` and `launch_coupled_scatter_lists` of
`cpp/cuda/kernels/coupled_rates.cu` apply `scanStep`. -/
def doublingScan (values : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => values
  | passes + 1 => scanStep (2 ^ passes) (doublingScan values passes)

/-- **A block scanned on its own**: the sum of the values from the start of the entry's block
through the entry. It is what `scan_blocks` of `cpp/metal/kernels/scan.metal` leaves in
`values`. -/
def blockScan (width : ℕ) (values : ℕ → ℕ) (index : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico (index / width * width) (index + 1), values j

/-- **A block's total**: the scanned entry at the block's last index within the count, which
`scan_blocks` of `cpp/metal/kernels/scan.metal` writes to `totals`. -/
def blockTotal (width count : ℕ) (values : ℕ → ℕ) (group : ℕ) : ℕ :=
  blockScan width values (min count ((group + 1) * width) - 1)

/-- **Adding the blocks before**: every entry outside the first block gains the scanned total of
the block before its own. It is `scan_add` of `cpp/metal/kernels/scan.metal`. -/
def scanAdd (width : ℕ) (totals values : ℕ → ℕ) (index : ℕ) : ℕ :=
  if 0 < index / width then values index + totals (index / width - 1) else values index

/-- **The blocked scan** with `levels` levels of totals above the values, as `encode_scan` of
`cpp/metal/metal_cell_kernels.mm` applies `scan_blocks` and `scan_add`. The host stops at the
level that has one block; a level above that adds nothing, since a single block has no block
before it. -/
def blockedScan (width : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _, values => blockScan width values
  | levels + 1, count, values =>
    scanAdd width
      (blockedScan width levels ((count + width - 1) / width) (blockTotal width count values))
      (blockScan width values)

/-! ### The scan in order -/

/-- The first entry is the first value. -/
theorem inclusiveScan_zero (values : ℕ → ℕ) : inclusiveScan values 0 = values 0 := by
  simp [inclusiveScan]

/-- **Each entry is the one before it plus one value.** -/
theorem inclusiveScan_succ (values : ℕ → ℕ) (k : ℕ) :
    inclusiveScan values (k + 1) = inclusiveScan values k + values (k + 1) := by
  unfold inclusiveScan
  rw [Finset.sum_range_succ]

/-- **The last entry is the total.** -/
theorem inclusiveScan_last (values : ℕ → ℕ) (nonempty : 0 < n) :
    inclusiveScan values (n - 1) = ∑ j ∈ Finset.range n, values j := by
  unfold inclusiveScan
  rw [Nat.sub_add_cancel nonempty]

/-- **The entries never decrease.** -/
theorem inclusiveScan_mono (values : ℕ → ℕ) : Monotone (inclusiveScan values) := by
  intro a b a_le_b
  unfold inclusiveScan
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- **An element's range ends where its entry says**: the start of its range plus its count is
its entry. -/
theorem scanStart_add (values : ℕ → ℕ) (k : ℕ) :
    scanStart (inclusiveScan values) k + values k = inclusiveScan values k := by
  cases k with
  | zero => simp [scanStart, inclusiveScan]
  | succ k => simp [scanStart, inclusiveScan_succ]

/-- **An element's range is as long as its count.** -/
theorem inclusiveScan_sub_scanStart (values : ℕ → ℕ) (k : ℕ) :
    inclusiveScan values k - scanStart (inclusiveScan values) k = values k := by
  have ends := scanStart_add values k
  omega

/-- **A later element starts at or after the end of an earlier one.** -/
theorem inclusiveScan_le_scanStart (values : ℕ → ℕ) (earlier : j < k) :
    inclusiveScan values j ≤ scanStart (inclusiveScan values) k := by
  have k_ne_zero : k ≠ 0 := by omega
  simp only [scanStart, k_ne_zero, ↓reduceIte]
  exact inclusiveScan_mono values (by omega)

/-- **Every slot lies below the total.** The slot `offset` of element `k`, of `n` elements, is
below the last entry. -/
theorem scanStart_add_lt_total (values : ℕ → ℕ) {offset : ℕ} (k_lt_n : k < n)
    (within : offset < values k) :
    scanStart (inclusiveScan values) k + offset < ∑ j ∈ Finset.range n, values j := by
  have ends := scanStart_add values k
  have last := inclusiveScan_last (n := n) values (by omega)
  have below := inclusiveScan_mono values (show k ≤ n - 1 by omega)
  omega

/-- **Two elements never share a slot.** A slot of one element is a slot of another only if the
two are the same element and the same offset within it. -/
theorem scanStart_add_injective (values : ℕ → ℕ) {a b : ℕ} (a_within : a < values j)
    (b_within : b < values k)
    (same_slot : scanStart (inclusiveScan values) j + a = scanStart (inclusiveScan values) k + b) :
    j = k ∧ a = b := by
  have ends_j := scanStart_add values j
  have ends_k := scanStart_add values k
  rcases Nat.lt_trichotomy j k with earlier | same | later
  · have apart := inclusiveScan_le_scanStart values earlier
    omega
  · subst same
    exact ⟨rfl, by omega⟩
  · have apart := inclusiveScan_le_scanStart values later
    omega

/-! ### Compaction -/

/-- **A kept element's slot lies below the number kept.** For flags that are zero or one, the
kept element `k` goes to slot `ends k - 1`, which is below the total. -/
theorem inclusiveScan_sub_one_lt_total (values : ℕ → ℕ) (k_lt_n : k < n) (kept : values k = 1) :
    inclusiveScan values k - 1 < ∑ j ∈ Finset.range n, values j := by
  have slot := scanStart_add_lt_total (offset := 0) values k_lt_n (by omega)
  have ends := scanStart_add values k
  omega

/-- **Kept elements go to distinct slots.** -/
theorem inclusiveScan_sub_one_injective (values : ℕ → ℕ) (kept_j : values j = 1)
    (kept_k : values k = 1) (same_slot : inclusiveScan values j - 1 = inclusiveScan values k - 1) :
    j = k := by
  have ends_j := scanStart_add values j
  have ends_k := scanStart_add values k
  exact (scanStart_add_injective (a := 0) (b := 0) values (by omega) (by omega) (by omega)).1

/-! ### The doubling scan -/

/-- **After `p` passes an entry holds the `2 ^ p` values that end at it**, or all the values up
to it where there are fewer. -/
theorem doublingScan_eq_sum (values : ℕ → ℕ) (passes i : ℕ) :
    doublingScan values passes i = ∑ j ∈ Finset.Ico (i + 1 - 2 ^ passes) (i + 1), values j := by
  induction passes generalizing i with
  | zero => simp [doublingScan]
  | succ passes held =>
    have double : 2 ^ (passes + 1) = 2 * 2 ^ passes := by ring
    simp only [doublingScan, scanStep]
    split_ifs with reaches
    · rw [held i, held (i - 2 ^ passes), add_comm]
      have before : i - 2 ^ passes + 1 - 2 ^ passes = i + 1 - 2 ^ (passes + 1) := by omega
      have joins : i - 2 ^ passes + 1 = i + 1 - 2 ^ passes := by omega
      rw [before, joins]
      exact Finset.sum_Ico_consecutive values (by omega) (by omega)
    · rw [held i]
      have from_zero : i + 1 - 2 ^ passes = i + 1 - 2 ^ (passes + 1) := by omega
      rw [from_zero]

/-- **Once the offsets reach the count the doubling scan is the scan.** -/
theorem doublingScan_eq_inclusiveScan (values : ℕ → ℕ) {passes : ℕ} (covered : i < 2 ^ passes) :
    doublingScan values passes i = inclusiveScan values i := by
  have from_zero : i + 1 - 2 ^ passes = 0 := by omega
  rw [doublingScan_eq_sum, from_zero, inclusiveScan, Finset.range_eq_Ico]

/-- **The hosts' passes suffice.** The offsets `1, 2, 4, …` below a count `n` are
`Nat.clog 2 n` in number, and after them every entry below `n` is the scan's. -/
theorem doublingScan_clog (values : ℕ → ℕ) (i_lt_n : i < n) :
    doublingScan values (Nat.clog 2 n) i = inclusiveScan values i :=
  doublingScan_eq_inclusiveScan values (lt_of_lt_of_le i_lt_n (Nat.le_pow_clog (by norm_num) n))

/-! ### The blocked scan -/

/-- The values of the blocks before block `groups` are those below its first index. -/
private theorem sum_blocks (values : ℕ → ℕ) (width groups : ℕ) :
    ∑ g ∈ Finset.range groups, ∑ j ∈ Finset.Ico (g * width) ((g + 1) * width), values j =
      ∑ j ∈ Finset.range (groups * width), values j := by
  induction groups with
  | zero => simp
  | succ groups held =>
    rw [Finset.sum_range_succ, held, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive values (Nat.zero_le _)
      (Nat.mul_le_mul_right width (Nat.le_succ groups))

/-- **The total of a block that lies within the count is the sum of its values.** -/
theorem blockTotal_eq_sum (values : ℕ → ℕ) {count group : ℕ} (width_pos : 0 < width)
    (within : (group + 1) * width ≤ count) :
    blockTotal width count values group =
      ∑ j ∈ Finset.Ico (group * width) ((group + 1) * width), values j := by
  have positive : 0 < (group + 1) * width := Nat.mul_pos (by omega) width_pos
  have last_block : ((group + 1) * width - 1) / width = group := by
    rw [Nat.div_eq_iff width_pos]
    constructor
    · have expand : (group + 1) * width = group * width + width := by ring
      omega
    · have expand : (group + 1) * width = group * width + width := by ring
      omega
  unfold blockTotal blockScan
  rw [Nat.min_eq_right within, last_block, Nat.sub_add_cancel positive]

/-- **One level of the blocked scan.** Where the totals of the blocks have been scanned, adding
to each block's own scan the scanned total of the block before it gives the scan of the
values. -/
theorem scanAdd_blockScan (values : ℕ → ℕ) {count : ℕ} (width_pos : 0 < width)
    (i_lt_count : i < count) :
    scanAdd width (inclusiveScan (blockTotal width count values)) (blockScan width values) i =
      inclusiveScan values i := by
  have block_start : i / width * width ≤ i := Nat.div_mul_le_self i width
  have own_block : blockScan width values i + ∑ j ∈ Finset.range (i / width * width), values j =
      inclusiveScan values i := by
    unfold blockScan inclusiveScan
    rw [add_comm, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive values (by omega) (by omega)
  unfold scanAdd
  split_ifs with later_block
  · have blocks_before : inclusiveScan (blockTotal width count values) (i / width - 1) =
        ∑ j ∈ Finset.range (i / width * width), values j := by
      unfold inclusiveScan
      rw [Nat.sub_add_cancel later_block, ← sum_blocks]
      apply Finset.sum_congr rfl
      intro g g_before
      have g_lt : g < i / width := Finset.mem_range.mp g_before
      have ends_before : (g + 1) * width ≤ i / width * width :=
        Nat.mul_le_mul_right width (by omega)
      exact blockTotal_eq_sum values width_pos (by omega)
    rw [blocks_before, own_block]
  · have first_block : i / width = 0 := Nat.eq_zero_of_not_pos later_block
    rw [← own_block, first_block]
    simp

/-- **The blocked scan is the scan.** With `levels` levels of totals, blocks of `width` scan up
to `width ^ (levels + 1)` values. -/
theorem blockedScan_eq_inclusiveScan (values : ℕ → ℕ) {levels count : ℕ} (width_pos : 0 < width)
    (i_lt_count : i < count) (fits : count ≤ width ^ (levels + 1)) :
    blockedScan width levels count values i = inclusiveScan values i := by
  induction levels generalizing count values i with
  | zero =>
    have i_lt_width : i < width := by simpa using lt_of_lt_of_le i_lt_count fits
    have first_block : i / width = 0 := Nat.div_eq_of_lt i_lt_width
    simp only [blockedScan, blockScan, inclusiveScan, first_block, zero_mul, Finset.range_eq_Ico]
  | succ levels held =>
    have groups_fit : (count + width - 1) / width ≤ width ^ (levels + 1) := by
      have expand : width ^ (levels + 1 + 1) = width ^ (levels + 1) * width := by ring
      rw [Nat.div_le_iff_le_mul_add_pred width_pos]
      rw [expand] at fits
      have commute : width * width ^ (levels + 1) = width ^ (levels + 1) * width := by ring
      omega
    have scanned : ∀ g, g < (count + width - 1) / width →
        blockedScan width levels ((count + width - 1) / width) (blockTotal width count values) g =
          inclusiveScan (blockTotal width count values) g :=
      fun g g_lt => held (blockTotal width count values) g_lt groups_fit
    have same : scanAdd width
        (blockedScan width levels ((count + width - 1) / width) (blockTotal width count values))
        (blockScan width values) i =
        scanAdd width (inclusiveScan (blockTotal width count values)) (blockScan width values)
          i := by
      unfold scanAdd
      split_ifs with later_block
      · have before_groups : i / width - 1 < (count + width - 1) / width := by
          have i_block : i / width ≤ (count + width - 1) / width :=
            Nat.div_le_div_right (by omega)
          omega
        rw [scanned _ before_groups]
      · rfl
    change scanAdd width _ (blockScan width values) i = _
    rw [same, scanAdd_blockScan values width_pos i_lt_count]

end MicroSimulator
