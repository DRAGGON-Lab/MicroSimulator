import MicroSimulator.Scheme.Scan

/-!
# Prefix sums

The scan of counts as the three backends compute it, used from outside the library.
-/

open MicroSimulator

/-- The first entry of a scan is the first count. -/
example (values : ℕ → ℕ) : inclusiveScan values 0 = values 0 :=
  inclusiveScan_zero values

/-- Each entry is the one before it plus one count. -/
example (values : ℕ → ℕ) (k : ℕ) :
    inclusiveScan values (k + 1) = inclusiveScan values k + values (k + 1) :=
  inclusiveScan_succ values k

/-- The last of four entries is the total of the four counts. -/
example (values : ℕ → ℕ) : inclusiveScan values 3 = ∑ j ∈ Finset.range 4, values j :=
  inclusiveScan_last (n := 4) values (by norm_num)

/-- The scan of the counts one, two, three, four ends at ten. -/
example : inclusiveScan (fun k => k + 1) 3 = 10 := by
  simp [inclusiveScan, Finset.sum_range_succ]

/-- The entries of a scan never decrease. -/
example (values : ℕ → ℕ) : Monotone (inclusiveScan values) :=
  inclusiveScan_mono values

/-- An element's range runs from its start for as many slots as it counted. -/
example (values : ℕ → ℕ) (k : ℕ) :
    scanStart (inclusiveScan values) k + values k = inclusiveScan values k :=
  scanStart_add values k

/-- The length of an element's range is its count. -/
example (values : ℕ → ℕ) (k : ℕ) :
    inclusiveScan values k - scanStart (inclusiveScan values) k = values k :=
  inclusiveScan_sub_scanStart values k

/-- The third element starts at or after the end of the first. -/
example (values : ℕ → ℕ) : inclusiveScan values 0 ≤ scanStart (inclusiveScan values) 2 :=
  inclusiveScan_le_scanStart values (by norm_num)

/-- Every slot an element fills lies below the length of the list. -/
example (values : ℕ → ℕ) (n k offset : ℕ) (k_lt_n : k < n) (within : offset < values k) :
    scanStart (inclusiveScan values) k + offset < ∑ j ∈ Finset.range n, values j :=
  scanStart_add_lt_total values k_lt_n within

/-- Two elements never fill the same slot. -/
example (values : ℕ → ℕ) (j k a b : ℕ) (a_within : a < values j) (b_within : b < values k)
    (same_slot : scanStart (inclusiveScan values) j + a = scanStart (inclusiveScan values) k + b) :
    j = k ∧ a = b :=
  scanStart_add_injective values a_within b_within same_slot

/-- A kept element of a mask goes to a slot below the number kept. -/
example (mask : ℕ → ℕ) (n k : ℕ) (k_lt_n : k < n) (kept : mask k = 1) :
    inclusiveScan mask k - 1 < ∑ j ∈ Finset.range n, mask j :=
  inclusiveScan_sub_one_lt_total mask k_lt_n kept

/-- Two kept elements of a mask go to different slots. -/
example (mask : ℕ → ℕ) (j k : ℕ) (kept_j : mask j = 1) (kept_k : mask k = 1)
    (different : j ≠ k) : inclusiveScan mask j - 1 ≠ inclusiveScan mask k - 1 :=
  fun same_slot => different (inclusiveScan_sub_one_injective mask kept_j kept_k same_slot)

/-- After two passes of doubling an entry holds the four values that end at it. -/
example (values : ℕ → ℕ) : doublingScan values 2 9 = ∑ j ∈ Finset.Ico 6 10, values j :=
  doublingScan_eq_sum values 2 9

/-- Three passes of doubling scan eight values. -/
example (values : ℕ → ℕ) : doublingScan values 3 7 = inclusiveScan values 7 :=
  doublingScan_eq_inclusiveScan values (by norm_num)

/-- The passes the hosts make scan every entry below the count. -/
example (values : ℕ → ℕ) (n i : ℕ) (i_lt_n : i < n) :
    doublingScan values (Nat.clog 2 n) i = inclusiveScan values i :=
  doublingScan_clog values i_lt_n

/-- One pass of doubling adds the entry one place before. -/
example (values : ℕ → ℕ) : scanStep 1 values 5 = values 5 + values 4 := by
  simp [scanStep]

/-- The total of the second block of four is the sum of its four values. -/
example (values : ℕ → ℕ) : blockTotal 4 10 values 1 = ∑ j ∈ Finset.Ico 4 8, values j :=
  blockTotal_eq_sum (group := 1) values (by norm_num) (by norm_num)

/-- Adding the scanned totals of the blocks before to a block's own scan gives the scan. -/
example (values : ℕ → ℕ) (width count i : ℕ) (width_pos : 0 < width) (i_lt_count : i < count) :
    scanAdd width (inclusiveScan (blockTotal width count values)) (blockScan width values) i =
      inclusiveScan values i :=
  scanAdd_blockScan values width_pos i_lt_count

/-- Blocks of 1024 with one level of totals scan a million values. -/
example (values : ℕ → ℕ) (i : ℕ) (i_lt_count : i < 1000000) :
    blockedScan 1024 1 1000000 values i = inclusiveScan values i :=
  blockedScan_eq_inclusiveScan values (by norm_num) i_lt_count (by norm_num)
