import MicroSimulator.Mechanics.Scheme.Drag.SpheroidSeries

/-!
# Use of the drag series close to a sphere

Each statement about the series, at the type the roadmap gave it.
-/

open MicroSimulator

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAlong e - nearAlong (e ^ 2)| ≤ e ^ 6 :=
  abs_openAlong_sub_nearAlong_le e_pos near_sphere

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAcross e - nearAcross (e ^ 2)| ≤ e ^ 6 :=
  abs_openAcross_sub_nearAcross_le e_pos near_sphere

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openSpin e - nearSpin (e ^ 2)| ≤ e ^ 6 :=
  abs_openSpin_sub_nearSpin_le e_pos near_sphere

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openTumble e - nearTumble (e ^ 2)| ≤ e ^ 6 :=
  abs_openTumble_sub_nearTumble_le e_pos near_sphere
