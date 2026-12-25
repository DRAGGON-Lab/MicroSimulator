module

public import MicroSimulator.Cells.TentBound /- Kernel.exists_tent_sub_le -/
public import MicroSimulator.Coupling.Colony.AnsweringLevels /- DiffusesAmong -/
public import MicroSimulator.WellPosedness.Equations.Numbers /- cellOf, Alike -/

/-!
# How the cells slow what diffuses

A signal goes around the cells of a document and slowly through them, so its diffusivity at a place
follows how much of the space there each of them fills. A cell fills its volume, spread over the
space around it by the weights of a tent. The volume follows its numbers and so do the weights,
wherever it lies and at all places alike (`Model.exists_tentOf_sub_le`). So the diffusivity, taken
as one bounded field, varies with the numbers of the cells as a locally Lipschitz function does,
`LocallyLipschitz.shareField`.

It follows the place as well, more slowly the less the cells fill,
`Model.exists_shareAmong_follows`.

No signal is stopped, because a solute diffuses inside each cell. A document has finitely many
strains, so one share of the diffusivity is left everywhere, whatever the cells do. With that
`Model.slowedOf`, the diffusivity among cells with given numbers, is one in which the signals
diffuse, `Model.exists_diffusesAmong`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### The weights of a tent -/

/-- **The weights of a tent follow its cell**, at all points of a bounded device alike. -/
theorem exists_tentOf_sub_le (bounded : Bornology.IsBounded model.device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) {least greatest : ℝ} (least_pos : 0 < least) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ rod rod' : Rod, least ≤ R rod → R rod ≤ greatest → least ≤ R rod' →
      R rod' ≤ greatest → ∀ x, |(model.tentOf R R_pos).w rod x - (model.tentOf R R_pos).w rod' x| ≤
        K * (dist rod.x rod'.x + |R rod - R rod'|) := by
  obtain ⟨K, K_nonneg, near⟩ := Kernel.exists_tent_sub_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos
    _ (norm_zero_le_tent R_pos) (greatest := greatest) least_pos
  refine ⟨K, K_nonneg, fun rod rod' low high low' high' x =>
    (near rod rod' low high low' high' x).trans ?_⟩
  rw [dist_self, add_zero]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) K_nonneg
  simpa using model.lipschitzWith_seat.dist_le_mul rod.x rod'.x

/-! ### The share of the diffusivity as a field -/

variable {ι : Type} [Fintype ι]

/-- The hindrance of a strain is a share. -/
theorem hindrance_inside_mem (s : Fin model.names.strains) :
    hindrance (model.inside s) ∈ Icc 0 1 := by
  obtain ⟨inside_pos, inside_le⟩ := model.inside_mem s
  exact ⟨hindrance_nonneg ⟨inside_pos.le, inside_le⟩, (div_le_one (by linarith)).mpr (by linarith)⟩

/-- **What the cells leave of the diffusivity follows the place**, the slower the less they fill. -/
theorem exists_shareAmong_follows (bounded : Bornology.IsBounded model.device.Ω) :
    ∃ K : ℝ≥0, ∀ {ι : Type} [Fintype ι] (rod : ι → Rod) (strain : ι → Fin model.names.strains)
      (V : ℝ≥0), ∑ i, (rod i).capsuleVolume ≤ V →
        LipschitzOnWith (K * V) (model.shareAmong rod strain) model.device.Ω := by
  have R_pos : (0 : ℝ) < (model.degradationRadius : ℚ) :=
    Rat.cast_pos.mpr model.degradationRadius.2
  obtain ⟨K, K_nonneg, follows⟩ := Kernel.exists_tent_follows model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem
    (fun _ => (model.degradationRadius : ℚ)) (fun _ => R_pos) _
    (norm_zero_le_tent fun _ => R_pos) (greatest := (model.degradationRadius : ℚ)) R_pos
  refine ⟨6 * ⟨K, K_nonneg⟩, fun {ι} _ rod strain V V_le =>
    .of_dist_le_mul fun x x_mem x' x'_mem => ?_⟩
  push_cast
  change _ ≤ 6 * K * V * dist x x'
  have part_nonneg (x : ℝ³) (i) := model.filled_nonneg (rod i) x
  have weigh := fun s => model.hindrance_inside_mem s
  -- a sum of what the cells fill, each counted by a share
  have sums (β : ι → ℝ) (β_mem : ∀ i, β i ∈ Icc 0 1) :
      |∑ i, β i * ((rod i).capsuleVolume * model.crowdKernel.w (rod i) x) -
        ∑ i, β i * ((rod i).capsuleVolume * model.crowdKernel.w (rod i) x')| ≤
          V * (K * dist x x') := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      ((Finset.sum_mul _ (fun i => (rod i).capsuleVolume) (K * dist x x')).symm.trans_le
        (mul_le_mul_of_nonneg_right V_le (by positivity)))
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (β_mem i).1,
      abs_of_pos (rod i).capsuleVolume_pos]
    refine (mul_le_of_le_one_left (mul_nonneg (rod i).capsuleVolume_pos.le (abs_nonneg _))
      (β_mem i).2).trans ?_
    exact mul_le_mul_of_nonneg_left (follows (rod i) le_rfl le_rfl x x_mem x' x'_mem)
      (rod i).capsuleVolume_pos.le
  have first := sums (fun i => hindrance (model.inside (strain i))) fun i => weigh (strain i)
  have second := sums (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at second
  refine (abs_crowdedDiffusivity_sub_le
    (Finset.sum_nonneg fun i _ => mul_nonneg (weigh _).1 (part_nonneg x i))
    (Finset.sum_nonneg fun i _ => mul_nonneg (weigh _).1 (part_nonneg x' i))
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (part_nonneg x' i) (weigh _).2)).trans ?_
  linarith

/-- What the cells leave of the diffusivity is a bounded field. -/
theorem memLp_shareAmong (rod : ι → Rod) (strain : ι → Fin model.names.strains) :
    MemLp (model.shareAmong rod strain) ⊤ model.device.volume := by
  obtain ⟨least, least_pos, share_mem⟩ := model.exists_shareAmong_mem_Icc
  refine memLp_top_of_bound (AEMeasurable.aestronglyMeasurable ?_) 1 (.of_forall fun x => ?_)
  · have weights (i : ι) :=
      (model.crowdKernel.aestronglyMeasurable (rod i)).aemeasurable
    unfold shareAmong crowdedDiffusivity relativeDiffusivity
    fun_prop
  · have within := share_mem rod strain x
    exact (Real.norm_of_nonneg (least_pos.le.trans within.1)).trans_le within.2

/-- **What the cells leave of the diffusivity**, as a bounded field. -/
noncomputable def shareField (rod : ι → Rod) (strain : ι → Fin model.names.strains) :
    Lp ℝ ⊤ model.device.volume :=
  (model.memLp_shareAmong rod strain).toLp

/-- At almost every place it is the share. -/
theorem coeFn_shareField (rod : ι → Rod) (strain : ι → Fin model.names.strains) :
    model.shareField rod strain =ᵐ[model.device.volume] model.shareAmong rod strain :=
  MemLp.coeFn_toLp _

/-- **The share follows the cells**: where their places and volumes vary continuously, so does the
whole field, in a bounded device. -/
theorem _root_.LocallyLipschitz.shareField {X : Type*} [PseudoEMetricSpace X]
    (bounded : Bornology.IsBounded model.device.Ω) {rod : X → ι → Rod}
    (strain : ι → Fin model.names.strains) (hx : ∀ i, LocallyLipschitz fun a => (rod a i).x)
    (hV : ∀ i, LocallyLipschitz fun a => (rod a i).capsuleVolume) :
    LocallyLipschitz fun a => model.shareField (rod a) strain := by
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  have R_pos : (0 : ℝ) < (model.degradationRadius : ℚ) :=
    Rat.cast_pos.mpr model.degradationRadius.2
  obtain ⟨W, -, W_le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem
    (fun _ => (model.degradationRadius : ℚ)) (fun _ => R_pos) _
    (norm_zero_le_tent fun _ => R_pos) (greatest := (model.degradationRadius : ℚ)) R_pos
  obtain ⟨K, K_nonneg, near⟩ := exists_tentOf_sub_le bounded
    (fun _ => (model.degradationRadius : ℚ)) (fun _ => R_pos)
    (greatest := (model.degradationRadius : ℚ)) R_pos
  -- the weights of a cell, as a bounded field
  have member (rod : Rod) : MemLp (model.crowdKernel.w rod) ⊤ model.device.volume :=
    memLp_top_of_bound (model.crowdKernel.aestronglyMeasurable rod) W (.of_forall fun x =>
      (Real.norm_of_nonneg (model.crowdKernel.nonneg rod x)).trans_le
        (W_le rod le_rfl le_rfl x))
  let weight (rod : Rod) : Lp ℝ ⊤ model.device.volume := (member rod).toLp
  have weights (i : ι) : LocallyLipschitz fun a => weight (rod a i) :=
    (hx i).of_dist_le (C := K) fun a b => by
      rw [dist_eq_norm, ← MemLp.toLp_sub]
      refine Device.norm_le_of_ae_abs_le (by positivity) ?_
      filter_upwards [MemLp.coeFn_toLp ((member (rod a i)).sub (member (rod b i)))] with x same
      rw [same]
      refine (near (rod a i) (rod b i) le_rfl le_rfl le_rfl le_rfl x).trans_eq ?_
      rw [sub_self, abs_zero, add_zero]
  -- what they fill, each times a number of its strain
  let filled (β : ι → ℝ) (a : X) : Lp ℝ ⊤ model.device.volume :=
    ∑ i, (β i * (rod a i).capsuleVolume) • weight (rod a i)
  have fills (β : ι → ℝ) : LocallyLipschitz (filled β) :=
    .finset_sum _ fun i _ => (locallyLipschitz_mul (.const _) (hV i)).smul_vector (weights i)
  have filled_eq (β : ι → ℝ) (a : X) : filled β a =ᵐ[model.device.volume] fun x =>
      ∑ i, β i * ((rod a i).capsuleVolume * model.crowdKernel.w (rod a i) x) := by
    have each := ae_all_iff.mpr fun i => (Lp.coeFn_smul (β i * (rod a i).capsuleVolume)
      (weight (rod a i))).and (MemLp.coeFn_toLp (member (rod a i)))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i =>
      (β i * (rod a i).capsuleVolume) • weight (rod a i), each] with x total each
    rw [total, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(each i).1, Pi.smul_apply, (each i).2, smul_eq_mul, mul_assoc]
  let β (i : ι) : ℝ := hindrance (model.inside (strain i))
  have β_mem (i : ι) : β i ∈ Icc 0 1 := model.hindrance_inside_mem (strain i)
  refine ((fills β).prodMk (fills 1)).of_dist_le (C := 6) fun a b => ?_
  have first : ‖filled β a - filled β b‖ ≤
      dist (filled β a, filled 1 a) (filled β b, filled 1 b) :=
    (dist_eq_norm _ _).symm.trans_le (le_max_left _ _)
  have second : ‖filled 1 a - filled 1 b‖ ≤
      dist (filled β a, filled 1 a) (filled β b, filled 1 b) :=
    (dist_eq_norm _ _).symm.trans_le (le_max_right _ _)
  rw [dist_eq_norm]
  refine Device.norm_le_of_ae_abs_le (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (model.shareField (rod a) strain) (model.shareField (rod b) strain),
    model.coeFn_shareField (rod a) strain, model.coeFn_shareField (rod b) strain,
    filled_eq β a, filled_eq β b, filled_eq 1 a, filled_eq 1 b,
    Lp.coeFn_sub (filled β a) (filled β b), Lp.coeFn_sub (filled 1 a) (filled 1 b),
    Device.ae_abs_le_norm (filled β a - filled β b),
    Device.ae_abs_le_norm (filled 1 a - filled 1 b)]
    with x difference share share' S S' φ φ' ΔS Δφ S_near φ_near
  simp only [Pi.one_apply, one_mul] at φ φ'
  rw [ΔS, Pi.sub_apply, S, S'] at S_near
  rw [Δφ, Pi.sub_apply, φ, φ'] at φ_near
  have part_nonneg (a : X) (i : ι) := model.filled_nonneg (rod a i) x
  rw [difference, Pi.sub_apply, share, share']
  refine (abs_crowdedDiffusivity_sub_le
    (Finset.sum_nonneg fun i _ => mul_nonneg (β_mem i).1 (part_nonneg a i))
    (Finset.sum_nonneg fun i _ => mul_nonneg (β_mem i).1 (part_nonneg b i))
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (part_nonneg b i) (β_mem i).2)).trans ?_
  linarith

/-! ### The diffusivity among the cells -/

variable {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **The diffusivity of a signal among cells with the numbers `z`.** -/
noncomputable def slowedOf (start : model.State) (k : Fin model.names.signals)
    (z : Number start → ℝ) : Lp ℝ ⊤ model.device.volume :=
  model.coupled.D k • model.shareField (fun i => (cellOf z i).pressed)
    fun i => (start.cell i).mark.strain

/-- At almost every place it is that in the medium times the share that the cells leave. -/
theorem coeFn_slowedOf (k : Fin model.names.signals) (z : Number start → ℝ) :
    slowedOf start k z =ᵐ[model.device.volume] fun x => model.coupled.D k *
      model.shareAmong (fun i => (cellOf z i).pressed) (fun i => (start.cell i).mark.strain) x := by
  let field := model.shareField (fun i => (cellOf z i).pressed) fun i => (start.cell i).mark.strain
  filter_upwards [Lp.coeFn_smul (model.coupled.D k) field, model.coeFn_shareField
    (fun i => (cellOf z i).pressed) fun i => (start.cell i).mark.strain] with x scaled share
  exact scaled.trans (congrArg (model.coupled.D k * ·) share)

/-- **It varies continuously** with the colony and with its numbers. -/
theorem locallyLipschitz_slowedOf (bounded : Bornology.IsBounded model.device.Ω)
    (k : Fin model.names.signals) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      slowedOf p.1.state k p.2.2 := by
  have strains (p : Alike limits reach start × Sensed start) :
      slowedOf p.1.state k p.2.2 = model.coupled.D k •
        model.shareField (fun i => (cellOf (start := p.1.state) p.2.2 i).pressed)
          fun i => (start.cell i).mark.strain :=
    congrArg (fun strain => model.coupled.D k • model.shareField _ strain)
      (funext p.1.strain_eq)
  simp only [strains]
  refine (LocallyLipschitz.const (model.coupled.D k)).smul_vector (.shareField bounded _
    (fun i => locallyLipschitz_toLp fun j => locallyLipschitz_number_alike (i, .place j))
      fun i => ?_)
  have volume_eq (p : Alike limits reach start × Sensed start) :
      (cellOf (start := p.1.state) p.2.2 i).pressed.capsuleVolume =
        Real.pi * (p.1.cell i).rest.r ^ 2 * lengthOf (start := p.1.state) p.2.2 i +
          4 / 3 * Real.pi * (p.1.cell i).rest.r ^ 3 := by
    rw [← pressed_cellOf_l]
    rfl
  simp only [volume_eq]
  exact LocallyLipschitz.contDiffAt_comp
    (φ := fun a : ℝ × ℝ => Real.pi * a.1 ^ 2 * a.2 + 4 / 3 * Real.pi * a.1 ^ 3)
    ((locallyLipschitz_r i).prodMk (locallyLipschitz_lengthOf i)) fun _ => by fun_prop

/-- **The signals of a document diffuse among its cells**, all between the same two diffusivities,
whatever the numbers of the cells and in all colonies alike. -/
theorem exists_diffusesAmong (bounded : Bornology.IsBounded model.device.Ω) :
    ∃ α β : ℝ, ∀ {limits : model.Limits} {reach : ℝ} {start : model.State},
      InRange limits reach start → ∀ k, model.device.DiffusesAmong (slowedOf start k) α β := by
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  obtain ⟨least, least_pos, share_mem⟩ := model.exists_shareAmong_mem_Icc
  obtain ⟨α, below, α_pos⟩ := ((Filter.eventually_all.mpr fun k =>
    Ioc_mem_nhdsGT (mul_pos (model.coupled.D_pos k) least_pos)).and self_mem_nhdsWithin).exists
  refine ⟨α, ∑ k, model.coupled.D k, fun {limits reach start} inRange k => ⟨α_pos, fun z => ?_,
    fun z => ?_, ?_⟩⟩
  · filter_upwards [coeFn_slowedOf k z] with x slowed
    rw [slowed]
    exact (below k).2.trans (mul_le_mul_of_nonneg_left (share_mem _ _ x).1
      (model.coupled.D_pos k).le)
  · have share_le : ‖model.shareField (fun i => (cellOf z i).pressed)
        fun i => (start.cell i).mark.strain‖ ≤ 1 := by
      refine Device.norm_le_of_ae_abs_le zero_le_one ?_
      filter_upwards [model.coeFn_shareField (fun i => (cellOf z i).pressed)
        fun i => (start.cell i).mark.strain] with x share
      have within := share_mem (fun i => (cellOf z i).pressed)
        (fun i => (start.cell i).mark.strain) x
      rw [share, abs_of_nonneg (least_pos.le.trans within.1)]
      exact within.2
    unfold slowedOf
    rw [norm_smul, Real.norm_of_nonneg (model.coupled.D_pos k).le]
    exact (mul_le_of_le_one_right (model.coupled.D_pos k).le share_le).trans
      (Finset.single_le_sum (f := model.coupled.D) (fun k _ => (model.coupled.D_pos k).le)
        (Finset.mem_univ k))
  · have senses : LocallyLipschitz fun z : Number start → ℝ => ((0, z) : Sensed start) :=
      (LocallyLipschitz.const _).prodMk LocallyLipschitz.id
    exact fun z => ((locallyLipschitz_slowedOf bounded k).at_self inRange).comp senses z

end MicroSimulator.Model
