module

public import MicroSimulator.Coupling.Model.RandomState /- State.stronglyMeasurable_of_names -/
public import MicroSimulator.WellPosedness.Continuity.Commute /- look_leave_of_divides -/
public import MicroSimulator.WellPosedness.Measurability.Random /- Distribution.measurable_sample -/
public import Mathlib.MeasureTheory.Function.Floor /- Nat.measurable_floor -/

/-!
# What an event leaves is measurable

An event leaves a state that depends on the state before and on the numbers drawn. Where the first
is a strongly measurable function of the draws, so is what the event of a cell leaves,
`Model.stronglyMeasurable_leave`.
-/

@[expose] public section

open Filter Topology MeasureTheory TopologicalSpace Set

namespace MicroSimulator

open Document

variable {Ω : Type*} [MeasurableSpace Ω]

/-- What holds in either of two cases is measurable if it is in each and the case is. -/
theorem measurableSet_ite {P A B : Ω → Prop} [DecidablePred P] (case : MeasurableSet {ω | P ω})
    (one : MeasurableSet {ω | A ω}) (two : MeasurableSet {ω | B ω}) :
    MeasurableSet {ω | if P ω then A ω else B ω} := by
  have : {ω | if P ω then A ω else B ω} =
      {ω | P ω} ∩ {ω | A ω} ∪ {ω | P ω}ᶜ ∩ {ω | B ω} := by
    ext ω
    by_cases here : P ω <;> simp [here]
  exact this ▸ (case.inter one).union (case.compl.inter two)

/-! ### Marks -/

/-- A topology that a map to a metric space and one to a discrete space give together comes from a
metric, if the two maps tell all points apart. -/
private theorem metrizable_inf_discrete {X Y Z : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    [discrete : TopologicalSpace Z] [DiscreteTopology Z] (f : X → Y) (g : X → Z)
    (apart : Function.Injective fun x => (f x, g x)) :
    @MetrizableSpace X (.induced f inferInstance ⊓ .induced g discrete) := by
  let : TopologicalSpace X := .induced f inferInstance ⊓ .induced g discrete
  refine IsEmbedding.metrizableSpace (f := fun x => (f x, g x)) ⟨⟨?_⟩, apart⟩
  exact ((induced_inf (g := fun x => (f x, g x)) (t₁ := .induced Prod.fst inferInstance)
    (t₂ := .induced Prod.snd discrete)).trans
      (congrArg₂ (· ⊓ ·) induced_compose induced_compose)).symm

section Marks

variable {names : Vocabulary}

/-- The topology of marks comes from a metric. -/
instance : MetrizableSpace (Mark names) := by
  refine @metrizable_inf_discrete _ _ _ _ _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl)
    (fun mark : Mark names =>
      (mark.strain, mark.divisionLength, mark.anchor, mark.linkedAt)) Mark.kept ?_
  rintro ⟨strain, property, length, anchor, fixed, tips, links, linkedAt⟩
    ⟨strain', property', length', anchor', fixed', tips', links', linkedAt'⟩ same
  simp only [Mark.kept, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- A mark varies continuously with its division length and with the mark that it is made from. -/
theorem Mark.continuous_withLength :
    Continuous fun p : Mark names × ℝ => { p.1 with divisionLength := p.2 } := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact Mark.tendsto (continuous_fst.tendsto p).mark_strain (continuous_fst.tendsto p).mark_kept
    (continuous_snd.tendsto p) (continuous_fst.tendsto p).mark_anchor
    (continuous_fst.tendsto p).mark_linkedAt

/-- A mark varies continuously with the one that it is made from by changing its joints. -/
theorem Mark.continuous_withTips (change : Tips → Tips) :
    Continuous fun mark : Mark names => { mark with tips := change mark.tips } := by
  refine continuous_iff_continuousAt.mpr fun mark => ?_
  have near := tendsto_id (x := 𝓝 mark)
  exact Mark.tendsto near.mark_strain
    (near.mark_kept.mono fun near kept =>
      Prod.ext (show near.property = mark.property from congrArg Prod.fst kept)
        (Prod.ext (show near.fixed = mark.fixed from congrArg (·.2.1) kept)
          (Prod.ext (congrArg change (show near.tips = mark.tips from congrArg (·.2.2.1) kept))
            (show near.links = mark.links from congrArg (·.2.2.2) kept))))
    near.mark_divisionLength near.mark_anchor near.mark_linkedAt

/-- A mark varies continuously with the one that it is made from by changing how many links it
has. -/
theorem Mark.continuous_withLinks (change : (Bool → ℕ) → Bool → ℕ) :
    Continuous fun mark : Mark names => { mark with links := change mark.links } := by
  refine continuous_iff_continuousAt.mpr fun mark => ?_
  have near := tendsto_id (x := 𝓝 mark)
  exact Mark.tendsto near.mark_strain
    (near.mark_kept.mono fun near kept =>
      Prod.ext (show near.property = mark.property from congrArg Prod.fst kept)
        (Prod.ext (show near.fixed = mark.fixed from congrArg (·.2.1) kept)
          (Prod.ext (show near.tips = mark.tips from congrArg (·.2.2.1) kept)
            (congrArg change (show near.links = mark.links from congrArg (·.2.2.2) kept)))))
    near.mark_divisionLength near.mark_anchor near.mark_linkedAt

/-- A mark varies continuously with the one that it is made from by stating whether it is held. -/
theorem Mark.continuous_withFixed (held : Bool) :
    Continuous fun mark : Mark names => { mark with fixed := held } := by
  refine continuous_iff_continuousAt.mpr fun mark => ?_
  have near := tendsto_id (x := 𝓝 mark)
  exact Mark.tendsto near.mark_strain
    (near.mark_kept.mono fun near kept =>
      Prod.ext (show near.property = mark.property from congrArg Prod.fst kept)
        (Prod.ext rfl (show (near.tips, near.links) = (mark.tips, mark.links) from
          congrArg (·.2.2) kept)))
    near.mark_divisionLength near.mark_anchor near.mark_linkedAt

/-- Whether a mark is held varies continuously with it. -/
theorem Mark.continuous_fixed : Continuous (Mark.fixed : Mark names → Bool) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_nhds_of_eventually_eq
    ((tendsto_id (x := 𝓝 _)).mark_kept.mono fun _ kept => congrArg (·.2.1) kept)

/-- The anchor of a mark varies continuously with it. -/
theorem Mark.continuous_anchor : Continuous (Mark.anchor : Mark names → ℝ³) :=
  continuous_iff_continuousAt.mpr fun _ => (tendsto_id (x := 𝓝 _)).mark_anchor

/-- The strain of a mark varies continuously with it. -/
theorem Mark.continuous_strain : Continuous (Mark.strain : Mark names → _) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_nhds_of_eventually_eq (tendsto_id (x := 𝓝 _)).mark_strain

end Marks

/-- **The direction after a tumble is measurable** in the numbers drawn. -/
theorem measurable_tumbleDirection (inPlane : Bool) :
    Measurable (tumbleDirection inPlane) := by
  have number (k : ℕ) : Measurable fun u : ℕ → unitInterval => (u k : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply k)
  have angle : Measurable fun u : ℕ → unitInterval => 2 * Real.pi * (u 0 : ℝ) :=
    (number 0).const_mul _
  have height : Measurable fun u : ℕ → unitInterval =>
      if inPlane then (0 : ℝ) else 2 * (u 1 : ℝ) - 1 := by
    cases inPlane
    · exact ((number 1).const_mul 2).sub_const 1
    · exact measurable_const
  have width := (measurable_const (a := (1 : ℝ)).sub (height.pow_const 2)).sqrt
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact width.mul (Real.measurable_cos.comp angle)
  · exact width.mul (Real.measurable_sin.comp angle)
  · exact height

/-! ### Counts that are dealt out -/

section Counts

/-- How many molecules a daughter takes is measurable. -/
theorem measurable_taken (n : ℕ) {share : Ω → ℝ} (measurable : Measurable share)
    {u : Ω → ℕ → unitInterval} (numbers : Measurable u) :
    Measurable fun ω => taken n (share ω) (u ω) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n step =>
    have last : MeasurableSet {ω | (u ω n : ℝ) < share ω} := measurableSet_lt
      (measurable_subtype_coe.comp ((measurable_pi_apply n).comp numbers)) measurable
    have eq : (fun ω => taken (n + 1) (share ω) (u ω)) = fun ω =>
        taken n (share ω) (u ω) + if (u ω n : ℝ) < share ω then 1 else 0 := by
      funext ω
      unfold taken Reactions.dealt
      rw [List.range_succ, List.map_append, List.countP_append]
      simp [List.countP_singleton]
    rw [eq]
    exact step.add (.ite last measurable_const measurable_const)

variable {π : Type*} [Finite π] [DecidableEq π]

/-- What is left of the copies of a group is measurable. -/
theorem measurable_drawMany (group : List π) (left : π → ℕ) (n : ℕ)
    {u : Ω → ℕ → unitInterval} (numbers : Measurable u) :
    Measurable fun ω => drawMany group (u ω) left n := by
  induction n with
  | zero => exact measurable_const
  | succ n step =>
    have one : Measurable fun p : (π → ℕ) × unitInterval => drawOne group p.1 p.2 := by
      refine measurable_from_prod_countable_right fun left => ?_
      have place : Measurable fun u : unitInterval =>
          min ⌊(u : ℝ) * ((group.map left).sum : ℕ)⌋₊ ((group.map left).sum - 1) :=
        (Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)).min measurable_const
      exact (measurable_from_top (f := fun k => (kindOf left group k).elim left fun p =>
        Function.update left p (left p - 1))).comp place
    exact one.comp (step.prodMk ((measurable_pi_apply n).comp numbers))

variable {names : Vocabulary} (strain : Strain names)

/-- The properties of a daughter are measurable, for a parent with given ones. -/
theorem Document.Strain.measurable_deals {u : Ω → ℕ → unitInterval} (numbers : Measurable u)
    {share : Ω → ℝ} (measurable : Measurable share) (held : Fin names.properties → ℝ)
    (second : Bool) : Measurable fun ω => strain.deals (u ω) (share ω) held second := by
  have dealt (n : ℕ) : Measurable fun ω => dealFor (u ω) names n :=
    measurable_pi_iff.mpr fun m =>
      (measurable_pi_apply (2 * (6 + names.species + Nat.pair n m) + 0 + 1)).comp numbers
  refine measurable_pi_iff.mpr fun p => ?_
  unfold Strain.deals
  split
  · next group _ =>
    have left := (measurable_pi_apply p).comp (measurable_drawMany group
      (fun q => 2 * countOf (held q)) (group.map fun q => countOf (held q)).sum
        (dealt (strain.partitions.idxOf group)))
    refine (measurable_from_top (f := ((↑) : ℕ → ℝ))).comp ?_
    cases second
    · exact (measurable_from_top (f := fun n => 2 * countOf (held p) - n)).comp left
    · exact left
  · by_cases shared : p ∈ strain.shares
    · simp only [ite_eq_left shared]
      have first := measurable_taken (countOf (held p)) measurable
        (dealt (strain.partitions.length + p))
      refine (measurable_from_top (f := ((↑) : ℕ → ℝ))).comp ?_
      cases second
      · exact first
      · exact (measurable_from_top (f := fun n => countOf (held p) - n)).comp first
    · simp only [ite_eq_right shared]
      exact measurable_const

/-- What a daughter has of a property is what the parent had or a whole number. -/
theorem Document.Strain.deals_eq (u : ℕ → unitInterval) (share : ℝ)
    (held : Fin names.properties → ℝ) (second : Bool) (p : Fin names.properties) :
    strain.deals u share held second p = held p ∨
      ∃ n : ℕ, strain.deals u share held second p = n := by
  unfold Strain.deals
  split
  · exact .inr ⟨_, rfl⟩
  · by_cases shared : p ∈ strain.shares
    · simp only [ite_eq_left shared]
      exact .inr ⟨_, rfl⟩
    · exact .inl (ite_eq_right shared)

/-- A mark varies continuously with the one that it is made from by stating other properties. -/
theorem Mark.continuous_withProperty (held : Fin names.properties → ℝ) :
    Continuous fun mark : Mark names => { mark with property := held } := by
  refine continuous_iff_continuousAt.mpr fun mark => ?_
  have near := tendsto_id (x := 𝓝 mark)
  exact Mark.tendsto near.mark_strain
    (near.mark_kept.mono fun near kept => Prod.ext rfl
      (show (near.fixed, near.tips, near.links) = (mark.fixed, mark.tips, mark.links) from
        congrArg Prod.snd kept))
    near.mark_divisionLength near.mark_anchor near.mark_linkedAt

/-- **The mark that a daughter is dealt** is strongly measurable. -/
theorem Document.Strain.stronglyMeasurable_dealt {u : Ω → ℕ → unitInterval}
    (numbers : Measurable u) {share : Ω → ℝ} (measurable : Measurable share)
    {mark : Ω → Mark names} (random : StronglyMeasurable mark) (second : Bool) :
    StronglyMeasurable fun ω =>
      { mark ω with property := strain.deals (u ω) (share ω) (mark ω).property second } := by
  -- the properties of the parent are among countably many
  let kept (held : Fin names.properties → ℝ) : Set (Mark names) := {mark | mark.property = held}
  have is_open (held) : IsOpen (kept held) := isOpen_iff_eventually.mpr fun mark here =>
    (tendsto_id (x := 𝓝 mark)).mark_kept.mono fun _ same => (congrArg Prod.fst same).trans here
  have few : (range fun ω => (mark ω).property).Countable := by
    have separable := random.isSeparable_range
    obtain ⟨dense, countable, subset⟩ := separable
    refine (countable.image Mark.property).mono ?_
    rintro _ ⟨ω, rfl⟩
    obtain ⟨near, here, near_mem⟩ := mem_closure_iff.mp (subset (mem_range_self ω)) _
      (is_open (mark ω).property) rfl
    exact ⟨near, near_mem, here⟩
  -- and so are those of the daughter
  let all : Set (Fin names.properties → ℝ) := ⋃ held ∈ range fun ω => (mark ω).property,
    {new | ∀ p, new p ∈ insert (held p) (range ((↑) : ℕ → ℝ))}
  have countable : all.Countable := few.biUnion fun held _ =>
    countable_pi fun p => (countable_range _).insert _
  have mem (ω) : strain.deals (u ω) (share ω) (mark ω).property second ∈ all := by
    refine mem_biUnion (mem_range_self ω) fun p => ?_
    rcases strain.deals_eq (u ω) (share ω) (mark ω).property second p with same | ⟨n, eq⟩
    · exact .inl same
    · exact .inr ⟨n, eq.symm⟩
  have : Countable all := countable.to_subtype
  refine stronglyMeasurable_choose
    (n := fun ω => (⟨strain.deals (u ω) (share ω) (mark ω).property second, mem ω⟩ : all))
    (h := fun new ω => { mark ω with property := new.1 }) (fun new => ?_)
    (fun new => (Mark.continuous_withProperty new.1).comp_stronglyMeasurable random) fun _ => rfl
  have : {ω | (⟨strain.deals (u ω) (share ω) (mark ω).property second, mem ω⟩ : all) = new} =
      ⋃ held ∈ range fun ω => (mark ω).property, mark ⁻¹' kept held ∩
        {ω | strain.deals (u ω) (share ω) held second = new.1} := by
    ext ω
    simp only [Subtype.ext_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, kept,
      exists_prop]
    exact ⟨fun same => ⟨_, mem_range_self ω, rfl, same⟩, fun ⟨_, _, same, eq⟩ => same ▸ eq⟩
  borelize (Mark names)
  rw [this]
  exact .biUnion few fun held _ => (random.measurable (is_open held).measurableSet).inter
    (strain.measurable_deals numbers measurable held second (measurableSet_singleton _))

end Counts

/-! ### Daughters -/

section Daughters

variable {names : Vocabulary} (strain : Strain names) {u : Ω → ℕ → unitInterval}
  (numbers : Measurable u) {parent : Ω → names.Cell}
  (random : StronglyMeasurable parent) (second : Bool)

include numbers in
/-- The number drawn for one thing is measurable. -/
private theorem measurable_drawFor (k : ℕ) : Measurable fun ω => drawFor (u ω) second k :=
  (measurable_pi_apply _).comp numbers

include numbers in
/-- The part of a daughter is measurable. -/
private theorem measurable_part : Measurable fun ω => strain.part (u ω) second := by
  have share : Measurable fun ω => strain.share (u ω) := by
    have drawn : Measurable fun ω =>
        strain.divisionFraction.elim (1 / 2 : ℝ) (·.sample (u ω 0)) := by
      cases strain.divisionFraction with
      | none => exact measurable_const
      | some fraction =>
        exact fraction.measurable_sample.comp ((measurable_pi_apply 0).comp numbers)
    exact Measurable.ite ((measurableSet_lt measurable_const drawn).inter
      (measurableSet_lt drawn measurable_const)) drawn measurable_const
  cases second
  · exact share
  · exact share.const_sub 1

include numbers in
/-- The jitter of a daughter is measurable. -/
private theorem measurable_wobble : Measurable fun ω => strain.wobble (u ω) second := by
  have along (k : ℕ) : Measurable fun ω => (2 * (drawFor (u ω) second k : ℝ) - 1) / 1000 :=
    (((measurable_subtype_coe.comp (measurable_drawFor numbers second k)).const_mul 2).sub_const
      1).div_const 1000
  unfold Strain.wobble
  cases strain.jitter with
  | none => exact measurable_const
  | xy =>
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact along 0
    · exact along 1
    · exact measurable_const
  | xyz =>
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact along 0
    · exact along 1
    · exact along 2

include numbers in
/-- The turn of a daughter is strongly measurable. -/
private theorem stronglyMeasurable_turn {p : Ω → ℝ³} (random : StronglyMeasurable p) :
    StronglyMeasurable fun ω => strain.turn (u ω) (p ω) second := by
  have drawn : StronglyMeasurable fun ω => strain.drawnAxis (u ω) second :=
    ((measurable_tumbleDirection _).comp
      (measurable_pi_iff.mpr fun _ => measurable_drawFor numbers second _)).stronglyMeasurable
  have across : StronglyMeasurable fun ω => strain.drawnAcross (u ω) (p ω) second :=
    drawn.sub (StronglyMeasurable.smul (f := fun ω => inner ℝ (strain.drawnAxis (u ω) second) (p ω))
      (drawn.inner random) random)
  refine StronglyMeasurable.add (.sub ?_ random)
    (measurable_wobble strain numbers second).stronglyMeasurable
  unfold Strain.newAxis
  cases strain.divisionAxis with
  | same => exact random
  | any => exact drawn
  | across =>
    exact .ite (across.measurable (measurableSet_singleton 0)) random
      (across.norm.measurable.inv.stronglyMeasurable.smul across)

include numbers random in
/-- The length of a daughter is measurable. -/
theorem Document.Strain.measurable_daughterLength :
    Measurable fun ω => strain.daughterLength (u ω) (parent ω) second := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  have l : StronglyMeasurable fun ω => (parent ω).pressed.l :=
    (parts.fst.snd.snd.fst.add parts.fst.snd.snd.snd.snd.neg).sup stronglyMeasurable_const
  have r : StronglyMeasurable fun ω => (parent ω).rest.r := parts.fst.snd.snd.snd.fst
  exact (measurable_part strain numbers second).mul (l.measurable.sub (r.measurable.const_mul 2))

include numbers random in
/-- The length at which she divides is measurable. -/
theorem Document.Strain.measurable_nextDivision :
    Measurable fun ω => strain.nextDivision (drawFor (u ω) second 3)
      (strain.daughterLength (u ω) (parent ω) second) := by
  unfold nextDivision
  cases strain.divisionLength with
  | none => exact measurable_const
  | some distribution =>
    have sample := distribution.measurable_sample.comp (measurable_drawFor numbers second 3)
    simp only [Option.elim]
    split_ifs
    · exact (strain.measurable_daughterLength numbers random second).add sample
    · exact measurable_const.add sample

include numbers random in
/-- The share of the biomass that the first daughter gets is measurable. -/
theorem Document.Strain.measurable_biomassShare :
    Measurable fun ω => strain.biomassShare (u ω) (parent ω) := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  have l : StronglyMeasurable fun ω => (parent ω).pressed.l :=
    (parts.fst.snd.snd.fst.add parts.fst.snd.snd.snd.snd.neg).sup stronglyMeasurable_const
  have r : StronglyMeasurable fun ω => (parent ω).rest.r := parts.fst.snd.snd.snd.fst
  have first := measurable_part strain numbers false
  have caps := r.measurable.const_mul 2
  have disk := (r.measurable.pow_const 2).const_mul Real.pi
  exact (disk.mul ((((first.mul (l.measurable.sub caps)).add
    (first.mul parts.fst.snd.snd.snd.snd.measurable)).max measurable_const).add caps)).div
      (disk.mul (parts.fst.snd.snd.fst.measurable.add caps))

open Classical in
include numbers random in
/-- **A daughter that chance decides is strongly measurable** if its parent is. -/
theorem Document.Strain.stronglyMeasurable_daughter
    (name : Name) (other : names.Cell) :
    StronglyMeasurable fun ω => if room : 2 * (parent ω).rest.r ≤ (parent ω).pressed.l then
      strain.daughter (u ω) (parent ω) name room second else other := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  have x : StronglyMeasurable fun ω => (parent ω).rest.x := parts.fst.fst
  have p : StronglyMeasurable fun ω => (parent ω).rest.p := parts.fst.snd.fst
  have l : StronglyMeasurable fun ω => (parent ω).pressed.l :=
    (parts.fst.snd.snd.fst.add parts.fst.snd.snd.snd.snd.neg).sup stronglyMeasurable_const
  have r : StronglyMeasurable fun ω => (parent ω).rest.r := parts.fst.snd.snd.snd.fst
  have compression : StronglyMeasurable fun ω => strain.part (u ω) second * (parent ω).C :=
    (measurable_part strain numbers second).stronglyMeasurable.mul parts.fst.snd.snd.snd.snd
  have q (s) : StronglyMeasurable fun ω => (parent ω).q s :=
    (continuous_apply s).comp_stronglyMeasurable parts.snd.fst
  have mark : StronglyMeasurable fun ω => (parent ω).mark := parts.snd.snd.fst
  have room : MeasurableSet {ω | 2 * (parent ω).rest.r ≤ (parent ω).pressed.l} :=
    measurableSet_le (r.measurable.const_mul 2) l.measurable
  have length : StronglyMeasurable fun ω => strain.daughterLength (u ω) (parent ω) second :=
    (strain.measurable_daughterLength numbers random second).stronglyMeasurable
  have axis : StronglyMeasurable fun ω => (parent ω).rest.p +
      strain.turn (u ω) (parent ω).rest.p second :=
    p.add (stronglyMeasurable_turn strain numbers second p)
  have share := strain.measurable_biomassShare numbers random
  have divides := (strain.measurable_nextDivision numbers random second).stronglyMeasurable
  have past : Measurable fun ω => strain.pastSplit (u ω) (parent ω) :=
    ((((Mark.continuous_anchor.comp_stronglyMeasurable mark).sub x).inner p).measurable).sub
      ((((measurable_part strain numbers false).mul
        (l.measurable.sub (r.measurable.const_mul 2))).add r.measurable).sub
          (l.measurable.div_const 2))
  have held : Measurable fun ω => strain.keepsHeld (u ω) (parent ω) second := by
    have side : Measurable fun ω => decide (0 < strain.pastSplit (u ω) (parent ω)) :=
      measurable_to_bool (by simpa [preimage] using measurableSet_lt measurable_const past)
    exact (measurable_of_finite fun b : Bool × Bool =>
      b.1 && (!strain.anchors || (second == b.2))).comp
        ((Mark.continuous_fixed.comp_stronglyMeasurable mark).measurable.prodMk side)
  let cell (ω : Ω) : names.Cell :=
    if room : 2 * (parent ω).rest.r ≤ (parent ω).pressed.l then
      strain.daughter (u ω) (parent ω) name room second else other
  have each {E : Type} [TopologicalSpace E] (F : names.Cell → E)
      {g : Ω → E} (measurable : StronglyMeasurable g)
      (eq : ∀ ω here, F (strain.daughter (u ω) (parent ω) name here second) = g ω) :
      StronglyMeasurable fun ω => F (cell ω) :=
    stronglyMeasurable_dite room F measurable eq
  refine Cell.stronglyMeasurable (f := cell)
    (each (fun cell => cell.rest.x)
      (x.add ((((l.sub length).measurable.div_const 2).const_mul
        (side second)).stronglyMeasurable.smul p))
          fun ω here => strain.x_daughter _ _ name here second)
    (each (fun cell => cell.rest.p) (axis.norm.measurable.inv.stronglyMeasurable.smul axis)
      fun ω here => strain.p_daughter _ _ name here second)
    (each (fun cell => cell.rest.l) ((length.add compression).sup stronglyMeasurable_const)
      fun ω here => strain.l_daughter _ _ name here second)
    (each (fun cell => cell.rest.r) r fun ω here => strain.r_daughter _ _ name here second)
    (each (fun cell => cell.C) compression fun ω here => strain.C_daughter _ _ name here second)
    (fun s => ?_)
    (each (fun cell => cell.mark)
      (stronglyMeasurable_choose (n := fun ω => strain.keepsHeld (u ω) (parent ω) second)
        (h := fun fixed ω => { (parent ω).mark with
          property := strain.deals (u ω) (strain.biomassShare (u ω) (parent ω))
            (parent ω).mark.property second
          divisionLength := strain.nextDivision (drawFor (u ω) second 3)
            (strain.daughterLength (u ω) (parent ω) second)
          fixed := fixed
          tips := (parent ω).mark.tips.daughter name strain.growsInChains second
          links := fun up => if up = second then (parent ω).mark.links up else 0 })
        (fun fixed => held (measurableSet_singleton fixed))
        (fun fixed => (Mark.continuous_withLinks
          fun links up => if up = second then links up else 0).comp_stronglyMeasurable
            ((Mark.continuous_withTips
              (Tips.daughter · name strain.growsInChains second)).comp_stronglyMeasurable
                ((Mark.continuous_withFixed fixed).comp_stronglyMeasurable
                  (Mark.continuous_withLength.comp_stronglyMeasurable
                    ((strain.stronglyMeasurable_dealt numbers share mark second).prodMk
                      divides)))))
        fun _ => rfl)
      fun ω here => ?_)
    (fun sort => each (fun cell => cell.chances sort) (g := fun _ => 0) stronglyMeasurable_const
      fun _ _ => rfl)
    (fun sort => each (fun cell => cell.waited sort) (g := fun _ => 0) stronglyMeasurable_const
      fun _ _ => rfl)
  · have inherits : StronglyMeasurable fun ω => strain.inherits (u ω) (parent ω).q second s := by
      unfold Strain.inherits
      cases strain.inheritance s with
      | none => exact q s
      | some factor =>
        exact (measurable_const.max ((q s).measurable.mul (factor.measurable_sample.comp
          (measurable_drawFor numbers second (6 + s))))).stronglyMeasurable
    exact each (fun cell => cell.q s) inherits fun _ _ => rfl
  · rw [← strain.divisionLength_daughter _ _ name here second]
    rfl

end Daughters

/-! ### Cells after a random event -/

/-- **A cell that has had a random event is strongly measurable** if it is before. -/
theorem Cell.stronglyMeasurable_struck {ξ η M : Type*} [Finite ξ] [Finite η] [DecidableEq η]
    [TopologicalSpace M] [MetrizableSpace M] {parent : Ω → Cell ξ η M}
    (random : StronglyMeasurable parent) (sort : η) :
    StronglyMeasurable fun ω => (parent ω).struck sort := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  have chances := parts.snd.snd.snd.fst
  have waited := parts.snd.snd.snd.snd
  refine Cell.stronglyMeasurable parts.fst.fst parts.fst.snd.fst parts.fst.snd.snd.fst
    parts.fst.snd.snd.snd.fst parts.fst.snd.snd.snd.snd
    (fun s => (continuous_apply s).comp_stronglyMeasurable parts.snd.fst)
    parts.snd.snd.fst (fun other => ?_) fun other => ?_
  · by_cases own : other = sort
    · subst own
      simp only [Cell.struck, Function.update_self]
      exact ((measurable_from_top (f := (· + 1))).comp
        ((continuous_apply other).comp_stronglyMeasurable chances).measurable).stronglyMeasurable
    · simp only [Cell.struck, Function.update_of_ne own]
      exact (continuous_apply other).comp_stronglyMeasurable chances
  · by_cases own : other = sort
    · subst own
      simp only [Cell.struck, Function.update_self]
      exact stronglyMeasurable_const
    · simp only [Cell.struck, Function.update_of_ne own]
      exact (continuous_apply other).comp_stronglyMeasurable waited

/-- **A cell that tumbles is strongly measurable** if it is before and its new axis is. -/
theorem Cell.stronglyMeasurable_tumbled {ξ η M : Type*} [Finite ξ] [Finite η] [DecidableEq η]
    [TopologicalSpace M] [MetrizableSpace M] {parent : Ω → Cell ξ η M}
    (random : StronglyMeasurable parent) (sort : η)
    {p : Ω → ℝ³} (unit : ∀ ω, ‖p ω‖ = 1) (axis : StronglyMeasurable p) :
    StronglyMeasurable fun ω => (parent ω).tumbled sort (p ω) (unit ω) := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable
    (Cell.stronglyMeasurable_struck random sort)
  exact Cell.stronglyMeasurable parts.fst.fst axis parts.fst.snd.snd.fst parts.fst.snd.snd.snd.fst
    parts.fst.snd.snd.snd.snd (fun s => (continuous_apply s).comp_stronglyMeasurable parts.snd.fst)
    parts.snd.snd.fst
    (fun other => (continuous_apply other).comp_stronglyMeasurable parts.snd.snd.snd.fst)
    fun other => (continuous_apply other).comp_stronglyMeasurable parts.snd.snd.snd.snd

/-! ### Cells that change their mark -/

/-- **A cell with another mark is strongly measurable** if it is before and the mark is. -/
theorem Cell.stronglyMeasurable_withMark {ξ η M : Type*} [Finite ξ] [Finite η] [TopologicalSpace M]
    [MetrizableSpace M] {parent : Ω → Cell ξ η M} (random : StronglyMeasurable parent)
    {mark : Ω → M} (random_mark : StronglyMeasurable mark) :
    StronglyMeasurable fun ω => { parent ω with mark := mark ω } := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  exact Cell.stronglyMeasurable parts.fst.fst parts.fst.snd.fst parts.fst.snd.snd.fst
    parts.fst.snd.snd.snd.fst parts.fst.snd.snd.snd.snd
    (fun s => (continuous_apply s).comp_stronglyMeasurable parts.snd.fst) random_mark
    (fun sort => (continuous_apply sort).comp_stronglyMeasurable parts.snd.snd.snd.fst)
    fun sort => (continuous_apply sort).comp_stronglyMeasurable parts.snd.snd.snd.snd

/-! ### What is shed -/

section Shed

variable {rod : Ω → Rod} (x : StronglyMeasurable fun ω => (rod ω).x)
  (p : StronglyMeasurable fun ω => (rod ω).p) (len : Measurable fun ω => (rod ω).l)
  (r : Measurable fun ω => (rod ω).r) (ρ : ℝ) (inPlane : Bool) {u : Ω → ℕ → unitInterval}
  (numbers : Measurable u)
include x p len r numbers

/-- **The place that is drawn for a particle** is strongly measurable. -/
theorem stronglyMeasurable_shedPlace {height : Ω → unitInterval} (heights : Measurable height) :
    StronglyMeasurable fun ω => shedPlace (rod ω) ρ inPlane (height ω) (u ω) := by
  have drawn : StronglyMeasurable fun ω => tumbleDirection inPlane (u ω) :=
    ((measurable_tumbleDirection _).comp numbers).stronglyMeasurable
  have across : StronglyMeasurable fun ω => shedAcross inPlane (u ω) (rod ω).p :=
    drawn.sub (StronglyMeasurable.smul (f := fun ω => inner ℝ (tumbleDirection inPlane (u ω))
      (rod ω).p) (drawn.inner p) p)
  have R := r.add_const ρ
  have h : Measurable fun ω => shedHeight (rod ω).l ((rod ω).r + ρ) (height ω : ℝ) :=
    (((measurable_subtype_coe.comp heights).const_mul 2).sub_const 1).mul
      ((len.div_const 2).add R)
  have ends : Measurable fun ω =>
      beyond (rod ω).l (shedHeight (rod ω).l ((rod ω).r + ρ) (height ω : ℝ)) :=
    ((continuous_abs.measurable.comp h).sub (len.div_const 2)).max measurable_const
  have out : Measurable fun ω => shedReach Real.sqrt ((rod ω).r + ρ)
      (beyond (rod ω).l (shedHeight (rod ω).l ((rod ω).r + ρ) (height ω : ℝ))) :=
    ((R.mul R).sub (ends.mul ends)).sqrt
  exact (x.add (h.stronglyMeasurable.smul p)).add (out.stronglyMeasurable.smul
    (across.norm.measurable.inv.stronglyMeasurable.smul across))

open Classical in
/-- **The place that is kept** is strongly measurable, and so is whether one is. -/
theorem Model.stronglyMeasurable_keptPlace (model : Model) :
    MeasurableSet {ω | (model.keptPlace (rod ω) ρ inPlane (u ω)).isSome} ∧
      StronglyMeasurable fun ω => (model.keptPlace (rod ω) ρ inPlane (u ω)).getD 0 := by
  unfold keptPlace
  generalize (8 : ℕ) = tries
  generalize (0 : ℕ) = n
  induction tries generalizing n with
  | zero => exact ⟨by simp [keptFrom], stronglyMeasurable_const⟩
  | succ tries step =>
    have number (k : ℕ) : Measurable fun ω => u ω k := (measurable_pi_apply k).comp numbers
    have place : StronglyMeasurable fun ω => triedPlace (rod ω) ρ inPlane (u ω) n :=
      stronglyMeasurable_shedPlace x p len r ρ inPlane
        (measurable_pi_iff.mpr fun k => number (4 * n + 1 + k)) (number (4 * n))
    have kept : MeasurableSet {ω | (u ω (4 * n + 3) : ℝ) <
        model.room ρ (triedPlace (rod ω) ρ inPlane (u ω) n)} :=
      measurableSet_lt (measurable_subtype_coe.comp (number _))
        ((model.continuous_room ρ).comp_stronglyMeasurable place).measurable
    obtain ⟨some, later⟩ := step (n + 1)
    constructor
    · convert measurableSet_ite kept (.const True) some using 2
      ext ω
      simp only [keptFrom]
      split_ifs <;> simp
    · have same : (fun ω => (model.keptFrom (rod ω) ρ inPlane (u ω) (tries + 1) n).getD 0) =
          fun ω => if (u ω (4 * n + 3) : ℝ) < model.room ρ (triedPlace (rod ω) ρ inPlane (u ω) n)
            then triedPlace (rod ω) ρ inPlane (u ω) n
            else (model.keptFrom (rod ω) ρ inPlane (u ω) tries (n + 1)).getD 0 := by
        funext ω
        simp only [keptFrom]
        split_ifs <;> rfl
      rw [same]
      exact StronglyMeasurable.ite kept place later

end Shed

/-- **A particle of matrix** is strongly measurable if the place is at which it starts. -/
theorem Model.stronglyMeasurable_particle {model : Model} {m : Fin model.names.strains}
    (matrix : model.isMatrix m) {x : Ω → ℝ³} (place : StronglyMeasurable x)
    {u : Ω → ℕ → unitInterval} (numbers : Measurable u) :
    StronglyMeasurable fun ω => model.particle m (x ω) (u ω) := by
  have sample (distribution : Distribution) (k : ℕ) :
      Measurable fun ω => distribution.sample (u ω k) :=
    distribution.measurable_sample.comp ((measurable_pi_apply k).comp numbers)
  have length : Measurable fun ω => (model.strain m).nextDivision (u ω 32) ((0 : ℚ≥0) : ℚ) := by
    unfold Strain.nextDivision
    cases (model.strain m).divisionLength with
    | none => exact measurable_const
    | some distribution =>
      simp only [Option.elim]
      split_ifs
      exacts [(sample distribution 32).const_add _, (sample distribution 32).const_add _]
  have mark_eq (ω) : (model.particle m (x ω) (u ω)).mark = { (model.particle m 0 0).mark with
      divisionLength := (model.strain m).nextDivision (u ω 32) ((0 : ℚ≥0) : ℚ) } := by
    have property := property_particle matrix (x ω) (u ω)
    exact congrArg (fun property => ({ (model.particle m 0 0).mark with
      property := property
      divisionLength := (model.strain m).nextDivision (u ω 32) ((0 : ℚ≥0) : ℚ) } :
        Mark model.names)) property
  refine Cell.stronglyMeasurable
    ((model.continuous_x_particleRod m).comp_stronglyMeasurable place) ?_ ?_ ?_
    stronglyMeasurable_const (fun s => (sample _ _).stronglyMeasurable) ?_
    (fun _ => stronglyMeasurable_const) fun _ => stronglyMeasurable_const
  · change StronglyMeasurable fun ω => (model.particleRod m (x ω)).p
    simp only [p_particleRod]
    exact stronglyMeasurable_const
  · change StronglyMeasurable fun ω => (model.particleRod m (x ω)).l
    simp only [l_particleRod]
    exact stronglyMeasurable_const
  · change StronglyMeasurable fun ω => (model.particleRod m (x ω)).r
    simp only [r_particleRod]
    exact stronglyMeasurable_const
  · simp only [mark_eq]
    exact Mark.continuous_withLength.comp_stronglyMeasurable
      (stronglyMeasurable_const.prodMk length.stronglyMeasurable)

/-- **What a cell sheds** is strongly measurable, and so is whether it sheds. -/
theorem Model.stronglyMeasurable_shedBy {model : Model} (sound : model.isSound)
    {parent : Ω → model.names.Cell} (random : StronglyMeasurable parent)
    {u : Ω → ℕ → unitInterval} (numbers : Measurable u) (sort : model.names.Chance)
    (other : model.names.Cell) :
    MeasurableSet {ω | (model.shedBy (parent ω) sort (u ω)).isSome} ∧
      StronglyMeasurable fun ω => (model.shedBy (parent ω) sort (u ω)).getD other := by
  cases sort with
  | tumble | react | meet | bind | unbind => exact ⟨by simp [shedBy], stronglyMeasurable_const⟩
  | shed m =>
    have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
    have strains (s) : MeasurableSet {ω | (parent ω).mark.strain = s} :=
      (Mark.continuous_strain.comp_stronglyMeasurable parts.snd.snd.fst).measurable
        (measurableSet_singleton s)
    have kept (inPlane : Bool) := model.stronglyMeasurable_keptPlace
      (rod := fun ω => (parent ω).pressed) parts.fst.fst parts.fst.snd.fst
        ((parts.fst.snd.snd.fst.measurable.sub parts.fst.snd.snd.snd.snd.measurable).max
          measurable_const) parts.fst.snd.snd.snd.fst.measurable ((model.strain m).radius : ℚ)
            inPlane numbers
    constructor
    · have some : Measurable fun ω => (model.shedBy (parent ω) (.shed m) (u ω)).isSome := by
        refine (stronglyMeasurable_choose strains (h := fun s ω =>
          ((model.strain s).shedding m).isSome && (model.keptPlace (parent ω).pressed
            ((model.strain m).radius : ℚ) ((model.strain s).jitter = .xy) (u ω)).isSome)
              (fun s => ?_) fun ω => ?_).measurable
        · have := measurable_to_bool (f := fun ω => (model.keptPlace (parent ω).pressed
            ((model.strain m).radius : ℚ) ((model.strain s).jitter = .xy) (u ω)).isSome)
              (by simpa [preimage] using (kept _).1)
          exact ((measurable_of_finite fun b : Bool =>
            ((model.strain s).shedding m).isSome && b).comp this).stronglyMeasurable
        · rw [shedBy_shed]
          split_ifs with states <;> simp [states]
      exact some (measurableSet_singleton true)
    · refine stronglyMeasurable_choose strains (h := fun s ω =>
        if ((model.strain s).shedding m).isSome then
          if (model.keptPlace (parent ω).pressed ((model.strain m).radius : ℚ)
              ((model.strain s).jitter = .xy) (u ω)).isSome then
            model.particle m ((model.keptPlace (parent ω).pressed ((model.strain m).radius : ℚ)
              ((model.strain s).jitter = .xy) (u ω)).getD 0) (u ω) else other
        else other) (fun s => ?_) fun ω => ?_
      · by_cases states : ((model.strain s).shedding m).isSome
        · simp only [ite_eq_left states]
          exact (stronglyMeasurable_particle (matrix_of_shedding sound states) (kept _).2
            numbers).ite (kept _).1 stronglyMeasurable_const
        · simp only [ite_eq_right states]
          exact stronglyMeasurable_const
      · rw [shedBy_shed]
        by_cases states : ((model.strain (parent ω).mark.strain).shedding m).isSome
        · rw [ite_eq_left states, ite_eq_left states]
          cases model.keptPlace (parent ω).pressed ((model.strain m).radius : ℚ)
            ((model.strain (parent ω).mark.strain).jitter = .xy) (u ω) <;> rfl
        · rw [ite_eq_right states, ite_eq_right states]
          rfl

/-! ### What is left -/

namespace Model

variable {model : Model} {draws : Ω → Draws model.names.Chance} (random_draws : Measurable draws)
  {state : Ω → model.State} (random : StronglyMeasurable state) (name : Name)

/-- The cell with a name is what is found under it. -/
theorem cellOr_eq_look (other : model.names.Cell)
    (state : model.State) (name : Name) :
    State.cellOr other state name = (look state name).getD other := by
  by_cases here : name ∈ state.alive
  · rw [State.cellOr_of_mem other here, look_of_mem here]
    rfl
  · rw [State.cellOr_of_notMem other here, look_of_notMem here]
    rfl

include random in
/-- It is measurable whether a name is that of a living cell. -/
theorem measurableSet_mem_alive : MeasurableSet {ω | name ∈ (state ω).alive} := by
  have open_mem : IsOpen {state : model.State | name ∈ state.alive} :=
    isOpen_iff_eventually.mpr fun state here =>
      (State.eventually_alive_eq state).mono fun near same =>
        show name ∈ near.alive from same.symm ▸ here
  borelize model.State
  exact random.measurable open_mem.measurableSet

open Classical in
include random_draws random in
/-- **What the event of a cell leaves is strongly measurable**, where it is measurable for what the
cell is due. Where nothing is due the state stays as it is. -/
theorem stronglyMeasurable_leave (sound : model.isSound)
    (excesses : ∀ cause, MeasurableSet {ω | 0 ≤ excessOf (draws ω) (state ω) name cause}) :
    StronglyMeasurable fun ω =>
      if IsDueTo (draws ω) (state ω) name then leave (draws ω) (state ω) name else state ω := by
  rcases isEmpty_or_nonempty model.names.Cell with
    none | ⟨⟨other⟩⟩
  · have never (ω) : ¬ IsDueTo (draws ω) (state ω) name := fun due =>
      none.elim ((state ω).cell ⟨name, due.mem⟩)
    simpa only [never, ite_false] using random
  have margins (kind : model.Condition) : MeasurableSet {ω | 0 ≤ marginOf (state ω) name kind} :=
    excesses (.inl kind)
  -- the parent and the numbers that its event draws
  let parent (ω : Ω) := State.cellOr other (state ω) name
  have random_parent : StronglyMeasurable parent :=
    (State.continuous_cellOr other name).comp_stronglyMeasurable random
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random_parent
  have strains (s) : MeasurableSet {ω | (parent ω).mark.strain = s} :=
    (Mark.continuous_strain.comp_stronglyMeasurable parts.snd.snd.fst).measurable
      (measurableSet_singleton s)
  have numbers : Measurable fun ω => (draws ω).ofDivision name :=
    ((measurable_pi_apply _).comp random_draws).snd
  -- what it becomes, by the conditions that are due
  let dues (ω : Ω) (kind : model.Condition) : Bool := decide (0 ≤ marginOf (state ω) name kind)
  have random_dues : Measurable dues := measurable_pi_iff.mpr fun kind =>
    measurable_to_bool (by simpa [preimage, dues] using margins kind)
  let changed (ω : Ω) : model.names.Cell :=
    { parent ω with
      mark := model.changedMark (parent ω).mark fun kind => 0 ≤ marginOf (state ω) name kind }
  have random_changed : StronglyMeasurable changed :=
    Cell.stronglyMeasurable_withMark random_parent (stronglyMeasurable_choose (n := dues)
      (fun due => random_dues (measurableSet_singleton due))
      (h := fun due ω => model.changedMark (parent ω).mark fun kind => due kind = true)
      (fun due => (continuous_changedMark _).comp_stronglyMeasurable parts.snd.snd.fst)
        fun _ => by simp only [dues, decide_eq_true_eq])
  have nexts (s) : MeasurableSet {ω | (changed ω).mark.strain = s} :=
    (Mark.continuous_strain.comp_stronglyMeasurable
      (Cell.continuous_coordinates.comp_stronglyMeasurable random_changed).snd.snd.fst).measurable
        (measurableSet_singleton s)
  let daughter (second : Bool) (ω : Ω) : model.names.Cell :=
    if room : 2 * (changed ω).rest.r ≤ (changed ω).pressed.l then
      (model.strain (changed ω).mark.strain).daughter ((draws ω).ofDivision name)
        (changed ω) name room second else other
  have random_daughter (second : Bool) : StronglyMeasurable (daughter second) :=
    stronglyMeasurable_choose nexts (fun s =>
      (model.strain s).stronglyMeasurable_daughter numbers random_changed second name other)
        fun _ => rfl
  -- the parent after a random event, and what it sheds
  have chances (sort) (k : ℕ) : MeasurableSet {ω | (parent ω).chances sort = k} :=
    ((continuous_apply sort).comp_stronglyMeasurable parts.snd.snd.snd.fst).measurable
      (measurableSet_singleton k)
  have random_numbers (sort) : Measurable fun ω => (draws ω).ofChance name (parent ω) sort :=
    (stronglyMeasurable_choose (chances sort) (h := fun k ω => (draws ω (name, some (sort, k))).2)
      (fun k => ((measurable_pi_apply _).comp random_draws).snd.stronglyMeasurable)
        fun _ => rfl).measurable
  have place : StronglyMeasurable fun ω => (parent ω).pressed.place :=
    parts.fst.fst.prodMk (parts.fst.snd.fst.prodMk
      (((parts.fst.snd.snd.fst.add parts.fst.snd.snd.snd.snd.neg).sup
        stronglyMeasurable_const).prodMk parts.fst.snd.snd.snd.fst))
  have random_struck (sort) : StronglyMeasurable fun ω =>
      model.struck (parent ω) sort ((draws ω).ofChance name (parent ω) sort) := by
    have numbers := random_numbers sort
    cases sort with
    | tumble =>
      exact Cell.stronglyMeasurable_tumbled random_parent _ _ (stronglyMeasurable_choose strains
        (h := fun s ω => tumbleDirection (model.strain s).tumblesInPlane
          ((draws ω).ofChance name (parent ω) .tumble))
        (fun s => ((measurable_tumbleDirection _).comp numbers).stronglyMeasurable) fun _ => rfl)
    | react | meet | shed | bind | unbind =>
      exact Cell.stronglyMeasurable_withMark (Cell.stronglyMeasurable_struck random_parent _)
        ((continuous_markAfter _).comp_stronglyMeasurable (parts.snd.snd.fst.prodMk place))
  let happens (ω : Ω) : Option model.names.Chance :=
    sortOf fun sort => 0 ≤ excessOf (draws ω) (state ω) name (.inr sort)
  have random_happens (sort) : MeasurableSet {ω | happens ω = sort} := by
    have some : Measurable fun ω => fun sort =>
        decide (0 ≤ excessOf (draws ω) (state ω) name (.inr sort)) :=
      measurable_pi_iff.mpr fun sort =>
        measurable_to_bool (by simpa [preimage] using excesses (.inr sort))
    have eq : {ω | happens ω = sort} = (fun ω => fun sort =>
        decide (0 ≤ excessOf (draws ω) (state ω) name (.inr sort))) ⁻¹'
          {due : model.names.Chance → Bool | sortOf (fun sort => due sort = true) = sort} := by
      ext ω
      simp [happens]
    exact eq ▸ some (Set.to_countable _).measurableSet
  let struck (ω : Ω) : model.names.Cell := (happens ω).elim (parent ω) fun sort =>
    model.struck (parent ω) sort ((draws ω).ofChance name (parent ω) sort)
  have measurable_struck : StronglyMeasurable struck :=
    stronglyMeasurable_choose random_happens
      (h := fun sort ω => sort.elim (parent ω) fun sort =>
        model.struck (parent ω) sort ((draws ω).ofChance name (parent ω) sort))
      (fun sort => by
        cases sort with
        | none => exact random_parent
        | some sort => exact random_struck sort) fun _ => rfl
  let born (ω : Ω) : model.names.Cell := (happens ω).elim other fun sort =>
    (model.shedBy (parent ω) sort ((draws ω).ofChance name (parent ω) sort)).getD other
  have random_born : StronglyMeasurable born :=
    stronglyMeasurable_choose random_happens
      (h := fun sort ω => sort.elim other fun sort =>
        (model.shedBy (parent ω) sort ((draws ω).ofChance name (parent ω) sort)).getD other)
      (fun sort => by
        cases sort with
        | none => exact stronglyMeasurable_const
        | some sort =>
          exact (stronglyMeasurable_shedBy sound random_parent (random_numbers sort) sort other).2)
      fun _ => rfl
  let sheds (ω : Ω) (found_name : Name) : Prop := ∃ sort, happens ω = some sort ∧
    (found_name = Name.shed name (Encodable.encode sort) ((parent ω).chances sort) ∧
      found_name ∉ (state ω).alive) ∧
        (model.shedBy (parent ω) sort ((draws ω).ofChance name (parent ω) sort)).isSome
  have random_sheds (found_name) : MeasurableSet {ω | sheds ω found_name} := by
    have : {ω | sheds ω found_name} = ⋃ sort, {ω | happens ω = some sort} ∩
        (((⋃ k, {ω | (parent ω).chances sort = k} ∩
          {_ω | found_name = Name.shed name (Encodable.encode sort) k}) ∩
            {ω | found_name ∈ (state ω).alive}ᶜ) ∩ {ω | (model.shedBy (parent ω) sort
              ((draws ω).ofChance name (parent ω) sort)).isSome}) := by
      ext ω
      simp [sheds]
    rw [this]
    exact .iUnion fun sort => (random_happens _).inter
      (((MeasurableSet.iUnion fun k => (chances sort k).inter (.const _)).inter
        (measurableSet_mem_alive random found_name).compl).inter
          (stronglyMeasurable_shedBy sound random_parent (random_numbers sort) sort other).1)
  -- whether it is gone, divides, changes its strain or lets go, or has a random event
  let divides (ω : Ω) : Prop :=
    ∃ kind : model.Condition, kind.Divides ∧ 0 ≤ marginOf (state ω) name kind
  have random_divides : MeasurableSet {ω | divides ω} := by
    have : {ω | divides ω} =
        ⋃ kind : model.Condition, {ω | kind.Divides ∧ 0 ≤ marginOf (state ω) name kind} := by
      ext ω
      simp [divides]
    rw [this]
    exact .iUnion fun kind => (MeasurableSet.const _).inter (margins kind)
  let changes (ω : Ω) : Prop := ∃ kind : model.Condition, 0 ≤ marginOf (state ω) name kind
  have random_changes : MeasurableSet {ω | changes ω} := by
    have : {ω | changes ω} = ⋃ kind, {ω | 0 ≤ marginOf (state ω) name kind} := by
      ext ω
      simp [changes]
    rw [this]
    exact .iUnion margins
  have random_due : MeasurableSet {ω | IsDueTo (draws ω) (state ω) name} := by
    have : {ω | IsDueTo (draws ω) (state ω) name} =
        ⋃ cause, {ω | 0 ≤ excessOf (draws ω) (state ω) name cause} := by
      ext ω
      simp [IsDueTo]
    rw [this]
    exact .iUnion excesses
  let after (ω : Ω) : model.State :=
    if IsDueTo (draws ω) (state ω) name then leave (draws ω) (state ω) name else state ω
  -- what is found under each name
  have found (ω : Ω) (found_name : Name) : look (after ω) found_name =
      if 0 ≤ marginOf (state ω) name .death then
        if found_name = name then none else look (state ω) found_name
      else if divides ω then
        if found_name = Name.daughter name false then some (daughter false ω)
        else if found_name = Name.daughter name true then some (daughter true ω)
        else if found_name = name then none else look (state ω) found_name
      else if changes ω then
        if found_name = name then some (changed ω) else look (state ω) found_name
      else if IsDueTo (draws ω) (state ω) name then
        if sheds ω found_name then some (born ω)
        else if found_name = name then some (struck ω) else look (state ω) found_name
      else look (state ω) found_name := by
    by_cases due : IsDueTo (draws ω) (state ω) name
    · have after_eq : after ω = leave (draws ω) (state ω) name := ite_eq_left due
      let i : (state ω).alive := ⟨name, due.mem⟩
      have parent_eq : parent ω = (state ω).cell i := State.cellOr_of_mem other due.mem
      have changed_eq : changed ω = becoming (state ω) i := by
        simp only [changed, parent_eq]
        rfl
      rw [after_eq]
      rcases event_cases (state ω) name with
        dies | ⟨lives, kind, kind_divides, past⟩ | ⟨lives, whole, k, past⟩ | stays
      · rw [ite_eq_left dies, show leave (draws ω) (state ω) name = _ from
          leave_of_dies (i := i) (draws ω) dies]
        exact look_remove i found_name
      · have here : divides ω := ⟨kind, kind_divides, past⟩
        have room := room_of_margin (i := i) kind_divides past
        have daughter_eq (second : Bool) : daughter second ω =
            (model.strain (becoming (state ω) i).mark.strain).daughter
              ((draws ω).ofDivision i) (becoming (state ω) i) i room second := by
          have born (cell cell' : model.names.Cell) (u)
              (room : 2 * cell.rest.r ≤ cell.pressed.l) (room') (same : cell = cell') :
              (model.strain cell.mark.strain).daughter u cell i room second =
                (model.strain cell'.mark.strain).daughter u cell' i room' second := by
            subst same
            rfl
          have room' : 2 * (changed ω).rest.r ≤ (changed ω).pressed.l := changed_eq ▸ room
          refine (dite_eq_left room').trans ?_
          exact born _ (becoming (state ω) i) _ room' room changed_eq
        rw [ite_eq_right (not_le.mpr lives), ite_eq_left here, daughter_eq, daughter_eq]
        exact look_leave_of_divides (i := i) lives kind_divides past found_name
      · have not_here : ¬ divides ω := fun ⟨kind, kind_divides, past⟩ =>
          not_lt.mpr past (whole kind kind_divides)
        have here : changes ω := ⟨k, past⟩
        rw [ite_eq_right (not_le.mpr lives), ite_eq_right not_here, ite_eq_left here, changed_eq,
          show leave (draws ω) (state ω) name = _ from
            leave_of_changes (i := i) (draws ω) lives whole past]
        exact look_change i _ found_name
      · have not_here : ¬ divides ω := fun ⟨kind, _, past⟩ => not_lt.mpr past (stays kind)
        have not_changed : ¬ changes ω := fun ⟨kind, past⟩ => not_lt.mpr past (stays kind)
        obtain ⟨sort, happens_eq⟩ := due.exists_sortOf stays
        have struck_eq : struck ω = struckOf (draws ω) (state ω) i sort := by
          simp only [struck, happens, happens_eq, parent_eq]
          rfl
        rw [ite_eq_right (not_le.mpr (stays _)), ite_eq_right not_here, ite_eq_right not_changed,
          ite_eq_left due, struck_eq, show leave (draws ω) (state ω) name = _ from
            leave_of_sortOf (i := i) (draws ω) stays happens_eq]
        refine (look_chanceOf i sort found_name).trans ?_
        have happens_eq' : happens ω = some sort := happens_eq
        have born_eq : bornOf (draws ω) (state ω) i sort =
            model.shedBy (parent ω) sort ((draws ω).ofChance name (parent ω) sort) := by
          rw [parent_eq]
          rfl
        have sheds_iff : sheds ω found_name ↔
            (found_name = Name.shed i (Encodable.encode sort) (((state ω).cell i).chances sort) ∧
              found_name ∉ (state ω).alive) ∧ (bornOf (draws ω) (state ω) i sort).isSome := by
          rw [born_eq]
          simp only [sheds, happens_eq', Option.some.injEq, exists_eq_left', parent_eq]
          rfl
        by_cases here : sheds ω found_name
        · rw [ite_eq_left here, ite_eq_left (sheds_iff.mp here)]
          obtain ⟨cell, eq⟩ := Option.isSome_iff_exists.mp (sheds_iff.mp here).2
          rw [eq]
          rw [born_eq] at eq
          simp only [born, happens_eq', Option.elim_some, eq, Option.getD_some]
        · rw [ite_eq_right here, ite_eq_right (mt sheds_iff.mpr here)]
    · have not_gone : ¬ 0 ≤ marginOf (state ω) name .death := fun past =>
        due ⟨.inl .death, past⟩
      have not_here : ¬ divides ω := fun ⟨kind, _, past⟩ => due ⟨.inl kind, past⟩
      have not_changed : ¬ changes ω := fun ⟨kind, past⟩ => due ⟨.inl kind, past⟩
      rw [ite_eq_right not_gone, ite_eq_right not_here, ite_eq_right not_changed,
        ite_eq_right due]
      exact congrArg (look · found_name) (ite_eq_right due)
  refine State.stronglyMeasurable_of_names (f := after) other (fun found_name => ?_)
    (fun found_name => ?_) ?_ ?_
  · have : {ω | found_name ∈ (after ω).alive} =
      {ω | if 0 ≤ marginOf (state ω) name .death then
        if found_name = name then False else found_name ∈ (state ω).alive
      else if divides ω then
        if found_name = Name.daughter name false then True
        else if found_name = Name.daughter name true then True
        else if found_name = name then False else found_name ∈ (state ω).alive
      else if changes ω then
        if found_name = name then True else found_name ∈ (state ω).alive
      else if IsDueTo (draws ω) (state ω) name then
        if sheds ω found_name then True
        else if found_name = name then True else found_name ∈ (state ω).alive
      else found_name ∈ (state ω).alive} := by
      ext ω
      simp only [mem_ofPred_eq, mem_alive_iff, found]
      split_ifs <;> simp
    rw [this]
    have old := measurableSet_mem_alive random found_name
    have less : MeasurableSet
        {ω | if found_name = name then False else found_name ∈ (state ω).alive} :=
      measurableSet_ite (.const _) (.const _) old
    have more : MeasurableSet
        {ω | if found_name = name then True else found_name ∈ (state ω).alive} :=
      measurableSet_ite (.const _) (.const _) old
    exact measurableSet_ite (margins .death) less
      (measurableSet_ite random_divides (measurableSet_ite (.const _) (.const _)
        (measurableSet_ite (.const _) (.const _) less))
          (measurableSet_ite random_changes more (measurableSet_ite random_due
            (measurableSet_ite (random_sheds found_name) (.const _) more) old)))
  · have eq : (fun ω => State.cellOr other (after ω) found_name) = fun ω =>
      if 0 ≤ marginOf (state ω) name .death then
        if found_name = name then other else State.cellOr other (state ω) found_name
      else if divides ω then
        if found_name = Name.daughter name false then daughter false ω
        else if found_name = Name.daughter name true then daughter true ω
        else if found_name = name then other else State.cellOr other (state ω) found_name
      else if changes ω then
        if found_name = name then changed ω else State.cellOr other (state ω) found_name
      else if IsDueTo (draws ω) (state ω) name then
        if sheds ω found_name then born ω
        else if found_name = name then struck ω else State.cellOr other (state ω) found_name
      else State.cellOr other (state ω) found_name := by
      funext ω
      simp only [cellOr_eq_look, found]
      split_ifs <;> rfl
    rw [eq]
    have old : StronglyMeasurable fun ω => State.cellOr other (state ω) found_name :=
      (State.continuous_cellOr other found_name).comp_stronglyMeasurable random
    have less : StronglyMeasurable fun ω =>
        if found_name = name then other else State.cellOr other (state ω) found_name :=
      stronglyMeasurable_const.ite (.const _) old
    exact .ite (margins .death) less (.ite random_divides
      (.ite (.const _) (random_daughter false)
        (.ite (.const _) (random_daughter true) less))
      (.ite random_changes (random_changed.ite (.const _) old)
        (.ite random_due (random_born.ite (random_sheds found_name)
          (measurable_struck.ite (.const _) old)) old)))
  · have t_eq : (fun ω => (after ω).t) = fun ω => (state ω).t := by
      funext ω
      change (if _ then _ else _ : model.State).t = _
      split_ifs
      · exact leave_t _
      · rfl
    exact t_eq ▸ State.continuous_t.comp_stronglyMeasurable random
  · have c_eq : (fun ω => (after ω).c) = fun ω => (state ω).c := by
      funext ω
      change (if _ then _ else _ : model.State).c = _
      split_ifs
      · exact leave_c
      · rfl
    exact c_eq ▸ (continuous_induced_dom (f := State.coordinates)).snd.snd.comp_stronglyMeasurable
      random

end Model

end MicroSimulator
