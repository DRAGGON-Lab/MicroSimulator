module

public import MicroSimulator.Coupling.Model.NearState /- State.tendsto_ofCells -/
public import MicroSimulator.WellPosedness.Continuity.Advance /- advance, marginOf -/
public import MicroSimulator.WellPosedness.Continuity.NearStart /- SolutionsNear -/

/-!
# Near states of a document

A state in range that is near another has the same cells, with the same strains and properties. It
is a colony alike, so near starts have near solutions, and with the solution being continuous in
time, `Model.advance` is continuous in the state and the time together, `tendsto_advance`. The
margin of every condition is continuous in the state, `tendsto_marginOf`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {reach : ℝ} {start : model.State}

/-- **The states in range**, whatever their reach. -/
def statesInRange (limits : model.Limits) : Set model.State :=
  {state | ∃ reach, InRange limits reach state}

/-! ### Marks -/

/-- Marks near a mark have its strain and keep what it does, with a division length and an anchor
near its own, and links that hold it near where its own do. -/
theorem _root_.MicroSimulator.Mark.nhds_eq {names : Vocabulary} (mark : Mark names) :
    𝓝 mark = comap (fun mark : Mark names =>
      (mark.strain, mark.divisionLength, mark.anchor, mark.linkedAt))
        (𝓝 (mark.strain, mark.divisionLength, mark.anchor, mark.linkedAt)) ⊓
        comap Mark.kept (pure mark.kept) := by
  refine (nhds_inf (t₁ := .induced (fun mark : Mark names =>
    (mark.strain, mark.divisionLength, mark.anchor, mark.linkedAt)) inferInstance)
    (t₂ := .induced Mark.kept ⊥)).trans ?_
  have pure_eq : @nhds _ ⊥ mark.kept = pure mark.kept :=
    congrFun (@nhds_discrete _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl)) _
  rw [nhds_induced, @nhds_induced _ _ ⊥, pure_eq]

section Marks

variable {names : Vocabulary} {B : Type*} {l : Filter B} {f : B → Mark names} {mark : Mark names}

/-- **Marks come near a mark** if they have in the end its strain and keep what it does, and their
division lengths, their anchors, and the points that hold their poles come near its own. -/
theorem _root_.MicroSimulator.Mark.tendsto (strain : ∀ᶠ b in l, (f b).strain = mark.strain)
    (kept : ∀ᶠ b in l, (f b).kept = mark.kept)
    (length : Tendsto (fun b => (f b).divisionLength) l (𝓝 mark.divisionLength))
    (anchor : Tendsto (fun b => (f b).anchor) l (𝓝 mark.anchor))
    (linkedAt : Tendsto (fun b => (f b).linkedAt) l (𝓝 mark.linkedAt)) :
    Tendsto f l (𝓝 mark) := by
  rw [Mark.nhds_eq]
  exact tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ((tendsto_nhds_of_eventually_eq strain).prodMk_nhds
    (length.prodMk_nhds (anchor.prodMk_nhds linkedAt))),
      tendsto_comap_iff.mpr (tendsto_pure.mpr kept)⟩

variable (tendsto : Tendsto f l (𝓝 mark))
include tendsto

/-- The strains are in the end the same. -/
theorem _root_.Filter.Tendsto.mark_strain : ∀ᶠ b in l, (f b).strain = mark.strain := by
  rw [Mark.nhds_eq] at tendsto
  exact (tendsto_comap_iff.mp (tendsto_inf.mp tendsto).1).fst_nhds.eventually
    (show ∀ᶠ n in 𝓝 mark.strain, n = mark.strain by simp)

/-- What the marks keep is in the end the same. -/
theorem _root_.Filter.Tendsto.mark_kept : ∀ᶠ b in l, (f b).kept = mark.kept := by
  rw [Mark.nhds_eq] at tendsto
  exact tendsto_pure.mp (tendsto_comap_iff.mp (tendsto_inf.mp tendsto).2)

/-- The division lengths come near. -/
theorem _root_.Filter.Tendsto.mark_divisionLength :
    Tendsto (fun b => (f b).divisionLength) l (𝓝 mark.divisionLength) := by
  rw [Mark.nhds_eq] at tendsto
  exact (tendsto_comap_iff.mp (tendsto_inf.mp tendsto).1).snd_nhds.fst_nhds

/-- The anchors come near. -/
theorem _root_.Filter.Tendsto.mark_anchor :
    Tendsto (fun b => (f b).anchor) l (𝓝 mark.anchor) := by
  rw [Mark.nhds_eq] at tendsto
  exact (tendsto_comap_iff.mp (tendsto_inf.mp tendsto).1).snd_nhds.snd_nhds.fst_nhds

/-- The points that hold the poles come near. -/
theorem _root_.Filter.Tendsto.mark_linkedAt :
    Tendsto (fun b => (f b).linkedAt) l (𝓝 mark.linkedAt) := by
  rw [Mark.nhds_eq] at tendsto
  exact (tendsto_comap_iff.mp (tendsto_inf.mp tendsto).1).snd_nhds.snd_nhds.snd_nhds

end Marks

/-- **Where the links hold a cell after a random event** varies continuously with the mark before
and the place of the cell. -/
theorem _root_.Filter.Tendsto.linkedAfter {B : Type*} {l : Filter B} {f : B → Mark model.names}
    {mark : Mark model.names} {g : B → RodPlace ℝ³} {x : RodPlace ℝ³} (marks : Tendsto f l (𝓝 mark))
    (places : Tendsto g l (𝓝 x)) (sort : model.names.Chance) :
    Tendsto (fun b => model.linkedAfter (f b) (g b) sort) l
      (𝓝 (model.linkedAfter mark x sort)) := by
  have holds := marks.mark_linkedAt
  cases sort with
  | tumble | react | meet | shed | unbind => exact holds
  | bind up =>
    refine holds.update up ?_
    have links : ∀ᶠ b in l, (f b).links up = mark.links up :=
      marks.mark_kept.mono fun _ kept => congrFun (congrArg (·.2.2.2) kept) up
    have pole : Tendsto (fun b => poleAt (g b) up) l (𝓝 (poleAt x up)) := by
      have continuous : Continuous fun x : RodPlace ℝ³ => poleAt x up := by
        unfold poleAt rodPoint
        fun_prop
      exact (continuous.tendsto x).comp places
    have coordinate {v : B → ℝ³} {w : ℝ³} (near : Tendsto v l (𝓝 w)) (j : Fin 3) :
        Tendsto (fun b => v b j) l (𝓝 (w j)) := ((PiLp.continuous_apply 2 _ j).tendsto w).comp near
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun j => ?_)
    unfold meanAnchor
    refine Tendsto.congr' (f₁ := fun b => ((mark.links up : ℝ) * (f b).linkedAt up j +
      1 * poleAt (g b) up j) / ((mark.links up : ℝ) + 1)) (links.mono fun b same => by
        simp only [same]) ?_
    exact ((tendsto_const_nhds.mul (coordinate (tendsto_pi_nhds.mp holds up) j)).add
        (tendsto_const_nhds.mul (coordinate pole j))).div_const _

/-- **The mark that a random event leaves** varies continuously with the mark before and with the
place of the cell. -/
theorem continuous_markAfter (sort : model.names.Chance) :
    Continuous fun p : Mark model.names × RodPlace ℝ³ => model.markAfter p.1 p.2 sort := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨near, places⟩ := And.intro (continuous_fst.tendsto p) (continuous_snd.tendsto p)
  refine Mark.tendsto (near.mark_strain.mono fun _ same => congrArg (model.strainAfter · sort) same)
    (near.mark_strain.and near.mark_kept |>.mono fun near ⟨strain, kept⟩ => ?_)
    near.mark_divisionLength near.mark_anchor (near.linkedAfter places sort)
  have tips : near.1.tips = p.1.tips := congrArg (·.2.2.1) kept
  refine Prod.ext (propertyAfter_congr strain (congrArg Prod.fst kept) sort) (Prod.ext
    (show near.1.fixed = p.1.fixed from congrArg (·.2.1) kept) (Prod.ext ?_
      (congrArg (model.linksAfter · sort) (congrArg (·.2.2.2) kept))))
  change model.tipsAfter near.1 sort = model.tipsAfter p.1 sort
  cases sort <;> simp only [tipsAfter, strain, tips]

/-- **The mark of a cell after its change of strain and after its joint and its links let go**
varies continuously with the mark before, where the same conditions are due. -/
theorem continuous_changedMark (due : model.Condition → Prop) :
    Continuous fun mark : Mark model.names => model.changedMark mark due := by
  refine continuous_iff_continuousAt.mpr fun mark => ?_
  have near := Filter.tendsto_id (x := 𝓝 mark)
  refine Mark.tendsto (near.mark_strain.mono fun _ same =>
    congrArg (fun s => model.nextOf s fun k => due (.change k)) same)
    (near.mark_strain.and near.mark_kept |>.mono fun near ⟨(strain : near.strain = _), kept⟩ => ?_)
    near.mark_divisionLength near.mark_anchor near.mark_linkedAt
  have tips : near.tips = mark.tips := congrArg (·.2.2.1) kept
  have links : near.links = mark.links := congrArg (·.2.2.2) kept
  refine Prod.ext (show near.property = mark.property from congrArg Prod.fst kept) (Prod.ext
    (show near.fixed = mark.fixed from congrArg (·.2.1) kept) ?_)
  simp only [Mark.kept, changedMark, strain, tips, links]

/-! ### Colonies alike near a state -/

namespace Alike

/-- **Colonies alike near a state**: those whose states are near it. -/
noncomputable def nearState (limits : model.Limits) (reach : ℝ) (start : model.State) :
    Filter (Alike limits reach start) :=
  comap state (𝓝 start)

section Near

variable {F : Filter (Alike limits reach start)} (near : F ≤ nearState limits reach start)
include near

/-- What they are comes near what the state is. -/
theorem tendsto_parts : Tendsto (fun alike : Alike limits reach start =>
    (alike.cell, alike.t, alike.c)) F (𝓝 (start.cell, start.t, start.c)) :=
  State.tendsto_ofCells.mp ((tendsto_comap (f := state)).mono_left near)

/-- Each cell comes near that of the state. -/
theorem tendsto_cell (i : start.alive) :
    Tendsto (fun alike : Alike limits reach start => alike.cell i) F (𝓝 (start.cell i)) :=
  tendsto_pi_nhds.mp (tendsto_parts near).fst_nhds i

/-- Each signal comes near that of the state. -/
theorem tendsto_c (k : Fin model.names.signals) :
    Tendsto (fun alike : Alike limits reach start => alike.c k) F (𝓝 (start.c k)) :=
  tendsto_pi_nhds.mp (tendsto_parts near).snd_nhds.snd_nhds k

/-- They come near the state as a colony alike. -/
theorem tendsto_self (inRange : InRange limits reach start) :
    Tendsto id F (𝓝 (self inRange)) := by
  rw [nhds_induced, tendsto_comap_iff]
  refine tendsto_pi_nhds.mpr fun i => ?_
  exact (tendsto_cell near i).cell_r.prodMk_nhds
    ((tendsto_cell near i).cell_mark.mark_divisionLength.prodMk_nhds
      ((tendsto_cell near i).cell_mark.mark_anchor.prodMk_nhds
        (tendsto_cell near i).cell_mark.mark_linkedAt))

/-- The numbers of the cells come near those of the state. -/
theorem tendsto_numbersOf : Tendsto (fun alike : Alike limits reach start =>
    (numbersOf alike.cell : Number start → ℝ)) F (𝓝 (numbersOf start.cell)) := by
  refine tendsto_pi_nhds.mpr ?_
  rintro ⟨i, number⟩
  have cell := tendsto_cell near i
  cases number with
  | place j => exact ((PiLp.continuous_apply 2 _ j).tendsto _).comp cell.cell_x
  | axis j => exact ((PiLp.continuous_apply 2 _ j).tendsto _).comp cell.cell_p
  | length => exact cell.cell_pressed_l
  | compression => exact cell.cell_C
  | species q =>
    exact (cell.cell_q q).mul ((tendsto_const_nhds.mul (cell.cell_r.pow 2)).mul
      (cell.cell_l.add (tendsto_const_nhds.mul cell.cell_r)))
  | waited sort => exact cell.cell_waited sort

end Near

/-- **States in range near a state are those of colonies alike**, with a little more reach. -/
theorem nhdsWithin_le (inRange : InRange limits reach start) :
    𝓝[statesInRange limits] start ≤
      map state (nearState limits (reach + 1) start) := by
  unfold nearState
  rw [Filter.map_comap, nhdsWithin]
  refine le_inf inf_le_left (le_principal_iff.mpr ?_)
  change ∀ᶠ near in 𝓝[statesInRange limits] start, near ∈ range state
  rw [eventually_nhdsWithin_iff, State.nhds_eq, eventually_map]
  set F := 𝓝 (start.cell, start.t, start.c)
  have cells (i : start.alive) :
      Tendsto (fun p : (start.alive → model.names.Cell) × ℝ × _ => p.1 i) F (𝓝 (start.cell i)) :=
    ((continuous_apply i).comp continuous_fst).tendsto _
  have strain (i : start.alive) : ∀ᶠ p in F, (p.1 i).mark.strain = (start.cell i).mark.strain :=
    (cells i).cell_mark.mark_strain
  have kept (i : start.alive) : ∀ᶠ p in F, (p.1 i).mark.kept = (start.cell i).mark.kept :=
    (cells i).cell_mark.mark_kept
  have place (i : start.alive) : ∀ᶠ p in F,
      ‖(p.1 i).rest.x‖ + (p.1 i).rest.L + limits.longest < reach + 1 := by
    have L : Tendsto (fun p : (start.alive → model.names.Cell) × ℝ × _ => (p.1 i).rest.L) F
        (𝓝 (start.cell i).rest.L) :=
      (cells i).cell_l.add (tendsto_const_nhds.mul (cells i).cell_r)
    exact (((cells i).cell_x.norm.add L).add_const _).eventually_lt_const
      ((inRange.place_le i).trans_lt (lt_add_one reach))
  have length (i : start.alive) : ∀ᶠ p in F,
      (model.rangeOf (start.cell i).mark.strain).holdsLength →
        |(p.1 i).mark.divisionLength| < reach + 1 := by
    by_cases bounded : (model.rangeOf (start.cell i).mark.strain).holdsLength
    · exact ((cells i).cell_mark.mark_divisionLength.abs.eventually_lt_const
        ((inRange.divisionLength_le i bounded).trans_lt (lt_add_one reach))).mono fun _ le _ => le
    · exact .of_forall fun _ holds => absurd holds bounded
  have anchor (i : start.alive) : ∀ᶠ p in F, ‖(p.1 i).mark.anchor‖ < reach + 1 :=
    (cells i).cell_mark.mark_anchor.norm.eventually_lt_const
      ((inRange.anchor_le i).trans_lt (lt_add_one reach))
  have biomass : ∀ᶠ p in F,
      ∑ i, (p.1 i).rest.B < Real.pi * limits.thinnest ^ 2 * (reach + 1) := by
    have thin := limits.thinnest_pos
    have sums : Tendsto (fun p : (start.alive → model.names.Cell) × ℝ × _ => ∑ i, (p.1 i).rest.B) F
        (𝓝 (∑ i, (start.cell i).rest.B)) := tendsto_finsetSum _ fun i _ =>
      (tendsto_const_nhds.mul ((cells i).cell_r.pow 2)).mul
        ((cells i).cell_l.add (tendsto_const_nhds.mul (cells i).cell_r))
    exact sums.eventually_lt_const (inRange.biomass_le.trans_lt (by gcongr; linarith))
  filter_upwards [eventually_all.mpr strain, eventually_all.mpr kept, eventually_all.mpr place,
    eventually_all.mpr length, eventually_all.mpr anchor, biomass]
    with p strain kept place length anchor biomass ⟨_, within⟩
  refine ⟨⟨p.2.1, p.1, p.2.2, strain, kept, ?_⟩, rfl⟩
  exact { within with
    place_le := fun i => (place i).le
    divisionLength_le := fun i bounded => (length i (by rwa [← strain i])).le
    anchor_le := fun i => (anchor i).le
    links_le := fun i => (within.links_le i)
    biomass_le := biomass.le }

end Alike

/-! ### A solution is continuous in time -/

variable (sound : model.isSound) (covered : model.isCovered)
  (inRange : InRange limits reach start)
include sound covered inRange

omit sound covered in
/-- **The signals of a solution, and the numbers of its cells, are continuous in time.** -/
theorem continuousOn_solution {T : ℝ} (T_nonneg : 0 ≤ T) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) :
    (∀ k, ContinuousOn (fun t => (motion.c t k).fst) (Icc 0 T)) ∧
      ContinuousOn (fun t => (numbersOf (motion.cell t) : Number start → ℝ)) (Icc 0 T) := by
  constructor
  · exact solves.c_continuous
  · refine continuousOn_pi.mpr fun j => ?_
    exact (numbers_isSolution (ρ := fun t i k => model.exchangeKernel.read (motion.cell t i).rest
      (motion.c t k).fst) solves inRange.unpressed T_nonneg (fun _ _ _ _ => rfl) (fun t t_mem i k =>
        read_nonneg (solves.c_nonneg k t t_mem) (motion.cell t i).rest) j).continuousOn T_nonneg

/-! ### To advance is continuous in the state and the time -/

omit sound covered inRange in
/-- What is near something that comes near a point comes near it too. -/
private theorem tendsto_of_near {B E : Type*} [SeminormedAddCommGroup E] {l : Filter B}
    {f g : B → E} {a : E} (near : ∀ ε > 0, ∀ᶠ b in l, ‖f b - g b‖ < ε)
    (tendsto : Tendsto g l (𝓝 a)) : Tendsto f l (𝓝 a) := by
  have apart : Tendsto (fun b => f b - g b) l (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε ε_pos => (near ε ε_pos).mono fun b less => by
      rwa [dist_zero_right]
  simpa using apart.add tendsto

/-- The signals and the numbers of near states after near times are near. -/
private theorem tendsto_advance_parts {t : ℝ} (t_nonneg : 0 ≤ t) :
    (∀ k, Tendsto (fun p : Alike limits (reach + 1) start × ℝ => (advance p.1.state p.2).c k)
      (Alike.nearState limits (reach + 1) start ×ˢ 𝓝[Ici 0] t) (𝓝 ((advance start t).c k))) ∧
    Tendsto (fun p : Alike limits (reach + 1) start × ℝ =>
      (numbersOf (advance p.1.state p.2).cell : Number start → ℝ))
      (Alike.nearState limits (reach + 1) start ×ˢ 𝓝[Ici 0] t)
        (𝓝 (numbersOf (advance start t).cell)) := by
  have T_nonneg : 0 ≤ t + 1 := by linarith
  have wider : InRange limits (reach + 1) start := inRange.mono (by linarith)
  have solves := isSolution_solutionOf sound covered inRange T_nonneg
  have t_mem : t ∈ Icc 0 (t + 1) := ⟨t_nonneg, by linarith⟩
  obtain ⟨cells, signals⟩ := advance_parts sound covered inRange solves t_mem
  have inside : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (by linarith))
  obtain ⟨c_continuous, z_continuous⟩ := continuousOn_solution inRange T_nonneg solves
  have near {ε : ℝ} (ε_pos : 0 < ε) :
      ∀ᶠ p : Alike limits (reach + 1) start × ℝ in
        Alike.nearState limits (reach + 1) start ×ˢ 𝓝[Ici 0] t,
          (∀ k, ‖(advance p.1.state p.2).c k - ((solutionOf start (t + 1)).c p.2 k).fst‖ < ε) ∧
          ‖(numbersOf (advance p.1.state p.2).cell : Number start → ℝ) -
            numbersOf ((solutionOf start (t + 1)).cell p.2)‖ < ε := by
    obtain ⟨δ, δ_pos, close⟩ := Alike.solutionsNear wider sound covered T_nonneg solves ε_pos
    have c_near : ∀ᶠ alike in Alike.nearState limits (reach + 1) start,
        ∀ k, ‖alike.c k - start.c k‖ ≤ δ := eventually_all.mpr fun k =>
      (Metric.tendsto_nhds.mp (Alike.tendsto_c le_rfl k) δ δ_pos).mono fun _ less =>
        (dist_eq_norm _ _).symm.trans_le less.le
    have t_near : ∀ᶠ alike in Alike.nearState limits (reach + 1) start,
        |alike.t - start.t| ≤ δ :=
      (Metric.tendsto_nhds.mp (Alike.tendsto_parts le_rfl).snd_nhds.fst_nhds δ δ_pos).mono
        fun _ less => (Real.dist_eq _ _).symm.trans_le less.le
    have z_near : ∀ᶠ alike in Alike.nearState limits (reach + 1) start,
        ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ δ :=
      (Metric.tendsto_nhds.mp (Alike.tendsto_numbersOf le_rfl) δ δ_pos).mono fun _ less =>
        (dist_eq_norm _ _).symm.trans_le less.le
    have all := ((Alike.tendsto_self le_rfl wider).eventually close).and
      (t_near.and (c_near.and z_near))
    filter_upwards [all.prod_mk inside] with p ⟨⟨close, t_near, c_near, z_near⟩, now⟩
    exact close t_near c_near z_near p.2 now _
      (isSolution_solutionOf sound covered p.1.inRange now.1) p.2 ⟨now.1, le_rfl⟩
  constructor
  · intro k
    refine tendsto_of_near (fun ε ε_pos => (near ε_pos).mono fun _ close => close.1 k) ?_
    rw [signals k]
    exact ((c_continuous k t t_mem).mono_of_mem_nhdsWithin inside).tendsto.comp tendsto_snd
  · refine tendsto_of_near (fun ε ε_pos => (near ε_pos).mono fun _ close => close.2) ?_
    rw [cells]
    exact ((z_continuous t t_mem).mono_of_mem_nhdsWithin inside).tendsto.comp tendsto_snd

omit sound covered inRange in
/-- **A cell comes near one** if its numbers, its radius, and its mark do and it has in the end had
as many random events. -/
theorem tendsto_cell_of_numbers {B : Type*} {l : Filter B} {f : B → start.alive → model.names.Cell}
    {cell : start.alive → model.names.Cell} (i : start.alive)
    (number : ∀ number, Tendsto (fun b => numbersOf (f b) (i, number)) l
      (𝓝 (numbersOf cell (i, number))))
    (pressed : ∀ᶠ b in l, (f b i).IsPressed) (pressed' : (cell i).IsPressed)
    (radius : Tendsto (fun b => (f b i).rest.r) l (𝓝 (cell i).rest.r))
    (mark : Tendsto (fun b => (f b i).mark) l (𝓝 (cell i).mark))
    (chances : ∀ sort, ∀ᶠ b in l, (f b i).chances sort = (cell i).chances sort) :
    Tendsto (fun b => f b i) l (𝓝 (cell i)) := by
  have vector {f : B → ℝ³} {v : ℝ³}
      (coordinates : ∀ j, Tendsto (fun b => f b j) l (𝓝 (v j))) : Tendsto f l (𝓝 v) :=
    ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).tendsto _).comp (tendsto_pi_nhds.mpr coordinates)
  have rest_l {cell : model.names.Cell} (pressed : cell.IsPressed) :
      cell.pressed.l + cell.C = cell.rest.l := by
    rw [pressed.l_eq, sub_add_cancel]
  have len : Tendsto (fun b => (f b i).rest.l) l (𝓝 (cell i).rest.l) := by
    rw [← rest_l pressed']
    exact ((number .length).add (number .compression)).congr' (pressed.mono fun b => rest_l)
  refine Cell.tendsto (vector fun j => number (.place j)) (vector fun j => number (.axis j)) len
    radius (number .compression) (fun q => ?_) mark chances fun sort => number (.waited sort)
  have amount := number (.species q)
  have B : Tendsto (fun b => (f b i).rest.B) l (𝓝 (cell i).rest.B) :=
    (tendsto_const_nhds.mul (radius.pow 2)).mul (len.add (tendsto_const_nhds.mul radius))
  have quotient := amount.div B (cell i).rest.B_pos.ne'
  have level (cell : model.names.Cell) : cell.q q * cell.rest.B / cell.rest.B = cell.q q :=
    mul_div_cancel_right₀ _ cell.rest.B_pos.ne'
  have limit := level (cell i)
  exact (limit ▸ quotient).congr fun b => level (f b i)

/-- **To advance is continuous in the state and the time together**, among states in range. -/
theorem tendsto_advance {t : ℝ} (t_nonneg : 0 ≤ t) :
    Tendsto (fun p : model.State × ℝ => advance p.1 p.2)
      (𝓝[statesInRange limits] start ×ˢ 𝓝[Ici 0] t) (𝓝 (advance start t)) := by
  obtain ⟨c_tendsto, z_tendsto⟩ := tendsto_advance_parts sound covered inRange t_nonneg
  have le : 𝓝[statesInRange limits] start ×ˢ 𝓝[Ici 0] t ≤
      map (Prod.map Alike.state id) (Alike.nearState limits (reach + 1) start ×ˢ 𝓝[Ici 0] t) := by
    rw [← Filter.prod_map_map_eq', map_id]
    exact Filter.prod_mono (Alike.nhdsWithin_le inRange) le_rfl
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) le
  set H := Alike.nearState limits (reach + 1) start ×ˢ 𝓝[Ici 0] t
  have near : map Prod.fst H ≤ Alike.nearState limits (reach + 1) start := tendsto_fst
  have nonneg : ∀ᶠ p in H, 0 ≤ p.2 := tendsto_snd.eventually self_mem_nhdsWithin
  refine (State.tendsto_ofCells (state := advance start t)
    (f := fun p : Alike limits (reach + 1) start × ℝ =>
    ((advance p.1.state p.2).cell, p.1.t + p.2, (advance p.1.state p.2).c))).mpr ?_
  refine (tendsto_pi_nhds.mpr fun i => ?_).prodMk_nhds
    (.prodMk_nhds ?_ (tendsto_pi_nhds.mpr c_tendsto))
  · have cell := tendsto_map'_iff.mp (Alike.tendsto_cell near i)
    obtain ⟨r_eq, mark_eq, chances_eq⟩ :=
      advance_cell sound covered inRange t_nonneg i
    have parts := nonneg.mono fun p p_nonneg =>
      advance_cell sound covered p.1.inRange p_nonneg i
    have pressed {state : model.State} (within : ∃ far, InRange limits far state)
        (i : state.alive) : (state.cell i).IsPressed := within.choose_spec.orderly.pressed i
    refine tendsto_cell_of_numbers (f := fun p : Alike limits (reach + 1) start × ℝ =>
      (advance p.1.state p.2).cell) (cell := (advance start t).cell) i
        (fun number => tendsto_pi_nhds.mp z_tendsto (i, number))
          (nonneg.mono fun p p_nonneg => pressed (p.1.inRange.advance sound covered p_nonneg) i)
            (pressed (inRange.advance sound covered t_nonneg) i) ?_ ?_ fun sort => ?_
    · rw [r_eq]
      exact cell.cell_r.congr' (parts.mono fun _ part => part.1.symm)
    · rw [mark_eq]
      exact cell.cell_mark.congr' (parts.mono fun _ part => part.2.1.symm)
    · filter_upwards [cell.cell_chances sort, parts] with p same part
      rw [part.2.2, chances_eq]
      exact same
  · have time := tendsto_map'_iff.mp (Alike.tendsto_parts near).snd_nhds.fst_nhds
    exact time.add (tendsto_snd.mono_right nhdsWithin_le_nhds)

/-! ### Margins are continuous in the state -/

omit sound covered in
/-- **The margins of a state** are those of what its cells read and of their numbers. -/
theorem marginOf_eq_marginAt (i : start.alive) (kind : model.Condition) :
    marginOf start i kind = marginAt (fun i k => model.exchangeKernel.read (start.cell i).rest
      (start.c k), numbersOf start.cell) i kind := by
  have cell (i : start.alive) := cellOf_numbersOf (cell := start.cell)
    (inRange.orderly.pressed i) (fun none => inRange.unpressed none i) rfl rfl rfl
      (inRange.species_nonneg i)
  have senses : Senses (rest start) 0 (fun i k => model.exchangeKernel.read (start.cell i).rest
      (start.c k), numbersOf start.cell) :=
    ⟨funext fun i => (cell i).symm, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun i => (start.cell i).rest.unit_p, fun i k => congrArg (fun cell : model.names.Cell =>
        model.exchangeKernel.read cell.rest (start.c k)) (cell i),
      fun i k => read_nonneg (inRange.c_nonneg k) _⟩
  exact (marginOf_eq i kind).trans (margin_eq senses i kind)

omit sound covered in
/-- What the cells read of the signals comes near what those of the state read. -/
private theorem tendsto_reads (bounded : Bornology.IsBounded model.device.Ω) :
    Tendsto (fun alike : Alike limits (reach + 1) start => fun (i : start.alive) k =>
      model.exchangeKernel.read (alike.cell i).rest (alike.c k))
      (Alike.nearState limits (reach + 1) start)
        (𝓝 fun i k => model.exchangeKernel.read (start.cell i).rest (start.c k)) := by
  have wider : InRange limits (reach + 1) start := inRange.mono (by linarith)
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  choose weights tents using fun alike : Alike limits (reach + 1) start =>
    exists_weights bounded alike.state
  let near (alike : Alike limits (reach + 1) start) (i : start.alive) :
      Weight model.device.volume := (weights alike).near (numbersOf alike.cell) i
  have near_eq (alike : Alike limits (reach + 1) start) (i : start.alive) :
      (near alike i).w = model.exchangeKernel.w (alike.cell i).rest := by
    refine ((tents alike).near_eq _ i).trans (congrArg (fun cell : model.names.Cell =>
      model.exchangeKernel.w cell.rest) ?_)
    exact cellOf_numbersOf (start := alike.state) (cell := alike.cell)
      (alike.inRange.orderly.pressed i) (fun none => alike.inRange.unpressed none i) rfl rfl rfl
        (alike.inRange.species_nonneg i)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  -- what is read is the amount of the weighed signal
  have reads (alike : Alike limits (reach + 1) start) :
      model.exchangeKernel.read (alike.cell i).rest (alike.c k) =
        ‖(near alike i).weigh 1 (toAmount _ (alike.c k))‖ := by
    refine Eq.symm (((near alike i).norm_weigh (toAmount_nonneg.mpr
      (alike.inRange.c_nonneg k))).trans
        ((integral_congr_ae ?_).trans (model.exchangeKernel.read_eq _ _).symm))
    filter_upwards [coeFn_toAmount (alike.c k)] with x same
    rw [same, near_eq alike i]
    rfl
  have signal : Tendsto (fun alike : Alike limits (reach + 1) start => toAmount _ (alike.c k))
      (Alike.nearState limits (reach + 1) start)
        (𝓝 (toAmount model.device.volume (start.c k))) :=
    ((toAmount _).continuous.tendsto _).comp (Alike.tendsto_c le_rfl k)
  have weighed : Tendsto (fun alike : Alike limits (reach + 1) start =>
      (near alike i).weigh 1 (toAmount _ (alike.c k)))
      (Alike.nearState limits (reach + 1) start)
        (𝓝 ((near (Alike.self wider) i).weigh 1 (toAmount _ (start.c k)))) := by
    refine tendsto_of_near (fun ε ε_pos => ?_)
      ((((near (Alike.self wider) i).weigh 1).continuous.tendsto _).comp signal)
    set m := ‖toAmount model.device.volume (start.c k)‖ + 1 with m_eq
    have m_pos : 0 < m := by positivity
    have cell := Alike.tendsto_cell (limits := limits) (reach := reach + 1) le_rfl i
    obtain ⟨η, η_pos, close⟩ := exists_tentOf_near bounded (fun rod => 5 / 2 * rod.r)
      (fun rod => mul_pos (by norm_num) rod.r_pos) (r := 5 / 2 * (start.cell i).rest.r)
      (mul_pos (by norm_num) (start.cell i).rest.r_pos) (δ := ε / (2 * m)) (by positivity)
    have weights : ∀ᶠ alike in Alike.nearState limits (reach + 1) start,
        ∀ x, |(near alike i).w x - (near (Alike.self wider) i).w x| ≤ ε / (2 * m) := by
      filter_upwards [Metric.tendsto_nhds.mp (tendsto_const_nhds (x := (5 / 2 : ℝ)) |>.mul
        cell.cell_r) η η_pos, Metric.tendsto_nhds.mp cell.cell_x η η_pos] with alike radius place x
      rw [near_eq, near_eq]
      refine close _ _ radius ?_ place x
      exact (congrArg abs (sub_self _)).trans_lt (abs_zero.trans_lt η_pos)
    filter_upwards [weights, signal.norm.eventually_lt_const (lt_add_one _)]
      with alike weights less
    refine (Weight.norm_weigh_sub_le weights 1 _).trans_lt ?_
    calc ε / (2 * m) * ‖toAmount model.device.volume (alike.c k)‖
        ≤ ε / (2 * m) * m := mul_le_mul_of_nonneg_left less.le (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self ε_pos
  have limit : model.exchangeKernel.read (start.cell i).rest (start.c k) =
      ‖(near (Alike.self wider) i).weigh 1 (toAmount _ (start.c k))‖ := reads (Alike.self wider)
  simp only [reads]
  rw [limit]
  exact weighed.norm

omit covered in
/-- **The margin of every condition is continuous in the state**, among states in range. -/
theorem tendsto_marginOf (name : Name) (kind : model.Condition) :
    Tendsto (fun state => marginOf state name kind) (𝓝[statesInRange limits] start)
      (𝓝 (marginOf start name kind)) := by
  have wider : InRange limits (reach + 1) start := inRange.mono (by linarith)
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) (Alike.nhdsWithin_le inRange)
  by_cases alive : name ∈ start.alive
  · let i : start.alive := ⟨name, alive⟩
    have margins (alike : Alike limits (reach + 1) start) :=
      marginOf_eq_marginAt (start := alike.state) alike.inRange i kind
    have limit := margins (Alike.self wider)
    have reads : Tendsto (fun alike : Alike limits (reach + 1) start => fun (i : start.alive) k =>
        model.exchangeKernel.read (alike.cell i).rest (alike.c k))
        (Alike.nearState limits (reach + 1) start)
          (𝓝 fun i k => model.exchangeKernel.read (start.cell i).rest (start.c k)) := by
      rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
      · exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr isEmptyElim
      · exact tendsto_reads inRange (isBounded_device sound k₀)
    have continuous := (continuous_marginAt_alike sound i kind).tendsto
      (Alike.self wider, (fun i k => model.exchangeKernel.read (start.cell i).rest (start.c k),
        numbersOf start.cell))
    have joined := continuous.comp ((Alike.tendsto_self le_rfl wider).prodMk_nhds
      (reads.prodMk_nhds (Alike.tendsto_numbersOf le_rfl)))
    change marginOf start name kind = _ at limit
    rw [limit]
    exact joined.congr fun alike => (margins alike).symm
  · have gone (alike : Alike limits (reach + 1) start) : marginOf alike.state name kind = -1 :=
      dite_eq_right alive
    have limit : marginOf start name kind = -1 := dite_eq_right alive
    rw [limit]
    exact tendsto_const_nhds.congr fun alike => (gone alike).symm

omit covered in
/-- **How far a cell is past any cause is continuous in the draws and the state together.** The wait
that is drawn for its next random event of a sort is one of the draws, and near states have been
through as many. -/
theorem tendsto_excessOf (draws : Draws model.names.Chance) (name : Name)
    (cause : model.Condition ⊕ model.names.Chance) :
    Tendsto (fun p : Draws model.names.Chance × model.State => excessOf p.1 p.2 name cause)
      (𝓝 draws ×ˢ 𝓝[statesInRange limits] start) (𝓝 (excessOf draws start name cause)) := by
  cases cause with
  | inl kind => exact (tendsto_marginOf sound inRange name kind).comp tendsto_snd
  | inr sort =>
    refine Tendsto.mono_left ?_ (Filter.prod_mono le_rfl (Alike.nhdsWithin_le inRange))
    rw [← map_id (f := 𝓝 draws), Filter.prod_map_map_eq]
    refine tendsto_map'_iff.mpr ?_
    by_cases alive : name ∈ start.alive
    · let i : start.alive := ⟨name, alive⟩
      set F := 𝓝 draws ×ˢ Alike.nearState limits (reach + 1) start
      have cell : Tendsto (fun p : Draws model.names.Chance × Alike limits (reach + 1) start =>
          p.2.cell i) F (𝓝 (start.cell i)) := (Alike.tendsto_cell le_rfl i).comp tendsto_snd
      have drawn : Tendsto (fun p : Draws model.names.Chance × Alike limits (reach + 1) start =>
          (p.1 (name, some (sort, (start.cell i).chances sort))).1) F
            (𝓝 (draws.wait name (start.cell i) sort)) :=
        (tendsto_pi_nhds.mp tendsto_fst (name, some (sort, (start.cell i).chances sort))).fst_nhds
      have limit : excessOf draws start name (.inr sort) =
          (start.cell i).waited sort - draws.wait name (start.cell i) sort := dite_eq_left alive
      rw [limit]
      refine ((cell.cell_waited sort).sub drawn).congr' ?_
      filter_upwards [cell.cell_chances sort] with p same
      refine Eq.trans ?_ (dite_eq_left alive).symm
      change _ = (p.2.cell i).waited sort - (p.1 (name, some (sort, (p.2.cell i).chances sort))).1
      rw [same]
    · have limit : excessOf draws start name (.inr sort) = -1 := dite_eq_right alive
      rw [limit]
      exact tendsto_const_nhds.congr fun p => (dite_eq_right alive).symm

end MicroSimulator.Model
