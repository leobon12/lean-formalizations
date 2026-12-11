import GMCTilings.Normalizer.Facet

/-!
# Clipped conductances and the rooting identity (4.1)

For a configuration `N` and a measurable clipping set `D`: `cellL N v` is the cell through the mass of balls, `condClip D N v w` is the conductance `a_m(v,w)` of T3 §4.1, by the cylinder of W5's `condF`,
and `piClip`, `sumClip`, `rootSum` are `π_m(v)`, `∑_v π_m(v)`, and the root's ratio at `z`. These are explicit and measurable in all their arguments (on all configurations, through `locPart`).

* `lintegral_rootSum_le`: (4.1) in the direction that Proposition 4.4 needs, with no positivity hypothesis (as T3's proof of (4.1) notes).
* `condClip_eq`: for atomic configurations, `condClip D N v w = H^{d-1}(P̄_v ∩ P̄_w ∩ D)/|v-w|`.

`rootSum` sums over all nuclei whose closed cell contains `z`, so no tie-breaking is needed: (4.1) becomes Tonelli.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Normalizer

open BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson

variable {d : ℕ}

/-! ### Integrals against `locPart` -/

instance instSFiniteLocPart (N : Config (Euc d)) : SFinite (locPart N) := by
  rw [← locKernel_apply]
  infer_instance

/-- Joint measurability of the integral against a configuration. -/
lemma measurable_lintegral_locPart {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)} (hM : Measurable M)
    {F : P → Euc d → ℝ≥0∞} (hF : Measurable fun q : P × Euc d => F q.1 q.2) :
    Measurable fun p => ∫⁻ x, F p x ∂locPart (M p) := by
  have h := Measurable.lintegral_kernel_prod_right' (κ := locKernel.comap M hM) hF
  simpa only [Kernel.comap_apply, locKernel_apply] using h

/-- `locPart` of a measure which is finite on balls is the measure. -/
lemma locPart_of_isLocallyFinite (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] : locPart μ = μ :=
  locPart_eq fun _ => (isCompact_closedBall _ _).measure_lt_top.ne

/-! ### Cells and clipped conductances -/

/-- The closed cell of `v`, through the mass of balls. -/
def cellL (N : Config (Euc d)) (v : Euc d) : Set (Euc d) := {x | locPart N (ball x ‖x - v‖) = 0}

lemma measurableSet_mem_cellL {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)} (hM : Measurable M) {V X : P → Euc d}
    (hV : Measurable V) (hX : Measurable X) : MeasurableSet {p | X p ∈ cellL (M p) (V p)} :=
  measurableSet_cellRel hM hV hX

lemma measurableSet_cellL (N : Config (Euc d)) (v : Euc d) : MeasurableSet (cellL N v) :=
  measurableSet_mem_cellL (P := Euc d) measurable_const measurable_const measurable_id

/-- The cylinder over the facet of `v`, `w` clipped to `D`. -/
noncomputable def cylClip (D : Set (Euc d)) (N : Config (Euc d)) (v w : Euc d) : ℝ≥0∞ :=
  volume {x : Euc d | footPoint v w x ∈ D ∧ footPoint v w x ∈ cellL N v ∧ footPoint v w x ∈ cellL N w ∧ cylT v w x ∈ Icc (0 : ℝ) 1}

/-- `a_m(v,w)`, clipped to `D`. -/
noncomputable def condClip (D : Set (Euc d)) (N : Config (Euc d)) (v w : Euc d) : ℝ≥0∞ :=
  cylClip D N v w / ENNReal.ofReal (‖w - v‖ ^ 2)

theorem measurable_condClip {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)}
    (hM : Measurable M) {V W : P → Euc d} (hV : Measurable V) (hW : Measurable W) :
    Measurable fun p => condClip D (M p) (V p) (W p) := by
  have hM' : Measurable fun q : P × Euc d => M q.1 := hM.comp measurable_fst
  have hV' : Measurable fun q : P × Euc d => V q.1 := hV.comp measurable_fst
  have hW' : Measurable fun q : P × Euc d => W q.1 := hW.comp measurable_fst
  have hF : Measurable fun q : P × Euc d => footPoint (V q.1) (W q.1) q.2 := measurable_footPoint hV' hW' measurable_snd
  have hA : MeasurableSet {q : P × Euc d | footPoint (V q.1) (W q.1) q.2 ∈ D ∧ footPoint (V q.1) (W q.1) q.2 ∈ cellL (M q.1) (V q.1) ∧
      footPoint (V q.1) (W q.1) q.2 ∈ cellL (M q.1) (W q.1) ∧ cylT (V q.1) (W q.1) q.2 ∈ Icc (0 : ℝ) 1} :=
    (hF hD).inter ((measurableSet_mem_cellL hM' hV' hF).inter ((measurableSet_mem_cellL hM' hW' hF).inter
      ((measurable_cylT hV' hW' measurable_snd) measurableSet_Icc)))
  have hvol : Measurable fun p => cylClip D (M p) (V p) (W p) := measurable_measure_prodMk_left hA
  exact hvol.div (ENNReal.measurable_ofReal.comp ((hW.sub hV).norm.pow_const 2))

/-- With no clipping, `condClip` is W5's `condF`. -/
theorem condClip_univ (N : Config (Euc d)) (v w : Euc d) : condClip univ N v w = condF N v w := by
  simp only [condClip, cylClip, condF, cylVolume, mem_univ, true_and]
  rfl

theorem condClip_mono {D D' : Set (Euc d)} (h : D ⊆ D') (N : Config (Euc d)) (v w : Euc d) : condClip D N v w ≤ condClip D' N v w := by
  refine ENNReal.div_le_div_right (measure_mono fun x hx => ?_) _
  exact ⟨h hx.1, hx.2⟩

open Classical in
/-- `π_m(v)`, clipped to `D`. -/
noncomputable def piClip (D : Set (Euc d)) (N : Config (Euc d)) (v : Euc d) : ℝ≥0∞ :=
  ∫⁻ w, (if w = v then 0 else condClip D N v w) ∂locPart N

/-- `∑_v π_m(v)`, clipped to `D`. -/
noncomputable def sumClip (D : Set (Euc d)) (N : Config (Euc d)) : ℝ≥0∞ := ∫⁻ v, piClip D N v ∂locPart N

theorem measurable_piClip {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {M : P → Config (Euc d)}
    (hM : Measurable M) {V : P → Euc d} (hV : Measurable V) : Measurable fun p => piClip D (M p) (V p) := by
  classical
  refine measurable_lintegral_locPart hM ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_snd (hV.comp measurable_fst)) measurable_const ?_
  exact measurable_condClip hD (hM.comp measurable_fst) (hV.comp measurable_fst) measurable_snd

theorem measurable_sumClip {D : Set (Euc d)} (hD : MeasurableSet D) : Measurable (sumClip D : Config (Euc d) → ℝ≥0∞) :=
  measurable_lintegral_locPart (P := Config (Euc d)) measurable_id
    (measurable_piClip hD (measurable_id.comp measurable_fst) measurable_snd)

/-- The root's ratio at `z`: the sum over the nuclei whose closed cell contains `z`. For a unique nearest nucleus this is `π_m(o)/μ(P_o ∩ D)`. -/
noncomputable def rootSum (D : Set (Euc d)) (N μ : Config (Euc d)) (z : Euc d) : ℝ≥0∞ :=
  ∫⁻ v, {v | z ∈ cellL N v}.indicator (fun v => piClip D N v / locPart μ (cellL N v ∩ D)) v ∂locPart N

/-- The ratio's denominator, in parameters. -/
lemma measurable_locPart_cellL {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {M K : P → Config (Euc d)}
    (hM : Measurable M) (hK : Measurable K) {V : P → Euc d} (hV : Measurable V) :
    Measurable fun p => locPart (K p) (cellL (M p) (V p) ∩ D) := by
  have hA : MeasurableSet {q : P × Euc d | q.2 ∈ cellL (M q.1) (V q.1) ∩ D} :=
    (measurableSet_mem_cellL (hM.comp measurable_fst) (hV.comp measurable_fst) measurable_snd).inter (measurable_snd hD)
  have h := measurable_locPart_section hK hA
  have e : ∀ p, Prod.mk p ⁻¹' {q : P × Euc d | q.2 ∈ cellL (M q.1) (V q.1) ∩ D} = cellL (M p) (V p) ∩ D := fun p => rfl
  simp only [e] at h
  exact h

theorem measurable_rootSum {D : Set (Euc d)} (hD : MeasurableSet D) {P : Type*} [MeasurableSpace P] {M K : P → Config (Euc d)}
    (hM : Measurable M) (hK : Measurable K) {Z : P → Euc d} (hZ : Measurable Z) :
    Measurable fun p => rootSum D (M p) (K p) (Z p) := by
  refine measurable_lintegral_locPart hM ?_
  have hset : MeasurableSet {q : P × Euc d | Z q.1 ∈ cellL (M q.1) q.2} :=
    measurableSet_mem_cellL (hM.comp measurable_fst) measurable_snd (hZ.comp measurable_fst)
  have hf : Measurable fun q : P × Euc d => piClip D (M q.1) q.2 / locPart (K q.1) (cellL (M q.1) q.2 ∩ D) :=
    (measurable_piClip hD (hM.comp measurable_fst) measurable_snd).div
      (measurable_locPart_cellL hD (hM.comp measurable_fst) (hK.comp measurable_fst) measurable_snd)
  exact hf.indicator hset

/-! ### (4.1) -/

/-- **(4.1)**, in the direction used in Proposition 4.4. No positivity of `μ` on cells is needed. -/
theorem lintegral_rootSum_le {D : Set (Euc d)} (hD : MeasurableSet D) (N μ : Config (Euc d)) :
    ∫⁻ z in D, rootSum D N μ z ∂locPart μ ≤ sumClip D N := by
  have hm : Measurable fun q : Euc d × Euc d => {v | q.1 ∈ cellL N v}.indicator (fun v => piClip D N v / locPart μ (cellL N v ∩ D)) q.2 := by
    have hset : MeasurableSet {q : Euc d × Euc d | q.1 ∈ cellL N q.2} :=
      measurableSet_mem_cellL measurable_const measurable_snd measurable_fst
    have hf : Measurable fun q : Euc d × Euc d => piClip D N q.2 / locPart μ (cellL N q.2 ∩ D) :=
      (measurable_piClip hD measurable_const measurable_snd).div (measurable_locPart_cellL hD measurable_const measurable_const measurable_snd)
    exact hf.indicator hset
  unfold rootSum sumClip
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_mono fun v => ?_
  have hset : MeasurableSet (cellL N v) := measurableSet_cellL N v
  have hpt : ∀ z, {v | z ∈ cellL N v}.indicator (fun v => piClip D N v / locPart μ (cellL N v ∩ D)) v =
      (cellL N v).indicator (fun _ => piClip D N v / locPart μ (cellL N v ∩ D)) z := by
    intro z
    by_cases h : z ∈ cellL N v
    · rw [indicator_of_mem (show v ∈ {v | z ∈ cellL N v} from h), indicator_of_mem h]
    · rw [indicator_of_notMem (show v ∉ {v | z ∈ cellL N v} from h), indicator_of_notMem h]
  simp_rw [hpt]
  rw [lintegral_indicator hset, setLIntegral_const, Measure.restrict_apply hset]
  set a := piClip D N v
  set b := locPart μ (cellL N v ∩ D)
  by_cases hb : b = 0
  · simp [hb]
  by_cases hb' : b = ⊤
  · simp [hb']
  rw [ENNReal.div_mul_cancel hb hb']

/-! ### Atomic configurations -/

/-- The cells of `N` through balls are the Voronoi cells of its atoms. -/
def CellEq (N : Config (Euc d)) : Prop := ∀ v, voronoiCell (nuclei N) v = cellL N v

/-- On the good set. -/
theorem cellEq_of_mem_goodSet {N : Config (Euc d)} (h : N ∈ goodSet d) : CellEq N := fun v => by
  ext x
  exact mem_voronoiCell_iff_locPart h v x

/-- Finite sums of Dirac masses. -/
theorem IsPointMeasure.cellEq {N : Config (Euc d)} (h : IsPointMeasure N) : CellEq N := by
  classical
  obtain ⟨n, a, rfl⟩ := h
  intro v
  have hfin : ∀ R : ℕ, (∑ i, Measure.dirac (a i) : Measure (Euc d)) (closedBall 0 (R : ℝ)) ≠ ⊤ := fun R => by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_ne_top.2 fun i _ => measure_ne_top _ _
  have hlp := locPart_eq (N := (∑ i, Measure.dirac (a i) : Measure (Euc d))) hfin
  have hnuc : ∀ x, x ∈ nuclei (∑ i, Measure.dirac (a i) : Measure (Euc d)) ↔ ∃ i, x = a i := by
    intro x
    simp only [nuclei, mem_ofPred_eq, Measure.finsetSum_apply, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_forall,
      Measure.dirac_apply' _ (measurableSet_singleton x), indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false, not_not, mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
  ext x
  rw [cellL, mem_ofPred_eq, hlp, Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
  constructor
  · intro hx i _
    rw [Measure.dirac_apply' _ measurableSet_ball, indicator_of_notMem]
    intro hmem
    have h1 := hx (a i) ((hnuc _).2 ⟨i, rfl⟩)
    have h2 : ‖x - a i‖ < ‖x - v‖ := by
      have := mem_ball.1 hmem
      rwa [dist_comm, dist_eq_norm] at this
    linarith
  · intro h0 w hw
    obtain ⟨i, rfl⟩ := (hnuc w).1 hw
    have h1 := h0 i (Finset.mem_univ _)
    rw [Measure.dirac_apply' _ measurableSet_ball, indicator_apply_eq_zero] at h1
    by_contra hlt
    rw [not_le] at hlt
    have hmem : a i ∈ ball x ‖x - v‖ := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact hlt
    simpa using h1 hmem

/-- **The clipped facet measure as a volume**: the cylinder formula of W5's `voronoiCond_eq_condF`, with `D`. -/
theorem condClip_eq {D : Set (Euc d)} (hD : MeasurableSet D) {N : Config (Euc d)} (hN : CellEq N) {v w : Euc d} (hv : v ∈ nuclei N)
    (hw : w ∈ nuclei N) (hvw : v ≠ w) :
    condClip D N v w = μHE[d - 1] (voronoiCell (nuclei N) v ∩ voronoiCell (nuclei N) w ∩ D) / ENNReal.ofReal ‖w - v‖ := by
  set S := nuclei N with hS
  set e := w - v with he
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  set m : Euc d := (1 / 2 : ℝ) • (v + w) with hm
  set F := voronoiCell S v ∩ voronoiCell S w ∩ D with hF
  have hFm : MeasurableSet F := ((isClosed_voronoiCell S v).inter (isClosed_voronoiCell S w)).measurableSet.inter hD
  let Y : Set (Euc d) := (fun y => y + m) ⁻¹' F
  have hYm : MeasurableSet Y := (measurable_id.add_const m) hFm
  have hinnerm : ⟪e, m⟫ = (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
    rw [hm, inner_smul_right, he, inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm v w]
    ring
  have hY : ∀ y ∈ Y, ⟪e, y⟫ = 0 := by
    intro y hy
    have h1 := inner_eq_of_mem_cells hv hw hy.1.1 hy.1.2
    rw [inner_add_right, ← he, hinnerm] at h1
    linarith
  have hcyl : orthogonalCylinder e 0 1 Y = {x : Euc d | footPoint v w x ∈ D ∧ footPoint v w x ∈ cellL N v ∧
      footPoint v w x ∈ cellL N w ∧ cylT v w x ∈ Icc (0 : ℝ) 1} := by
    ext x
    have hfoot : hyperplaneProjection (w - v) x + m = footPoint v w x := by
      rw [hyperplaneProjection_apply]
      rfl
    simp only [orthogonalCylinder, mem_ofPred_eq, Y, mem_preimage, hF, mem_inter_iff, he, hfoot, ← hN v, ← hN w, cylT, ← hS]
    tauto
  have hvol := orthogonalCylinder_volume e he0 0 1 hYm hY
  rw [hcyl, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hvol
  have hiso : Isometry fun y : Euc d => y + m := isometry_add_right m
  have hYF : μHE[d - 1] Y = μHE[d - 1] F := by
    have hr : range (fun y : Euc d => y + m) = univ := (Equiv.addRight m).surjective.range_eq
    have := hiso.euclideanHausdorffMeasure_preimage (d := d - 1) F
    rwa [hr, inter_univ] at this
  have henorm : ‖e‖ₑ = ENNReal.ofReal ‖e‖ := (ofReal_norm e).symm
  have hne0 : ENNReal.ofReal ‖e‖ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact norm_pos_iff.2 he0
  have hsq : ENNReal.ofReal (‖e‖ ^ 2) = ENNReal.ofReal ‖e‖ * ENNReal.ofReal ‖e‖ := by
    rw [pow_two, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [condClip, cylClip, ← he, hvol, hYF, hsq, henorm]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]
  rw [ENNReal.mul_div_mul_left _ _ hne0 ENNReal.ofReal_ne_top]

end GMCTilings.Normalizer
