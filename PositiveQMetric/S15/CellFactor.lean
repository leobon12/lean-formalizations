import PositiveQMetric.S15.Cells
import PositiveQMetric.S15.Resampling
import PositiveQMetric.S15.RationalComparison
import PositiveQMetric.S15.Factorization
import PositiveQMetric.S15.Geodesic
import PositiveQMetric.S15.Inputs
import HigherDimLQGMetric.Determ.GridBox
import HigherDimLQGMetric.Determ.GridGeometry
import Mathlib.Topology.ContinuousMap.Interval

/-!
# Actual cell arrays determine a geodesic distance

SV-15.3–SV-15.4, Proposition 13.10, paper pp. 61–62, text lines 3276–3307.
The coordinates are the buffered infima from SV-15.3. Equality of these
countable coordinates gives equality of actual cell internal metrics by
Proposition 12.11, and equality of lengths off the translated grid then gives
equality of the endpoint distances. The final conditional-copy argument
produces a measurable scalar factor of the actual cell array.
-/

noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- The countable rational observations of all translated cells. -/
abbrev RationalCellArray (d : ℕ) :=
  (Fin d → ℤ) → ((Fin d → ℚ) × (Fin d → ℚ)) → ℝ≥0∞

/-- The actual SV-15.3 buffered cell array; coordinates outside a cell are
infinite, as proved by `cellCoordinate_eq_top_of_notMem`. -/
def cellArray {d : ℕ} (D : ExtMetric (Space d)) (δ : ℝ)
    (θ : Fin d → ℝ) : RationalCellArray d :=
  fun i p => cellCoordinate D δ i θ
    (HigherDimLFPP.ratPt p.1) (HigherDimLFPP.ratPt p.2)

/-- Joint measurability of the complete countable cell array. -/
theorem measurable_cellArray {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (D : Z → ExtMetric (Space d)) (δ : ℝ)
    (hbuffer : BufferedIntrinsicMeasurabilityInput D) :
    Measurable (fun zθ : Z × (Fin d → ℝ) => cellArray (D zθ.1) δ zθ.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro p
  exact measurable_cellCoordinate D δ i _ _ (fun V => hbuffer V p.1 p.2)

private theorem continuous_val_of_bounded {d : ℕ} (D : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric) : Continuous D.toExtMetric.val := by
  apply D.continuous_val_of_bounded_balls
  intro x
  convert hDb x 1 (by norm_num) using 1
  ext y
  change D.toExtMetric (y, x) ≤ 1 ↔ D.toExtMetric (x, y) ≤ 1
  rw [D.toExtMetric.comm y x]

/-- One cell's internal metric is determined by that cell's rational buffered
coordinates. Reconstruction uses the actual §12 theorem (Proposition 12.11),
not bare lower semicontinuity and Euclidean density. -/
theorem internal_eq_of_cellArray_eq_at {d : ℕ} (D E : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric)
    (hDg : BoundedPathGermAccessInput D.toExtMetric)
    (hDr : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hEb : MetricBallsBoundedInput E.toExtMetric)
    (hEg : BoundedPathGermAccessInput E.toExtMetric)
    (hEr : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (δ : ℝ) (θ : Fin d → ℝ) (i : Fin d → ℤ)
    (harray : cellArray D.toExtMetric δ θ i = cellArray E.toExtMetric δ θ i) :
    ∀ x y : HigherDimLQGMetric.determCube δ θ i,
      D.toExtMetric.internal (HigherDimLQGMetric.determCube δ θ i) (x, y) =
        E.toExtMetric.internal (HigherDimLQGMetric.determCube δ θ i) (x, y) := by
  intro x y
  have hq (p q : RationalIn (HigherDimLQGMetric.determCube δ θ i)) :
      D.toExtMetric.internal (HigherDimLQGMetric.determCube δ θ i)
        (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩) =
      E.toExtMetric.internal (HigherDimLQGMetric.determCube δ θ i)
        (⟨HigherDimLFPP.ratPt p, p.2⟩, ⟨HigherDimLFPP.ratPt q, q.2⟩) := by
    have hc := congrFun harray (p.1, q.1)
    change cellCoordinate D.toExtMetric δ i θ _ _ =
      cellCoordinate E.toExtMetric δ i θ _ _ at hc
    rw [cellCoordinate_eq_internal D.toExtMetric (continuous_val_of_bounded D hDb),
      cellCoordinate_eq_internal E.toExtMetric (continuous_val_of_bounded E hEb)] at hc
    exact hc
  have ho := HigherDimLQGMetric.determ_isOpen_cube δ θ i
  apply le_antisymm
  · simpa only [ENNReal.coe_one, one_mul] using
      intrinsic_comparison_of_rational E D hEb hEg hEr hDb hDg hDr ho 1 one_ne_zero
        (fun p q => by simpa only [ENNReal.coe_one, one_mul] using (hq p q).le) (x, y)
  · simpa only [ENNReal.coe_one, one_mul] using
      intrinsic_comparison_of_rational D E hDb hDg hDr hEb hEg hEr ho 1 one_ne_zero
        (fun p q => by simpa only [ENNReal.coe_one, one_mul] using (hq p q).symm.le) (x, y)

/-- The complete cell internal metric is determined by the rational buffered
array. Reconstruction uses the actual §12 theorem, not bare lower
semicontinuity and Euclidean density. -/
theorem internal_eq_of_cellArray_eq {d : ℕ} (D E : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric)
    (hDg : BoundedPathGermAccessInput D.toExtMetric)
    (hDr : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hEb : MetricBallsBoundedInput E.toExtMetric)
    (hEg : BoundedPathGermAccessInput E.toExtMetric)
    (hEr : LocalIntrinsicRationalDensityInput E.toExtMetric)
    (δ : ℝ) (θ : Fin d → ℝ)
    (harray : cellArray D.toExtMetric δ θ = cellArray E.toExtMetric δ θ) :
    ∀ i, ∀ x y : HigherDimLQGMetric.determCube δ θ i,
      D.toExtMetric.internal (HigherDimLQGMetric.determCube δ θ i) (x, y) =
        E.toExtMetric.internal (HigherDimLQGMetric.determCube δ θ i) (x, y) :=
  fun i => internal_eq_of_cellArray_eq_at D E hDb hDg hDr hEb hEg hEr δ θ i
    (congrFun harray i)

/-- A constant-speed unit-interval geodesic is a finite metric-continuous
curve after the canonical constant extension to the real line. -/
theorem IsConstantSpeedGeodesic.extension_curve
    {X : Type*} [TopologicalSpace X] {D : ExtMetric X} {p q : X}
    {P : C(unitInterval, X)} {L : ℝ≥0}
    (h : IsConstantSpeedGeodesic D p q P L) :
    LQGMetric.LM.T17Curve (D.pt ∘ ContinuousMap.IccExtendCM P) 0 1 ∧
      D.len (ContinuousMap.IccExtendCM P) 0 1 = D (p, q) := by
  have hspeed (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ)
      (hy : y ∈ Icc (0 : ℝ) 1) :
      D (ContinuousMap.IccExtendCM P x, ContinuousMap.IccExtendCM P y) =
        (L : ℝ≥0∞) * ENNReal.ofReal |x - y| := by
    simpa only [ContinuousMap.IccExtendCM_of_mem hx,
      ContinuousMap.IccExtendCM_of_mem hy] using h.2.2.2 ⟨x, hx⟩ ⟨y, hy⟩
  have hlip : LipschitzOnWith L (D.pt ∘ ContinuousMap.IccExtendCM P) (Icc (0 : ℝ) 1) := by
    intro x hx y hy
    change D (ContinuousMap.IccExtendCM P x, ContinuousMap.IccExtendCM P y) ≤ _
    rw [hspeed x hx y hy, edist_dist, Real.dist_eq]
  have hvar : eVariationOn (D.pt ∘ ContinuousMap.IccExtendCM P) (Icc (0 : ℝ) 1) = L := by
    simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using
      variation_subinterval_of_constant_speed L hspeed le_rfl zero_le_one le_rfl
  refine ⟨⟨zero_le_one, hlip.continuousOn, hvar ▸ ENNReal.coe_ne_top⟩, ?_⟩
  have hend := h.2.2.2 0 1
  have h01 : ((0 : unitInterval) : ℝ) - ((1 : unitInterval) : ℝ) = -1 := by simp
  rw [h01, abs_neg, abs_one, ENNReal.ofReal_one, mul_one, h.2.1, h.2.2.1] at hend
  simpa only [ExtMetric.len, LQGMetric.MetricGeometry.curveLength, hvar] using hend.symm

/-- The subtype and real-interval formulas define the same spatial
occupation measure. -/
theorem occupation_eq_extension {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : C(unitInterval, X)) (L : ℝ≥0) :
    occupation P L = (L : ℝ≥0∞) • Measure.map (ContinuousMap.IccExtendCM P)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  unfold occupation
  congr 1
  rw [← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map (ContinuousMap.IccExtendCM P).continuous.measurable
      measurable_subtype_coe]
  congr 1
  funext t
  exact (ContinuousMap.IccExtendCM_of_mem t.2).symm

/-- The fixed translated grid is Borel, although its hyperplanes are only
countably many closed sets. -/
theorem measurableSet_translatedGrid {d : ℕ} (δ : ℝ) (θ : Fin d → ℝ) :
    MeasurableSet (HigherDimLQGMetric.determGrid δ θ) := by
  have he : HigherDimLQGMetric.determGrid δ θ =
      ⋃ i : Fin d, ⋃ k : ℤ, {x : Space d | x i = δ * ((k : ℝ) + θ i)} := by
    ext x
    simp only [HigherDimLQGMetric.determGrid, Set.mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k =>
    measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
      measurable_const

/-- The geodesic's actual cell length is precisely its spatial occupation
mass, using its finite metric-continuous extension. -/
theorem IsConstantSpeedGeodesic.lengthMeasure_eq_occupation
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {D : ExtMetric X} {p q : X} {P : C(unitInterval, X)} {L : ℝ≥0}
    (h : IsConstantSpeedGeodesic D p q P L) {S : Set X} (hS : MeasurableSet S) :
    LQGMetric.LM.t17LenMeas (D.pt ∘ ContinuousMap.IccExtendCM P) 0 1
      (Icc (0 : ℝ) 1 ∩ (ContinuousMap.IccExtendCM P) ⁻¹' S) = occupation P L S := by
  rw [occupation_eq_extension]
  apply lengthMeasure_cell_of_constant_speed L
    (ContinuousMap.IccExtendCM P).continuous.measurable h.extension_curve.1
  · intro x hx y hy
    simpa only [ContinuousMap.IccExtendCM_of_mem hx,
      ContinuousMap.IccExtendCM_of_mem hy] using h.2.2.2 ⟨x, hx⟩ ⟨y, hy⟩
  · exact hS

/-- A translated grid has zero occupation mass for almost every translation.
The curve is fixed before the translation is sampled. -/
theorem ae_occupation_grid_null {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (P : C(unitInterval, Space d)) (L : ℝ≥0) :
    ∀ᵐ θ ∂(volume : Measure (Fin d → ℝ)),
      occupation P L (HigherDimLQGMetric.determGrid δ θ) = 0 := by
  have hn := HigherDimLQGMetric.determ_grid_null hδ
    (ContinuousMap.IccExtendCM P).continuous.measurable
    ((L : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) 1))
  filter_upwards [hn] with θ hθ
  rw [occupation_eq_extension, Measure.smul_apply,
    Measure.map_apply (ContinuousMap.IccExtendCM P).continuous.measurable
      (measurableSet_translatedGrid δ θ)]
  exact hθ

/-- Equality of the actual rational cell arrays recovers a geodesic distance
off a null translated grid. All local metric identifications are proved above. -/
theorem distance_eq_of_cellArray_eq {d : ℕ} (D E : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric)
    (hDg : BoundedPathGermAccessInput D.toExtMetric)
    (hDr : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hEb : MetricBallsBoundedInput E.toExtMetric)
    (hEg : BoundedPathGermAccessInput E.toExtMetric)
    (hEr : LocalIntrinsicRationalDensityInput E.toExtMetric)
    {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℝ) (c : ℝ≥0)
    (hED : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    (hDE : ∀ x y, D (x, y) ≤ (c : ℝ≥0∞) * E (x, y))
    {p q : Space d} {P Q : C(unitInterval, Space d)} {L K : ℝ≥0}
    (hP : IsConstantSpeedGeodesic D.toExtMetric p q P L)
    (hQ : IsConstantSpeedGeodesic E.toExtMetric p q Q K)
    (hnullP : occupation P L (HigherDimLQGMetric.determGrid δ θ) = 0)
    (hnullQ : occupation Q K (HigherDimLQGMetric.determGrid δ θ) = 0)
    (harray : cellArray D.toExtMetric δ θ = cellArray E.toExtMetric δ θ) :
    D (p, q) = E (p, q) := by
  have hdisj : Pairwise (Function.onFun Disjoint (HigherDimLQGMetric.determCube δ θ)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact (HigherDimLQGMetric.determ_cube_disjoint_closure hδ θ hij hj)
      (subset_closure hi)
  apply distance_eq_of_cell_internal_eq c hED hDE
    (ContinuousMap.IccExtendCM P).continuous (ContinuousMap.IccExtendCM Q).continuous
    hP.extension_curve.1 hQ.extension_curve.1
    (by rw [ContinuousMap.IccExtendCM_of_mem (show (0 : ℝ) ∈ Icc 0 1 by simp)]
        exact hP.2.1)
    (by rw [ContinuousMap.IccExtendCM_of_mem (show (1 : ℝ) ∈ Icc 0 1 by simp)]
        exact hP.2.2.1)
    (by rw [ContinuousMap.IccExtendCM_of_mem (show (0 : ℝ) ∈ Icc 0 1 by simp)]
        exact hQ.2.1)
    (by rw [ContinuousMap.IccExtendCM_of_mem (show (1 : ℝ) ∈ Icc 0 1 by simp)]
        exact hQ.2.2.1)
    hP.extension_curve.2 hQ.extension_curve.2
    (HigherDimLQGMetric.determCube δ θ)
    (HigherDimLQGMetric.determ_isOpen_cube δ θ) hdisj
    (fun t _ ht => ⟨_, HigherDimLQGMetric.determ_mem_cube_of_not_grid hδ θ ht⟩)
    (fun t _ ht => ⟨_, HigherDimLQGMetric.determ_mem_cube_of_not_grid hδ θ ht⟩)
    (by rw [hP.lengthMeasure_eq_occupation (measurableSet_translatedGrid δ θ), hnullP])
    (by rw [hQ.lengthMeasure_eq_occupation (measurableSet_translatedGrid δ θ), hnullQ])
    (internal_eq_of_cellArray_eq D E hDb hDg hDr hEb hEg hEr δ θ harray)

/-- SV-15.4, second target: resampling one cell. `E` is a metric whose cell
array agrees with that of `D` off the cell `i₀` (for instance the metric
reconstructed after resampling the `i₀`-th coordinate), and which is
dominated by `c • D` (SV-15.1, valid under any coupling of two marginals).
The original selected geodesic of `D` then gives
`(E(p,q) − D(p,q))₊ ≤ (c − 1) µ_D(U_{i₀})`, with `µ_D` its occupation measure. -/
theorem resampled_increment_le_occupation {d : ℕ} (D E : LSCMetric (Space d))
    (hDb : MetricBallsBoundedInput D.toExtMetric)
    (hDg : BoundedPathGermAccessInput D.toExtMetric)
    (hDr : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hEb : MetricBallsBoundedInput E.toExtMetric)
    (hEg : BoundedPathGermAccessInput E.toExtMetric)
    (hEr : LocalIntrinsicRationalDensityInput E.toExtMetric)
    {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℝ) (c : ℝ≥0) (hc : 1 ≤ c)
    (hED : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    {p q : Space d} {P : C(unitInterval, Space d)} {L : ℝ≥0}
    (hP : IsConstantSpeedGeodesic D.toExtMetric p q P L)
    (hnullP : occupation P L (HigherDimLQGMetric.determGrid δ θ) = 0)
    (i₀ : Fin d → ℤ)
    (harray : ∀ i, i ≠ i₀ →
      cellArray D.toExtMetric δ θ i = cellArray E.toExtMetric δ θ i) :
    max ((E (p, q)).toReal - (D (p, q)).toReal) 0 ≤
      ((c : ℝ) - 1) * (occupation P L (HigherDimLQGMetric.determCube δ θ i₀)).toReal := by
  have hdisj : Pairwise (Function.onFun Disjoint (HigherDimLQGMetric.determCube δ θ)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact (HigherDimLQGMetric.determ_cube_disjoint_closure hδ θ hij hj)
      (subset_closure hi)
  have h0 : ContinuousMap.IccExtendCM P 0 = p := by
    rw [ContinuousMap.IccExtendCM_of_mem (show (0 : ℝ) ∈ Icc 0 1 by simp)]
    exact hP.2.1
  have h1 : ContinuousMap.IccExtendCM P 1 = q := by
    rw [ContinuousMap.IccExtendCM_of_mem (show (1 : ℝ) ∈ Icc 0 1 by simp)]
    exact hP.2.2.1
  have hgeod : D.toExtMetric.len (ContinuousMap.IccExtendCM P) 0 1 =
      D.toExtMetric (ContinuousMap.IccExtendCM P 0, ContinuousMap.IccExtendCM P 1) := by
    rw [h0, h1]
    exact hP.extension_curve.2
  have hmain := resampled_distance_increment_le c hc hED
    (ContinuousMap.IccExtendCM P).continuous hP.extension_curve.1 hgeod
    (HigherDimLQGMetric.determCube δ θ) (HigherDimLQGMetric.determ_isOpen_cube δ θ) hdisj
    (G := HigherDimLQGMetric.determGrid δ θ)
    (fun t _ ht => ⟨_, HigherDimLQGMetric.determ_mem_cube_of_not_grid hδ θ ht⟩)
    (by rw [hP.lengthMeasure_eq_occupation (measurableSet_translatedGrid δ θ), hnullP])
    i₀ (fun i hi => internal_eq_of_cellArray_eq_at D E hDb hDg hDr hEb hEg hEr δ θ i
      (harray i hi))
  rw [hP.lengthMeasure_eq_occupation
    (HigherDimLQGMetric.determ_isOpen_cube δ θ i₀).measurableSet, h0, h1] at hmain
  exact hmain

/-- Lower and upper comparison under every coupling of the fiber law with
itself. Only the one-sided form of SV-15.1 is assumed; the reverse inequality
is its application to the swapped coupling. -/
theorem two_sided_of_coupling_comparison {M : Type*} [MeasurableSpace M]
    {X : Type*} (code : M → X × X → ℝ≥0∞) (ν : Measure M) (c : ℝ≥0)
    (hcomp : ∀ ρ : Measure (M × M), ρ.fst = ν → ρ.snd = ν →
      ∀ᵐ mm ∂ρ, ∀ x y, code mm.2 (x, y) ≤ (c : ℝ≥0∞) * code mm.1 (x, y))
    (ρ : Measure (M × M)) (hfst : ρ.fst = ν) (hsnd : ρ.snd = ν) :
    ∀ᵐ mm ∂ρ, ∀ x y, code mm.2 (x, y) ≤ (c : ℝ≥0∞) * code mm.1 (x, y) ∧
      code mm.1 (x, y) ≤ (c : ℝ≥0∞) * code mm.2 (x, y) := by
  have hswap_fst : (ρ.map Prod.swap).fst = ν := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    exact hsnd
  have hswap_snd : (ρ.map Prod.swap).snd = ν := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    exact hfst
  have hsw := hcomp _ hswap_fst hswap_snd
  have hsw' : ∀ᵐ mm ∂ρ, ∀ x y, code mm.1 (x, y) ≤ (c : ℝ≥0∞) * code mm.2 (x, y) := by
    have he : MeasurableEmbedding (Prod.swap : M × M → M × M) :=
      (MeasurableEquiv.prodComm (α := M) (β := M)).measurableEmbedding
    rw [he.ae_map_iff] at hsw
    exact hsw
  filter_upwards [hcomp ρ hfst hsnd, hsw'] with mm h1 h2 x y
  exact ⟨h1 x y, h2 x y⟩

/-- SV-15.4, first target: on one probability fiber `ν` of metric codes and
for one fixed translation `θ`, a rational distance is a measurable function
of the countable cell array. The hypotheses are the step's actual inputs:
SV-15.1's comparison under every coupling of `ν` with itself, SV-15.2's
geodesic (with zero grid occupation, SV-15.4's Fubini statement), and the
§12 reconstruction predecessors, almost surely. Pathwise uniqueness under
equal arrays (`distance_eq_of_cellArray_eq`) is turned into a factor by the
conditional-copy argument (`determinedBy_of_coupling_fiber_equality`). -/
theorem cellArray_determines_distance {d : ℕ} {M : Type*} [MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty M]
    (code : M → LSCMetric (Space d)) (ν : Measure M) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℝ) (c : ℝ≥0) (p q : Space d)
    (harrayMeas : Measurable fun m => cellArray (code m).toExtMetric δ θ)
    (hXmeas : Measurable fun m => ((code m).toExtMetric (p, q)).toReal)
    (hgeom : ∀ᵐ m ∂ν, MetricBallsBoundedInput (code m).toExtMetric ∧
      BoundedPathGermAccessInput (code m).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (code m).toExtMetric)
    (hgeod : ∀ᵐ m ∂ν, ∃ (P : C(unitInterval, Space d)) (L : ℝ≥0),
      IsConstantSpeedGeodesic (code m).toExtMetric p q P L ∧
        occupation P L (HigherDimLQGMetric.determGrid δ θ) = 0)
    (hcomp : ∀ ρ : Measure (M × M), ρ.fst = ν → ρ.snd = ν →
      ∀ᵐ mm ∂ρ, ∀ x y, (code mm.2).toExtMetric (x, y) ≤
        (c : ℝ≥0∞) * (code mm.1).toExtMetric (x, y)) :
    LQGMetric.AEDeterminedBy (fun m => ((code m).toExtMetric (p, q)).toReal)
      (fun m => cellArray (code m).toExtMetric δ θ) ν := by
  apply determinedBy_of_coupling_fiber_equality ν _ _ harrayMeas hXmeas
  intro ρ hfst hsnd
  have hfst' : ρ.fst = ν := hfst
  have hsnd' : ρ.snd = ν := hsnd
  have h1 : ∀ᵐ mm ∂ρ, (MetricBallsBoundedInput (code mm.1).toExtMetric ∧
      BoundedPathGermAccessInput (code mm.1).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (code mm.1).toExtMetric) ∧
      ∃ (P : C(unitInterval, Space d)) (L : ℝ≥0),
        IsConstantSpeedGeodesic (code mm.1).toExtMetric p q P L ∧
          occupation P L (HigherDimLQGMetric.determGrid δ θ) = 0 := by
    have := (hgeom.and hgeod)
    rw [← hfst] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 : ∀ᵐ mm ∂ρ, (MetricBallsBoundedInput (code mm.2).toExtMetric ∧
      BoundedPathGermAccessInput (code mm.2).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (code mm.2).toExtMetric) ∧
      ∃ (P : C(unitInterval, Space d)) (L : ℝ≥0),
        IsConstantSpeedGeodesic (code mm.2).toExtMetric p q P L ∧
          occupation P L (HigherDimLQGMetric.determGrid δ θ) = 0 := by
    have := (hgeom.and hgeod)
    rw [← hsnd] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  filter_upwards [h1, h2, two_sided_of_coupling_comparison
    (fun m => (code m).toExtMetric) ν c hcomp ρ hfst' hsnd'] with mm hm1 hm2 hcmp harr
  obtain ⟨⟨hDb, hDg, hDr⟩, P, L, hP, hnP⟩ := hm1
  obtain ⟨⟨hEb, hEg, hEr⟩, Q, K, hQ, hnQ⟩ := hm2
  have heq := distance_eq_of_cellArray_eq (code mm.1) (code mm.2) hDb hDg hDr hEb hEg hEr
    hδ θ c (fun x y => (hcmp x y).1) (fun x y => (hcmp x y).2) hP hQ hnP hnQ harr
  change ((code mm.1).toExtMetric (p, q)).toReal = ((code mm.2).toExtMetric (p, q)).toReal
  rw [show (code mm.1).toExtMetric (p, q) = (code mm.2).toExtMetric (p, q) from heq]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.internal_eq_of_cellArray_eq_at
#print axioms PositiveQMetric.S15.distance_eq_of_cellArray_eq
#print axioms PositiveQMetric.S15.resampled_increment_le_occupation
#print axioms PositiveQMetric.S15.cellArray_determines_distance
