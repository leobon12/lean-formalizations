import PositiveQMetric.S15.CellFactor
import PositiveQMetric.S15.CellProducts
import Mathlib.Probability.Independence.InfinitePi

/-!
# Translated cells: conditional products and a null grid (SV-15.3)

SV-15.3–SV-15.4, Proposition 13.10, paper pp. 61–62, text lines 3276–3295.
For a fixed translation the cells `U_i(θ) = δ(i + θ + (0,1)^d)` form a
deterministic countable disjoint open family, so Proposition 12.17 applies
directly to them (input `DisjointOpenConditionalProductInput`); the buffered
cell array of SV-15.3 coincides with their actual intrinsic codes. The
Fubini statement `ae_shift_ae_occupation_grid_null` gives, for almost every
translation, zero grid occupation of an already selected geodesic under any
fixed law. Hence a deterministic translation can be fixed before the
conditional variance argument: no joint measurability in `(w, θ)` of the
independence property is needed (SIMPLER than the blueprint's `∀ᵐ w, ∀ᵐ θ`).
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- The open cells of one translated mesh are pairwise disjoint. -/
theorem pairwise_disjoint_determCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℝ) :
    Pairwise (Function.onFun Disjoint (HigherDimLQGMetric.determCube δ θ)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  exact (HigherDimLQGMetric.determ_cube_disjoint_closure hδ θ hij hj) (subset_closure hi)

/-- SV-15.3, product clause: for every fixed translation, the countable cell
array has independent coordinates under almost every conditional fiber law.
The only inputs are Proposition 12.17 and almost-sure Euclidean continuity of
the identity into the metric's finite component (bounded metric balls, 12.7),
which identifies the buffered infima with the actual intrinsic codes. -/
theorem translated_cells_conditional_product {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] {d : ℕ} (lawW : Measure S) (κ : Kernel S M)
    (code : M → LSCMetric (Space d))
    (hprod : DisjointOpenConditionalProductInput lawW κ (fun m => (code m).toExtMetric))
    (hcont : ∀ᵐ w ∂lawW, ∀ᵐ m ∂(κ w), Continuous (code m).toExtMetric.val)
    {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℝ) :
    ∀ᵐ w ∂lawW, iIndepFun (fun i m => cellArray (code m).toExtMetric δ θ i) (κ w) := by
  have h := hprod (Fin d → ℤ) (HigherDimLQGMetric.determCube δ θ)
    (HigherDimLQGMetric.determ_isOpen_cube δ θ) (pairwise_disjoint_determCube hδ θ)
  filter_upwards [h, hcont] with w hw hc
  refine (iIndepFun_congr fun i => ?_).mp hw
  filter_upwards [hc] with m hm
  funext pq
  exact (cellCoordinate_eq_internal (code m).toExtMetric hm δ i θ _ _).symm

/-- SV-15.3, law clause: the complete countable cell array has the infinite
product law on almost every fiber (cylinder uniqueness). -/
theorem translated_cells_infinitePi {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] {d : ℕ} (lawW : Measure S) (κ : Kernel S M)
    (code : M → LSCMetric (Space d))
    (hprod : DisjointOpenConditionalProductInput lawW κ (fun m => (code m).toExtMetric))
    (hcont : ∀ᵐ w ∂lawW, ∀ᵐ m ∂(κ w), Continuous (code m).toExtMetric.val)
    {δ : ℝ} (hδ : 0 < δ) (θ : Fin d → ℝ)
    (hmeas : ∀ i, Measurable fun m => cellArray (code m).toExtMetric δ θ i) :
    ∀ᵐ w ∂lawW, (κ w).map (fun m i => cellArray (code m).toExtMetric δ θ i) =
      Measure.infinitePi (fun i => (κ w).map (fun m => cellArray (code m).toExtMetric δ θ i)) := by
  filter_upwards [translated_cells_conditional_product lawW κ code hprod hcont hδ θ] with w hw
  exact hw.map_fun_eq_infinitePi_map hmeas

/-- The translated-grid incidence relation is jointly Borel. -/
theorem measurableSet_grid_incidence {Z : Type*} [MeasurableSpace Z] {d : ℕ} (δ : ℝ)
    (F : Z → Space d) (hF : Measurable F) (G : Z → (Fin d → ℝ)) (hG : Measurable G) :
    MeasurableSet {z | F z ∈ HigherDimLQGMetric.determGrid δ (G z)} := by
  have he : {z | F z ∈ HigherDimLQGMetric.determGrid δ (G z)} =
      ⋃ i : Fin d, ⋃ k : ℤ, {z | F z i = δ * ((k : ℝ) + G z i)} := by
    ext z
    simp only [HigherDimLQGMetric.determGrid, Set.mem_ofPred_eq, mem_iUnion]
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => ?_
  exact measurableSet_eq_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp hF)
    (measurable_const.mul (measurable_const.add ((measurable_pi_apply i).comp hG)))

/-- SV-15.4, Fubini over the independent uniform translation: for almost
every translation, an already selected family of geodesics has zero grid
occupation almost surely under the fixed law `μ`. The selection is made before
the translation (blueprint SV-15.2). -/
theorem ae_shift_ae_occupation_grid_null {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) [SFinite μ] (P : Z → C(unitInterval, Space d))
    (hP : Measurable fun zt : Z × unitInterval => P zt.1 zt.2) (L : Z → ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ θ ∂(volume : Measure (Fin d → ℝ)), ∀ᵐ z ∂μ,
      occupation (P z) (L z) (HigherDimLQGMetric.determGrid δ θ) = 0 := by
  let g : Z × (Fin d → ℝ) → ℝ≥0∞ := fun x =>
    (volume : Measure unitInterval) {t | P x.1 t ∈ HigherDimLQGMetric.determGrid δ x.2}
  have hE : MeasurableSet {y : (Z × (Fin d → ℝ)) × unitInterval |
      P y.1.1 y.2 ∈ HigherDimLQGMetric.determGrid δ y.1.2} :=
    measurableSet_grid_incidence δ (fun y : (Z × (Fin d → ℝ)) × unitInterval => P y.1.1 y.2)
      (hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (fun y => y.1.2) (measurable_snd.comp measurable_fst)
  have hg : Measurable g := measurable_measure_prodMk_left hE
  have hpoint : ∀ z, ∀ᵐ θ ∂(volume : Measure (Fin d → ℝ)), g (z, θ) = 0 := by
    intro z
    filter_upwards [ae_occupation_grid_null hδ (P z) 1] with θ hθ
    have hm := measurableSet_translatedGrid δ θ
    rw [occupation, Measure.smul_apply, Measure.map_apply (P z).continuous.measurable hm,
      ENNReal.coe_one, one_smul] at hθ
    exact hθ
  have hcomm := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (Fin d → ℝ)))
    (p := fun z θ => g (z, θ) = 0) (measurableSet_eq_fun hg measurable_const)).mp
    (Filter.Eventually.of_forall hpoint)
  filter_upwards [hcomm] with θ hθ
  filter_upwards [hθ] with z hz
  have hm := measurableSet_translatedGrid δ θ
  rw [occupation, Measure.smul_apply, Measure.map_apply (P z).continuous.measurable hm]
  change (L z : ℝ≥0∞) • g (z, θ) = 0
  rw [hz, smul_zero]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.translated_cells_conditional_product
#print axioms PositiveQMetric.S15.translated_cells_infinitePi
#print axioms PositiveQMetric.S15.ae_shift_ae_occupation_grid_null
