import PositiveQMetric.Field.Normalizer
import PositiveQMetric.Metric.LowerSemicontinuous
import LQGMetric.Metric.InternalOps

/-!
# Extended LFPP positivity and density comparison

SV-01.17–18; (2.7)–(2.8), paper text lines 352–361. The path
infimum, compact-mollifier convolution, and lower median are F-0's exact
definitions. Comparisons include infinite distances and arbitrary
constraints; the real-valued API is used only for joined endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Distinct endpoints in an open connected domain have strictly positive
finite LFPP distance. -/
theorem lfppDistanceIn_pos_lt_top {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (g : Distribution d) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    0 < lfppDistanceIn ξ ρ ε g U x y ∧ lfppDistanceIn ξ ρ ε g U x y < ⊤ := by
  have hjoin := HigherDimLQGMetric.DGZ.pcwJoined_of_isPreconnected hU hUc hx hy
  rw [lfppDistanceIn, weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε g) hjoin]
  exact ⟨ENNReal.ofReal_pos.mpr
    (HigherDimLFPP.lfppDistOn_pos (continuous_mollify ρ ε g) hxy hjoin), ENNReal.ofReal_lt_top⟩

/-- The exponential comparison of (2.7), in both directions, with no loss
at infinite or empty-path distances. -/
theorem weightedDistanceIn_log_comparison {d : ℕ} (ξ : ℝ) (φ ψ : Space d → ℝ)
    (U : Set (Space d)) (x y : Space d) {M : ℝ}
    (hM : ∀ z ∈ U, |φ z - ψ z| ≤ M) :
    weightedDistanceIn ξ φ U x y ≤
        ENNReal.ofReal (Real.exp (|ξ| * M)) * weightedDistanceIn ξ ψ U x y ∧
      weightedDistanceIn ξ ψ U x y ≤
        ENNReal.ofReal (Real.exp (|ξ| * M)) * weightedDistanceIn ξ φ U x y := by
  exact ⟨HigherDimLQGMetric.fieldDistIn_le_exp_mul hM,
    HigherDimLQGMetric.fieldDistIn_le_exp_mul (fun z hz => by
      rw [abs_sub_comm]; exact hM z hz)⟩

/-- The actual global approximant belongs to the shared separating lsc
extended-metric carrier. Its distances are the literal extended path infima. -/
def approximationLSCMetric {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (g : Distribution d) : LSCMetric (Space d) :=
  ⟨fun p => lfppDistance ξ ρ ε g p.1 p.2, by
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x
        dsimp only
        rw [← lfppMetric_edist]
        exact edist_self _
      · intro x y hxy
        dsimp only at hxy
        rw [← lfppMetric_edist] at hxy
        exact congrArg (lfppMetric ξ ρ ε g).unpt (edist_eq_zero.mp hxy)
      · intro x y
        dsimp only
        rw [← lfppMetric_edist, ← lfppMetric_edist]
        exact edist_comm _ _
      · intro x y z
        dsimp only
        rw [← lfppMetric_edist, ← lfppMetric_edist, ← lfppMetric_edist]
        exact edist_triangle _ _ _
    · exact (continuous_lfppDistance ξ ρ ε g).lowerSemicontinuous⟩

@[simp] theorem approximationLSCMetric_apply {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε : Scale) (g : Distribution d) (x y : Space d) :
    approximationLSCMetric ξ ρ ε g (x, y) = lfppDistance ξ ρ ε g x y := rfl

/-- The global approximant is a length metric also in V-0's extended carrier;
this transports the proved continuous LFPP length metric by its exact distance. -/
theorem approximationLSCMetric_isLength {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε : Scale) (g : Distribution d) : (approximationLSCMetric ξ ρ ε g).toExtMetric.IsLength := by
  let D := (approximationLSCMetric ξ ρ ε g).toExtMetric
  let E := lfppMetric ξ ρ ε g
  let e : E.Space ≃ D.Space :=
    { toFun := fun a => D.pt (E.unpt a)
      invFun := fun a => E.pt (D.val a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ a b : E.Space, edist (e a) (e b) = (1 : ℝ≥0∞) * edist a b := by
    intro a b
    rw [one_mul]
    change lfppDistance ξ ρ ε g (E.unpt a) (E.unpt b) = edist a b
    exact (lfppMetric_edist ξ ρ ε g (E.unpt a) (E.unpt b)).symm
  intro x y
  have h := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq e
    one_ne_zero ENNReal.one_ne_top he univ (E.pt x) (E.pt y)
  have hu : e '' univ = univ := by
    ext z
    exact ⟨fun _ => mem_univ _, fun _ => ⟨e.symm z, mem_univ _, e.apply_symm_apply z⟩⟩
  rw [hu, one_mul,
    LQGMetric.MetricGeometry.internalEDist_univ_of_isLengthSpace (lfppMetric_isLength ξ ρ ε g)] at h
  exact h.trans (lfppMetric_edist ξ ρ ε g x y)

/-- The source point median is the positive real lower quantile of the
actual constrained point variable in the open reference cube. -/
theorem pointMedian_characterization (d : Dimension) (ξ : ℝ) (ρ : Mollifier d.1) (ε : Scale) :
    0 < internalPointMedian d ξ ρ ε ∧
      ∀ m : ℝ, internalPointMedian d ξ ρ ε ≤ m ↔
        (2 : ℝ≥0∞)⁻¹ ≤ wholeSpaceLaw d {g | internalPointDistance ξ ρ ε g ≤ m} :=
  ⟨internalPointMedian_pos d ξ ρ ε, internalPointMedian_le_iff d ξ ρ ε⟩

#print axioms lfppDistanceIn_pos_lt_top
#print axioms weightedDistanceIn_log_comparison
#print axioms approximationLSCMetric
#print axioms approximationLSCMetric_isLength
#print axioms pointMedian_characterization

end PositiveQMetric
