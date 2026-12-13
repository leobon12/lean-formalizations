import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Metric.ContMetric
import HigherDimLQGMetric.Metric.WeylBasic
import HigherDimLQGMetric.Sharp.ScaledMetric
import HigherDimLQGMetric.Limits.Median
import HigherDimLQGMetric.Sphere.Conv
import HigherDimLFPP.Paths.DistOn
import SmallParameterAllDim.F.Assembly.CommonField

/-!
# Positive multiples of strong metrics; median normalization (packet PF-NV of `planning/PLAN-F.md`)

* `isStrongExpMetric_smul`: if `E` is a strong assignment at `(ξ, Q)` (Definition 1.1 of [U], the four axioms of
  `HigherDimLQGMetric.IsStrongExpMetric`) and `c > 0`, then `g ↦ c · E g` is a strong assignment at `(ξ, Q)`. Each axiom
  is the corresponding axiom of `E` multiplied by `c`: (I) `ContMetric.isLength_smul`, (II) `ContMetric.internal_smul`,
  (III) `weylScale_smul`, (IV) the identity multiplied by `c`.
* `faceDist_pos`: the face distance of a continuous metric is positive (the faces are disjoint compact sets).
* `exists_isLowerMedianOne`, `exists_isFaceMedianOne`: a strong assignment rescaled by the inverse lower median of the
  point distance `E(0, e₁)` (resp. of the face distance) is strong with lower median one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

variable {d : ℕ}

/-- The assignment `g ↦ c · E g`. -/
def smulAssign (c : ℝ) (hc : 0 < c) (E : DistRd d → ContMetric d) : DistRd d → ContMetric d :=
  fun g => (E g).smul c hc

theorem smulAssign_apply (c : ℝ) (hc : 0 < c) (E : DistRd d → ContMetric d) (g : DistRd d) :
    (smulAssign c hc E g).1 = c • (E g).1 := rfl

theorem measurable_smulAssign {c : ℝ} (hc : 0 < c) {E : DistRd d → ContMetric d} (hE : Measurable E) :
    Measurable (smulAssign c hc E) := by
  apply Measurable.subtype_mk
  exact (continuous_const_smul c).measurable.comp (measurable_subtype_coe.comp hE)

/-- **Strong metrics are closed under positive constant multiples.** -/
theorem isStrongExpMetric_smul {ξ Q c : ℝ} (hc : 0 < c) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ Q E) : IsStrongExpMetric d ξ Q (smulAssign c hc E) where
  measurable := measurable_smulAssign hc hE.measurable
  length := by
    intro Ω _ P _ h hh
    filter_upwards [hE.length P h hh] with ω hω
    exact ContMetric.isLength_smul hc hω
  locality := by
    intro Ω _ P _ h hh U
    obtain ⟨F, hFm, hF⟩ := hE.locality P h hh U
    refine ⟨fun k z w => ENNReal.ofReal c * F k z w, ?_, ?_⟩
    · apply measurable_pi_iff.mpr
      intro z
      apply measurable_pi_iff.mpr
      intro w
      exact measurable_const.mul ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hFm))
    · filter_upwards [hF] with ω hω z hz w hw
      rw [smulAssign, ContMetric.internal_smul hc, hω z hz w hw]
  weyl := by
    intro Ω _ P _ h hh
    filter_upwards [hE.weyl P h hh] with ω hω f z w
    rw [smulAssign, weylScale_smul c hc, hω f z w, ← ENNReal.ofReal_mul hc.le]
    rfl
  coord := by
    intro Ω _ P _ h hh r hr z
    filter_upwards [hE.coord P h hh r hr z] with ω hω u v
    simp only [smulAssign, ContMetric.smul_apply, hω u v]

/-- The face distance of a continuous metric is positive: it is the minimum over the compact set
`face 0 × face 1` of a function that is positive off the diagonal, and the two faces are disjoint. -/
theorem faceDist_pos (D : ContMetric d) (hd : 1 ≤ d) : 0 < faceDist d D.1 := by
  set K : Set (Rd d × Rd d) := cubeFace d 0 ×ˢ cubeFace d 1
  have hKc : IsCompact K :=
    (FaceMedian.isCompact_cubeFace (d := d) 0).prod (FaceMedian.isCompact_cubeFace (d := d) 1)
  have hne : K.Nonempty := ⟨(0, e₁ d), FaceMedian.zero_mem_face, by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases hi : (i : ℕ) = 0 <;> simp [e₁, hi]
    · simp [e₁, hi]⟩
  obtain ⟨p, hpK, hp⟩ := hKc.exists_isMinOn hne D.continuous_apply.continuousOn
  have hpne : p.1 ≠ p.2 := by
    intro h
    have h0 := hpK.1.2 ⟨0, hd⟩ rfl
    have h1 := hpK.2.2 ⟨0, hd⟩ rfl
    rw [h] at h0
    rw [h0] at h1
    exact zero_ne_one h1
  have hpos : 0 < D.1 p := D.apply_pos hpne
  refine lt_of_lt_of_le hpos ?_
  unfold faceDist
  have : Nonempty (cubeFace d 0) := ⟨⟨0, FaceMedian.zero_mem_face⟩⟩
  refine le_ciInf fun x => ?_
  have : Nonempty (cubeFace d 1) := ⟨⟨p.2, hpK.2⟩⟩
  exact le_ciInf fun y => hp (show ((x : Rd d), (y : Rd d)) ∈ K from ⟨x.2, y.2⟩)

/-- Rescaling to lower median one: for a measurable `Φ` of the metric that is positively homogeneous and a.s. positive on
`E`, the assignment `m⁻¹ · E` (`m` the lower median of `Φ ∘ E`) is strong and `Φ` has lower median one on it. -/
theorem exists_lowerMedianOne_of (hd : 2 ≤ d) {ξ Q : ℝ} {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ Q E)
    (Φ : C(Rd d × Rd d, ℝ) → ℝ) (hΦm : Measurable Φ) (hΦ : ∀ c : ℝ, 0 < c → ∀ F, Φ (c • F) = c * Φ F)
    (hpos : ∀ g, 0 < Φ (E g).1) :
    ∃ E' : DistRd d → ContMetric d, IsStrongExpMetric d ξ Q E' ∧
      LQGMetric.lowerMedian (normLGFLaw d) (fun g => Φ (E' g).1) = 1 := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hX : AEMeasurable (fun g => Φ (E g).1) (normLGFLaw d) :=
    (hΦm.comp (measurable_subtype_coe.comp hE.measurable)).aemeasurable
  have hm : 0 < LQGMetric.lowerMedian (normLGFLaw d) (fun g => Φ (E g).1) :=
    l6c_lowerMedian_pos hX (Filter.Eventually.of_forall hpos)
  set m := LQGMetric.lowerMedian (normLGFLaw d) (fun g => Φ (E g).1) with hm_def
  have hc : 0 < m⁻¹ := inv_pos.mpr hm
  refine ⟨smulAssign m⁻¹ hc E, isStrongExpMetric_smul hc hE, ?_⟩
  have h1 : (fun g => Φ (smulAssign m⁻¹ hc E g).1) = fun g => m⁻¹ * Φ (E g).1 := by
    funext g
    rw [smulAssign_apply, hΦ _ hc]
  rw [h1]
  have h2 := l6c_lowerMedian_const_mul hX hc
  exact h2.trans (inv_mul_cancel₀ hm.ne')

/-- A strong assignment rescaled to point median one (`IsLowerMedianOne`). -/
theorem exists_isLowerMedianOne {ξ Q : ℝ} (hd : 2 ≤ d) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ Q E) :
    ∃ E' : DistRd d → ContMetric d, IsStrongExpMetric d ξ Q E' ∧ IsLowerMedianOne d E' :=
  exists_lowerMedianOne_of hd hE (fun F => F (0, e₁ d)) (continuous_eval_const _).measurable
    (fun _ _ _ => rfl) fun g => (E g).apply_pos (HigherDimLFPP.e₁_ne_zero (by omega)).symm

/-- A strong assignment rescaled to opposite-face median one (`IsFaceMedianOne`). -/
theorem exists_isFaceMedianOne {ξ Q : ℝ} (hd : 2 ≤ d) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ Q E) :
    ∃ E' : DistRd d → ContMetric d, IsStrongExpMetric d ξ Q E' ∧ IsFaceMedianOne d E' :=
  exists_lowerMedianOne_of hd hE (faceDist d) (continuous_faceDist d).measurable
    (fun _ hc F => faceDist_smul d hc F) fun g => faceDist_pos (E g) (by omega)

end SmallParameterAllDim.F
