import PositiveQMetric.S13.B_Inputs
import PositiveQMetric.S13.InverseMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# SV-13.15: all inverse crossing moments

Paper Lemma 13.2, text lines 2843–2845 (PDF p. 53). We reuse the generic
ConformalDimension tail-to-moment lemma, not its finite-metric tail theorem.
Scale/location uniformity uses equality in law. The smooth/fine factors are
allowed to be dependent.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S13

/-- The unit crossing has every inverse moment, by the forward worker's
checked scalar tail-integration provider. No metric-carrier conversion occurs. -/
theorem inverse_moments_of_loglog_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞)
    (h14 : SV13_14Input P X) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, (X ω)⁻¹ ^ p ∂P) < ⊤ := by
  obtain ⟨c, C, hc, hC, htail⟩ := h14
  obtain ⟨M, hM, hbound⟩ := inverse_moments_of_log_square_tail P X hc hC htail p hp
  exact hbound.trans_lt hM

/-- Equality in law of the normalized crossing transports each inverse
moment. Positivity/finiteness is required only of the normalizing factor. -/
theorem normalized_inverse_moment_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ≥0∞) (u : Ω → ℝ)
    (hu : ∀ ω, 0 < u ω)
    (hlaw : IdentDistrib (fun ω => X ω / ENNReal.ofReal (u ω)) Y P P)
    (p : ℝ) :
    (∫⁻ ω, (ENNReal.ofReal (u ω) / X ω) ^ p ∂P) =
      ∫⁻ ω, (Y ω)⁻¹ ^ p ∂P := by
  calc
    _ = ∫⁻ ω, ((X ω / ENNReal.ofReal (u ω))⁻¹) ^ p ∂P := by
      apply lintegral_congr
      intro ω
      rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_pos.mpr (hu ω)).ne')]
    _ = _ := (hlaw.inv.comp (measurable_id.pow_const p)).lintegral_eq

/-- A smooth Weyl comparison transports inverse moments to the fine field
by integral Hölder. No independence of either random factor is used. -/
theorem fine_inverse_moment_of_smooth_comparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y A : Ω → ℝ≥0∞) (hXm : AEMeasurable X P)
    (hA : Lemma21SmoothInput P A)
    (hcomp : ∀ᵐ ω ∂P, X ω ≤ A ω * Y ω)
    {p : ℝ} (hp : 0 < p)
    (hX : (∫⁻ ω, (X ω)⁻¹ ^ (2 * p) ∂P) < ⊤) :
    (∫⁻ ω, (Y ω)⁻¹ ^ p ∂P) < ⊤ := by
  have hbound : ∀ᵐ ω ∂P, (Y ω)⁻¹ ≤ A ω * (X ω)⁻¹ := by
    filter_upwards [hcomp] with ω hω
    have hi := mul_le_mul' (le_refl (A ω)) (ENNReal.inv_le_inv.mpr hω)
    rw [ENNReal.mul_inv (Or.inl (hA.2.1 ω).1.ne') (Or.inl (hA.2.1 ω).2.ne),
      ← mul_assoc, ENNReal.mul_inv_cancel (hA.2.1 ω).1.ne' (hA.2.1 ω).2.ne,
      one_mul] at hi
    exact hi
  have hAi : (∫⁻ ω, (A ω ^ p) ^ (2 : ℝ) ∂P) < ⊤ := by
    simpa only [← ENNReal.rpow_mul, mul_comm p 2] using hA.2.2 (2 * p) (by positivity)
  have hXi : (∫⁻ ω, ((X ω)⁻¹ ^ p) ^ (2 : ℝ) ∂P) < ⊤ := by
    simpa only [← ENNReal.rpow_mul, mul_comm p 2] using hX
  calc
    (∫⁻ ω, (Y ω)⁻¹ ^ p ∂P) ≤ ∫⁻ ω, (A ω * (X ω)⁻¹) ^ p ∂P :=
      lintegral_mono_ae (hbound.mono fun ω hω => ENNReal.rpow_le_rpow hω hp.le)
    _ = ∫⁻ ω, A ω ^ p * (X ω)⁻¹ ^ p ∂P := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    _ ≤ (∫⁻ ω, (A ω ^ p) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ((X ω)⁻¹ ^ p) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
        (hA.1.pow_const p) (hXm.inv.pow_const p)
    _ < ⊤ := ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hAi.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hXi.ne)

/-- SV-13.15, base family alone: every normalized inverse crossing moment,
uniformly in positive real scale and center, from the exact SV-13.14 tail and
the SV-13.6 normalized law. No fine-field input is needed for this half. -/
theorem baseInverseMoments_of_lowerTail {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (ξ Q a b : ℝ)
    (h14 : SV13_14Input P (fun ω => cross (D (h ω)).toExtMetric 0 a b))
    (h6 : SV13_6LawInput P D h ξ Q a b) :
    ∀ p : ℝ, 0 < p → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ r : Scale, ∀ z : Space d,
        ∫⁻ ω, (ENNReal.ofReal (crossingUnit ξ Q (h ω) r z) /
          cross (D (h ω)).toExtMetric z (a * r.1) (b * r.1)) ^ p ∂P ≤ C := by
  intro p hp
  refine ⟨∫⁻ ω, (cross (D (h ω)).toExtMetric 0 a b)⁻¹ ^ p ∂P,
    inverse_moments_of_loglog_tail P _ h14 hp, ?_⟩
  intro r z
  exact le_of_eq (normalized_inverse_moment_eq P _ _
    (fun ω => crossingUnit ξ Q (h ω) r z)
    (fun ω => HigherDimLQGMetric.sNorm_pos ξ Q (h ω) r.2 z) (h6 r z) p)

/-- SV-13.15: both uniform inverse-moment families, from the exact earlier
tail, normalized laws, and local smooth Weyl comparison. These remain named
conditional inputs until their producers are connected. -/
theorem inverseMoments_of_lowerTail_and_scale_inputs {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Distribution d → LSCMetric (Space d)) (h : Ω → Distribution d)
    (fine : Scale → Ω → Distribution d) (ξ Q a b : ℝ) (A : Ω → ℝ≥0∞)
    (h14 : SV13_14Input P (fun ω => cross (D (h ω)).toExtMetric 0 a b))
    (h6 : SV13_6LawInput P D h ξ Q a b)
    (h12 : SV13_12LawInput P D fine ξ Q a b)
    (hA : Lemma21SmoothInput P A)
    (hcomp : SV13_11FineComparisonInput P D h fine A a b) :
    SV13_15Input P D h fine ξ Q a b := by
  have hXm := (h6 ⟨1, one_pos⟩ 0).aemeasurable_snd
  constructor
  · exact baseInverseMoments_of_lowerTail P D h ξ Q a b h14 h6
  · intro p hp
    have hfin := fine_inverse_moment_of_smooth_comparison P _ _ A hXm hA hcomp hp
      (inverse_moments_of_loglog_tail P _ h14 (by positivity : 0 < 2 * p))
    refine ⟨∫⁻ ω, (cross (D (fine ⟨1, one_pos⟩ ω)).toExtMetric 0 a b)⁻¹ ^ p ∂P,
      hfin, ?_⟩
    intro s z
    exact le_of_eq (normalized_inverse_moment_eq P _ _ (fun _ => s.1 ^ (ξ * Q))
      (fun _ => Real.rpow_pos_of_pos s.2 (ξ * Q)) (h12 s z) p)

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.inverse_moments_of_loglog_tail
#print axioms PositiveQMetric.S13.fine_inverse_moment_of_smooth_comparison
#print axioms PositiveQMetric.S13.baseInverseMoments_of_lowerTail
#print axioms PositiveQMetric.S13.inverseMoments_of_lowerTail_and_scale_inputs
