import NonposCharge.Proofs.S13ResSym
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The decay of the inverse transform of `Ψ̂` (for Lemma 13.1(a))
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set FourierTransform
open PositiveQMetric HigherDimLQGMetric
open scoped ContDiff Nat

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- The dominating function. -/
def ww (v : Space d) : ℝ := (1 + ‖v‖⁻¹) * ((1 + ‖v‖) ^ (d + 1))⁻¹

omit [NeZero d] in
theorem integrable_pow_inv : Integrable fun v : Space d => ((1 + ‖v‖) ^ (d + 1))⁻¹ := by
  have h := integrable_one_add_norm (E := Space d) (μ := volume) (r := (d : ℝ) + 1) (by simp)
  refine h.congr (Eventually.of_forall fun v => ?_)
  beta_reduce
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]

omit [NeZero d] in
theorem integrable_ww (hd : 2 ≤ d) : Integrable (ww : Space d → ℝ) := by
  have h1 := integrable_pow_inv (d := d)
  have hm : AEStronglyMeasurable (ww : Space d → ℝ) volume := by unfold ww; fun_prop
  have hball : IntegrableOn (ww : Space d → ℝ) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 2) (α := 1) (by simp; omega) (by simp; omega) ?_ hm
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Space d))] with v hv0 hv
    have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hv1 : ‖v‖ < 1 := by simpa using hv
    rw [ww, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    have h2 : 1 ≤ ‖v‖⁻¹ := (one_le_inv₀ hv0').2 hv1.le
    have h3 : ((1 + ‖v‖) ^ (d + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    calc (1 + ‖v‖⁻¹) * ((1 + ‖v‖) ^ (d + 1))⁻¹ ≤ (1 + ‖v‖⁻¹) * 1 := by gcongr
      _ ≤ _ := by linarith
  have hc : IntegrableOn (ww : Space d → ℝ) (Metric.ball 0 1)ᶜ := by
    refine (h1.const_mul 2).integrableOn.mono' hm.restrict ((ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun v hv => ?_))
    have hv1 : 1 ≤ ‖v‖ := by simpa using hv
    rw [ww, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
    gcongr; linarith
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space d) 1)]
  exact hball.union hc

theorem ae_ne_zero_space : ∀ᵐ v : Space d, v ≠ 0 := by
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using NeZero.pos d)
  exact compl_mem_ae_iff.2 (measure_singleton (0 : Space d))

/-- The regularized symbol, complex. -/
def mc (ε : ℝ) (ζ : Space d) : ℂ := (me K ε ζ : ℂ)

theorem contDiff_mc {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (mc K ε) := Complex.ofRealCLM.contDiff.comp (contDiff_me K hε)

theorem exists_mc_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ v : Space d, v ≠ 0 → ∀ p ≤ k, ∀ i ≤ d + 1,
    ‖v‖ ^ p * ‖iteratedFDeriv ℝ i (mc K ε) v‖ ≤ C * ww v := by
  obtain ⟨C, hC0, hC⟩ := exists_me_bound K (k + d + 1)
  refine ⟨C, hC0, fun ε hε v hv p hp i hi => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ i (mc K ε) v‖ = ‖iteratedFDeriv ℝ i (me K ε) v‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (contDiff_me K hε).contDiffAt (by exact_mod_cast le_top)
  have h2 := hC ε hε v i hi
  rw [h1]
  set X := ‖iteratedFDeriv ℝ i (me K ε) v‖
  have hX : 0 ≤ X := norm_nonneg _
  have hs : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hr := norm_le_ne ε v
  set r := ne ε v
  set s := ‖v‖
  have hr0 : 0 < r := hs.trans_le hr
  have h3 : (1 + r) ^ (k + d + 1) * X ≤ C * (1 + s⁻¹) := by
    have h4 : (1 + r) ^ (k + d + 1) * X ≤ C * (1 + r⁻¹) := by
      have : (1 + r) ^ (k + d + 1) * X * r ≤ C * (1 + r⁻¹) * r := by
        calc _ = (1 + r) ^ (k + d + 1) * r * X := by ring
          _ ≤ C * (1 + r) := h2
          _ = _ := by field_simp; ring
      exact le_of_mul_le_mul_right this hr0
    exact h4.trans (by gcongr)
  have h5 : s ^ p * (1 + s) ^ (d + 1) ≤ (1 + r) ^ (k + d + 1) := by
    calc s ^ p * (1 + s) ^ (d + 1) ≤ (1 + r) ^ p * (1 + r) ^ (d + 1) := by gcongr; linarith
      _ ≤ (1 + r) ^ k * (1 + r) ^ (d + 1) := by gcongr; linarith
      _ = _ := by ring
  rw [ww, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc s ^ p * X * (1 + s) ^ (d + 1) = (s ^ p * (1 + s) ^ (d + 1)) * X := by ring
    _ ≤ (1 + r) ^ (k + d + 1) * X := by gcongr
    _ ≤ _ := h3

/-- Uniform decay of the transforms of the regularized symbols. -/
theorem exists_fourier_mc_bound (hd : 2 ≤ d) (k n : ℕ) (hn : n ≤ d + 1) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ w : Space d, ‖w‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕 (mc K ε)) w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_mc_bound K k
  have hw := integrable_ww (d := d) hd
  have hae : ∀ᵐ v : Space d, v ≠ 0 := ae_ne_zero_space
  have hi : ∀ ε : ℝ, 0 < ε → ∀ p i : ℕ, p ≤ k → i ≤ d + 1 → Integrable (fun v => ‖v‖ ^ p * ‖iteratedFDeriv ℝ i (mc K ε) v‖) := fun ε hε p i hp hi =>
    (hw.const_mul C).mono' ((continuous_norm.pow p).mul ((contDiff_mc K hε).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).aestronglyMeasurable
      (by filter_upwards [hae] with v hv; rw [Real.norm_of_nonneg (by positivity)]; exact hC ε hε v hv p hp i hi)
  refine ⟨(2 * Real.pi) ^ k * (2 * k + 2) ^ n * ∑ _p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1), ∫ v : Space d, C * ww v, fun ε hε w => ?_⟩
  refine (Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := k) (N := (d + 1 : ℕ)) ((contDiff_mc K hε).of_le (by exact_mod_cast le_top))
    (fun p i hp hi' => hi ε hε p i (by exact_mod_cast hp) (by exact_mod_cast hi')) le_rfl (by exact_mod_cast hn) w).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity)
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  have h3 := Finset.mem_range.1 h1
  have h4 := Finset.mem_range.1 h2
  exact integral_mono_ae (hi ε hε _ _ (by omega) (by omega)) (hw.const_mul C) (by filter_upwards [hae] with v hv; exact hC ε hε v hv _ (by omega) _ (by omega))

end NonposCharge.Proofs.S13Res
