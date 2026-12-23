import NonposCharge.Proofs.S15PinLev
import NonposCharge.Proofs.S15AtoQua
import NonposCharge.Proofs.S15EpiCross
import NonposCharge.Proofs.S15ScaLev

/-!
# Lemma 15.22 (`lem:med`): the two normalizers

`𝔞_ε / a_t` is the lower median of `a_t⁻¹ D_{h^p_t}(C_ρ,S_{2ρ})`. This variable converges in probability to `D_{h^p}(C_ρ,S_{2ρ})` (Lemma 15.17), which has only one median (Lemma 15.20), so the medians converge (Lemma 15.21).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The crossing of `a_t⁻¹ D_{h^p_t}` is `a_t⁻¹` times the crossing of `D_{h^p_t}`. -/
theorem crossT_approxP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) {ξ : ℝ} (hξ : 0 < ξ) (ε a b : ℝ) (ω : Ω) :
    crossT (S.approxP pin ξ ε ω) a b = ENNReal.ofReal (S.a ξ (cutT ε))⁻¹ * crossT (S.distE pin ξ ε ω) a b :=
  setDist_mul _ (ENNReal.ofReal_pos.2 (inv_a_pos hξ S _)).ne' ENNReal.ofReal_ne_top _ _ _

/-- `𝔞_ε / a_t` is the lower median of the crossing of `a_t⁻¹ D_{h^p_t}`. -/
theorem ofReal_aeps_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (ε : ℝ) :
    lowerMed P (fun ω => crossT (S.approxP pin ξ ε ω) ρ (2 * ρ)) = ENNReal.ofReal (S.aeps pin ρ ξ ε / S.a ξ (cutT ε)) := by
  have h1 := inv_a_pos hξ S (cutT ε)
  simp only [crossT_approxP S pin hξ]
  rw [lowerMed_mul (ENNReal.ofReal_pos.2 h1).ne' ENNReal.ofReal_ne_top, ← S.ofReal_aeps pin hρ, ← ENNReal.ofReal_mul h1.le, div_eq_inv_mul]

/-- **Lemma 15.22** (`lem:med`). -/
theorem normalizer_ratio (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsContactLimit K ξ D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < lowerMed P (fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ)) ∧ lowerMed P (fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ)) < ∞ ∧
      Tendsto (fun ε : ℝ => S.aeps pin ρ ξ ε / S.a ξ (cutT ε)) (𝓝[>] 0) (𝓝 (lowerMed P (fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ))).toReal) := by
  have := S.isProbabilityMeasure
  have hs := hD.1.1
  have hρ' : ρ < 2 * ρ := by linarith
  have hX : Measurable fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ) := ((measurable_crossT ρ (2 * ρ)).comp hs.measurable).comp (S.measurable_hp pin)
  have hc := (crossing_pos_finite hd hξ hs S pin).1 ρ (2 * ρ) hρ hρ'
  have h1 := lowerMed_lt_top (P := P) (hc.mono fun _ h => h.2)
  refine ⟨lowerMed_pos hX (hc.mono fun _ h => h.1), h1, ?_⟩
  have hu := crossing_unique_quantile hd hξ hs S pin hρ hρ' (τ := 2⁻¹) (by simp) (ENNReal.inv_lt_one.2 (by norm_num))
  have h2 := lowerMed_tendsto hX ((crossing_convergence hd hξ hD S pin).1 ρ (2 * ρ) hρ hρ') fun m hm => hu.unique hm (isQuantileOf_lowerMed hX)
  refine ((ENNReal.tendsto_toReal h1.ne).comp h2).congr fun ε => ?_
  simp only [Function.comp_apply]
  rw [ofReal_aeps_div S pin hρ hξ, ENNReal.toReal_ofReal (div_pos (S.aeps_pos pin hρ ξ ε) (S.a_pos hξ _)).le]

end NonposCharge.Proofs
