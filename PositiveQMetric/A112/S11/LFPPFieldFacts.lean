import PositiveQMetric.S11.LFPPFieldFacts
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.LFPPArray

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.LFPPFieldFacts` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly HigherDimLQGMetric

variable {p : Parameters} {ε : ℕ → Scale}

/-- SV-11.9's deterministic-vertex menu moments from (12.1), at a fixed centre, for levels shifted
by a finite `j₀`; geometric decay `C θ^j` with `θ = 2^(-β) < 1`. -/
theorem menu_momentA (I3 : S11PointMomentLFPP p) (I2 : S11Prop112A p ε) (x₀ : Fin p.d → ℚ) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ θ : ℝ≥0∞, θ < 1 ∧ ∃ j₀ : ℕ,
      ∀ j, ∀ v ∈ I2.menu x₀ (j + j₀), ∀ᶠ e in smallScales,
        ∫⁻ h, pointVal p e x₀ v h ^ q ∂fieldLaw p ≤ C * θ ^ j := by
  set X := HigherDimLFPP.ratPt x₀
  set Cm : ℝ := max I2.menuRadius 0 with hCm
  have hCm0 : 0 ≤ Cm := le_max_right _ _
  obtain ⟨q, β, C, δ₀, ε₀, hq, hβ, hC, hδ₀, hε₀, hmom⟩ := I3 (‖X‖ + Cm)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, Cm * (1 / 2 : ℝ) ^ j₀ ≤ δ₀ := by
    have ht : Tendsto (fun j : ℕ => Cm * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul Cm
    obtain ⟨j₀, hj⟩ := (ht.eventually (gt_mem_nhds hδ₀)).exists
    exact ⟨j₀, hj.le⟩
  refine ⟨q, hq, ENNReal.ofReal (C * (Cm * (1 / 2 : ℝ) ^ j₀) ^ β), ENNReal.ofReal_ne_top,
    ENNReal.ofReal ((1 / 2 : ℝ) ^ β), ?_, j₀, fun j v hv => ?_⟩
  · rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  set V := HigherDimLFPP.ratPt v
  have hclose : dist V X ≤ Cm * (1 / 2 : ℝ) ^ (j + j₀) :=
    (I2.menu_close x₀ (j + j₀) v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : (1 / 2 : ℝ) ^ (j + j₀) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hgeo : Cm * (1 / 2 : ℝ) ^ (j + j₀) ≤ Cm * (1 / 2 : ℝ) ^ j₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hCm0
  by_cases hVX : V = X
  · refine Eventually.of_forall fun e => le_trans (le_of_eq ?_) bot_le
    apply lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h => ?_)
    simp only [Pi.zero_apply]
    show ENNReal.ofReal ((prelimitMetric p e h).1 (X, V)) ^ q = 0
    rw [hVX, (prelimitMetric p e h).apply_self, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hq]
  have hdist : 0 < dist X V := dist_pos.mpr (Ne.symm hVX)
  have hpos : 0 < min (dist X V) ε₀ := lt_min hdist hε₀
  filter_upwards [smallScales_lt hpos] with e he
  have hXV : dist X V ≤ Cm * (1 / 2 : ℝ) ^ (j + j₀) := by rw [dist_comm]; exact hclose
  have hVn : ‖V‖ ≤ ‖X‖ + Cm := by
    have h1 := norm_sub_norm_le V X
    rw [← dist_eq_norm] at h1
    have h2 : Cm * (1 / 2 : ℝ) ^ (j + j₀) ≤ Cm := mul_le_of_le_one_right hCm0 hpow
    linarith
  have hb := hmom X V (le_add_of_nonneg_right hCm0) hVn
    hdist (hXV.trans (hgeo.trans hj₀)) e (he.trans_le (min_le_left _ _))
    (he.le.trans (min_le_right _ _))
  have heq : ∫⁻ h, pointVal p e x₀ v h ^ q ∂fieldLaw p =
      ∫⁻ h, normalizedLFPP p e h (X, V) ^ q ∂fieldLaw p := by
    simp only [pointVal_eq]
    rfl
  rw [heq]
  refine hb.trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : dist X V ^ β ≤ (Cm * (1 / 2 : ℝ) ^ (j + j₀)) ^ β :=
    Real.rpow_le_rpow dist_nonneg hXV hβ.le
  have h2 : (Cm * (1 / 2 : ℝ) ^ (j + j₀)) ^ β =
      (Cm * (1 / 2 : ℝ) ^ j₀) ^ β * ((1 / 2 : ℝ) ^ β) ^ j := by
    rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ j), ← mul_assoc,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm (by norm_num)]
  rw [mul_assoc, ← h2]
  exact mul_le_mul_of_nonneg_left h1 hC

end PositiveQMetric.S11

