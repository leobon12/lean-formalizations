import PositiveQMetric.S05.Inputs
import PositiveQMetric.Field.WhiteNoise

/-!
# The §2 point and band laws for the actual sharp field (F-0)

Discharges the inputs `CenterPointLawInput` and `CenterBandLawInput` used by
SV-05.14/15 for the actual sharp field of (2.1) built in F-0
(`PositiveQMetric.Field.WhiteNoise`): any family of continuous sharp versions
`H k` of `H_k = W(bandVector K 2^-k 1 ·)` satisfies
`H_m(z) ~ N(0, m log 2)` and `H_(m+j)(z) - H_m(z) ~ N(0, j log 2)` for every
deterministic `z` (white-noise isonormality, `IsWhiteNoise.hasLaw`, and the
band-vector inner products of `HigherDimLFPP.Field.BandVec`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric

/-- `‖bandVec K 2^-t 1 z‖² = t log 2`. -/
theorem norm_sharp_bandVec_sq {d : ℕ} (K : NoiseKernel d) (t : ℝ≥0) (z : Space d) :
    ‖HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 z‖ ^ 2 = t * Real.log 2 := by
  rw [HigherDimLFPP.norm_bandVec_sq K.2 (dyadicScale t).2 (dyadicScale_le_one t),
    ← log_inv_dyadicScale t]

/-- Nested sharp bands: `⟨bandVec 2^-(t') 1 z, bandVec 2^-t 1 z⟩ = t log 2` for `t ≤ t'`. -/
theorem inner_sharp_bandVec {d : ℕ} (K : NoiseKernel d) {t t' : ℝ≥0} (htt : t ≤ t')
    (z : Space d) :
    inner ℝ (HigherDimLFPP.bandVec K.1 (dyadicScale t').1 1 z)
      (HigherDimLFPP.bandVec K.1 (dyadicScale t).1 1 z) = t * Real.log 2 := by
  have hle : (dyadicScale t').1 ≤ (dyadicScale t).1 := by
    simp only [dyadicScale]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast htt))
  rw [← norm_sharp_bandVec_sq K t z, ← real_inner_self_eq_norm_sq,
    HigherDimLFPP.inner_bandVec K.2 (dyadicScale t').2 (dyadicScale t).2,
    HigherDimLFPP.inner_bandVec K.2 (dyadicScale t).2 (dyadicScale t).2, max_eq_right hle,
    max_self]

/-- **`CenterPointLawInput` for the F-0 sharp field.** -/
theorem centerPointLaw_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) :
    CenterPointLawInput P H := by
  intro z m
  have h := hW.hasLaw (ι := Unit) (fun _ => HigherDimLFPP.bandVec K.1 (dyadicScale m).1 1 z)
    (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul] at h
  rw [norm_sharp_bandVec_sq] at h
  exact h.congr ((hH m).ae_eq z)

/-- **`CenterBandLawInput` for the F-0 sharp field.** -/
theorem centerBandLaw_sharp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) :
    CenterBandLawInput P H := by
  intro z m j
  set f₁ := HigherDimLFPP.bandVec K.1 (dyadicScale ((m + j : ℕ) : ℝ≥0)).1 1 z
  set f₂ := HigherDimLFPP.bandVec K.1 (dyadicScale (m : ℝ≥0)).1 1 z
  have h := hW.hasLaw (ι := Fin 2) ![f₁, f₂] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, neg_one_mul, one_smul, neg_smul, ← sub_eq_add_neg] at h
  have hnorm : ‖f₁ - f₂‖ ^ 2 = (j : ℝ) * Real.log 2 := by
    rw [norm_sub_sq_real, norm_sharp_bandVec_sq, norm_sharp_bandVec_sq,
      inner_sharp_bandVec K (by exact_mod_cast Nat.le_add_right m j)]
    push_cast
    ring
  rw [hnorm] at h
  refine h.congr ?_
  filter_upwards [(hH (m + j)).ae_eq z, (hH m).ae_eq z] with ω h1 h2
  rw [h1, h2]

end PositiveQMetric

#print axioms PositiveQMetric.centerPointLaw_sharp
#print axioms PositiveQMetric.centerBandLaw_sharp
