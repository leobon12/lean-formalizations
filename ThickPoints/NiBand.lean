import ThickPoints.NiColour
import ThickPoints.SkelX
import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckMeas
import HigherDimLFPP.Field.SymmetryLaw

/-!
# The bands under isometries and change of sign

If `H` is a band of `W`, then `x ↦ -H(x₀ + O x)` is a band, for the same `s, t`, of another white noise on the same space (`isBand_flip`). So every statement for all models holds for both at once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (scaleKernel bandKernel bandVec IsBandVersion simFun simST simL2 simL2ᵢ)

namespace ThickPoints.Ni

variable {d : ℕ} {K : Space d → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The library's `simFun_bandKernel` for a kernel which is only radial. -/
theorem simFun_bandKernel (hK : IsBandKernel K) (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Space d) :
    simFun O x₀ r (bandKernel K (a / r) (b / r) z) = bandKernel K a b (x₀ + r • O z) := by
  funext p
  obtain ⟨t, y⟩ := p
  have hmem : r⁻¹ * t ∈ Ioo (a / r) (b / r) ↔ t ∈ Ioo a b := by
    simp only [mem_Ioo, inv_mul_eq_div, div_lt_div_iff_of_pos_right hr]
  simp only [simFun, simST, bandKernel]
  by_cases ht : t ∈ Ioo a b
  · have ht0 : 0 < t := lt_trans ha ht.1
    rw [indicator_of_mem (hmem.2 ht), indicator_of_mem ht]
    simp only [scaleKernel]
    rw [HigherDimLFPP.simST_arg O x₀ z y hr.ne', hK.radial _ _ (O.symm.norm_map (t⁻¹ • (x₀ + r • O z - y))),
      Real.mul_rpow (inv_nonneg.2 hr.le) ht0.le, ← mul_assoc, ← mul_assoc, HigherDimLFPP.sim_rpow_mul_inv_rpow hr, one_mul]
  · rw [indicator_of_notMem (fun h => ht (hmem.1 h)), indicator_of_notMem ht, mul_zero]

theorem bandVec_sim (hK : IsBandKernel K) (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Space d) :
    bandVec K a b (x₀ + r • O z) = simL2 O x₀ hr (bandVec K (a / r) (b / r) z) := by
  apply Lp.ext
  filter_upwards [ST.coeFn_bandVec hK ha b (x₀ + r • O z), HigherDimLFPP.coeFn_simL2 O x₀ hr (bandVec K (a / r) (b / r) z),
    HigherDimLFPP.simFun_congr O x₀ hr (ST.coeFn_bandVec hK (div_pos ha hr) (b / r) z)] with p h1 h2 h3
  rw [h1, h2, h3, simFun_bandKernel hK O x₀ hr ha b z]

/-- The white noise of the reflected and turned bands. -/
def flipNoise (W : WhiteNoiseIndex d → Ω → ℝ) (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) : WhiteNoiseIndex d → Ω → ℝ :=
  fun f => W (simL2 O x₀ one_pos (-f))

theorem isWhiteNoise_flip (hW : IsWhiteNoise P W) (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) : IsWhiteNoise P (flipNoise W O x₀) :=
  hW.comp_linearIsometryEquiv ((LinearIsometryEquiv.neg ℝ).trans (simL2 O x₀ one_pos))

theorem isBand_flip (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {s t : ℝ} {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H) (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) :
    IsBand P (flipNoise W O x₀) K s t fun x ω => -H (x₀ + O x) ω where
  continuous ω := ((hH.continuous ω).comp (continuous_const.add O.continuous)).neg
  measurable z := (hH.measurable _).neg
  ae_eq z := by
    have h := bandVec_sim hK O x₀ one_pos (Real.rpow_pos_of_pos two_pos (-t)) ((2 : ℝ) ^ (-s)) z
    rw [div_one, div_one, one_smul] at h
    filter_upwards [hH.ae_eq (x₀ + O z), hW.smul_ae (-1) (simL2 O x₀ one_pos (bandVec K ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) z))] with ω h1 h2
    rw [h1, h, flipNoise, map_neg, ← neg_one_smul ℝ (simL2 O x₀ one_pos _), h2, neg_one_mul]

theorem isBandSequence_flip (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H) (O : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) :
    IsBandSequence P (flipNoise W O x₀) K fun n x ω => -H n (x₀ + O x) ω := fun n => isBand_flip hK hW (hH n) O x₀

end ThickPoints.Ni
