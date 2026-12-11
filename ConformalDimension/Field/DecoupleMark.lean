import ConformalDimension.Field.DecoupleScale
import ConformalDimension.Field.DecoupleGap

/-!
# The mark annulus and the consumer form of residual decoupling (blueprint B §B0, §B5, §B6–B8, packet PB6)

**Named constants for part A's mark** (blueprint B §B0 with `s_K = 1`, ruling C11): the mark annulus
`A = {6 ≤ ‖x‖ ≤ 12}` (`markInner`, `markOuter`; inner radius `6 > 2e s_K`), its enlargement
`A⁺ = {6/e ≤ ‖x‖ ≤ 12e}` (`markPlusInner`, `markPlusOuter`), the doubly enlarged annulus `A⁺⁺ = e^{[0,1]} A⁺ =
{6/e ≤ ‖x‖ ≤ 12e²}` (`markPlusPlusOuter`, used by B6.3 and B8 Step 6), and the fine cutoff ratio `r₀ = 1/4`
(`fineCutoff`; `2 s_K r₀ = 1/2 < c_A/e² = 6/e²`). The separation `decSep` for these constants is `≤ 4` for `A⁺`
(`decSep_markPlus_le`) and `≤ 5` for `A⁺⁺` (`decSep_markPlusPlus_le`).

**Consumer form of B5.4** (`residual_decoupling_dilate`): functionals `F̂_i` of distributions on the BASE annulus
`{ρ₁ ≤ ‖x‖ ≤ ρ₂}` composed with the dilations `g ↦ g(e^{t_i} ·)`:
`E ∏ F̂_i(G(e^{t_i}·)) ≤ C^{|s|} ∏ (E F̂_i(G^f_0)^r)^{1/r}` under the almost-sure Weyl hypothesis
`F̂_i(G(e^{t_i}·)) ≤ e^{ξ sup_{A_i}|G^c_{t_i}|} F̂_i(G^f_{t_i}(e^{t_i}·))` (B5.1(c) identifies the laws on the right);
`residual_decoupling_residualLaw`: the left side as an integral against `μ_G = residualLaw d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)
open ConformalDimension.Radial (distDilate)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The mark annulus (named constants) -/

/-- Inner radius `c_A = 6` of the mark annulus `A` (`> 2e s_K`, `s_K = 1`). -/
def markInner : ℝ := 6

/-- Outer radius `C_A = 12` of the mark annulus `A`. -/
def markOuter : ℝ := 12

/-- Inner radius `c_A/e` of the enlargement `A⁺`. -/
def markPlusInner : ℝ := markInner / Real.exp 1

/-- Outer radius `e C_A` of the enlargement `A⁺`. -/
def markPlusOuter : ℝ := markOuter * Real.exp 1

/-- Outer radius `e² C_A` of the doubly enlarged annulus `A⁺⁺ = e^{[0,1]} A⁺` (inner radius `markPlusInner`). -/
def markPlusPlusOuter : ℝ := markOuter * Real.exp 2

/-- The fine cutoff ratio `r₀ = 1/4` (the fine field of scale `t` uses the noise below `r₀ e^t`). -/
def fineCutoff : ℝ := 1 / 4

theorem fineCutoff_pos : 0 < fineCutoff := by unfold fineCutoff; norm_num

theorem exp_one_bounds : 2.7182818283 < Real.exp 1 ∧ Real.exp 1 < 2.7182818286 :=
  ⟨Real.exp_one_gt_d9, Real.exp_one_lt_d9⟩

theorem markPlusOuter_pos : 0 < markPlusOuter := by unfold markPlusOuter markOuter; positivity

theorem markPlusPlusOuter_pos : 0 < markPlusPlusOuter := by unfold markPlusPlusOuter markOuter; positivity

/-- `2 s_K r₀ ≤ c_A/e` (needed for B5.1). -/
theorem two_mul_fineCutoff_le_markPlusInner : 2 * fineCutoff ≤ markPlusInner := by
  unfold fineCutoff markPlusInner markInner
  rw [le_div_iff₀ (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

/-- The blueprint's condition `2 s_K r₀ < c_A / e²` holds for the named constants. -/
theorem two_mul_fineCutoff_lt_markInner_div_exp_two : 2 * fineCutoff < markInner / Real.exp 2 := by
  unfold fineCutoff markInner
  rw [lt_div_iff₀ (Real.exp_pos 2), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]

/-- `A ⊆ A⁺`. -/
theorem markPlusInner_le_markInner : markPlusInner ≤ markInner := by
  unfold markPlusInner markInner
  rw [div_le_iff₀ (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

theorem markOuter_le_markPlusOuter : markOuter ≤ markPlusOuter := by
  unfold markPlusOuter markOuter
  linarith [Real.exp_one_gt_d9]

theorem markPlusOuter_le_markPlusPlusOuter : markPlusOuter ≤ markPlusPlusOuter := by
  unfold markPlusOuter markPlusPlusOuter markOuter
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

/-- The separation of B5.4 for `A⁺` and `r₀ = 1/4` is at most `4`. -/
theorem decSep_markPlus_le : decSep markPlusInner markPlusOuter fineCutoff ≤ 4 := by
  refine max_le (by norm_num) ?_
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hden : 0 < markPlusInner - fineCutoff := by
    unfold markPlusInner markInner fineCutoff
    rw [sub_pos, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  rw [Real.log_le_iff_le_exp (div_pos (by unfold markPlusOuter markOuter fineCutoff; positivity) hden),
    div_le_iff₀ hden]
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
    have h2 : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h4' : (54 : ℝ) < (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by nlinarith
    linarith [show Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 =
      (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) by ring]
  have hpi : markPlusInner * Real.exp 1 = 6 := by
    unfold markPlusInner markInner; field_simp
  unfold markPlusOuter markOuter fineCutoff
  have hmi : markPlusInner ≥ 2.2 := by
    unfold markPlusInner markInner
    rw [ge_iff_le, le_div_iff₀ (Real.exp_pos 1)]
    linarith
  nlinarith

/-- The separation of B5.4 for `A⁺⁺` and `r₀ = 1/4` is at most `5`. -/
theorem decSep_markPlusPlus_le : decSep markPlusInner markPlusPlusOuter fineCutoff ≤ 5 := by
  refine max_le (by norm_num) ?_
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hden : 0 < markPlusInner - fineCutoff := by
    unfold markPlusInner markInner fineCutoff
    rw [sub_pos, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [Real.log_le_iff_le_exp (div_pos (by unfold markPlusPlusOuter markOuter fineCutoff; positivity) hden),
    div_le_iff₀ hden]
  have h5 : (140 : ℝ) ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
    have h2 : (7.38 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h4' : (54 : ℝ) < (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by nlinarith
    have h5' : (140 : ℝ) < (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) * Real.exp 1 := by nlinarith
    linarith [show Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 =
      (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) * Real.exp 1 by ring]
  have hmi : markPlusInner ≥ 2.2 := by
    unfold markPlusInner markInner
    rw [ge_iff_le, le_div_iff₀ (Real.exp_pos 1)]
    linarith
  unfold markPlusPlusOuter markOuter fineCutoff
  rw [he2']
  nlinarith

/-! ## Dilations and the pairing σ-algebras -/

theorem tsupport_dilTest_subset (s : ℝ) (φ : TestRd d) :
    tsupport (dilTest s φ : Rd d → ℝ) ⊆ (fun x => Real.exp (-s) • x) ⁻¹' tsupport (φ : Rd d → ℝ) := by
  have e : (dilTest s φ : Rd d → ℝ) = (φ : Rd d → ℝ) ∘ fun x => Real.exp (-s) • x := funext fun x => dilTest_apply s φ x
  rw [e]
  exact tsupport_comp_subset_preimage _ (continuous_const_smul _)

theorem preimage_closedAnnulus (s ρ₁ ρ₂ : ℝ) :
    (fun x : Rd d => Real.exp (-s) • x) ⁻¹' closedAnnulus ρ₁ ρ₂ =
      closedAnnulus (ρ₁ * Real.exp s) (ρ₂ * Real.exp s) := by
  ext x
  have hp := Real.exp_pos s
  have e : ‖Real.exp (-s) • x‖ = (Real.exp s)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  show (ρ₁ ≤ ‖Real.exp (-s) • x‖ ∧ ‖Real.exp (-s) • x‖ ≤ ρ₂) ↔
    (ρ₁ * Real.exp s ≤ ‖x‖ ∧ ‖x‖ ≤ ρ₂ * Real.exp s)
  rw [e, le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp, mul_comm (Real.exp s), mul_comm (Real.exp s)]

/-- `g ↦ g(e^s ·)` maps the pairings with tests supported in `(e^{-s} ·)⁻¹' V` to those supported in `V`. -/
theorem measurable_distDilate_fieldSigmaOn (s : ℝ) (V : Set (Rd d)) :
    Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) ((fun x => Real.exp (-s) • x) ⁻¹' V),
      HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) V] (distDilate s) := by
  refine Measurable.of_comap_le ?_
  rw [HigherDimLQGMetric.fieldSigmaOn, MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun ψ => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have hψ : tsupport (dilTest s ψ.1 : Rd d → ℝ) ⊆ (fun x => Real.exp (-s) • x) ⁻¹' V :=
    (tsupport_dilTest_subset s ψ.1).trans (preimage_mono ψ.2)
  have hc : Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) ((fun x => Real.exp (-s) • x) ⁻¹' V),
      MeasurableSpace.pi] fun (g : DistRd d) (ψ' : TestsIn ((fun x => Real.exp (-s) • x) ⁻¹' V)) => g ψ'.1 := by
    rw [HigherDimLQGMetric.fieldSigmaOn]
    exact comap_measurable _
  have h : Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) ((fun x => Real.exp (-s) • x) ⁻¹' V)]
      fun g : DistRd d => g (dilTest s ψ.1) :=
    (measurable_pi_apply (⟨dilTest s ψ.1, hψ⟩ : TestsIn ((fun x => Real.exp (-s) • x) ⁻¹' V))).comp hc
  have e : (fun g : DistRd d => (fun (g : DistRd d) (ψ : TestsIn V) => g ψ.1) (distDilate s g) ψ) =
      fun g => (Real.exp s ^ d)⁻¹ * g (dilTest s ψ.1) := funext fun g => Radial.distDilate_apply s g ψ.1
  simp only [Function.comp_def]
  rw [e]
  exact h.const_mul _

/-! ## The consumer form of B5.4 -/

/-- **Proposition B5.4, consumer form**: functionals `F̂_i ≥ 0` of distributions, measurable for the pairings with
tests supported in the base annulus `{ρ₁ ≤ ‖x‖ ≤ ρ₂}`, applied to `G(e^{t_i} ·)`. If almost surely
`F̂_i(G(e^{t_i}·)) ≤ e^{ξ sup_{A_i} |G^c_{t_i}|} F̂_i(G^f_{t_i}(e^{t_i}·))` for all `i ∈ s` (`A_i = e^{t_i} A`) and
the scales are pairwise `decSep ρ₁ ρ₂ r₀`-separated, then
`E ∏ F̂_i(G(e^{t_i}·)) ≤ C^{|s|} ∏ (E F̂_i(G^f_0)^r)^{1/r}`, `C = decConst d ξ r ρ₂ r₀`, `G^f_0 = fineField P W r₀`. -/
theorem residual_decoupling_dilate [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ} (hr₀ : 0 < r₀)
    (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → decSep ρ₁ ρ₂ r₀ ≤ |t i - t j|) (F : ι → DistRd d → ℝ≥0∞)
    (hFm : ∀ i ∈ s, Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g) (closedAnnulus ρ₁ ρ₂)] (F i))
    (hFae : ∀ᵐ ω ∂P, ∀ i ∈ s, F i (distDilate (t i) (residual P W ω)) ≤ ENNReal.ofReal (Real.exp (ξ *
      supAbs (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) *
        F i (distDilate (t i) (fineField P W (r₀ * Real.exp (t i)) ω))) :
    ∫⁻ ω, ∏ i ∈ s, F i (distDilate (t i) (residual P W ω)) ∂P ≤
      ENNReal.ofReal (decConst d ξ r ρ₂ r₀) ^ s.card * ∏ i ∈ s, (∫⁻ ω, F i (fineField P W r₀ ω) ^ r ∂P) ^ (1 / r) := by
  have hFm' : ∀ i ∈ s, Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g)
      (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] fun g => F i (distDilate (t i) g) := by
    intro i hi
    have h := measurable_distDilate_fieldSigmaOn (d := d) (t i) (closedAnnulus ρ₁ ρ₂)
    rw [preimage_closedAnnulus] at h
    exact (hFm i hi).comp h
  have h := residual_decoupling hW hr₀ hρ₁ hρ₂ hξ hr s hsep (fun i g => F i (distDilate (t i) g)) hFm' hFae
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  congr 1
  have hV : closedAnnulus (d := d) ρ₁ ρ₂ ⊆ {x | 2 * r₀ ≤ ‖x‖} := fun x hx => hρ₁.trans hx.1
  exact lintegral_distDilate_fineField (F := fun g => F i g ^ r) hW hW hr₀ hV (t i)
    ((hFm i hi).pow_const r)

/-- **The left side of B5.4 against `μ_G`**: `∫ ∏ F̂_i(g(e^{t_i}·)) dμ_G(g) = E ∏ F̂_i(G(e^{t_i}·))` for any white
noise (so the consumer form bounds integrals against `μ_G = residualLaw d`). -/
theorem lintegral_residualLaw_eq [NeZero d] (hW : IsWhiteNoise P W) {Φ : DistRd d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ g, Φ g ∂(residualLaw d) = ∫⁻ ω, Φ (residual P W ω) ∂P := by
  rw [← map_residual hW, lintegral_map hΦ (measurable_residual hW)]

end ConformalDimension.Field
