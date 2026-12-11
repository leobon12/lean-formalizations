import ConformalDimension.Radial.Interfaces
import ConformalDimension.Marks.Fine

/-!
# Residual marks at separated scales (packet PB9; blueprint B §B8, Step 6)

Two tools for the residual cause of Lemma B8.1.

* `lintegral_prod_resMark_rpow_le` (**deterministic scales**): for `q ≥ 1` there is `K < ∞` such that for every finite
  family of scales `t_i`, pairwise `H₀`-separated (`H₀ = resSep = decSep ρ₁ ρ₂ r₀` of PB6 with PB7's mark radii),
  `E_{μ_G} ∏_i M^⊥(g(e^{t_i} ·))^q ≤ K^{|s|}`. Proof: PB7's fine marks (`resMark_fine_decomp`, exponent `2q`) and PB6's
  residual decoupling (`residual_decoupling_rv`, Hölder exponent `r = 2`, Weyl exponent `qξ`) on a fixed white noise.
* `lintegral_mul_prod_distDilate_palm_le` (**random scales under `P_*`**): the scales may depend on `(w, ϑ)`;
  since `P_* = (q(0)/E₀q(0))·μ_W ⊗ μ_G ⊗ Haar` with a density depending on `w` only, the residual `g` is integrated
  first (Tonelli), for fixed `(w, ϑ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ConformalDimension.Radial.PB9

open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

/-- The separation `H₀` of residual scales required by the decoupling (PB6's `decSep` at PB7's mark radii). -/
def resSep : ℝ := Field.decSep Marks.markRhoIn Marks.markRhoOut Field.fineCutoff

theorem one_le_resSep : 1 ≤ resSep := Field.one_le_decSep _ _ _

theorem two_mul_fineCutoff_le_markRhoIn : 2 * Field.fineCutoff ≤ Marks.markRhoIn := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
  unfold Field.fineCutoff Marks.markRhoIn Marks.cutR Marks.shellRho
  nlinarith

theorem markRhoOut_pos : 0 < Marks.markRhoOut := by
  unfold Marks.markRhoOut; linarith [Marks.shellR_pos 4]

theorem fineCutoff_pos : 0 < Field.fineCutoff := by unfold Field.fineCutoff; norm_num

variable [NeZero d]

/-- **Residual marks at deterministic separated scales.** For `q ≥ 1` there is `K < ∞` such that for every finite
family of pairwise `H₀`-separated scales, `E_{μ_G} ∏_{i∈s} M^⊥(g(e^{t_i} ·))^q ≤ K^{|s|}`. -/
theorem lintegral_prod_resMark_rpow_le {ξ Q a γ : ℝ} {D L : DistRd d → ContMetric d}
    (hS : RadialSetting d ξ Q a γ D L) {q : ℝ} (hq : 1 ≤ q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {ι : Type*} (s : Finset ι) (t : ι → ℝ),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → resSep ≤ |t i - t j|) →
      ∫⁻ g, ∏ i ∈ s, Marks.resMark hS.covariant hS.strong a γ (distDilate (t i) g) ^ q
          ∂(Field.residualLaw d) ≤ K ^ s.card := by
  have hq0 : 0 ≤ q := by linarith
  have hQ0 : 0 ≤ Q := by rw [← hS.a_add_gamma]; linarith [hS.a_pos, hS.gamma_pos]
  obtain ⟨C, hC, hdec⟩ := Marks.resMark_fine_decomp hS.two_le hS.xi_pos hQ0 hS.covariant hS.strong
    hS.a_pos.le γ (q := 2 * q) (by linarith)
  refine ⟨ENNReal.ofReal (Field.decConst d (q * ξ) 2 Marks.markRhoOut Field.fineCutoff) * C ^ (1 / 2 : ℝ),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC), ?_⟩
  intro ι s t hsep
  have hW := Field.isWhiteNoise_stdWN (d := d)
  set P := LQGDimension.ExistAsm.stdP with hP
  set W := Field.stdWN d with hWdef
  set R := Marks.resMark hS.covariant hS.strong a γ with hR
  have hRm : Measurable R := Marks.measurable_resMark hS.covariant hS.strong a γ
  have hΦ : Measurable fun g : DistRd d => ∏ i ∈ s, R (distDilate (t i) g) ^ q :=
    Finset.measurable_prod _ fun i _ => (hRm.comp (measurable_distDilate (t i))).pow_const q
  rw [Field.lintegral_residualLaw_eq hW hΦ]
  choose Y hY using fun i => hdec hW (t i)
  have key := Field.residual_decoupling_rv hW (ρ₁ := Marks.markRhoIn) (ρ₂ := Marks.markRhoOut)
    (r₀ := Field.fineCutoff) (ξ := q * ξ) (r := 2) fineCutoff_pos two_mul_fineCutoff_le_markRhoIn markRhoOut_pos
    (mul_pos (by linarith) hS.xi_pos) one_lt_two s hsep
    (fun i ω => R (distDilate (t i) (Field.residual P W ω)) ^ q) (fun i ω => Y i ω ^ q) ?_ ?_
  rotate_left
  · intro i _
    obtain ⟨Y', hY'm, hY'e⟩ := (hY i).1
    exact ⟨fun ω => Y' ω ^ q, hY'm.pow_const q, hY'e.fun_comp (· ^ q)⟩
  · have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, R (distDilate (t i) (Field.residual P W ω)) ≤
        ENNReal.ofReal (Real.exp (ξ * Field.supAbs (Field.closedAnnulus (Marks.markRhoIn * Real.exp (t i))
          (Marks.markRhoOut * Real.exp (t i))) (Field.coarseField P W (Field.fineCutoff * Real.exp (t i)) ω))) *
          Y i ω :=
      (Filter.eventually_all_finset s).2 fun i _ => (hY i).2.1
    filter_upwards [hall] with ω hω i hi
    refine (ENNReal.rpow_le_rpow (hω i hi) hq0).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0,
      ← Real.exp_mul]
    congr 3
    ring
  refine key.trans ?_
  rw [mul_pow]
  refine mul_le_mul' le_rfl ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ => ?_
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ ω, (Y i ω ^ q) ^ (2 : ℝ) ∂P = ∫⁻ ω, Y i ω ^ (2 * q) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.rpow_mul, mul_comm]
    _ ≤ C := (hY i).2.2

/-- **Residual factors at random separated scales under `P_*`.** Let `φ ≥ 0` and the scales `σ_i` be measurable
functions of the environment that do not depend on the residual coordinate `ω.2.1` (only on `(w, ϑ)`), and suppose the
scales satisfy a property `Sep` (e.g. separation) wherever `φ ≠ 0`. If `E_{μ_G} ∏_i F(g(e^{t_i}·)) ≤ K` for all
deterministic `t` with `Sep t`, then `E_*[φ ∏_i F(g(e^{σ_i}·))] ≤ K E_* φ`. -/
theorem lintegral_mul_prod_distDilate_palm_le {ξ a : ℝ} {F : DistRd d → ℝ≥0∞}
    (hF : Measurable F) {ι : Type*} (s : Finset ι) {K : ℝ≥0∞} {Sep : (ι → ℝ) → Prop}
    (hK : ∀ t : ι → ℝ, Sep t → ∫⁻ g, ∏ i ∈ s, F (distDilate (t i) g) ∂(Field.residualLaw d) ≤ K)
    {φ : envSpace d → ℝ≥0∞} (hφ : Measurable φ) {σ : ι → envSpace d → ℝ} (hσ : ∀ i, Measurable (σ i))
    (hφg : ∀ (ω : envSpace d) (g : DistRd d), φ (ω.1, g, ω.2.2) = φ ω)
    (hσg : ∀ i (ω : envSpace d) (g : DistRd d), σ i (ω.1, g, ω.2.2) = σ i ω)
    (hsep : ∀ ω, φ ω ≠ 0 → Sep fun i => σ i ω) :
    ∫⁻ ω, φ ω * ∏ i ∈ s, F (distDilate (σ i ω) ω.2.1) ∂(palmLaw d a ξ (Field.residualLaw d)) ≤
      K * ∫⁻ ω, φ ω ∂(palmLaw d a ξ (Field.residualLaw d)) := by
  set μG := Field.residualLaw d with hμG
  set P₀ := envLaw₀ d a μG with hP₀
  set c : ℝ := ∫ ω', qProc ξ ω' 0 ∂P₀ with hc
  set ρ : envSpace d → ℝ≥0∞ := fun ω => ENNReal.ofReal (qProc ξ ω 0 / c) with hρ
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp ((measurable_qProc ξ 0).div_const _)
  set Pr : envSpace d → ℝ≥0∞ := fun ω => ∏ i ∈ s, F (distDilate (σ i ω) ω.2.1) with hPr
  have hPrm : Measurable Pr := Finset.measurable_prod _ fun i _ =>
    hF.comp (measurable_distDilate_uncurry.comp ((hσ i).prodMk (measurable_fst.comp measurable_snd)))
  have hΦm : Measurable fun ω => φ ω * Pr ω := hφ.mul hPrm
  rw [lintegral_palmLaw hΦm, lintegral_palmLaw hφ]
  set H : envSpace d → ℝ≥0∞ := fun ω => ρ ω * (φ ω * Pr ω) with hH
  set H' : envSpace d → ℝ≥0∞ := fun ω => ρ ω * φ ω with hH'
  have hHm : Measurable H := hρm.mul hΦm
  have hH'm : Measurable H' := hρm.mul hφ
  change ∫⁻ ω, H ω ∂P₀ ≤ K * ∫⁻ ω, H' ω ∂P₀
  have hP₀e : P₀ = (wienerDriftLaw a).prod (μG.prod circleLaw) := rfl
  rw [hP₀e, lintegral_prod _ hHm.aemeasurable, lintegral_prod _ hH'm.aemeasurable,
    ← lintegral_const_mul _ (hH'm.lintegral_prod_right')]
  refine lintegral_mono fun w => ?_
  have hHw : Measurable fun p : DistRd d × UnitAddCircle => H (w, p) := hHm.comp measurable_prodMk_left
  have hH'w : Measurable fun p : DistRd d × UnitAddCircle => H' (w, p) := hH'm.comp measurable_prodMk_left
  rw [lintegral_prod_symm _ hHw.aemeasurable, lintegral_prod_symm _ hH'w.aemeasurable,
    ← lintegral_const_mul _ hH'w.lintegral_prod_left']
  refine lintegral_mono fun θ => ?_
  -- for fixed `(w, θ)`: integrate the residual
  set ω₀ : envSpace d := (w, 0, θ) with hω₀
  have hρc : ∀ g : DistRd d, ρ (w, g, θ) = ρ ω₀ := fun g => rfl
  have hφc : ∀ g : DistRd d, φ (w, g, θ) = φ ω₀ := fun g => hφg ω₀ g
  have hσc : ∀ i (g : DistRd d), σ i (w, g, θ) = σ i ω₀ := fun i g => hσg i ω₀ g
  have e1 : ∫⁻ g, H (w, g, θ) ∂μG = ρ ω₀ * φ ω₀ * ∫⁻ g, ∏ i ∈ s, F (distDilate (σ i ω₀) g) ∂μG := by
    have hm : Measurable fun g : DistRd d => ∏ i ∈ s, F (distDilate (σ i ω₀) g) :=
      Finset.measurable_prod _ fun i _ => hF.comp (measurable_distDilate (σ i ω₀))
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun g => ?_
    simp only [hH, hPr, hρc g, hφc g, hσc _ g, mul_assoc]
  have e2 : ∫⁻ g, H' (w, g, θ) ∂μG = ρ ω₀ * φ ω₀ := by
    have : ∀ g : DistRd d, H' (w, g, θ) = ρ ω₀ * φ ω₀ := fun g => by simp only [hH', hρc g, hφc g]
    simp_rw [this]
    rw [lintegral_const, measure_univ, mul_one]
  change ∫⁻ g, H (w, g, θ) ∂μG ≤ K * ∫⁻ g, H' (w, g, θ) ∂μG
  rw [e1, e2]
  by_cases h0 : φ ω₀ = 0
  · rw [h0, mul_zero, zero_mul]; exact bot_le
  · calc ρ ω₀ * φ ω₀ * ∫⁻ g, ∏ i ∈ s, F (distDilate (σ i ω₀) g) ∂μG ≤ ρ ω₀ * φ ω₀ * K :=
          mul_le_mul' le_rfl (hK _ (hsep ω₀ h0))
      _ = K * (ρ ω₀ * φ ω₀) := mul_comm _ _

end ConformalDimension.Radial.PB9
