import SmallParameterAllDim.G.Unif.Majorant
import SmallParameterAllDim.G.Frame
import HigherDimLQGContinuity.Concentration.Main
import HigherDimLQGContinuity.MarginalEuclid.ExpMoment
import ConformalDimension.Inputs.Proper
import HigherDimLQGMetric.Sec8.Geod

/-!
# G (3.20)–(3.21): concentration of `log ρ(0, e₁)` for every `d ≥ 2` (packet PG-CC of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §3.3, (3.20) `‖log ρ(0, e₁)‖_p ≤ C p ξ` and (3.21)
`E exp(c |log ρ(0, e₁)| / ξ) ≤ 2`, without the log-Sobolev bootstrap (PLAN-G finding PG-S1), from the unit-scale input
`UnitScaleInput` (packet PG-IN).

Route (HigherDimLQGContinuity's `concentration_logRho_of_two_le`, `HDC/Concentration/Main.lean`, with its two `3 ≤ d`
inputs replaced):
* the majorant `exists_geodMajorant (3 ≤ d)` is replaced by PG-MJ's `geodMajorant_of_input` (every `d ≥ 2`, `E e^U ≤ M`
  with `c = 1`);
* the frame `exists_pairingFrame (3 ≤ d)` by PG-FR's `exists_pairingFrame_two_le`;
* HDC's `lemma21_core` (E4 all-order log-moments, (U0) and geodesic existence, `3 ≤ d`) by: the input's single-window
  log-integrability `hI.logInt` (with `integral_log_rho`: `E log ρ(0, e₁) = 0`), and geodesic existence from
  ConformalDimension's properness `strong_proper` and HDM's `sec8_exists_constSpeedGeod`.
The a priori `L^p` membership is NOT needed: GaussianLQG's `gaussian_Lp_inequality` uses its hypothesis
`MemLp F p` only to get `Integrable F` (the proof is projection + Lévy upward + Fatou). We restate it with `Integrable F`
(`gaussian_Lp_inequality_of_integrable`, same proof, public helpers of `GaussianLQG.GaussLp`). This matters: the input
gives the moments of order `p` only on order-dependent windows, while (3.20) needs one window for all `p`.

(3.21) follows from (3.20) (with `‖·‖_p ≤ ‖·‖_2` for `1 ≤ p < 2`) by HDC's `n5_exp_moment_generic`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open GaussianLQG (Coord stdP shiftBy coordDeriv)

variable {d : ℕ}

/-! ## The Gaussian `L^p` inequality under integrability only -/

open GaussianLQG.GaussLp in
/-- **The Gaussian `L^p` inequality with `Integrable F` in place of `MemLp F p`** (GaussianLQG's
`gaussian_Lp_inequality`, `GLQG/Probability/GaussianLp.lean:54`, whose proof uses `MemLp F p` only through
`Integrable F`; the proof below is that proof). The conclusion bounds `‖F - E F‖_p` by `c_p ‖Γ‖_p`; in particular `F` is in
`L^p` whenever the right side is finite. -/
theorem gaussian_Lp_inequality_of_integrable {F : Coord → ℝ} (hF : Measurable F) {𝒢 : Set Coord}
    (h𝒢 : MeasurableSet 𝒢) (h𝒢c : stdP 𝒢ᶜ = 0) {L : ℕ → ℝ}
    (hH : ∀ ω ∈ 𝒢, ∀ v v' : ℕ →₀ ℝ,
      |F (shiftBy ω v) - F (shiftBy ω v')| ≤ ∑ j ∈ v.support ∪ v'.support, L j * |v j - v' j|)
    {p : ℝ} (hp : 1 ≤ p) (hFi : Integrable F stdP) :
    eLpNorm (fun ω => F ω - ∫ ω', F ω' ∂stdP) (ENNReal.ofReal p) stdP ≤
      ENNReal.ofReal (Real.pi / 2 * (∫ x, |x| ^ p ∂gaussianReal 0 1) ^ (1 / p)) *
        (∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv F j ω ^ 2)) ^ (p / 2) ∂stdP) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hH' : ShiftLipschitzOn F 𝒢 L := hH
  have hL : ∀ i, 0 ≤ L i := hH'.nonneg (nonempty_of_measure_compl_eq_zero h𝒢c)
  set EF := ∫ ω', F ω' ∂stdP with hEF
  set C := ENNReal.ofReal (Real.pi / 2) ^ p * (∫⁻ t, ‖t‖ₑ ^ p ∂gaussianReal 0 1) *
    ∫⁻ ω, gradPow F p ω ∂stdP with hC
  have hcont : ∀ n, Continuous (projF F n) := fun n =>
    (lipschitzWith_projF hF hFi h𝒢 h𝒢c hH' hL n).continuous
  have hmeasn : ∀ n, Measurable fun ω => ‖projF F n (headN n ω) - EF‖ₑ ^ p := fun n =>
    ((((hcont n).measurable.comp (measurable_headN n)).sub_const EF).enorm).pow_const p
  have hbound : ∀ n, ∫⁻ ω, ‖projF F n (headN n ω) - EF‖ₑ ^ p ∂stdP ≤ C := by
    intro n
    rw [(measurePreserving_headN n).lintegral_comp
      ((((hcont n).measurable.sub_const EF).enorm).pow_const p)]
    exact lintegral_projF_sub_le hF hFi h𝒢 h𝒢c hH' hL n hp
  have hlim : ∀ᵐ ω ∂stdP, Tendsto (fun n => projF F n (headN n ω)) atTop (𝓝 (F ω)) :=
    tendsto_ae_integral_joinN hF hFi fun n => (hcont n).measurable
  have hfatou : ∫⁻ ω, ‖F ω - EF‖ₑ ^ p ∂stdP ≤ C := by
    calc ∫⁻ ω, ‖F ω - EF‖ₑ ^ p ∂stdP
        = ∫⁻ ω, liminf (fun n => ‖projF F n (headN n ω) - EF‖ₑ ^ p) atTop ∂stdP := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          have ht : Tendsto (fun n => ‖projF F n (headN n ω) - EF‖ₑ ^ p) atTop
              (𝓝 (‖F ω - EF‖ₑ ^ p)) :=
            ((ENNReal.continuous_rpow_const.tendsto _).comp
              ((continuous_enorm.tendsto _).comp (hω.sub_const EF)))
          exact ht.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ‖projF F n (headN n ω) - EF‖ₑ ^ p ∂stdP) atTop :=
          lintegral_liminf_le' fun n => (hmeasn n).aemeasurable
      _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  change _ ≤ ENNReal.ofReal (GaussianLQG.GaussLp.gaussLpConst p) *
    (∫⁻ ω, gradPow F p ω ∂stdP) ^ (1 / p)
  rw [ofReal_gaussLpConst hp0]
  exact rpow_inv_le_of_le hp0 hfatou

/-! ## Geodesics of the normalized metric -/

/-- For `ξ` subcritical and `D` strong, almost surely `ρ^D_g = e^{-E log D(0,e₁)} D_g` has a constant-speed geodesic
from `0` to `e₁` (properness: ConformalDimension `strong_proper`; existence: HDM `sec8_exists_constSpeedGeod`; scaling by a
positive constant keeps geodesics: HDM `isConstSpeedGeodFn_smul_iff`). -/
theorem ae_exists_constSpeedGeod_rho (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ g ∂(normLGFLaw d), ∃ η : C(unitInterval, Rd d), IsConstSpeedGeod (rho D g) 0 (e₁ d) η := by
  have hspec := normLGFLaw_spec_holds d hd
  have := hspec.1
  have hh : IsNormalizedLGF (id : DistRd d → DistRd d) (normLGFLaw d) := hspec.2.1
  filter_upwards [ConformalDimension.strong_proper hd hξ.1 hξ.2 hD (normLGFLaw d) id hh.1,
    hD.length (normLGFLaw d) id hh.1.isLGFPlusCont] with g hprop hlen
  obtain ⟨η, hη⟩ := sec8_exists_constSpeedGeod (D (id g)) hlen 0 (e₁ d)
  refine ⟨η, ?_⟩
  rw [isConstSpeedGeod_iff] at hη ⊢
  exact (isConstSpeedGeodFn_smul_iff (D g).1 0 (e₁ d) η _ (Real.exp_pos _)).2 hη

/-! ## Concentration -/

/-- **(3.20) for `p ≥ 2`, every `d ≥ 2`** (HDC `concentration_logRho_of_two_le` with PG-MJ's majorant and PG-FR's
frame): there are `ξ₂ > 0` and `C₃ ≥ 0` with `‖log ρ(0, e₁)‖_p ≤ C₃ p ξ` for all `ξ ∈ (0, ξ₂]`, all strong `D` and all
`p ≥ 2`. -/
theorem concentration_logRho_two_le_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∃ ξ₂ C₃ : ℝ, 0 < ξ₂ ∧ 0 ≤ C₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d))) (ENNReal.ofReal p) (normLGFLaw d) ≤
          ENNReal.ofReal (C₃ * p * ξ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ξm, σ, M, hξm, hσ, hσ1, hM, hmaj⟩ := geodMajorant_of_input hd hI
  obtain ⟨F⟩ := exists_pairingFrame_two_le hd
  have hCb : 0 ≤ F.Cb := zero_le_one.trans F.one_le_Cb
  have hc : (0 : ℝ) < 1 := one_pos
  refine ⟨min ξm ξ₁, 2 * Real.pi * Real.sqrt (F.Cb / (2 * 1)) * max M 1, lt_min hξm hI.pos,
    by positivity, fun ξ hξ D hD p hp => ?_⟩
  have hξm' : ξ ∈ Ioc (0 : ℝ) ξm := ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩
  have hξ₁' : ξ ∈ Ioc (0 : ℝ) ξ₁ := ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩
  have hsub := hI.sub ξ hξ₁'
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hξ0 : 0 < ξ := hξ.1
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hT := measurePreserving_frameT hd F
  obtain ⟨U, S, hUm, -, hU1, hS1, hUexp, hUspec⟩ := hmaj ξ hξm' D hD
  have hUexp' : ∫⁻ g, ENNReal.ofReal (Real.exp (1 * U g)) ∂(normLGFLaw d) ≤ ENNReal.ofReal M := by
    simpa only [one_mul] using hUexp
  have hgeo := ae_exists_constSpeedGeod_rho hd hsub hD
  set G := logRhoFrame F D with hGdef
  have hGm : Measurable G := measurable_logRhoFrame F hD.measurable
  have hFm : Measurable fun g => Real.log ((rho D g).1 (0, e₁ d)) :=
    measurable_log_rho_apply hD.measurable _
  have hGeq : G = (fun g => Real.log ((rho D g).1 (0, e₁ d))) ∘ F.T := rfl
  -- integrability and `E G = 0` from the input's log-integrability
  have hint := integrable_log_rho hd (hI.logInt ξ hξ₁' D hD)
  have hint0 := integral_log_rho hd (hI.logInt ξ hξ₁' D hD)
  have hGi : Integrable G stdP := by
    rw [hGeq]
    exact (hT.integrable_comp hFm.aestronglyMeasurable).2 hint
  have hEG : ∫ ω, G ω ∂stdP = 0 := by
    rw [hGeq, ← hint0, ← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable hFm.aestronglyMeasurable).symm
  -- hypothesis (H) and the Gaussian `L^p` inequality
  obtain ⟨𝒢, h𝒢m, h𝒢c, h𝒢good, h𝒢W, hH⟩ := exists_good_shiftLipschitz hd1 F hξ0.le hD
  have hLp := gaussian_Lp_inequality_of_integrable hGm h𝒢m h𝒢c
    (L := fun j => ξ * frameBound F j) hH hp1 hGi
  rw [hEG] at hLp
  simp only [sub_zero] at hLp
  -- the square function
  have hsq : ∀ᵐ ω ∂stdP, ∑' j, ENNReal.ofReal (coordDeriv G j ω ^ 2) ≤
      ENNReal.ofReal (ξ ^ 2 * (F.Cb * U (F.T ω))) := by
    have h1 := hT.quasiMeasurePreserving.ae hUspec
    have h2 := hT.quasiMeasurePreserving.ae hgeo
    have h3 : ∀ᵐ ω ∂stdP, ω ∈ 𝒢 := mem_ae_iff.2 h𝒢c
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    obtain ⟨B, hB, hUeq, hgeoω⟩ := hω1
    obtain ⟨η, hη⟩ := hω2
    obtain ⟨hrange, hball⟩ := hgeoω η hη
    rw [hUeq]
    exact tsum_coordDeriv_sq_le hd1 F hξ0.le (h𝒢good hω3) (h𝒢W ω hω3) hη (hS1 _) hB hσ hσ1
      hrange hball
  -- the moment of the square function
  set Y : ℝ := (ξ ^ 2 * F.Cb) ^ (p / 2) * ((p / 2 / 1) ^ (p / 2) * M) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hp2 : 0 < p / 2 := by linarith
  have hUmom := n4_lintegral_rpow_le (μ := normLGFLaw d) (fun g => zero_le_one.trans (hU1 g)) hc
    hUexp' hp2
  have hint_le : ∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv G j ω ^ 2)) ^ (p / 2) ∂stdP ≤
      ENNReal.ofReal Y := by
    have hpt : ∀ g, ENNReal.ofReal ((ξ ^ 2 * (F.Cb * U g)) ^ (p / 2)) =
        ENNReal.ofReal ((ξ ^ 2 * F.Cb) ^ (p / 2)) * ENNReal.ofReal (U g ^ (p / 2)) := fun g => by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        Real.mul_rpow (by positivity) (zero_le_one.trans (hU1 g))]
    have hmeas : Measurable fun g => ENNReal.ofReal ((ξ ^ 2 * (F.Cb * U g)) ^ (p / 2)) :=
      ((measurable_const.mul (measurable_const.mul hUm)).pow_const _).ennreal_ofReal
    calc ∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv G j ω ^ 2)) ^ (p / 2) ∂stdP
        ≤ ∫⁻ ω, ENNReal.ofReal ((ξ ^ 2 * (F.Cb * U (F.T ω))) ^ (p / 2)) ∂stdP := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsq] with ω hω
          have hnn : 0 ≤ ξ ^ 2 * (F.Cb * U (F.T ω)) :=
            mul_nonneg (sq_nonneg ξ) (mul_nonneg hCb (zero_le_one.trans (hU1 _)))
          rw [← ENNReal.ofReal_rpow_of_nonneg hnn hp2.le]
          exact ENNReal.rpow_le_rpow hω hp2.le
      _ = ∫⁻ g, ENNReal.ofReal ((ξ ^ 2 * (F.Cb * U g)) ^ (p / 2)) ∂(normLGFLaw d) :=
          hT.lintegral_comp hmeas
      _ = ENNReal.ofReal ((ξ ^ 2 * F.Cb) ^ (p / 2)) *
            ∫⁻ g, ENNReal.ofReal (U g ^ (p / 2)) ∂(normLGFLaw d) := by
          simp_rw [hpt]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((ξ ^ 2 * F.Cb) ^ (p / 2)) *
            ENNReal.ofReal ((p / 2 / 1) ^ (p / 2) * M) := by gcongr
      _ = ENNReal.ofReal Y := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hroot : (∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv G j ω ^ 2)) ^ (p / 2) ∂stdP) ^ (1 / p) ≤
      ENNReal.ofReal (Y ^ (1 / p)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hY0 (by positivity)]
    exact ENNReal.rpow_le_rpow hint_le (by positivity)
  -- assemble
  have hcp := n4_gaussLpConst_le hp1
  have hYb := n4_rpow_one_div_le hξ0.le hCb hc hM hp1
  rw [← hYdef] at hYb
  have heL : eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d))) (ENNReal.ofReal p) (normLGFLaw d) =
      eLpNorm G (ENNReal.ofReal p) stdP := by
    rw [hGeq, eLpNorm_comp_measurePreserving hFm.aestronglyMeasurable hT]
  rw [heL]
  have hcp0 : 0 ≤ Real.pi / 2 * (∫ x, |x| ^ p ∂(gaussianReal 0 1)) ^ (1 / p) := by
    have : 0 ≤ ∫ x, |x| ^ p ∂(gaussianReal 0 1) :=
      integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _
    positivity
  calc eLpNorm G (ENNReal.ofReal p) stdP
      ≤ ENNReal.ofReal (Real.pi / 2 * (∫ x, |x| ^ p ∂(gaussianReal 0 1)) ^ (1 / p)) *
          (∫⁻ ω, (∑' j, ENNReal.ofReal (coordDeriv G j ω ^ 2)) ^ (p / 2) ∂stdP) ^ (1 / p) := hLp
    _ ≤ ENNReal.ofReal (Real.pi / 2 * (∫ x, |x| ^ p ∂(gaussianReal 0 1)) ^ (1 / p)) *
          ENNReal.ofReal (Y ^ (1 / p)) := by gcongr
    _ = ENNReal.ofReal (Real.pi / 2 * (∫ x, |x| ^ p ∂(gaussianReal 0 1)) ^ (1 / p) *
          Y ^ (1 / p)) := (ENNReal.ofReal_mul hcp0).symm
    _ ≤ ENNReal.ofReal (2 * Real.pi * Real.sqrt (F.Cb / (2 * 1)) * max M 1 * p * ξ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
        calc Real.pi / 2 * (∫ x, |x| ^ p ∂(gaussianReal 0 1)) ^ (1 / p) * Y ^ (1 / p)
            ≤ (2 * Real.pi * Real.sqrt p) *
                (ξ * Real.sqrt (F.Cb / (2 * 1)) * Real.sqrt p * max M 1) :=
              mul_le_mul hcp hYb (by positivity) (by positivity)
          _ = 2 * Real.pi * Real.sqrt (F.Cb / (2 * 1)) * max M 1 * (Real.sqrt p * Real.sqrt p) * ξ := by
              ring
          _ = 2 * Real.pi * Real.sqrt (F.Cb / (2 * 1)) * max M 1 * p * ξ := by rw [hsp]

/-- **(3.20) for every `p ≥ 1`** (the `1 ≤ p < 2` range by `‖·‖_p ≤ ‖·‖_2`, as in HDC `concentration_logRho`). -/
theorem concentration_logRho_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∃ ξ₂ C₃ : ℝ, 0 < ξ₂ ∧ 0 ≤ C₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d))) (ENNReal.ofReal p) (normLGFLaw d) ≤
          ENNReal.ofReal (C₃ * p * ξ) := by
  obtain ⟨ξ₂, C₃, hξ₂, hC₃, h⟩ := concentration_logRho_two_le_of_input hd hI
  refine ⟨ξ₂, 2 * C₃, hξ₂, by positivity, fun ξ hξ D hD p hp => ?_⟩
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  rcases le_total 2 p with hp2 | hp2
  · refine (h ξ hξ D hD p hp2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ C₃ * p * ξ := by have := hξ.1; positivity
    nlinarith
  · have hFm : Measurable fun g => Real.log ((rho D g).1 (0, e₁ d)) :=
      measurable_log_rho_apply hD.measurable _
    calc eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d))) (ENNReal.ofReal p) (normLGFLaw d)
        ≤ eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d))) (ENNReal.ofReal 2) (normLGFLaw d) :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2)
            hFm.aestronglyMeasurable
      _ ≤ ENNReal.ofReal (C₃ * 2 * ξ) := h ξ hξ D hD 2 le_rfl
      _ ≤ ENNReal.ofReal (2 * C₃ * p * ξ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hξ0 := hξ.1
          have : 0 ≤ C₃ * ξ := by positivity
          nlinarith

/-- **G (3.20), `ConcentrationStmt d`, for every `d ≥ 2`** (packet PG-CC): from the unit-scale input, one window
`(0, ξ₂]` and one constant `C` with `‖log ρ^D(0, e₁)‖_p ≤ C p ξ` for every `p ≥ 2`. -/
theorem concentration_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ConcentrationStmt d := by
  obtain ⟨ξ₂, C, hξ₂, hC, h⟩ := concentration_logRho_two_le_of_input hd hI
  exact ⟨ξ₂, C, hξ₂, hC, h⟩

/-! ## The exponential moment (3.21) -/

/-- From an `L^n` bound to a moment bound: `‖X‖_n ≤ ofReal a` with `a ≥ 0` gives `∫ |X|^n ≤ a^n`. -/
theorem lintegral_abs_pow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) (h : eLpNorm X (ENNReal.ofReal n) μ ≤ ENNReal.ofReal a) :
    ∫⁻ x, ENNReal.ofReal (|X x| ^ n) ∂μ ≤ ENNReal.ofReal (a ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : ENNReal.ofReal n ≠ 0 := (ENNReal.ofReal_pos.2 hn0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hn0.le] at h
  have hpt : ∀ x, ENNReal.ofReal (|X x| ^ n) = ‖X x‖ₑ ^ (n : ℝ) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hn0.le,
      Real.rpow_natCast]
  simp_rw [hpt]
  have h2 := ENNReal.rpow_le_rpow h hn0.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg ha hn0.le, Real.rpow_natCast] at h2
  exact h2

/-- **G (3.21) for every `d ≥ 2`** (packet PG-CC): there are `ξ₂, c > 0` with
`E exp(c |log ρ^D(0, e₁)| / ξ) ≤ 2` for every `ξ ∈ (0, ξ₂]` and every strong `D` (from (3.20) for `p ≥ 1` and HDC's
`n5_exp_moment_generic`, `c = 1/(2e(C₃ + 1))`). -/
theorem expMoment_of_input (hd : 2 ≤ d) {ξ₁ β : ℝ} (hI : UnitScaleInput d ξ₁ β) :
    ∃ ξ₂ c : ℝ, 0 < ξ₂ ∧ 0 < c ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₂, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) ≤ 2 := by
  obtain ⟨ξ₂, C₃, hξ₂, hC₃, h⟩ := concentration_logRho_of_input hd hI
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set c : ℝ := 1 / (2 * Real.exp 1 * (C₃ + 1)) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨ξ₂, c, hξ₂, hc, fun ξ hξ D hD => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  set X : DistRd d → ℝ := fun g => Real.log ((rho D g).1 (0, e₁ d)) / ξ with hXdef
  have hXm : Measurable X := (measurable_log_rho_apply hD.measurable _).div_const ξ
  have hsmall : c * C₃ * Real.exp 1 ≤ 1 / 2 := by
    rw [hcdef, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    nlinarith
  have hmom : ∀ n : ℕ, 1 ≤ n →
      ∫⁻ g, ENNReal.ofReal (|X g| ^ n) ∂(normLGFLaw d) ≤ ENNReal.ofReal ((C₃ * n) ^ n) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL := h ξ hξ D hD n hn1
    have hpow := lintegral_abs_pow_le_of_eLpNorm_le hn (by positivity) hL
    have hpt : ∀ g, ENNReal.ofReal (|X g| ^ n) =
        ENNReal.ofReal ((ξ ^ n)⁻¹) * ENNReal.ofReal (|Real.log ((rho D g).1 (0, e₁ d))| ^ n) := by
      intro g
      rw [← ENNReal.ofReal_mul (by positivity), hXdef]
      simp only
      rw [abs_div, abs_of_pos hξ0, div_pow, div_eq_inv_mul]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal ((ξ ^ n)⁻¹) *
          ∫⁻ g, ENNReal.ofReal (|Real.log ((rho D g).1 (0, e₁ d))| ^ n) ∂(normLGFLaw d)
        ≤ ENNReal.ofReal ((ξ ^ n)⁻¹) * ENNReal.ofReal ((C₃ * n * ξ) ^ n) := by gcongr
      _ = ENNReal.ofReal ((C₃ * n) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow (C₃ * n) ξ n, mul_comm,
            mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hξ0.ne'), mul_one]
  have hgen := n5_exp_moment_generic (normLGFLaw d) X hXm C₃ c hC₃ hc.le hsmall hmom
  refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) hgen
  congr 2
  rw [hXdef]
  simp only
  rw [abs_div, abs_of_pos hξ0, mul_div_assoc]

end SmallParameterAllDim.G
