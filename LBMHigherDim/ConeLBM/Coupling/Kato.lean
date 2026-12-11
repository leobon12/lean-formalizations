import LBMHigherDim.ConeLBM.Coupling.GMC
import LBMHigherDim.Spectral.Estimates.Inputs
import LBMHigherDim.ConeLBM.GoodMeas

/-!
# Proposition L6.8 (a): the cone measure is in `𝒦_pb` (`ConeKatoInput`)

The blueprint's proof on the coupled cone: with `β' = (β + Q)/2`, the sublinearity of `S` and `S⋆` gives
`e^{αφ(y)} ≤ K |y|^{−αβ'}` on `B(0,1)`, and `e^{αφ}` is bounded on the annuli `{1 ≤ |y| ≤ R}` (continuity off `0`). So on
`B(0, R)` the measure `µ⋆` is dominated by `K µ_{h − β' log|·|, α} + C µ_{h,α}`; both are in `𝒦_pb` (Lemma L3.3 with `β'`,
SPEC's `ae_isKatoPB_specGMC`; Lemma A.2, LBM's `ae_isKatoPB_lbmGMC`), and a domination by a sum of measures with local power
ball bounds of one exponent gives that bound (`IsLocalPowerBound.of_dominated`). The result transfers to every version on the
canonical cone (`ae_coneLaw_of_cplGMC`, the set `𝒦_pb` is measurable: CLBM1's `measurableSet_isKatoPB`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A measure dominated on balls (with `R`-dependent finite constants) by a combination of two measures with local power ball
bounds of exponent `a ≥ 0` has the local power ball bound of exponent `a`. -/
theorem IsLocalPowerBound.of_dominated {μ₁ μ₂ ν : Measure (Euc d)} {a : ℝ} (h₁ : IsLocalPowerBound μ₁ a)
    (h₂ : IsLocalPowerBound μ₂ a)
    (h : ∀ R > 0, ∃ c₁ c₂ : ℝ≥0, ∀ x ∈ closedBall (0 : Euc d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
      ν (ball x r) ≤ c₁ * μ₁ (ball x r) + c₂ * μ₂ (ball x r)) :
    IsLocalPowerBound ν a := by
  intro R hR
  obtain ⟨c₁, c₂, hc⟩ := h R hR
  obtain ⟨C₁, hC₁⟩ := h₁ R hR
  obtain ⟨C₂, hC₂⟩ := h₂ R hR
  refine ⟨c₁ * max C₁ 0 + c₂ * max C₂ 0, fun x hx r hr => ?_⟩
  have hra : 0 ≤ r ^ a := Real.rpow_nonneg hr.1.le a
  have hb : ∀ (c : ℝ≥0) (C : ℝ) (m : ℝ≥0∞), m ≤ ENNReal.ofReal (C * r ^ a) →
      (c : ℝ≥0∞) * m ≤ ENNReal.ofReal (c * max C 0 * r ^ a) := by
    intro c C m hm
    calc (c : ℝ≥0∞) * m ≤ (c : ℝ≥0∞) * ENNReal.ofReal (max C 0 * r ^ a) := by
          gcongr
          exact hm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hra))
      _ = ENNReal.ofReal (c * max C 0 * r ^ a) := by
          rw [mul_assoc, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  calc ν (ball x r) ≤ c₁ * μ₁ (ball x r) + c₂ * μ₂ (ball x r) := hc x hx r hr
    _ ≤ ENNReal.ofReal (c₁ * max C₁ 0 * r ^ a) + ENNReal.ofReal (c₂ * max C₂ 0 * r ^ a) :=
        add_le_add (hb c₁ C₁ _ (hC₁ x hx r hr)) (hb c₂ C₂ _ (hC₂ x hx r hr))
    _ = ENNReal.ofReal ((c₁ * max C₁ 0 + c₂ * max C₂ 0) * r ^ a) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **The density bound** (proof of Proposition L6.8 (a)): on `CplGood`, for `β < β'` and every `R`, there are finite `K`,
`C` with `1_{y≠0} e^{αφ(y)} ≤ K |y|^{−αβ'} 1_{y≠0} + C` for `|y| ≤ R`. -/
theorem exists_cplDens_le {α β β' : ℝ} (hα : 0 < α) (hββ' : β < β') {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω)
    (R : ℝ) : ∃ K C : ℝ≥0, ∀ y : Rd d, ‖y‖ ≤ R → cplDens α β ω y ≤ K * logDensity α β' y + C := by
  set ε := β' - β with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C₁, hC₁⟩ := hω.subStar (ε / 2) (half_pos hε0)
  obtain ⟨C₂, hC₂⟩ := hω.sub (ε / 2) (half_pos hε0)
  -- the annulus `{1 ≤ |y| ≤ R}`
  set A : Set (Rd d) := closedBall 0 R ∩ {y | 1 ≤ ‖y‖} with hA
  have hAc : IsCompact A := (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hA0 : A ⊆ {0}ᶜ := fun y hy => by
    have : (1 : ℝ) ≤ ‖y‖ := hy.2
    exact norm_pos_iff.1 (by linarith)
  have hcA : ContinuousOn (fun y => Real.exp (α * cplPhi β ω y)) A :=
    Real.continuous_exp.comp_continuousOn (((continuousOn_cplPhi β ω).mono hA0).const_smul α)
  obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuousOn hcA
  refine ⟨Real.toNNReal (Real.exp (α * (C₁ + C₂))), Real.toNNReal M, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · simp [cplDens, hy0]
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [cplDens_of_ne ω hy0, logDensity_of_ne hy0]
  by_cases hy1 : 1 ≤ ‖y‖
  · refine le_trans ?_ le_add_self
    have hb := hM y ⟨mem_closedBall_zero_iff.2 hy, hy1⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    change _ ≤ ENNReal.ofReal M
    exact ENNReal.ofReal_le_ofReal hb
  · refine le_trans ?_ le_self_add
    push Not at hy1
    set t := -Real.log ‖y‖ with ht
    have ht0 : 0 ≤ t := by rw [ht]; linarith [Real.log_nonpos hpos.le hy1.le]
    have hφ : cplPhi β ω y ≤ C₁ + C₂ + β' * t := by
      have e : cplPhi β ω y = ω.2 t - radPathM ω.1 t + β * t := by
        simp only [cplPhi, radialValue, ht]; ring
      have h1 := hC₁ t
      have h2 := hC₂ t
      rw [abs_of_nonneg ht0] at h1 h2
      rw [e]
      have := neg_abs_le (radPathM ω.1 t)
      have := le_abs_self (ω.2 t)
      nlinarith
    have hrpow : ‖y‖ ^ (-(α * β')) = Real.exp (α * β' * t) := by
      rw [Real.rpow_def_of_pos hpos, ht]; ring_nf
    change _ ≤ ENNReal.ofReal (Real.exp (α * (C₁ + C₂))) * ENNReal.ofReal (‖y‖ ^ (-(α * β')))
    rw [hrpow, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    nlinarith

/-- **Proposition L6.8 (a), deterministic part**: on `CplGood`, if `µ_{h,α}` and `|·|^{−αβ'} µ_{h,α}` (`β < β'`) are in
`𝒦_pb`, so is `µ⋆`. -/
theorem isKatoPB_cplGMC_of {α β β' : ℝ} (hα : 0 < α) (hββ' : β < β') {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω)
    (hμ : IsKatoPB (canonGMC α ω.1)) (hspec : IsKatoPB ((canonGMC α ω.1).withDensity (logDensity α β'))) :
    IsKatoPB (cplGMC α β ω) := by
  obtain ⟨-, a₁, ha₁, h₁⟩ := hspec
  obtain ⟨-, a₂, ha₂, h₂⟩ := hμ
  set a := min a₁ a₂ with ha
  have hda : (d : ℝ) - 2 < a := lt_min ha₁ ha₂
  have hpb : IsLocalPowerBound (cplGMC α β ω) a := by
    refine IsLocalPowerBound.of_dominated (h₁.of_le_exponent (min_le_left _ _)) (h₂.of_le_exponent (min_le_right _ _))
      fun R _ => ?_
    obtain ⟨K, C, hKC⟩ := exists_cplDens_le (d := d) hα hββ' hω (R + 1)
    refine ⟨K, C, fun x hx r hr => ?_⟩
    have hsub : ∀ y ∈ ball x r, ‖y‖ ≤ R + 1 := fun y hy => by
      have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
      have h2 : dist y x < r := hy
      have h3 : ‖y‖ ≤ ‖x‖ + dist y x := by
        rw [dist_eq_norm]; calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel] 
          _ ≤ _ := norm_add_le _ _
      linarith [hr.2]
    rw [cplGMC, withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball]
    calc ∫⁻ y in ball x r, cplDens α β ω y ∂(canonGMC α ω.1)
        ≤ ∫⁻ y in ball x r, (K * logDensity α β' y + C) ∂(canonGMC α ω.1) :=
          setLIntegral_mono ((measurable_logDensity α β').const_mul _ |>.add_const _) fun y hy => hKC y (hsub y hy)
      _ = K * ∫⁻ y in ball x r, logDensity α β' y ∂(canonGMC α ω.1) + C * canonGMC α ω.1 (ball x r) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_logDensity α β'),
            setLIntegral_const]
  exact ⟨hpb.isLocallyFiniteMeasure, a, hda, hpb⟩

/-! ### The field statement -/

theorem alpha_sq_lt_two_mul {γ : ℝ} (hγ : Subcritical d γ) : GMCTilings.alpha d γ ^ 2 < 2 * d := by
  have h2 : (0 : ℝ) ≤ 2 * d := by positivity
  calc GMCTilings.alpha d γ ^ 2 < Real.sqrt (2 * d) ^ 2 :=
        pow_lt_pow_left₀ (alpha_lt_sqrt hγ) hγ.alpha_pos.le two_ne_zero
    _ = 2 * d := Real.sq_sqrt h2

theorem canonL1PhaseInput_alpha {γ : ℝ} (hγ : Subcritical d γ) :
    (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ) :=
  fun _ => canonL1PhaseInput hγ.two_le hγ.alpha_pos (alpha_sq_lt_two_mul hγ)

/-- **Proposition L6.8 (a) on the coupled cone**: a.s. `µ⋆ ∈ 𝒦_pb`. -/
theorem ae_isKatoPB_cplGMC {γ : ℝ} (hγ : Subcritical d γ) {β κ : ℝ} (hβ : β < GMCTilings.coupling d γ) (hκ : 0 < κ) :
    ∀ᵐ ω ∂(cplLaw d κ), IsKatoPB (cplGMC (GMCTilings.alpha d γ) β ω) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_cplLaw hd hκ
  have hα := hγ.alpha_pos
  have hL1 := canonL1PhaseInput_alpha hγ
  set β' := (β + GMCTilings.coupling d γ) / 2 with hβ'
  have hββ' : β < β' := by rw [hβ']; linarith
  have hβ'Q : β' < GMCTilings.coupling d γ := by rw [hβ']; linarith
  have hA4 := originBallBoundInput hd hL1 hα (alpha_lt_sqrt hγ)
  have hh := isNormalizedLGF_cplLaw hd hκ
  have hspec := ae_comp_of_ae_normLGFLaw hd hh (ae_isKatoPB_specGMC hγ hL1 hA4 hβ'Q)
  filter_upwards [ae_cplGood hd hκ, ae_isKatoPB_lbmGMC hγ (momFieldFacts hd) hL1 hh, hspec] with ω hω hμ hs
  refine isKatoPB_cplGMC_of hα hββ' hω hμ ?_
  have := hs.1
  rwa [specGMC_eq] at this

/-- **`ConeKatoInput` (Proposition L6.8 (a))**, for every subcritical `γ` and every `β < Q`: every Borel version of the
cone's GMC is a.s. in `𝒦_pb`. -/
theorem coneKatoInput {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ConeKatoInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) := by
  have hd := hγ.two_le
  have hκ : 0 < GMCTilings.coupling d γ - β := by linarith
  intro m hm
  exact ae_coneLaw_of_cplGMC hd hγ.alpha_pos (alpha_sq_lt_two_mul hγ) hκ hm (measurableSet_isKatoPB hd)
    (ae_isKatoPB_cplGMC hγ hβ hκ)

end LBMHigherDim
