import SmallParameterAllDim.G.Lower.UpperTailLower
import SmallParameterAllDim.G.Lower.Drift
import SmallParameterAllDim.G.Lower.MaxLikelihood
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.F.Median.Expansion

/-!
# DISCH-1: discharging named hypotheses whose producers have landed

Three consumer/producer pairs (namespace `SmallParameterAllDim.Discharge`):

1. `G.BendDriftInput d` (consumer G2-P9l, `G/Lower/UpperTailLower.lean`) from G2-P9f (`G/Lower/Drift.lean`):
   `bendDriftInput` (for `1 ≤ d`; `R₀ = 1/1000`, drift `bendDriftC Q R (R⁻¹ • u)`, so `R • b = u`), and the corollary
   `upperTailLower` = G (9.8) with the conformal identity `Mob.MobCovRd` as its only remaining hypothesis.
2. `G.IsCMLipFamily` / `G.BendDriftCMBound` (consumer G2-P9h, `G/Lower/MaxLikelihood.lean`) from G2-P9f:
   the drift family `bendFamily d Q R b = bendDriftC Q R b` on the transverse closed unit ball `bendIdx d`;
   `bendFamily_isCMLipFamily` (every `Q ≥ 0`, `0 < R ≤ 1/1000`), `bendDriftCMBound`, and the corollaries
   `lintegral_max_likelihood_bend` (G (9.6), unconditional, any `Q R^{3/2} ≤ κ`) and `lintegral_max_likelihood_bend_explicit`
   (explicit constant `exp (chainConst d (C Q R^{3/2}))`, every `Q ≥ 0`).
3. `F.EuclidGoodEventStmt d`, `F.MaxDevMomentUniformStmt d` (consumers PF-RATE, PF-31, PF-81) from PG-L42
   (`G/Remainder/GoodEvent.lean`): `euclidGoodEventStmt`, `maxDevMomentUniformStmt` (both `:= G.… hd`, exact match), and the
   corollaries `maxDev_lintegral_rate`, `maxDev_moment_rate` (unconditional), `prop31_log`, `prop31_unit`,
   `median_expansion` (only PG-L43's `F.RemainderLqStmt d` remaining).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace SmallParameterAllDim.Discharge

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open HigherDimLQGContinuity (subcritSet rho supDistLU euclidDistC)

variable {d : ℕ}

/-! ## 1. `BendDriftInput` (G2-P9l) from G2-P9f -/

/-- **G2-P9l's `BendDriftInput d` holds** (for every `d ≥ 1`), from G2-P9f's `bendDrift_isCMBounded` and
`bendDrift_eq_log` at the bend parameter `b = R⁻¹ u`, with `R₀ = 1/1000` and the drift `bendDriftC Q R (R⁻¹ • u)`. -/
theorem bendDriftInput (hd : 1 ≤ d) : G.BendDriftInput d := by
  obtain ⟨C, -, hB⟩ := G.bendDrift_isCMBounded hd
  refine ⟨C, 1 / 1000, by norm_num, fun Q hQ R hR u hu huR => ?_⟩
  obtain ⟨hR0, hR1⟩ := hR
  have hRb : R • (R⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  have hb : ⟪R⁻¹ • u, e₁ d⟫ = 0 := by rw [real_inner_smul_left, hu, mul_zero]
  have hb1 : ‖R⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0, mul_one]
    exact huR
  refine ⟨G.bendDriftC Q R (R⁻¹ • u), fun x hx => ?_, ?_⟩
  · rw [G.bendDriftC_apply, G.bendDrift_eq_log (by omega) hR0 hR1 hb hb1 hx, hRb]
  · exact (hB Q R (by linarith) hR0 hR1 _ _ hb hb hb1 hb1).1

/-- **G (9.8), Proposition 9.2** (G2-P9l with G2-P9f discharged): the only remaining hypothesis is the conformal identity
`Mob.MobCovRd d ξ (distExp d ξ) D`. Constants `c, C > 0` depending only on `d`: for every subcritical `ξ` with
`Q = distExp d ξ ≥ 1`, every strong `D` with `MobCovRd`, every normalized LGF `h` on any probability space, every a.s.
family `η` of constant-speed `D_h`-geodesics `0 → e₁` and `0 < r < c`: `P{r < maxDev d η} ≥ ¼ exp(−C Q² r³)`. -/
theorem upperTailLower (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ ∈ subcritSet d, 1 ≤ distExp d ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      Mob.MobCovRd d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∀ r : ℝ, 0 < r → r < c →
          ENNReal.ofReal (1 / 4 * Real.exp (-(C * distExp d ξ ^ 2 * r ^ 3))) ≤
            P {ω | r < STG.maxDev d (η ω)} :=
  G.upperTailLower_of_mobCov hd (bendDriftInput (by omega))

/-! ## 2. `IsCMLipFamily` / `BendDriftCMBound` (G2-P9h) from G2-P9f -/

/-- G's bend-parameter index set: the transverse closed unit ball `{b ⊥ e₁, ‖b‖ ≤ 1}`. -/
def bendIdx (d : ℕ) : Set (Rd d) := {b | ⟪b, e₁ d⟫ = 0 ∧ ‖b‖ ≤ 1}

theorem bendIdx_subset_closedBall : bendIdx d ⊆ Metric.closedBall 0 1 := fun b hb => by
  simpa [Metric.mem_closedBall, dist_zero_right] using hb.2

/-- The bend drift family of G2-P9f, `(Q, R, b) ↦ g_{b,R}` (`G.bendDriftC`). -/
def bendFamily (d : ℕ) : ℝ → ℝ → Rd d → C(Rd d, ℝ) := fun Q R b => G.bendDriftC Q R b

/-- (9.4) as G2-P9h's `IsCMLipFamily`, for every `Q ≥ 0` and `0 < R ≤ 1/1000`, with G2-P9f's constant `C`. -/
theorem bendFamily_isCMLipFamily (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q R : ℝ, 0 ≤ Q → 0 < R → R ≤ 1 / 1000 →
      G.IsCMLipFamily (bendFamily d Q R) (bendIdx d) (C * Q * R ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hB⟩ := G.bendDrift_isCMBounded hd
  refine ⟨C, hC, fun Q R hQ hR0 hR1 b hb b' hb' => ?_⟩
  have h := hB Q R hQ hR0 hR1 b b' hb.1 hb'.1 hb.2 hb'.2
  exact ⟨h.1, h.2⟩

/-- **G2-P9h's `BendDriftCMBound` holds for the bend drift family** (every `d ≥ 1`). -/
theorem bendDriftCMBound (hd : 1 ≤ d) : G.BendDriftCMBound (bendFamily d) (bendIdx d) := by
  obtain ⟨C, -, h⟩ := bendFamily_isCMLipFamily (d := d) hd
  exact ⟨C, 1 / 1000, by norm_num, fun Q hQ R hR => h Q R (by linarith) hR.1 hR.2⟩

/-- **G (9.6) for the bends, unconditional** (G2-P9h with G2-P9f discharged): for every `κ` there are `C, R₀ > 0` with
`E max_k L_{g_{Q,R,b_k}} ≤ C` whenever `Q ≥ 1`, `0 < R ≤ R₀`, `Q R^{3/2} ≤ κ`, for every whole-space LGF on any probability
space and every finite configuration of transverse bend parameters `b_k` in the closed unit ball. -/
theorem lintegral_max_likelihood_bend (hd : 1 ≤ d) (κ : ℝ) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ R ∈ Ioc (0 : ℝ) R₀, Q * R ^ (3 / 2 : ℝ) ≤ κ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) (N : ℕ) (b : Fin N → Rd d), (∀ k, b k ∈ bendIdx d) →
        ∫⁻ ω, ⨆ k, ENNReal.ofReal (G.cmLik hh (bendFamily d Q R (b k)) ω) ∂P ≤ ENNReal.ofReal C :=
  G.lintegral_max_likelihood_le_of_bendDrift bendIdx_subset_closedBall (bendDriftCMBound hd) κ

/-- **G (9.6) for the bends, explicit form**: with G2-P9f's constant `C₀`, for every `Q ≥ 0` and `0 < R ≤ 1/1000`,
`E max_k L_{g_{Q,R,b_k}} ≤ exp (chainConst d (C₀ Q R^{3/2}))`. -/
theorem lintegral_max_likelihood_bend_explicit (hd : 1 ≤ d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Q R : ℝ, 0 ≤ Q → 0 < R → R ≤ 1 / 1000 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) (N : ℕ) (b : Fin N → Rd d), (∀ k, b k ∈ bendIdx d) →
        ∫⁻ ω, ⨆ k, ENNReal.ofReal (G.cmLik hh (bendFamily d Q R (b k)) ω) ∂P ≤
          ENNReal.ofReal (Real.exp (G.chainConst d (C₀ * Q * R ^ (3 / 2 : ℝ)))) := by
  obtain ⟨C₀, hC₀, h⟩ := bendFamily_isCMLipFamily (d := d) hd
  exact ⟨C₀, hC₀, fun Q R hQ hR0 hR1 Ω _ P _ hf hh N b hb =>
    G.lintegral_iSup_fin_cmLik_le hh bendIdx_subset_closedBall (h Q R hQ hR0 hR1) b hb⟩

/-! ## 3. PG-L42's statements for PF-RATE, PF-31, PF-81 -/

/-- **`F.EuclidGoodEventStmt d` holds** (PG-L42 `G.euclid_good_event`, exact match). -/
theorem euclidGoodEventStmt (hd : 2 ≤ d) : F.EuclidGoodEventStmt d := G.euclid_good_event hd

/-- **`F.MaxDevMomentUniformStmt d` holds** (PG-L42 `G.maxDev_moment_uniform`, exact match). -/
theorem maxDevMomentUniformStmt (hd : 2 ≤ d) : F.MaxDevMomentUniformStmt d := G.maxDev_moment_uniform hd

/-- **PF-RATE, integral form, unconditional**: `E M(η)^p ≤ C ξ^{p/3}`. -/
theorem maxDev_lintegral_rate (hd : 2 ≤ d) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d ≤
        ENNReal.ofReal (C * ξ ^ (p / 3)) :=
  F.maxDev_lintegral_rate hd (euclidGoodEventStmt hd) (maxDevMomentUniformStmt hd)

/-- **PF-RATE `maxDev_moment_rate`, unconditional**: `‖M(η)‖_{L^p} ≤ C ξ^{1/3}` for every `p ≥ 1`, uniformly over strong
metrics at small `ξ` and a.s. constant-speed geodesics `0 → e₁`. -/
theorem maxDev_moment_rate (hd : 2 ≤ d) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p) ≤
        C * ξ ^ (1 / 3 : ℝ) :=
  F.maxDev_moment_rate hd (euclidGoodEventStmt hd) (maxDevMomentUniformStmt hd)

/-- **PF-31, F (3.6)**, with only PG-L43's `F.RemainderLqStmt d` remaining. -/
theorem prop31_log (hd : 2 ≤ d) (hRem : F.RemainderLqStmt d) :
    ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      eLpNorm (fun g => Real.log ((rho D g).1 (0, e₁ d)) / ξ - segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
        (normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ (1 / 8 : ℝ)) :=
  F.prop31_log hd (euclidGoodEventStmt hd) (maxDevMomentUniformStmt hd) hRem

/-- **PF-31, F (3.7)**, with only PG-L43's `F.RemainderLqStmt d` remaining. -/
theorem prop31_unit (hd : 2 ≤ d) (hRem : F.RemainderLqStmt d) :
    ∀ q : ℝ, 1 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      MemLp (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d)) (ENNReal.ofReal q) (normLGFLaw d) ∧
      eLpNorm (fun g => ((rho D g).1 (0, e₁ d) - 1) / ξ - segPairing g 0 (e₁ d)) (ENNReal.ofReal q)
        (normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ (1 / 8 : ℝ)) :=
  F.prop31_unit hd (euclidGoodEventStmt hd) (maxDevMomentUniformStmt hd) hRem

/-- **PF-81, F (8.1)** `med ρ(0,e₁) = 1 + O(ξ^{1+r})` for `0 < r < 1/8`, with only PG-L43's `F.RemainderLqStmt d`
remaining. -/
theorem median_expansion (hd : 2 ≤ d) (hRem : F.RemainderLqStmt d) :
    ∀ r : ℝ, 0 < r → r < 1 / 8 → ∃ ξ₄ C : ℝ, 0 < ξ₄ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₄,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      |LQGMetric.lowerMedian (normLGFLaw d) (fun g => (rho D g).1 (0, e₁ d)) - 1| ≤ C * ξ ^ (1 + r) :=
  F.median_expansion hd (euclidGoodEventStmt hd) (maxDevMomentUniformStmt hd) hRem

end SmallParameterAllDim.Discharge
