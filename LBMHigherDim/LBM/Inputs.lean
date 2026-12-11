import LBMHigherDim.Prototype.TierA
import LBMHigherDim.TimeChange.Bundle
import LBMHigherDim.GMC.Moments.Inputs
import LBMHigherDim.GMC.Moments.Remaining
import LBMHigherDim.GMC.Ident.Inputs
import LBMHigherDim.Field.SphPath

/-!
# Block LBM: the named inputs that remain open (packet LBM-ASM)

The targets `lbm_a1` … `lbm_a10` are proved in `LBMHigherDim/LBM/` from the landed blocks and from the named inputs below,
each the EXACT remaining proposition (mathematical reasons in `planning/reports/LBM-ASM.md`). Inputs on the field are
stated on the canonical space `(DistRd d, normLGFLaw d)` (universe `0`); `ae_of_normLGFLaw` transfers them to every
normalized LGF (`IsNormalizedLGF.map_eq_normLGFLaw`).

Status (round r2): `StrictPCAFUniqueInput` (TC2 `kato_strictUniqueness`), `ClockStartContInput` (`clockStartContInput`),
`BMTransienceInput` (`bmTransienceInput`), `ClockDivergeInput` (`clockDivergeInput`), hence `ClockIncreaseInput`,
`HeatKernelInput` (`heatKernelInput`, from LBM-L2A) and `MollClockInput` (`mollClockInput`, Thm L2.B) are PROVED; open:
`BridgeClockInput` (LBM-ASM2), `MartApproxInput` (LBM-GMC3).

Deterministic inputs (for a fixed measure `ν`):
* `StrictPCAFUniqueInput d`: uniqueness among strict PCAFs with the Green martingale (5.6) (Theorem 5.12, first sentence;
  packet LBM-TC2 (4));
* `ClockStartContInput d`: (B5), continuity in the start of the law of the pair `(B, F)` (Theorem 5.12 (B5));
* `BridgeClockInput d`: Theorem 5.15 (D1)–(D3) under Hypothesis L2A.1;
* `HeatKernelInput d`: Proposition 2.5 / Theorem L2A.11 (b) under Hypothesis L2A.1 (packet LBM-L2A);
* `BMTransienceInput d`: `|B_t| → ∞` for `d ≥ 3`.
Random inputs (on the canonical field):
* `ClockIncreaseInput d γ`: Theorem 5.12 (B3), (B4) for `µ_{h,α}`;
* `MollClockInput d γ`: Theorem L2.B (target (a6), the mollifier clock (2.5));
* `MartApproxInput d α`: Proposition L1.10 and Lemma A.2 uniformly in `n` for every Gaussian martingale approximation
  (target `lbm_a3_mart`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

/-- **Uniqueness among strict PCAFs** (Theorem 5.12, first sentence; blueprint L2): a PCAF in the strict sense whose
killed processes satisfy (5.6) for `ν` is indistinguishable from `pcafClock ν` under every `P_x`. (Packet LBM-TC2 (4).) -/
def StrictPCAFUniqueInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsKatoPB ν → ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0∞, IsStrictPCAF A → HasGreenMartingale A ν →
    ∀ x, ∀ᵐ b ∂(bm x), ∀ t, A b t = pcafClock ν b t

/-- **(B5)** (Theorem 5.12 (B5), blueprint L2): for `ν ∈ 𝒦_pb`, `x ↦ E_x[Ψ((B_s, F_s)_{s ≤ T})]` is continuous for bounded
continuous `Ψ` (convention `pathClockOn`: the clock is `0` off continuity). -/
def ClockStartContInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsKatoPB ν → ∀ T : ℝ≥0, 0 < T →
    ∀ Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) T, Euc d × ℝ) ℝ,
      Continuous fun x => ∫ b, Ψ (pathClockOn ν T b) ∂(bm x)

/-- **Theorem 5.15** (D1)–(D3) (blueprint L2, §Brownian bridges) for a measure satisfying Hypothesis L2A.1. -/
def BridgeClockInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν → ∀ t : ℝ≥0, 0 < t →
    (∀ (x y : Euc d) (ϱs : ℕ → Euc d → ℝ), (∀ k, Continuous (ϱs k)) → (∀ k z, 0 ≤ ϱs k z) →
      IsVagueLimitSeq (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) ν →
      HasUniformKato (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) →
      ∀ η : ℝ, 0 < η → Tendsto (fun k => bridge x y t
        {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock ν) t b}) atTop (𝓝 0)) ∧
    (∀ x y : Euc d, ∀ᵐ b ∂(bridge x y t),
      (∃ F : ℝ≥0 → ℝ, TendstoUniformlyOn
        (fun (k : ℕ) s => GMCTilings.clockApprox ν ((1 / 2) ^ k) b s) F atTop (Set.Icc 0 t)) ∧
      (∀ s ≤ t, pcafClock ν b s ≠ ⊤) ∧
      ContinuousOn (pcafClock ν b) (Set.Icc 0 t) ∧
      StrictMonoOn (pcafClock ν b) (Set.Icc 0 t)) ∧
    ∀ Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) t, ℝ) ℝ,
      Continuous fun xy : Euc d × Euc d => ∫ b, Ψ (clockOn ν t b) ∂(bridge xy.1 xy.2 t)

/-- **Proposition 2.5** (Theorem L2A.11 (b), blueprint L2A) under Hypothesis L2A.1: the Liouville heat kernel, Borel in
`(t, x, y)`, for every `t > 0` and every start. (Packet LBM-L2A; its statement is not on disk yet.) -/
def HeatKernelInput (d : ℕ) : Prop :=
  ∀ ν : Measure (Euc d), IsTCMeasure ν → HasHeatKernel (lbmLawFrom ν) ν

/-- **Transience of Brownian motion** for `d ≥ 3` ([MP10, Theorem 3.20]): `|B_t| → ∞`, `P_x`-a.s. for every `x`. -/
def BMTransienceInput (d : ℕ) : Prop :=
  3 ≤ d → ∀ x : Euc d, ∀ᵐ b ∂(bm x), Tendsto (fun t => ‖b t‖) atTop atTop

/-- **Theorem 5.12 (B3), (B4)** for the LBM measure (blueprint L2; the scaling–Blumenthal argument of (B3), the
Borel–Cantelli argument of (B4)), on the canonical field. -/
def ClockIncreaseInput (d : ℕ) (γ : ℝ) : Prop :=
  ∀ᵐ g ∂(normLGFLaw d), ∀ x, ∀ᵐ b ∂(bm x), StrictMono (pcafClock (lbmGMC d γ g) b) ∧
    Tendsto (pcafClock (lbmGMC d γ g) b) atTop (𝓝 ⊤)

/-- **Theorem 5.12 (B4)** for the LBM measure (blueprint L2: scaling `F_h[B](τ_{2^n}) = a_n Y_n` with `Y_n ∼ Y_0 > 0` and
`a_n = 2^{nαQ} e^{α h_{2^n}(0)} → ∞` by Borel–Cantelli, then every start by the Markov property), on the canonical field.
(B3) is proved (`ae_strictMono_pcafClock`); `clockIncreaseInput_of` gives `ClockIncreaseInput` from this. -/
def ClockDivergeInput (d : ℕ) (γ : ℝ) : Prop :=
  ∀ᵐ g ∂(normLGFLaw d), ∀ x, ∀ᵐ b ∂(bm x), Tendsto (pcafClock (lbmGMC d γ g) b) atTop (𝓝 ⊤)

/-- **Theorem L2.B** (target (a6), the mollifier clock (2.5); blueprint L2 §5.1), on the canonical field. -/
def MollClockInput (d : ℕ) (γ : ℝ) : Prop :=
  (∀ R η : ℝ, 0 < R → 0 < η → Tendsto (fun ε => ⨆ x ∈ Metric.ball (0 : Euc d) R, ((normLGFLaw d).prod (bm x))
      {q | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
        (pcafClock (lbmGMC d γ q.1)) (exitBall R q.2) q.2}) (𝓝[>] 0) (𝓝 0)) ∧
  ∀ (x : Euc d) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun ε => ((normLGFLaw d).prod (bm x))
      {q | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
        (pcafClock (lbmGMC d γ q.1)) T q.2}) (𝓝[>] 0) (𝓝 0)

/-- **Proposition L1.10 and Lemma A.2, uniformly in `n`, for every Gaussian martingale approximation** (Definition L1.10a;
blueprint L1; L2-GMC-8): a.s. the measures `martDensity · dy` converge vaguely to `Ψ_α(h)` and have the local power ball
bound with every exponent `a < a_α`, with one constant for all `n`. -/
def MartApproxInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}, IsNormalizedLGF h P → IsGaussMartApprox P h ℱ hn →
    ∀ᵐ ω ∂P,
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (martDensity P α hn k ω y))
        (canonGMC α (h ω)) ∧
      ∀ a : ℝ, a < d + α ^ 2 / 2 - Real.sqrt (2 * d) * α → ∀ R : ℝ, 0 < R →
        ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Metric.closedBall (0 : Rd d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
          volume.withDensity (fun y => ENNReal.ofReal (martDensity P α hn n ω y)) (Metric.ball x r) ≤
            ENNReal.ofReal (C * r ^ a)

end LBMHigherDim
