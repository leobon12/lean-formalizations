import ParameterizedWalk.Brownian.FeynmanKacCorollaries
import ParameterizedWalk.Brownian.FeynmanKacBoundary
import ParameterizedWalk.Joint.BallInputs
import ParameterizedWalk.Coupling.ChainConvergence

/-!
# The continuum inputs (C1)–(C3), in the forms used by `Joint/`

Blueprint W4 §6, *Continuum inputs (C)*; W5 Lemma 9.10, Lemma 9.14 (on balls, `ν = 0`, `g ∈ C_c^∞`), Lemmas 9.3, 9.9. PW-WP6B proves them for the functional `feynmanKacValue`, under the Wiener law with
the clock `A` itself. `Joint/BallInputs.lean` states them with `ballExitLaplace`, `ballVal`, `bmLaw` and the everywhere measurable clock `clockAt` (PW-WP9A). For a start in `D` the two agree, since `A` is a.s.
continuous there. (The identification and (C1), (C3) follow PW-WP6C's draft, handed over for this purpose.)

For `D` open and bounded, `μ` living on `D` with the decay condition, and every `A` with `IsRevuzPCAF D μ A`:

* `feynmanKacOnBalls_of_isRevuzPCAF`: (C1), `FeynmanKacOnBalls D μ A α` for `0 < α < 1`, `α ≤ 1 - δ`;
* `exitLaplaceStability_of_isRevuzPCAF`: (C2), `ExitLaplaceStability D A`;
* `exitClockBounded_of_isRevuzPCAF`: (C3), `ExitClockBounded D A`.

Identification: `ae_ballVal_startAt_eq`, `ballExitLaplace_eq_feynmanKacValue`; and `IsWeakSolution.congr_of_eqOn`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Identification of the two forms -/

section Identification

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} {W : Set (Euc d)} {z : Euc d}

/-- For a start in `D`, the clock `clockAt` at the exit time from `W` is `A` itself, a.s. -/
lemma ae_ballVal_startAt_eq (hA : IsRevuzPCAF D μ A) (hz : z ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ballVal A W (startAt z ω) =
      (startAt z ω (pathExitTime W (startAt z ω)).toNNReal,
        A (startAt z ω) (pathExitTime W (startAt z ω)).toNNReal) := by
  filter_upwards [hA.pathwise z hz] with ω hω
  simp only [ballVal, exitNN]
  rw [clockAt_eq_of_continuous hω.2.2.1]

/-- For a start in `D`, `ballExitLaplace` is `feynmanKacValue`. -/
theorem ballExitLaplace_eq_feynmanKacValue (hA : IsRevuzPCAF D μ A) (hW : IsOpen W) {g : Euc d → ℝ}
    (hg : Continuous g) (lam : ℝ) (hz : z ∈ D) :
    ballExitLaplace A W g lam z = feynmanKacValue A lam g W z := by
  rw [ballExitLaplace_eq_integral hA.measurable hW hg, feynmanKacValue]
  refine integral_congr_ae ?_
  filter_upwards [ae_ballVal_startAt_eq (W := W) hA hz] with ω hω
  rw [hω, neg_mul]

end Identification

/-! ### Congruence for the weak equation -/

/-- The weak form of `-Δu + uμ = ν₁ - ν₂` on an open set only depends on `u` there. -/
lemma IsWeakSolution.congr_of_eqOn {U : Set (Euc d)} (hU : IsOpen U) {μ ν₁ ν₂ : Measure (Euc d)}
    {u v : Euc d → ℝ} (h : IsWeakSolution U μ ν₁ ν₂ u) (huv : EqOn u v U) : IsWeakSolution U μ ν₁ ν₂ v := by
  intro φ hφ hφc hφU
  have h₁ := h φ hφ hφc hφU
  have hgrad : ∫ x in U, inner ℝ (gradient v x) (gradient φ x) = ∫ x in U, inner ℝ (gradient u x) (gradient φ x) := by
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    have hev : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) huv
    simp only [gradient, hev.fderiv_eq]
  have hmass : ∫ x, v x * φ x ∂μ = ∫ x, u x * φ x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show v x * φ x = u x * φ x
    by_cases hx : x ∈ U
    · rw [huv hx]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφU h), mul_zero, mul_zero]
  rw [hgrad, hmass]
  exact h₁

/-! ### The inputs -/

section Inputs

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- **Blueprint W4 (C1)** (Paper Lemma 9.10 on balls, `ν = 0`, `g ∈ C_c^∞`), in the form of `Joint/BallInputs.lean`:
for every PCAF `A` of `μ` on `D`, `FeynmanKacOnBalls D μ A α` for every exponent `0 < α < 1` with `α ≤ 1 - δ`. -/
theorem feynmanKacOnBalls_of_isRevuzPCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) (hA : IsRevuzPCAF D μ A) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) (hαδ : (α : ℝ) ≤ 1 - δ) : FeynmanKacOnBalls D μ A α := by
  intro x₀ R hR hBD g hg hgc c
  rw [closure_ball x₀ hR.ne'] at hBD
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have heq : EqOn (feynmanKacValue (measurePCAF μ D) (c : ℝ) g (ball x₀ R))
      (ballExitLaplace A (ball x₀ R) g c) (ball x₀ R) := fun x hx => by
    have hxD : x ∈ D := hBD (ball_subset_closedBall hx)
    rw [ballExitLaplace_eq_feynmanKacValue hA isOpen_ball hg.continuous _ hxD,
      feynmanKacValue_eq_of_isRevuzPCAF hd hD hDb hμ h hA hxD]
  have hreg := isC1HolderOn_feynmanKacValue hd hD hDb hμ h c.coe_nonneg hR hBD hg2 hgc (δ' := 1 - α) (by linarith)
    (by linarith) (by linarith)
  have hα : (1 - (1 - (α : ℝ))).toNNReal = α := by
    rw [sub_sub_cancel, Real.toNNReal_coe]
  rw [hα] at hreg
  have hweak := isWeakSolution_feynmanKacValue hd hD hDb hμ h c.coe_nonneg hR hBD hg2 hgc
  have hc : ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  rw [hc] at hweak
  exact ⟨hreg.congr isOpen_ball heq, hweak.congr_of_eqOn isOpen_ball heq⟩

/-- **Blueprint W4 (C2)** (Paper Lemma 9.14), in the form of `Joint/BallInputs.lean`. -/
theorem exitLaplaceStability_of_isRevuzPCAF (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C) (hA : IsRevuzPCAF D μ A) : ExitLaplaceStability D A := by
  intro x₀ R hR hBD g hg hgc c ε hε
  rw [closure_ball x₀ hR.ne'] at hBD
  obtain ⟨η₀, hη₀, H⟩ := exists_abs_feynmanKacValue_sub_le_of_isRevuzPCAF hd hD hDb hμ h hA c.coe_nonneg
    (hg.of_le (by simp)) hgc hR hBD hε
  refine ⟨η₀, hη₀, fun η hη hle => ?_⟩
  obtain ⟨H₁, H₂⟩ := H η hη hle
  refine ⟨fun x hx => ?_, fun x hx hxB => ?_⟩
  · rw [ballExitLaplace_eq_feynmanKacValue hA isOpen_ball hg.continuous _ hx,
      ballExitLaplace_eq_feynmanKacValue hA isOpen_ball hg.continuous _ hx]
    exact H₁ x hx
  · rw [ballExitLaplace_eq_feynmanKacValue hA isOpen_ball hg.continuous _ hx]
    exact H₂ x hx hxB

/-- **Blueprint W4 (C3)** (Paper Lemmas 9.3, 9.9), in the form of `Joint/BallInputs.lean`. -/
theorem exitClockBounded_of_isRevuzPCAF (hd : 2 ≤ d) (hDb : Bornology.IsBounded D) (h : DecayCondition D μ δ C)
    (hA : IsRevuzPCAF D μ A) : ExitClockBounded D A := by
  intro x₀ R hR hBD
  obtain ⟨K, hK, hle⟩ := exists_lintegral_exit_le hd hDb h hA (isOpen_ball (x := x₀) (ε := R))
    (subset_closure.trans hBD)
  refine ⟨K.toReal, fun z hz => ?_⟩
  have hzD : z ∈ D := hBD hz
  rw [ENNReal.ofReal_toReal hK]
  have hm : Measurable fun f : BrownianPath d => ((ballVal A (ball x₀ R) f).2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (measurable_snd.comp (measurable_ballVal hA.measurable isOpen_ball))
  calc ∫⁻ f, ((ballVal A (ball x₀ R) f).2 : ℝ≥0∞) ∂bmLaw z
      = ∫⁻ ω, (A (startAt z ω) (pathExitTime (ball x₀ R) (startAt z ω)).toNNReal : ℝ≥0∞)
          ∂euclideanWienerLaw d := by
        rw [lintegral_bmLaw z hm]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_ballVal_startAt_eq (W := ball x₀ R) hA hzD] with ω hω
        rw [hω]
    _ ≤ K := hle z hzD

end Inputs

end ParameterizedWalk
