import LBMHigherDim.LBM.Potential
import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.PCAF.GreenMart
import LBMHigherDim.PCAF.Exists
import LBMHigherDim.TimeChange.Inputs
import LBMHigherDim.TimeChange.Path
import LBMHigherDim.Prototype.TierC

/-!
# The cone clock, deterministic part (blueprint L6, Proposition L6.8 (a)–(e) from Hypothesis L2A.1; Lemma L6.8a, consequences)

`ConeClockBody ν` is the almost-sure body of the target `coneClock` for one fixed measure `ν`: `ν ∈ 𝒦_pb`, bounded continuous
potentials `g_R[ν]`, the clock is a strict PCAF with the Revuz formula, from every start it is finite, continuous, strictly
increasing and divergent with `X_t = B_{C_t}`, and `E_x[F(τ_R)] = g_R[ν](x)` for `x ∈ B(0,R)` (the `(G₁)` form, ruling L16 (5)).

* `coneClockBody_of_isTCMeasure`: Hypothesis L2A.1 (`IsTCMeasure ν`) implies `ConeClockBody ν` (blueprint L6, Lemma L6.8a,
  "Consequently": (a)–(e) are deterministic consequences of the good set).
* `lintegral_pcafClock_exitBall`: Theorem L2.10(c) in the form `E_x F(τ_R) = g_R[ν](x)`, for `ν ∈ 𝒦_pb`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The almost-sure body of `coneClock` (blueprint L6, Proposition L6.8 (a)–(e)) for one measure `ν`. -/
def ConeClockBody (ν : Measure (Euc d)) : Prop :=
  IsKatoPB ν ∧
    (∀ R : ℝ, 0 < R → (∃ C : ℝ≥0, ∀ x, greenPot R ν x ≤ C) ∧ Continuous fun x => (greenPot R ν x).toReal) ∧
    IsStrictPCAF (pcafClock ν) ∧ HasRevuzFormula (pcafClock ν) ν ∧
    (∀ x, ∀ᵐ b ∂(bm x), pcafClock ν b 0 = 0 ∧ (∀ t, pcafClock ν b t ≠ ⊤) ∧
      Continuous (pcafClock ν b) ∧ StrictMono (pcafClock ν b) ∧
      Tendsto (pcafClock ν b) atTop (𝓝 ⊤) ∧
      ∀ t, (GMCTilings.lbmPath ν b).path t = b (invClock (pcafClock ν) b t).toNNReal) ∧
    ∀ R : ℝ, 0 < R → ∀ x ∈ Metric.ball (0 : Euc d) R,
      ∫⁻ b, pcafClock ν b (exitBall R b).toNNReal ∂(bm x) = greenPot R ν x

/-- **Theorem L2.10(c)**, exit-time form: for `ν ∈ 𝒦_pb` and `x ∈ B(0,R)`, `E_x F^ν(τ_R) = g_R[ν](x)`. -/
theorem lintegral_pcafClock_exitBall (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 < R)
    {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) :
    ∫⁻ b, pcafClock ν b (exitBall R b).toNNReal ∂(bm x) = greenPot R ν x := by
  have := hν.1
  rw [← PCAF.lintegral_totalMass_killedF hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν hR hx]
  refine lintegral_congr_ae ?_
  filter_upwards [PCAF.ae_exitBall_ne_top hd (bmOccupation hd) (greenBallFacts hd) hR hx] with b hb
  have hle : exitBall R b ≤ ((exitBall R b).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hb).ge
  rw [PCAF.totalMass_killedF_of_le hle, PCAF.killedF_of_le hle]

/-- **Lemma L6.8a, consequences** (blueprint L6): Hypothesis L2A.1 gives every conclusion of Proposition L6.8 for `ν`. -/
theorem coneClockBody_of_isTCMeasure (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) : ConeClockBody ν := by
  have hK := hν.1
  have := hK.1
  obtain ⟨hS, hRev, -⟩ := kato_isStrictPCAF hd hK
  refine ⟨hK, fun R hR => ⟨?_, continuous_greenPot hd hK hR⟩, hS, hRev, fun x => ?_,
    fun R hR x hx => lintegral_pcafClock_exitBall hd hK hR hx⟩
  · obtain ⟨M, hM, -⟩ := PCAF.exists_greenPot_le hd (greenBallFacts hd) hK hR
    exact ⟨M, hM⟩
  · obtain ⟨Λ, -, hΛ, -, hΛp⟩ := hS.defining
    filter_upwards [(ae_iff.2 (hΛ x) : ∀ᵐ b ∂(bm x), b ∈ Λ), hν.2 x, ae_mem_tcGoodSet hd hK hν.2 x]
      with b hb hi hg
    exact ⟨(hΛp b hb).1, (hΛp b hb).2.2.2.1, (hΛp b hb).2.2.1, hi.1, hi.2, fun t => lbmPath_path_eq_of_mem hg t⟩

end LBMHigherDim
