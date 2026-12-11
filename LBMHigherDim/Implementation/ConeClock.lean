import LBMHigherDim.ConeLBM.ConeClockFinal

/-!
# Provider of the frozen theorem `coneClock`

Implementation module of the theorem anchor `LBMHigherDim/Frozen/ConeClock.lean` (packet LBM-FROZEN). It declares `LBMHigherDim.coneClock_impl` with the
frozen statement verbatim (copied from `LBMHigherDim/Prototype/TierC.lean` by `planning/tools/gen_frozen.py`), proved by `LBMHigherDim.coneClock' LBMHigherDim.coneClockInputs_proved` (`LBMHigherDim.ConeLBM.ConeClockFinal`, LBM-CLBM1, LBM-CLBM3, LBM-CONEGMC, orchestrator (L49, L56, L58)).
It imports library modules only, never the anchor. Sealing (orchestrator, `planning/tools/seal_anchor.py`): the anchor's
body becomes `by exact LBMHigherDim.coneClock_impl` applied to the explicit binder names.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)
variable {d : ℕ}

/-- **Proposition L6.8** (the cone clock from every start; every EVEN `d ≥ 2` (SA#05), every `β < Q`; ruling L17): a measurable
version of the GMC of a `β`-quantum cone exists (SA#06; Lemma L5.20a), and for every measurable version `M` (Definition L0.5 on
`ℝ^d ∖ {0}`, `M ω {0} = 0`), a.s.: (a) `M ∈ 𝒦_pb` with bounded
continuous potentials `g_R[M]`; (b) the clock is a strict PCAF with the Revuz formula; (c), (d) from every start it is finite,
continuous, strictly increasing and divergent; (e) the LBM from `x` is `B_{C_t}`, and `E_x[F(τ_R)] = g_R[M](x)` for `x ∈ B(0,R)`
(B–G Lemma 6.8 in the Green-function form (G₁), ruling L16 (5)). -/
theorem coneClock_impl (hd : Even d) {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
    ∀ᵐ ω ∂P, IsKatoPB (M ω) ∧
      (∀ R : ℝ, 0 < R → (∃ C : ℝ≥0, ∀ x, greenPot R (M ω) x ≤ C) ∧ Continuous fun x => (greenPot R (M ω) x).toReal) ∧
      IsStrictPCAF (pcafClock (M ω)) ∧ HasRevuzFormula (pcafClock (M ω)) (M ω) ∧
      (∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧ (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧
        Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤) ∧
        ∀ t, (GMCTilings.lbmPath (M ω) b).path t = b (invClock (pcafClock (M ω)) b t).toNNReal) ∧
      ∀ R : ℝ, 0 < R → ∀ x ∈ Metric.ball (0 : Euc d) R,
        ∫⁻ b, pcafClock (M ω) b (exitBall R b).toNNReal ∂(bm x) = greenPot R (M ω) x :=
  by exact LBMHigherDim.coneClock' LBMHigherDim.coneClockInputs_proved hd hγ hβ hcone

end LBMHigherDim
