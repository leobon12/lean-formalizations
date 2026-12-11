import ParameterizedWalk.Capacity.FineSupportQuasiOpen
import ParameterizedWalk.Capacity.Targets

/-!
# Bridge B1: full quasi-support ⇒ the PCAF charges immediately from every start (packet PW2-C1)

Remark 1.5 of the revised paper: "By full quasi-support and Theorem 5.1.5 in [FOT11], `A` is almost surely strictly
increasing on `[0, τ_D)` for quasi-every starting point, hence for every starting point by the Markov property at positive
rational times and the absolute continuity of the killed Brownian transition law."

Proof (no general Dirichlet-form theory): the set `N` of starting points from which `A = measurePCAF µ D` is not a.s.
positive at all positive times is quasi-open (`isQuasiOpen_notFullSupportSet`) and `µ`-null
(`measure_notFullSupportSet_eq_zero`); full quasi-support (in its printed "Equivalently" form, `hasFullQuasiSupport_iff`)
forces `Cap(N) = 0`; then `N = ∅` by the Markov upgrade (`hasFullSupport_of_brownianCapacity_eq_zero`).
-/

open MeasureTheory Set

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Under full quasi-support, the complement of the fine support of the PCAF has zero capacity. -/
theorem brownianCapacity_notFullSupportSet_eq_zero (hd : 2 ≤ d) {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
    (hq : HasFullQuasiSupport D μ) : brownianCapacity D (notFullSupportSet D (measurePCAF μ D)) = 0 := by
  have hN := isQuasiOpen_notFullSupportSet hd hD hDb hμ h
  have hμN := measure_notFullSupportSet_eq_zero hd hD hDb hμ h
  by_contra hne
  have := hasFullQuasiSupport_iff.1 hq _ hN.1 hN (pos_iff_ne_zero.2 hne)
  rw [hμN] at this
  exact lt_irrefl _ this

/-- **Bridge B1** (Remark 1.5; Theorem 1.8 case (3)). -/
theorem bridgeB1 : BridgeB1 := by
  intro d D μ δ C hd hD hDb hμ h hq
  exact hasFullSupport_of_brownianCapacity_eq_zero hD (isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h)
    (brownianCapacity_notFullSupportSet_eq_zero hd hD hDb hμ h hq)

/-- Bridge B1 for every PCAF of `µ` (all PCAFs of `µ` are indistinguishable, `IsRevuzPCAF.ae_eq_measurePCAF`). -/
theorem hasFullSupport_of_hasFullQuasiSupport (hd : 2 ≤ d) {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
    (hq : HasFullQuasiSupport D μ) {A : BrownianPath d → NNReal → NNReal} (hA : IsRevuzPCAF D μ A) :
    HasFullSupport D A :=
  HasFullSupport.of_isRevuzPCAF hd hD hDb hμ h (isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h) hA
    (bridgeB1 d D μ δ C hd hD hDb hμ h hq)

end ParameterizedWalk
