import ParameterizedWalk.Capacity.QuasiOpen
import ParameterizedWalk.Brownian.PCAFUniqueness

/-!
# The two bridges of track T7 (ruling W38): exact Lean targets (packet PW2-C1)

Definition 1.3(b) of the revised paper is "full quasi-support" (`HasFullQuasiSupport`). The old project encoded (b) as
`HasFullSupport D A` for the PCAF `A` of `µ` (`IsAdmissible`; for decaying `µ` this is
`HasFullSupport D (measurePCAF µ D)` by `isAdmissible_iff_hasFullSupport_measurePCAF`). Track T7 proves that the two
readings agree for every `µ` with the decay condition:

* **Bridge B1** (Remark 1.5, needed by Theorem 1.8 case (3)): full quasi-support ⇒ the PCAF is strictly increasing from
  every start (`HasFullSupport`);
* **Bridge B2** (needed by Remark 1.5's GMC claim, via LBM's strict increase of the GMC clock): the converse.

These `Prop`s fix the statements; both are proved: `ParameterizedWalk.bridgeB1` (`Capacity/BridgeB1.lean`) and
`ParameterizedWalk.bridgeB2` (`Capacity/BridgeB2.lean`). Together with `isAdmissible_iff_hasFullSupport_measurePCAF` they
give `definition_1_3 D µ ↔ IsAdmissible D µ` for bounded open `D` and `d ≥ 2`
(`ParameterizedWalk.Paper.definition_1_3_iff_isAdmissible`).
-/

open MeasureTheory

namespace ParameterizedWalk

open BouRabeeGwynne

/-- **Bridge B1**: for `d ≥ 2`, `D` bounded open and `µ` vanishing off `D` with the decay condition, full quasi-support of
`µ` implies that the PCAF of `µ` (killed at `τ_D`) is positive at all positive times, from every start in `D`. -/
def BridgeB1 : Prop :=
  ∀ (d : ℕ) (D : Set (Euc d)) (μ : Measure (Euc d)) (δ C : ℝ), 2 ≤ d → IsOpen D → Bornology.IsBounded D →
    μ Dᶜ = 0 → DecayCondition D μ δ C → HasFullQuasiSupport D μ → HasFullSupport D (measurePCAF μ D)

/-- **Bridge B2**: the converse of `BridgeB1`. -/
def BridgeB2 : Prop :=
  ∀ (d : ℕ) (D : Set (Euc d)) (μ : Measure (Euc d)) (δ C : ℝ), 2 ≤ d → IsOpen D → Bornology.IsBounded D →
    μ Dᶜ = 0 → DecayCondition D μ δ C → HasFullSupport D (measurePCAF μ D) → HasFullQuasiSupport D μ

end ParameterizedWalk
