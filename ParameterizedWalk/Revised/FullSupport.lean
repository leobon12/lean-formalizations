import ParameterizedWalk.Brownian.PCAFUniqueness
import ParameterizedWalk.NonVacuity.LebesguePCAF
import ParameterizedWalk.Revised.Setting

/-!
# Full support of the PCAF is derived, not assumed (packet PW2-FX1, ruling W39)

The printed Theorems 1.8, 1.9, 1.11, 7.1 and Remarks 1.12, 7.5 of the revised paper (7 Dec 2026) speak of the time change of
Brownian motion by "the PCAF corresponding to `µ`" and never assume that this PCAF has full support: for an admissible `µ`
that is a consequence (Remark 1.5). Ruling W39: the Paper statements quantify over every `A` with `IsRevuzPCAF D µ A` and
derive `HasFullSupport D A`. This module gives the derivation.

* `hasFullSupport_of_ae_eq`: full support passes along indistinguishability (`P_x`-a.s. equality at all times, every
  `x ∈ D`);
* `hasFullSupport_of_isAdmissible`: under the frozen `IsAdmissible D µ` (with `d ≥ 2`, `D` bounded open), every PCAF of `µ`
  has full support: `A = measurePCAF µ D` a.s. (`IsRevuzPCAF.ae_eq_measurePCAF`, uniqueness of the PCAF) and
  `measurePCAF µ D` has full support (`isAdmissible_iff_hasFullSupport_measurePCAF`);
* `hasFullSupport_of_isRevuzPCAF_volume`: the case `µ = λ_D` (`isAdmissible_volume_restrict`);
* `Domains.hasFullSupport`, `Domains.hasFullSupport_volume`: the same in the setting of the revised §1.4
  (`Revised.Domains`), as used by `Paper/S1Coupling.lean`, `Paper/S1Walk.lean`, `Paper/S7.lean`.

Under the printed Definition 1.3 (full quasi-support), full support of `measurePCAF µ D` is bridge B1 of track T7
(`Capacity/Targets.lean`); with it, `isAdmissible_iff_hasFullSupport_measurePCAF` gives `IsAdmissible D µ`, and the lemmas
here apply.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-- **Full support passes along indistinguishability**: if `A'` agrees with `A` at all times, `P_x`-almost surely for every
`x ∈ D`, and `A` has full support on `D`, then so has `A'`. -/
theorem hasFullSupport_of_ae_eq {D : Set (Euc d)} {A A' : BrownianPath d → ℝ≥0 → ℝ≥0} (hF : HasFullSupport D A)
    (h : ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A (startAt x ω) t = A' (startAt x ω) t) :
    HasFullSupport D A' := by
  intro x hx
  filter_upwards [hF x hx, h x hx] with ω h1 h2 t ht
  rw [← h2 t]
  exact h1 t ht

/-- **Every PCAF of an admissible measure has full support** (ruling W39; Remark 1.5 of the revised paper, for the frozen
`IsAdmissible`): for `d ≥ 2`, `D` bounded open, `µ` admissible and `A` any PCAF of `µ` (`IsRevuzPCAF D µ A`), `A` has full
support on `D`. Proof: `A = measurePCAF µ D` at all times, `P_x`-a.s. (`IsRevuzPCAF.ae_eq_measurePCAF`, uniqueness of the
PCAF), `measurePCAF µ D` has full support (`isAdmissible_iff_hasFullSupport_measurePCAF`), and `hasFullSupport_of_ae_eq`. -/
theorem hasFullSupport_of_isAdmissible (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : IsAdmissible D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    HasFullSupport D A := by
  obtain ⟨hμD, ⟨δ, C, hdec⟩, hF⟩ := (isAdmissible_iff_hasFullSupport_measurePCAF hd hD hDb).1 hμ
  exact hasFullSupport_of_ae_eq hF fun x hx =>
    (hA.ae_eq_measurePCAF hd hD hDb hμD hdec hx).mono fun ω hω t => (hω t).symm

/-- **Every PCAF of Lebesgue measure on `D` has full support** (ruling W39): the case `µ = λ_D` of
`hasFullSupport_of_isAdmissible`, as `λ_D` is admissible (`isAdmissible_volume_restrict`). -/
theorem hasFullSupport_of_isRevuzPCAF_volume (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D (volume.restrict D) A) :
    HasFullSupport D A :=
  hasFullSupport_of_isAdmissible hd hD hDb (isAdmissible_volume_restrict hD) hA

namespace Domains

variable {U V D : Set (Euc d)} (hS : Domains d U V D)
include hS

/-- In the setting of the revised §1.4 (`Revised.Domains`), every PCAF of an admissible `µ` has full support on `D`
(ruling W39; `hasFullSupport_of_isAdmissible`). -/
theorem hasFullSupport {μ : Measure (Euc d)} (hμ : IsAdmissible D μ) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ A) : HasFullSupport D A :=
  hasFullSupport_of_isAdmissible hS.two_le hS.isOpen_D hS.bounded_D hμ hA

/-- In the setting of the revised §1.4 (`Revised.Domains`), every PCAF of `µ = λ_D` has full support on `D` (ruling W39;
`hasFullSupport_of_isRevuzPCAF_volume`). -/
theorem hasFullSupport_volume {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D (volume.restrict D) A) :
    HasFullSupport D A :=
  hasFullSupport_of_isRevuzPCAF_volume hS.two_le hS.isOpen_D hS.bounded_D hA

end Domains

end ParameterizedWalk.Revised
