import SmallParameterAllDim.G.Unif.Input
import HigherDimLQGContinuity.Discharge.Estimates
import HigherDimLQGContinuity.MarginalEuclid.HolderMoment
import HigherDimLQGContinuity.Norm.Pin
import HigherDimLQGMetric.Shell.Across

/-!
# The unit-scale input of G §3 in `d ≥ 3` (packet PG-IN3 of `planning/PLAN-G.md`)

`unitScaleInput_high (hd : 3 ≤ d) : ∃ ξ₁ β, UnitScaleInput d ξ₁ β`, with `β = 1/2` and `ξ₁` half of a parameter below
which every `ξ` is subcritical (`HigherDimLQGMetric.subcritical_nonempty`). Sources (all proved, HigherDimLQGContinuity):

* `sub`, from `subcritical_nonempty`;
* `logInt`, field `logIntegrable` (E0) of `HigherDimLQGContinuity.uniformEstimates_holds hd hbar le_rfl _`
  (`Discharge/Estimates.lean:50`, Lemma 2.1 at the pin radius `s = 1`);
* `holder`, `HigherDimLQGContinuity.holderMoments_nat (N := 4) hd (phiRate_holds _) (strongRotLaw_holds hd)
  (concentration_holds hd)` at `β = 1/2` (`MarginalEuclid/HolderMoment.lean:419`), whose window is order-dependent;
* `cross`, field `cross` (E2) of the same `UniformEstimates`, under `pinLaw d 1 = normLGFLaw d` (`pinLaw_one`,
  `Norm/Pin.lean:132`), converted from `setDistIn (rho D g) univ` to `acrossDist (rho D g)` by
  `HigherDimLQGMetric.acrossDist_eq_setDistIn` (`Shell/Across.lean:28`, `V = univ`) on the almost sure event where
  `D g` is a length metric (axiom (I) at the field `id` of law `normLGFLaw d`), hence so is `rho D g`
  (`ContMetric.isLength_smul`). Its window is the whole `(0, ξ₁]` (we take `ξq = ξ₁`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

/-- **PG-IN3**: the unit-scale input of G §3 holds in every dimension `d ≥ 3`, with Hölder exponent `β = 1/2`. -/
theorem unitScaleInput_high {d : ℕ} (hd : 3 ≤ d) : ∃ ξ₁ β : ℝ, UnitScaleInput d ξ₁ β := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨ξ₀, hξ₀, hsub⟩ := subcritical_nonempty d hd2
  have hsubI : ∀ ξ ∈ Ioc (0 : ℝ) (ξ₀ / 2), ξ ∈ subcritSet d := fun ξ hξ =>
    ⟨hξ.1, hsub ξ ⟨hξ.1, hξ.2.trans_lt (half_lt_self hξ₀)⟩⟩
  have hbar : ξ₀ / 2 ∈ subcritSet d := hsubI _ ⟨half_pos hξ₀, le_rfl⟩
  have hUE : UniformEstimates d (ξ₀ / 2) 1 := uniformEstimates_holds hd hbar le_rfl (by norm_num)
  have hpin : pinLaw d 1 = normLGFLaw d := pinLaw_one hd2
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd2).1
  have hn : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd2).2.1
  refine ⟨ξ₀ / 2, 1 / 2, ⟨half_pos hξ₀, by norm_num, by norm_num, hsubI, hUE.logIntegrable, ?_, ?_⟩⟩
  · -- Hölder moments on `B̄₄`, exponent `1/2`
    intro p hp
    obtain ⟨ξ₅, C₆, hξ₅, -, hC⟩ := holderMoments_nat (N := 4) hd (phiRate_holds hd2) (strongRotLaw_holds hd)
      (concentration_holds hd) (β := 1 / 2) (by norm_num) (by norm_num) hp
    refine ⟨ξ₅, C₆, hξ₅, fun ξ hξ D hD => ?_⟩
    have h := hC ξ ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩ D hD
    simpa using h
  · -- inverse crossing moments
    intro z r₁ r₂ q hr₁ hr₁₂ hq
    obtain ⟨K, hK⟩ := hUE.cross z r₁ r₂ q hr₁ hr₁₂ hq
    refine ⟨ξ₀ / 2, K, half_pos hξ₀, fun ξ hξ D hD => ?_⟩
    have hξ' : ξ ∈ Ioc (0 : ℝ) (ξ₀ / 2) := ⟨hξ.1, hξ.2.trans (min_le_left _ _)⟩
    have h := hK ξ hξ' D hD
    rw [hpin] at h
    refine le_of_eq_of_le (lintegral_congr_ae ?_) h
    filter_upwards [hD.length (normLGFLaw d) id hn.1.isLGFPlusCont] with g hg
    have hρ : (rho D g).IsLength := ContMetric.isLength_smul (Real.exp_pos _) hg
    rw [acrossDist_eq_setDistIn (rho D g) hρ isOpen_univ hr₁₂ (subset_univ _)]

end SmallParameterAllDim.G
