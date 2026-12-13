import CriticalCase.MK.Occupation.Martingale
import CriticalCase.MK.Killed.Potential
import CriticalCase.Chaos.Martingale
import CriticalCase.Chaos.KilledPlug

/-!
# OCC-A unconditional headline (orchestration step PLUG-8)

Plugs the four landed predecessor headlines into the conditional headline `lintegral_sq_occJbar_sub_le_crit_of`
(`CriticalCase/MK/Occupation/Martingale.lean`):
* `_hKCA := CriticalCase.MK.Killed.lintegral_potential_eq_crit` (KC-A, `CriticalCase/MK/Killed/Potential.lean`);
* `_hOCC0 := lintegral_centOcc_unit_rpow_le` (OCC-0, `CriticalCase/MK/Occupation/UnitWindow.lean`);
* `_hL101 := CriticalCase.Chaos.exists_isHarmLimCrit` (CH-L101, `CriticalCase/Chaos/Martingale.lean`);
* `_hNU := CriticalCase.Chaos.exists_barrierLimit` (CH-NU, `CriticalCase/Chaos/KilledPlug.lean`).

The statement of `lintegral_sq_occJbar_sub_le_crit` is the OCC-A block of `planning/PACKETS-MK.md` verbatim (section
variables as in `planning/drafts/PLAN-MK/SigsA.lean`, with `Type*` written `Type u` to name the universe).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Occupation (occJbar mConst)

namespace CriticalCase.MK.Occupation

universe u

variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **OCC-A headline** ((11.6) at δ = 0; MK-C OCC-A with ∃-constants and the characterized limit). -/
theorem lintegral_sq_occJbar_sub_le_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {a : ℝ} (ha : 0 < a) {ℓ : ℝ} (hℓ : 0 < ℓ) {η : ℝ} (hη : 0 < η) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {w : Rd d → ℝ}
    (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
      (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T →
        ∫⁻ ω, ENNReal.ofReal ((occJbar P W γ γ a t₀ ℓ T m w ω - mConst γ ℓ m * Hinf w ω) ^ 2) ∂P ≤
          ENNReal.ofReal (C * A ^ 2 * Real.exp (-(2 * c₀ * T))) := by
  exact lintegral_sq_occJbar_sub_le_crit_of.{u, u}
    CriticalCase.MK.Killed.lintegral_potential_eq_crit
    lintegral_centOcc_unit_rpow_le
    CriticalCase.Chaos.exists_isHarmLimCrit
    CriticalCase.Chaos.exists_barrierLimit
    hW hγ hγd ha hℓ hη ht₀ hwm hwc hCw hH

end CriticalCase.MK.Occupation
