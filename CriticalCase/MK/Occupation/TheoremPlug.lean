import CriticalCase.MK.Occupation.Theorem
import CriticalCase.MK.Occupation.MartingalePlug

/-!
# OCC-B unconditional theorems (orchestration step PLUG-8)

Plugs OCC-A's unconditional headline `lintegral_sq_occJbar_sub_le_crit` (`CriticalCase/MK/Occupation/MartingalePlug.lean`)
into the binder `hOCCA` of the four conditional theorems of `CriticalCase/MK/Occupation/Theorem.lean`:
* `exists_theorem11_2_B_crit` (OCC-B plan headline, the OCC-B block of `planning/PACKETS-MK.md` verbatim)
  from `exists_theorem11_2_B_crit_of`;
* `eq11_3` (node `MK:eq11.3`, every `T ≥ 0`) from `eq11_3_of`;
* `thm11_2_almost_sure_limits` (node `MK:thm11.2#almost-sure-limits`) from `thm11_2_almost_sure_limits_of`;
* `theorem11_2_crit` (node `MK:thm11.2`, MK-C's export) from `theorem11_2_crit_of`.
Each statement is that of its `_of` theorem with the binder `hOCCA` removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Occupation (occJ charConst IsMarks IsEnvelope markVar)

namespace CriticalCase.MK.Occupation

universe u

variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **OCC-B headline** ((11.3) at δ = 0 with the graph's factor `(1+T)^{2p−2}`, constants before the marks). -/
theorem exists_theorem11_2_B_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ∀ T : ℝ, 1 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))) := by
  exact exists_theorem11_2_B_crit_of lintegral_sq_occJbar_sub_le_crit hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw hH

/-- **Graph node `MK:eq11.3`** ((11.3) at δ = 0, every `T ≥ 0`): `eq11_3_of` with OCC-A's headline plugged in. -/
theorem eq11_3 (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ∀ T : ℝ, 0 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T)))) := by
  exact eq11_3_of lintegral_sq_occJbar_sub_le_crit hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw hH

/-- **Graph node `MK:thm11.2#almost-sure-limits`**: for every real `b`, almost surely `J_{√j + b} → c_φ H^a_∞(w)`
(`thm11_2_almost_sure_limits_of` with OCC-A's headline plugged in). -/
theorem thm11_2_almost_sure_limits (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf)
    {𝒵 : Type} [MeasurableSpace 𝒵] {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} (hZ : IsMarks P W R t₀ ℓ Z ν)
    {φ : ℝ → 𝒵 → ℝ} {A₁ Ap : ℝ} (hφ : IsEnvelope ν φ γ η p A₁ Ap) (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (b : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ γ a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
      (𝓝 (charConst γ ℓ ν φ * Hinf w ω)) := by
  exact thm11_2_almost_sure_limits_of lintegral_sq_occJbar_sub_le_crit hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw
    hH hZ hφ hA₁ hAp b

/-- **Graph node `MK:thm11.2`** (Theorem 11.2 at δ = 0; MK-C's `theorem11_2_crit` form): `theorem11_2_crit_of` with
OCC-A's headline plugged in. -/
theorem theorem11_2_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2)
    (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ((∀ T : ℝ, ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
          (∫⁻ x, ‖w x‖ₑ) * ENNReal.ofReal (absConstK γ a ℓ η * A₁ * (1 + |T|) * Real.exp (γ * T))) ∧
        (∀ T : ℝ, Integrable (occJ P W γ γ a t₀ ℓ T φ Z w) P)) ∧
      (∀ T : ℝ, 1 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))))) ∧
      (∀ b : ℝ, ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => occJ P W γ γ a t₀ ℓ (√(j : ℝ) + b) φ Z w ω) atTop
        (𝓝 (charConst γ ℓ ν φ * Hinf w ω))) ∧
      (∀ᵐ ω ∂P, (∀ T, 0 ≤ Real.exp (γ * T) * occJ P W γ γ a t₀ ℓ T φ Z w ω) →
        Monotone (fun T => Real.exp (γ * T) * occJ P W γ γ a t₀ ℓ T φ Z w ω) →
          Tendsto (fun T => occJ P W γ γ a t₀ ℓ T φ Z w ω) atTop (𝓝 (charConst γ ℓ ν φ * Hinf w ω))) := by
  exact theorem11_2_crit_of lintegral_sq_occJbar_sub_le_crit hW hγ hγd ha ht₀ hℓ R hp1 hp2 hη hwm hwc hCw hH

end CriticalCase.MK.Occupation
