import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Distortion functions: increasing homeomorphisms of `[0, ∞)` (blueprint D, Lemma 1.6)

The frozen `ConformalDimension.IsQuasisymmetric` asks for a monotone `η : ℝ≥0 ≃ₜ ℝ≥0` ([CD] l. 46–50: "an increasing
homeomorphism η : [0, ∞) → [0, ∞)"). This file builds such `η`:

* `distortionOfStrictMono`: from a strictly increasing continuous unbounded `f : ℝ≥0 → ℝ≥0` with `f 0 = 0`
  (surjective by the intermediate value theorem, then `StrictMono.orderIsoOfSurjective` and `OrderIso.toHomeomorph`);
* `powDistortion C α β`: **Lemma 1.6**, `t ↦ C · max(t^α, t^β)` for `C, α, β > 0` (used by part A, packet PA-5: the
  paper's "continuous piecewise power bound … is an admissible distortion function", l. 1442–1444);
* `linearDistortion c`: `t ↦ c t` for `c ≠ 0`;
* `invDistortion η`: `t ↦ 1/η⁻¹(1/t)` (`0 ↦ 0`), the distortion of the inverse of an `η`-quasisymmetric map.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter
open scoped NNReal

namespace ConformalDimension

/-! ### Increasing homeomorphisms of `[0, ∞)` from strictly increasing functions -/

/-- A strictly increasing, continuous, unbounded `f : ℝ≥0 → ℝ≥0` with `f 0 = 0` is surjective. -/
theorem surjective_of_strictMono {f : ℝ≥0 → ℝ≥0} (hf : StrictMono f) (hc : Continuous f) (h0 : f 0 = 0)
    (htop : ∀ b, ∃ a, b ≤ f a) : Function.Surjective f :=
  hc.surjective (tendsto_atTop_atTop_of_monotone hf.monotone htop)
    (tendsto_atBot_atBot_of_monotone hf.monotone fun b => ⟨0, by rw [h0]; exact (zero_le : (0 : ℝ≥0) ≤ b)⟩)

/-- **Increasing homeomorphism of `[0, ∞)`** built from a strictly increasing, continuous, unbounded
`f : ℝ≥0 → ℝ≥0` with `f 0 = 0`. -/
def distortionOfStrictMono (f : ℝ≥0 → ℝ≥0) (hf : StrictMono f) (hc : Continuous f) (h0 : f 0 = 0)
    (htop : ∀ b, ∃ a, b ≤ f a) : ℝ≥0 ≃ₜ ℝ≥0 :=
  (StrictMono.orderIsoOfSurjective f hf (surjective_of_strictMono hf hc h0 htop)).toHomeomorph

@[simp] theorem distortionOfStrictMono_apply (f : ℝ≥0 → ℝ≥0) (hf : StrictMono f) (hc : Continuous f)
    (h0 : f 0 = 0) (htop : ∀ b, ∃ a, b ≤ f a) (t : ℝ≥0) :
    distortionOfStrictMono f hf hc h0 htop t = f t := rfl

theorem monotone_distortionOfStrictMono (f : ℝ≥0 → ℝ≥0) (hf : StrictMono f) (hc : Continuous f)
    (h0 : f 0 = 0) (htop : ∀ b, ∃ a, b ≤ f a) : Monotone (distortionOfStrictMono f hf hc h0 htop) :=
  hf.monotone

/-! ### Lemma 1.6: the power distortions `C · max(t^α, t^β)` -/

theorem strictMono_mul_max_rpow {C : ℝ≥0} {α β : ℝ} (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) :
    StrictMono fun t : ℝ≥0 => C * max (t ^ α) (t ^ β) := by
  intro a b hab
  have h : max (a ^ α) (a ^ β) < max (b ^ α) (b ^ β) :=
    max_lt (lt_max_of_lt_left (NNReal.rpow_lt_rpow hab hα))
      (lt_max_of_lt_right (NNReal.rpow_lt_rpow hab hβ))
  exact mul_lt_mul_of_pos_left h hC

theorem continuous_mul_max_rpow (C : ℝ≥0) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Continuous fun t : ℝ≥0 => C * max (t ^ α) (t ^ β) :=
  continuous_const.mul ((NNReal.continuous_rpow_const hα).max (NNReal.continuous_rpow_const hβ))

theorem mul_max_rpow_zero (C : ℝ≥0) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    C * max ((0 : ℝ≥0) ^ α) ((0 : ℝ≥0) ^ β) = 0 := by
  simp [NNReal.zero_rpow hα, NNReal.zero_rpow hβ]

theorem exists_le_mul_max_rpow {C : ℝ≥0} {α β : ℝ} (hC : 0 < C) (hα : 0 < α) (b : ℝ≥0) :
    ∃ a : ℝ≥0, b ≤ C * max (a ^ α) (a ^ β) := by
  refine ⟨(b / C) ^ α⁻¹, ?_⟩
  calc b = C * ((b / C) ^ α⁻¹) ^ α := by
        rw [NNReal.rpow_inv_rpow hα.ne', mul_div_cancel₀ b hC.ne']
    _ ≤ C * max (((b / C) ^ α⁻¹) ^ α) (((b / C) ^ α⁻¹) ^ β) := by
        gcongr
        exact le_max_left _ _

/-- **Lemma 1.6 (admissible distortions).** For `C > 0` and `α, β > 0`, `η(t) = C · max(t^α, t^β)` is an increasing
homeomorphism of `[0, ∞)`. (No order between `α` and `β` is needed; for `α ≤ β` it is `C t^α` on `[0, 1]` and `C t^β`
on `[1, ∞)`.) -/
def powDistortion (C : ℝ≥0) (α β : ℝ) (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) : ℝ≥0 ≃ₜ ℝ≥0 :=
  distortionOfStrictMono (fun t => C * max (t ^ α) (t ^ β)) (strictMono_mul_max_rpow hC hα hβ)
    (continuous_mul_max_rpow C hα.le hβ.le) (mul_max_rpow_zero C hα.ne' hβ.ne')
    (exists_le_mul_max_rpow hC hα)

@[simp] theorem powDistortion_apply (C : ℝ≥0) (α β : ℝ) (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) (t : ℝ≥0) :
    powDistortion C α β hC hα hβ t = C * max (t ^ α) (t ^ β) := rfl

theorem coe_powDistortion (C : ℝ≥0) (α β : ℝ) (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) (t : ℝ≥0) :
    (powDistortion C α β hC hα hβ t : ℝ) = C * max ((t : ℝ) ^ α) ((t : ℝ) ^ β) := by
  simp [NNReal.coe_rpow]

theorem monotone_powDistortion (C : ℝ≥0) (α β : ℝ) (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) :
    Monotone (powDistortion C α β hC hα hβ) :=
  monotone_distortionOfStrictMono _ _ _ _ _

/-! ### Linear distortions -/

/-- The linear distortion `t ↦ c t`, `c ≠ 0`. -/
def linearDistortion (c : ℝ≥0) (hc : c ≠ 0) : ℝ≥0 ≃ₜ ℝ≥0 := Homeomorph.mulLeft₀ c hc

@[simp] theorem linearDistortion_apply (c : ℝ≥0) (hc : c ≠ 0) (t : ℝ≥0) : linearDistortion c hc t = c * t := rfl

theorem monotone_linearDistortion (c : ℝ≥0) (hc : c ≠ 0) : Monotone (linearDistortion c hc) :=
  fun _ _ hab => mul_le_mul_of_nonneg_left hab (zero_le : (0 : ℝ≥0) ≤ c)

/-! ### Basic facts on monotone self-homeomorphisms of `[0, ∞)` -/

section Monotone

variable {η : ℝ≥0 ≃ₜ ℝ≥0}

theorem strictMono_of_monotone (hη : Monotone η) : StrictMono η :=
  hη.strictMono_of_injective η.injective

theorem map_zero_of_monotone (hη : Monotone η) : η 0 = 0 := by
  obtain ⟨a, ha⟩ := η.surjective 0
  refine le_antisymm ?_ (zero_le : (0 : ℝ≥0) ≤ η 0)
  calc η 0 ≤ η a := hη (zero_le : (0 : ℝ≥0) ≤ a)
    _ = 0 := ha

theorem pos_of_monotone (hη : Monotone η) {t : ℝ≥0} (ht : 0 < t) : 0 < η t := by
  have := strictMono_of_monotone hη ht
  rwa [map_zero_of_monotone hη] at this

theorem monotone_symm_of_monotone (hη : Monotone η) : Monotone η.symm := fun a b hab =>
  (strictMono_of_monotone hη).le_iff_le.1 (by simpa using hab)

end Monotone

/-! ### The distortion of an inverse map -/

/-- `t ↦ (φ t⁻¹)⁻¹` is monotone on `ℝ≥0` (with `0⁻¹ = 0`) for monotone `φ` with `φ 0 = 0` and `φ > 0` on `(0, ∞)`. -/
theorem monotone_inv_comp_inv {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ) (h0 : φ 0 = 0)
    (hpos : ∀ t, 0 < t → 0 < φ t) : Monotone fun t : ℝ≥0 => (φ t⁻¹)⁻¹ := by
  intro s t hst
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with hs | hs
  · simp [← hs, h0]
  · have ht : 0 < t := hs.trans_le hst
    exact inv_anti₀ (hpos _ (inv_pos.2 ht)) (hφ (inv_anti₀ hs hst))

/-- The underlying equivalence of `invDistortion`: `t ↦ (η⁻¹ t⁻¹)⁻¹`. -/
def invDistortionEquiv (η : ℝ≥0 ≃ₜ ℝ≥0) : ℝ≥0 ≃ ℝ≥0 :=
  ((Equiv.inv ℝ≥0).trans η.symm.toEquiv).trans (Equiv.inv ℝ≥0)

theorem invDistortionEquiv_apply (η : ℝ≥0 ≃ₜ ℝ≥0) (t : ℝ≥0) : invDistortionEquiv η t = (η.symm t⁻¹)⁻¹ := rfl

theorem invDistortionEquiv_symm_apply (η : ℝ≥0 ≃ₜ ℝ≥0) (t : ℝ≥0) :
    (invDistortionEquiv η).symm t = (η t⁻¹)⁻¹ := rfl

/-- The order isomorphism underlying `invDistortion`. -/
def invDistortionOrderIso (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : Monotone η) : ℝ≥0 ≃o ℝ≥0 :=
  Equiv.toOrderIso (invDistortionEquiv η)
    (monotone_inv_comp_inv (φ := η.symm) (monotone_symm_of_monotone hη)
      (map_zero_of_monotone (η := η.symm) (monotone_symm_of_monotone hη))
      fun _ ht => pos_of_monotone (η := η.symm) (monotone_symm_of_monotone hη) ht)
    (monotone_inv_comp_inv (φ := η) hη (map_zero_of_monotone hη) fun _ ht => pos_of_monotone hη ht)

/-- **The distortion of the inverse.** For a monotone `η : ℝ≥0 ≃ₜ ℝ≥0`, `t ↦ 1/η⁻¹(1/t)` (`0 ↦ 0`) is again an
increasing homeomorphism of `[0, ∞)` (an order isomorphism, hence a homeomorphism). -/
def invDistortion (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : Monotone η) : ℝ≥0 ≃ₜ ℝ≥0 :=
  (invDistortionOrderIso η hη).toHomeomorph

@[simp] theorem invDistortion_apply (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : Monotone η) (t : ℝ≥0) :
    invDistortion η hη t = (η.symm t⁻¹)⁻¹ := rfl

theorem monotone_invDistortion (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : Monotone η) : Monotone (invDistortion η hη) :=
  (invDistortionOrderIso η hη).monotone

end ConformalDimension
