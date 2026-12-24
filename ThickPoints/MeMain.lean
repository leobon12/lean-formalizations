import ThickPoints.SkelRT7
import ThickPoints.MeField
import ThickPoints.MeSlope

/-!
# Step H11a: the smoothed field does not depend on the density or on the real scale, up to `o(n)`

* `main_H11a : RT7.StH11a`.
* `ae_close` (`MeField.lean`): the stronger form with nearby points and radii in `[c 2^{-n}, C 2^{-n}]`.
* `ae_slope_thick_eq`: almost surely `curveSlope`, `slope` and `thick` are the same for `ρ` and `ρ'`, for all curves, points and levels at once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Me

/-- **H11a.** -/
theorem main_H11a : RT7.StH11a := by
  intro d hd Ω _ P _ h hh ρ ρ'
  filter_upwards [ae_close hd ρ ρ' hh] with ω H r
  obtain ⟨e, he, h1⟩ := H r 2⁻¹ 1 (by norm_num)
  refine ⟨e, he, fun n ε ε' x hx hε hε' => h1 n ε ε' x x hx (by rw [sub_self, norm_zero]; positivity) ?_ ?_⟩
  · rwa [← pow_succ', one_mul]
  · rwa [← pow_succ', one_mul]

/-- **`ℓ`, `T_α` and the uniform slopes (1.2) do not depend on the density `ρ`**: almost surely, for all curves, points and levels at once. -/
theorem ae_slope_thick_eq {d : ℕ} (hd : 2 ≤ d) (ρ ρ' : SmoothDensity d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsLogField h P) :
    ∀ᵐ ω ∂P, (∀ Q : Curve d, curveSlope ρ (h ω) Q = curveSlope ρ' (h ω) Q) ∧ (∀ x, slope ρ (h ω) x = slope ρ' (h ω) x) ∧ ∀ α, thick ρ (h ω) α = thick ρ' (h ω) α := by
  filter_upwards [ae_close hd ρ ρ' hh] with ω H using ⟨H.curveSlope_eq, H.slope_eq, H.thick_eq⟩

end ThickPoints.Me
