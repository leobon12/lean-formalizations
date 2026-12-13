import MinkowskiContent.Killed.Defs

/-!
# The δ = 0 killed toolkit: the resolvent kernel `R₀` (packet KC-A, plan `planning/PACKETS-MK.md`)

Source: MK = `source/minkowski-content-2026-11-24.pdf`, §10 (10.1) (l. 1352–1377) and §11 Lemma 11.1 (l. 1503–1564), at the
critical parameters `γ = √(2d)`, `δ = Q − γ = 0`; blueprint `blueprint/MK-C.md` §C0 ("Kernels at δ = 0").

The subcritical `MinkowskiContent.Killed.resolventR δ y z = (e^{−δ|z−y|} − e^{−δ(z+y)})/δ` is the junk value `0` at
`δ = 0` (division by `δ`), so it must never be used there (plan note MK-C). Its δ = 0 value is the limit
`R₀(y,z) = (z + y) − |z − y| = 2 min(y,z)` (`resolventR0`, `resolventR0_eq_add_sub_abs`; the limit itself is
`CriticalCase.MK.Killed.tendsto_resolventR_zero` in `Potential.lean`).

* `resolventR0 y z = 2 min(y,z)`;
* elementary facts: symmetry, nonnegativity, `R₀(y,z) = 2y` for `y ≤ z`, `R₀ ≤ 2y`, `R₀ ≤ 2z`;
* (E2) of `blueprint/MK-C.md` §C0, the `y ≤ z` clause of (10.1): `e^{γ(z−y)} R₀(y,z) = 2 h₀(y) e^{γz}` for `y ≤ z`
  (`exp_mul_resolventR0_eq_of_le`) and `≤` for all `y, z` (`exp_mul_resolventR0_le`). Here `h₀(y) = y e^{−γy}` is written out;
  it is definitionally `CriticalCase.Chaos.harmonicH0 γ y` (owner CH-DEF, rule D-5), which this file does not import (KC-A has no
  predecessor packet).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real Set

namespace CriticalCase.MK.Killed

/-- **`R₀(y,z) = 2 min(y,z)`**, the δ = 0 resolvent kernel of Brownian motion (variance rate one) killed at `0` (MK (10.1),
l. 1355–1360: `R_0(a,y) = 2(a ∧ y)`; `= ∫_0^∞ p⁺_t(y,z) dt` by `lintegral_killedDens_eq_crit`). -/
def resolventR0 (y z : ℝ) : ℝ := 2 * min y z

theorem resolventR0_def (y z : ℝ) : resolventR0 y z = 2 * min y z := rfl

theorem resolventR0_symm (y z : ℝ) : resolventR0 y z = resolventR0 z y := by
  rw [resolventR0, resolventR0, min_comm]

theorem resolventR0_nonneg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ resolventR0 y z := by
  unfold resolventR0
  have : 0 ≤ min y z := le_min hy hz
  linarith

theorem resolventR0_pos {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : 0 < resolventR0 y z := by
  unfold resolventR0
  have : 0 < min y z := lt_min hy hz
  linarith

/-- `R₀(y,z) = (z + y) − |z − y|` (every real `y, z`); this is the `δ ↓ 0` limit of `R_δ(y,z)`. -/
theorem resolventR0_eq_add_sub_abs (y z : ℝ) : resolventR0 y z = z + y - |z - y| := by
  unfold resolventR0
  rcases le_total y z with h | h
  · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    ring
  · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
    ring

theorem resolventR0_of_le {y z : ℝ} (hyz : y ≤ z) : resolventR0 y z = 2 * y := by
  rw [resolventR0, min_eq_left hyz]

theorem resolventR0_le_left (y z : ℝ) : resolventR0 y z ≤ 2 * y := by
  unfold resolventR0
  have := min_le_left y z
  linarith

theorem resolventR0_le_right (y z : ℝ) : resolventR0 y z ≤ 2 * z := by
  unfold resolventR0
  have := min_le_right y z
  linarith

theorem continuous_resolventR0 (y : ℝ) : Continuous (resolventR0 y) := by
  unfold resolventR0
  fun_prop

theorem measurable_resolventR0 (y : ℝ) : Measurable (resolventR0 y) :=
  (continuous_resolventR0 y).measurable

theorem measurable_resolventR0_uncurry : Measurable fun p : ℝ × ℝ => resolventR0 p.1 p.2 := by
  unfold resolventR0
  fun_prop

/-- **(E2), equality case** (the `y ≥ a` clause of MK (10.1), l. 1360: "for `y ≥ a` this potential density equals
`2h_0(a)e^{γy}`"): for `y ≤ z`, `e^{γ(z−y)} R₀(y,z) = 2 h₀(y) e^{γz}` with `h₀(y) = y e^{−γy}`
(`= CriticalCase.Chaos.harmonicH0 γ y` by `rfl`). -/
theorem exp_mul_resolventR0_eq_of_le (γ : ℝ) {y z : ℝ} (hyz : y ≤ z) :
    exp (γ * (z - y)) * resolventR0 y z = 2 * (y * exp (-(γ * y))) * exp (γ * z) := by
  rw [resolventR0_of_le hyz]
  have e : exp (γ * (z - y)) = exp (-(γ * y)) * exp (γ * z) := by
    rw [← exp_add]
    ring_nf
  rw [e]
  ring

/-- **(E2)** (`blueprint/MK-C.md` §C0, the δ = 0 twin of `MinkowskiContent.Killed.exp_mul_resolventR_le`): for all real
`y, z`, `e^{γ(z−y)} R₀(y,z) ≤ 2 h₀(y) e^{γz}`, `h₀(y) = y e^{−γy}`. -/
theorem exp_mul_resolventR0_le (γ y z : ℝ) :
    exp (γ * (z - y)) * resolventR0 y z ≤ 2 * (y * exp (-(γ * y))) * exp (γ * z) := by
  have e : exp (γ * (z - y)) = exp (-(γ * y)) * exp (γ * z) := by
    rw [← exp_add]
    ring_nf
  calc exp (γ * (z - y)) * resolventR0 y z ≤ exp (γ * (z - y)) * (2 * y) :=
        mul_le_mul_of_nonneg_left (resolventR0_le_left y z) (exp_pos _).le
    _ = 2 * (y * exp (-(γ * y))) * exp (γ * z) := by rw [e]; ring

end CriticalCase.MK.Killed
