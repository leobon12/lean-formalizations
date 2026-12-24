import OddDimQuantumCones.MmMemory

/-!
# The pathwise cocycle identities

`pwzH d r u w` and `Lam d u w` are the pathwise forms of `∫_0^u H(r + u − s) dw_s` and `∫_0^u K(u − s) dw_s` in (7.7), (7.8).
All identities hold for every continuous path `w`; no growth and no value at `0` is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open GMCTilings (qd Kd Hd Lam)
open GMCTilings.Forgetting (futAt)
open OddDimQuantumCones.Mm (pwzH Hd_zero integral_qd_window futAt_apply_of_nonneg)

namespace OddDimQuantumCones.Mk

variable {d : ℕ}

lemma intervalIntegrable_qd (hd : 3 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (qd d) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (GMCTilings.integrableOn_qd hd).mono_set fun x hx => lt_of_le_of_lt ha hx.1

/-- `s ↦ q(c − s)` is integrable on `[a, b]` for `b ≤ c`. -/
lemma intervalIntegrable_qd_sub (hd : 3 ≤ d) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable (fun s => qd d (c - s)) volume a b := by
  have h := (intervalIntegrable_qd hd (a := c - b) (b := c - a) (by linarith) (by linarith)).comp_sub_left c
  simpa using h.symm

lemma intervalIntegrable_qd_mul (hd : 3 ≤ d) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun s => qd d (c - s) * w s) volume a b :=
  (intervalIntegrable_qd_sub hd hab hbc).mul_continuousOn hw.continuousOn

/-- The splitting of the convolution at time `u`. -/
lemma integral_split (hd : 3 ≤ d) {r u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) (w : C(ℝ, ℝ)) :
    ∫ s in (0 : ℝ)..(u + v), qd d (r + (u + v) - s) * w s =
      (∫ s in (0 : ℝ)..u, qd d (r + v + u - s) * w s) + (∫ s in (0 : ℝ)..v, qd d (r + v - s) * futAt u w s) +
        (Hd d r - Hd d (r + v)) * w u := by
  have hcf : Continuous (futAt u w) := (futAt u w).continuous
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_qd_mul hd (a := 0) (b := u) (c := r + (u + v)) hu (by linarith) w.continuous)
    (intervalIntegrable_qd_mul hd (a := u) (b := u + v) (c := r + (u + v)) (by linarith) (by linarith) w.continuous)
  have e2 : ∫ s in u..(u + v), qd d (r + (u + v) - s) * w s = ∫ s in (0 : ℝ)..v, qd d (r + v - s) * w (u + s) := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := v) (fun s => qd d (r + (u + v) - s) * w s) u
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show r + (u + v) - (u + s) = r + v - s by ring]
  have e3 : ∫ s in (0 : ℝ)..v, qd d (r + v - s) * w (u + s) =
      (∫ s in (0 : ℝ)..v, qd d (r + v - s) * futAt u w s) + (Hd d r - Hd d (r + v)) * w u := by
    rw [← integral_qd_window hd hr hv, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (intervalIntegrable_qd_mul hd hv (by linarith) hcf)
        ((intervalIntegrable_qd_sub hd hv (by linarith)).mul_const _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hv] at hs
    simp only [futAt, ContinuousMap.coe_mk, max_eq_left hs.1]
    ring
  rw [← e1, e2, e3, show r + (u + v) = r + v + u by ring]
  ring

/-- **The cocycle identity of `∫_0^u H(r + u − s) dw_s`.** -/
theorem pwzH_cocycle (hd : 3 ≤ d) {r u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) (w : C(ℝ, ℝ)) :
    pwzH d r (u + v) w = pwzH d (r + v) u w + pwzH d r v (futAt u w) := by
  unfold pwzH
  rw [integral_split hd hr hu hv, futAt_apply_of_nonneg u w hv]
  ring

/-- **The cocycle identity of `∫_0^u K(u − s) dw_s`.** -/
theorem Lam_cocycle (hd : 3 ≤ d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (w : C(ℝ, ℝ)) :
    Lam d (u + v) w = Lam d u w - pwzH d v u w + pwzH d 0 u w + Lam d v (futAt u w) := by
  have h := integral_split hd le_rfl hu hv w
  simp only [zero_add] at h
  unfold Lam pwzH
  simp only [zero_add]
  rw [h, Hd_zero hd]
  ring

end OddDimQuantumCones.Mk
