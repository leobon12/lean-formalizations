import SubcriticalLimit.SkelMeas
import NonposCharge.Proofs.S11BindBasic

/-!
# `StA16`, deterministic part: from the internal form at the scales `e^{-m}` to the logarithmic modulus

`modulus_of_internal`: if `D(x,y; cbox x (10e^{-m})) ≤ C m^{-θ}` for `m ≥ m₀ ≥ 1` and `|x - y|_∞ ≤ e^{-m}` in the box of radius `R`, then `D(x,y) ≤ C' (log (1/|x-y|))^{-θ}` for `0 < |x-y| ≤ 1/2` in the ball of radius `R`,
with `C' = C (2^θ + ⌈e^{m₀}⌉)`. **`C'` does not depend on `D`**, so one constant serves a family of metrics (`StB04`).
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace SubcriticalLimit.A16

variable {d : ℕ}

theorem mem_cbox_of_norm {x y : Space d} {r : ℝ} (h : ‖x - y‖ ≤ r) : y ∈ cbox x r := fun i => by
  have h1 := PiLp.norm_apply_le (p := 2) (y - x) i
  rw [norm_sub_rev] at h1
  exact h1.trans h

theorem mem_cbox_zero {x : Space d} {r : ℝ} (h : ‖x‖ ≤ r) : x ∈ cbox (0 : Space d) r := mem_cbox_of_norm (by rwa [zero_sub, norm_neg])

/-- the distance is at most every internal distance -/
theorem le_intDist (D : LSCMetric (Space d)) (U : Set (Space d)) (x y : Space d) : D (x, y) ≤ intDist D.toExtMetric U x y :=
  LQGMetric.MetricGeometry.edist_le_internalEDist (D.toExtMetric.pt '' U) (D.toExtMetric.pt x) (D.toExtMetric.pt y)

/-- subdivision of a segment into `N` pieces -/
theorem le_of_subdivision (D : LSCMetric (Space d)) {R : ℝ} {δ : ℝ} {b : ℝ≥0∞} (hb : ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ δ → D (x, y) ≤ b)
    {x y : Space d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) {N : ℕ} (hN : 0 < N) (hd : ‖x - y‖ ≤ N * δ) : D (x, y) ≤ N * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let p : ℕ → Space d := fun j => x + ((j : ℝ) / N) • (y - x)
  have hp : ∀ j ≤ N, ‖p j‖ ≤ R := fun j hj => by
    have h1 : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj)⟩
    have h2 := (convex_closedBall (0 : Space d) R).add_smul_sub_mem (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) h1
    exact mem_closedBall_zero_iff.1 h2
  have hs : ∀ j, ‖p j - p (j + 1)‖ ≤ δ := fun j => by
    have h1 : p j - p (j + 1) = (1 / (N : ℝ)) • (x - y) := by
      simp only [p, Nat.cast_succ, add_div, add_smul, smul_sub]; abel
    rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hN']
    exact hd
  have hi : ∀ j ≤ N, D (p 0, p j) ≤ j * b := by
    intro j
    induction j with
    | zero => intro _; rw [show D (p 0, p 0) = 0 from D.toExtMetric.self _]; exact zero_le
    | succ j ih =>
      intro hj
      refine (D.toExtMetric.triangle (p 0) (p j) (p (j + 1))).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hb _ _ (hp _ (by omega)) (hp _ hj) (hs j))
  have h0 : p 0 = x := by simp [p]
  have h1 : p N = y := by simp [p, div_self hN'.ne']
  have h2 := hi N le_rfl
  rwa [h0, h1] at h2

/-- **From the internal form to the modulus**; the constant does not depend on the metric. -/
theorem modulus_of_internal {R : ℕ} {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {D : LSCMetric (Space d)}
    (hD : ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist D.toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-θ)))
    {x y : Space d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (h0 : 0 < ‖x - y‖) (h1 : ‖x - y‖ ≤ 1 / 2) :
    D (x, y) ≤ ENNReal.ofReal (C * (2 ^ θ + ⌈Real.exp m₀⌉₊) * Real.log (1 / ‖x - y‖) ^ (-θ)) := by
  have hb : ∀ m : ℕ, m₀ ≤ m → ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ Real.exp (-m) → D (x, y) ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-θ)) := fun m hm x y hx hy h =>
    (le_intDist D _ x y).trans (hD m hm x (mem_cbox_zero hx) y (mem_cbox_zero hy) (mem_cbox_of_norm h))
  set L := Real.log (1 / ‖x - y‖) with hL
  have hLe : ‖x - y‖ = Real.exp (-L) := by rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log h0]
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hm0 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hLθ : 0 ≤ L ^ (-θ) := Real.rpow_nonneg hL0.le _
  rcases le_or_gt (m₀ : ℝ) L with h | h
  · -- one scale
    have hm : m₀ ≤ ⌊L⌋₊ := Nat.le_floor h
    have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hL0.le
    have hf1 : (1 : ℝ) ≤ ⌊L⌋₊ := hm0.trans (Nat.cast_le.2 hm)
    refine (hb _ hm x y hx hy (hLe.trans_le (Real.exp_le_exp.2 (neg_le_neg hfl)))).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (⌊L⌋₊ : ℝ) ^ (-θ) ≤ (L / 2) ^ (-θ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.lt_floor_add_one L]) (by linarith)
    have h3 : (L / 2) ^ (-θ) = 2 ^ θ * L ^ (-θ) := by
      rw [Real.div_rpow hL0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h2.trans_eq h3).trans (mul_le_mul_of_nonneg_right ?_ hLθ)) hC
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · -- subdivision
    set N := ⌈Real.exp m₀⌉₊ with hN
    have hN0 : 0 < N := Nat.ceil_pos.2 (Real.exp_pos _)
    have h2 : ‖x - y‖ ≤ N * Real.exp (-m₀) := by
      have h3 : Real.exp m₀ * Real.exp (-m₀) ≤ N * Real.exp (-m₀) := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.exp_pos _).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      linarith
    refine (le_of_subdivision D (hb m₀ le_rfl) hx hy hN0 h2).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (m₀ : ℝ) ^ (-θ) ≤ L ^ (-θ) := Real.rpow_le_rpow_of_nonpos hL0 h.le (by linarith)
    have h4 : (0 : ℝ) ≤ 2 ^ θ := Real.rpow_nonneg zero_le_two _
    calc (N : ℝ) * (C * (m₀ : ℝ) ^ (-θ)) ≤ N * (C * L ^ (-θ)) := by gcongr
      _ = C * N * L ^ (-θ) := by ring
      _ ≤ C * (2 ^ θ + N) * L ^ (-θ) := by gcongr; linarith

end SubcriticalLimit.A16
