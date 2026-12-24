import ChargeContinuity.SkelB2
import ChargeContinuity.B8Core

/-!
# `StB11`, part 1: every path of positive diameter meets a thin point (deterministic)

* `exists_bound`: the integration over the levels (2.7), `B8.exists_point`: if exits to distance `2^{-k}` from the points of a path cost at least `e^{-εk} a_k`, `k ≥ M₀`, then at one point `p` of the path `a_k(p) ≤ M 2^{-k} e^{2εk}` for all large `k`.
* `isThin_of_bound`: for `a_k = u_k(t,·)` and `ε = (log 2)/4` such a point is thinner than the charge: `limsup H_k(p)/(k log 2) ≤ q - 1/(4t)`.
* `summable_rate`: the failure probabilities of `StB2`(a) are summable in `k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.B11
variable {d : ℕ}

theorem tendsto_msh : Tendsto msh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- one point of the path at which all large exits are cheap -/
theorem exists_bound {D : ExtMetric (Space d)} (hD : Reg D) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) (hne : P u ≠ P v) {ε : ℝ} (hε : 0 < ε) {a : ℕ → Space d → ℝ} {M₀ : ℕ}
    (hexit : ∀ k, M₀ ≤ k → ∀ s ∈ Icc u v, ∀ s' ∈ Icc s v, msh k ≤ ‖P s' - P s‖ → ENNReal.ofReal (Real.exp (-ε * k) * a k (P s)) ≤ D.len P s s') :
    ∃ s ∈ Icc u v, ∃ M : ℝ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, (msh k)⁻¹ * Real.exp (-ε * k) * (Real.exp (-ε * k) * a k (P s)) ≤ M := by
  have hc : 0 < dist (P v) (P u) := dist_pos.2 hne.symm
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((tendsto_msh.const_mul 2).eventually_le_const (show 2 * 0 < dist (P v) (P u) by rwa [mul_zero]))
  have huv : u ≤ v := hP.curve.1
  let N := max M₀ M₁
  let b : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((msh (N + k))⁻¹ * Real.exp (-ε * ↑(N + k)))
  obtain ⟨s, hs, h⟩ := B8.exists_point hD hP.curve hP.finite (f := fun x => dist x (P u)) (LipschitzWith.dist_left _) hc (left_mem_Icc.2 huv) (right_mem_Icc.2 huv) (by simp)
    (δ := fun k => msh (N + k)) (fun k => msh_pos _) (fun k => hM₁ _ ((le_max_right _ _).trans (Nat.le_add_right _ _)))
    (low := fun k x => ENNReal.ofReal (Real.exp (-ε * ↑(N + k)) * a (N + k) x))
    (fun k s hs t ht _ h => hexit _ ((le_max_left _ _).trans (Nat.le_add_right _ _)) s hs t ht (by rw [← dist_eq_norm]; exact h.ge)) b
  have hsum : ∑' k, b k * ENNReal.ofReal (msh (N + k)) ≠ ∞ := by
    have e : ∀ k, b k * ENNReal.ofReal (msh (N + k)) = ENNReal.ofReal (Real.exp (-ε * ↑(N + k))) := fun k => by
      have := (msh_pos (N + k)).ne'
      rw [← ENNReal.ofReal_mul (by have := msh_pos (N + k); positivity)]; congr 1; field_simp
    have hs1 : Summable fun k : ℕ => Real.exp (-ε * k) := by
      simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hε)
    simp only [e]
    have hs2 : Summable fun k : ℕ => Real.exp (-ε * ↑(N + k)) := by simpa only [add_comm N] using (summable_nat_add_iff N).2 hs1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs2]; exact ENNReal.ofReal_ne_top
  have hfin := h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP.finite.lt_top) hsum.lt_top)
  refine ⟨s, hs, (∑' k, b k * ENNReal.ofReal (Real.exp (-ε * ↑(N + k)) * a (N + k) (P s))).toReal + 1, lt_of_le_of_lt ENNReal.toReal_nonneg (lt_add_one _), eventually_atTop.2 ⟨N, fun k hk => ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := (ENNReal.le_tsum (f := fun k => b k * ENNReal.ofReal (Real.exp (-ε * ↑(N + k)) * a (N + k) (P s))) j)
  rw [← ENNReal.ofReal_mul (by have := msh_pos (N + j); positivity)] at h1
  exact ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 h1).trans (lt_add_one _).le

theorem msh_eq (k : ℕ) : msh k = Real.exp (-(k * Real.log 2)) := by
  rw [msh, ← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← Real.exp_nat_mul, Real.log_inv]; congr 1; ring

/-- the logarithm of the bound: a point with `2^{k} e^{-2εk} 2^{-kχ} e^{tH_k} ≤ M`, `ε = (log 2)/4`, is thinner than `χ/t` -/
theorem isThin_of_bound {H : ℕ → ℝ} {t χ M : ℝ} (ht : 0 < t) (hM : 0 < M)
    (h : ∀ᶠ k : ℕ in atTop, (msh k)⁻¹ * Real.exp (-(Real.log 2 / 4) * k) * (Real.exp (-(Real.log 2 / 4) * k) * (msh k ^ χ * Real.exp (t * H k))) ≤ M) : IsThin H (χ / t) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : ∀ᶠ k : ℕ in atTop, Real.log M ≤ (k : ℝ) * (Real.log 2 / 4) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_ge_atTop _
  have h3 : ∀ᶠ k : ℕ in atTop, ((H k / (k * Real.log 2) : ℝ) : EReal) ≤ ((χ / t - 1 / (4 * t) : ℝ) : EReal) := by
    filter_upwards [h, h2, eventually_gt_atTop 0] with k h1 h2 h3
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 h3
    rw [msh_eq, ← Real.exp_neg, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.le_log_iff_exp_le hM] at h1
    rw [EReal.coe_le_coe_iff, div_le_iff₀ (by positivity)]
    have h4 : t * H k ≤ (χ - 1 / 4) * (k * Real.log 2) := by nlinarith
    have h5 : (χ / t - 1 / (4 * t)) * (k * Real.log 2) = (χ - 1 / 4) * (k * Real.log 2) / t := by field_simp
    rw [h5, le_div_iff₀ ht, mul_comm]; exact h4
  refine (limsup_le_of_le (by isBoundedDefault) h3).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  have : 0 < 1 / (4 * t) := by positivity
  linarith

/-- the failure probabilities of `StB2`(a) are summable for a fixed `ε` -/
theorem summable_rate {c C ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : Summable fun k : ℕ => C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) := by
  refine Summable.mul_left _ ?_
  have hs1 : Summable fun k : ℕ => Real.exp (-1 * k) := by simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 one_pos)
  refine Summable.of_norm_bounded_eventually_nat hs1 ?_
  -- `log(k+2) ≤ η k` for large `k`
  have hη : 0 < c * ε ^ 2 / (|C| + 1) := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * ε ^ 2 / (|C| + 1) / 2 * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (half_pos hη), eventually_ge_atTop 1] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at h1
    exact (le_abs_self _).trans h1
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))) |>.eventually h1
  filter_upwards [h2, eventually_ge_atTop 2] with k h3 h4
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h4
  have hlog : 0 < Real.log (k + 2) := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h5 : (|C| + 1) * k ≤ c * ε ^ 2 * k ^ 2 / Real.log (k + 2) := by
    rw [le_div_iff₀ hlog]
    have h6 : Real.log (k + 2) ≤ c * ε ^ 2 / (|C| + 1) * k := h3.trans (by nlinarith)
    calc (|C| + 1) * k * Real.log (k + 2) ≤ (|C| + 1) * k * (c * ε ^ 2 / (|C| + 1) * k) := by gcongr
      _ = c * ε ^ 2 * k ^ 2 := by field_simp
  nlinarith [le_abs_self C]

/-- a test of `IsThin`: at `H = 0` the point is thin exactly for a positive charge -/
example {q : ℝ} : IsThin (fun _ => 0) q ↔ 0 < q := by simp [IsThin]

end ChargeContinuity.B11
