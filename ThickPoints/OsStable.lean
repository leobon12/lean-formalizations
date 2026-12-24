import ThickPoints.SkelRT4
import ThickPoints.PaErrors

/-!
# `GoodBands` does not see errors `o(n)`

`goodBands_of_close`: if `f_n` is continuous and `|f_n - H_n| ≤ e_R(n) = o(n)` on each ball `{|x| ≤ R}` for large `n`, then `GoodBands H a` gives `GoodBands f a`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval
open ThickPoints.RT4 (disp Osc GoodBands RoutesAt)

namespace ThickPoints.Os

variable {d : ℕ}

/-- `f_n` and `H_n` differ by `o(n)` on each ball. -/
def CloseTo (f H : ℕ → Space d → ℝ) : Prop := ∀ R : ℝ, ∃ e, RT4.Small e ∧ ∀ᶠ n : ℕ in atTop, ∀ x, ‖x‖ ≤ R → |f n x - H n x| ≤ e n

theorem CloseTo.symm {f H : ℕ → Space d → ℝ} (h : CloseTo f H) : CloseTo H f := fun R => by
  obtain ⟨e, he, h1⟩ := h R
  exact ⟨e, he, h1.mono fun n hn x hx => by rw [abs_sub_comm]; exact hn x hx⟩

theorem CloseTo.add_const {f H : ℕ → Space d → ℝ} (h : CloseTo f H) (c : ℝ) : CloseTo (fun n x => f n x + c) H := fun R => by
  obtain ⟨e, he, h1⟩ := h R
  refine ⟨fun n => e n + |c|, Pa.small_add he (Pa.small_const |c|), h1.mono fun n hn x hx => ?_⟩
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add_left (hn x hx) _)

/-- For continuous functions the error can be taken for all `n`, nonnegative and monotone. -/
theorem CloseTo.exists_error {f H : ℕ → Space d → ℝ} (h : CloseTo f H) (hf : ∀ n, Continuous (f n)) (hH : ∀ n, Continuous (H n)) (R : ℝ) :
    ∃ e, RT4.Small e ∧ Monotone e ∧ (∀ n, 0 ≤ e n) ∧ ∀ n x, ‖x‖ ≤ R → |f n x - H n x| ≤ e n := by
  classical
  obtain ⟨e, he, h1⟩ := h R
  obtain ⟨n₀, h1⟩ := eventually_atTop.1 h1
  have h2 : ∀ n, ∃ M, ∀ x : Space d, ‖x‖ ≤ R → |f n x - H n x| ≤ M := fun n => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn ((hf n).sub (hH n)).continuousOn
    exact ⟨M, fun x hx => hM x (mem_closedBall_zero_iff.2 hx)⟩
  choose M hM using h2
  have h3 : RT4.Small fun n => if n₀ ≤ n then e n else M n := by
    refine Tendsto.congr' ?_ he
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [hn, ite_true]
  obtain ⟨e', he', hm, h4⟩ := Pa.exists_monotone_majorant h3
  refine ⟨e', he', hm, fun n => (h4 n).1, fun n x hx => le_trans ?_ ((le_abs_self _).trans (h4 n).2)⟩
  split_ifs with hn
  exacts [h1 n hn x hx, hM n x hx]

theorem exists_disp_bound (K : ℝ) (q : ℕ) : ∃ D, 0 ≤ D ∧ ∀ n, disp K q n ≤ D := by
  obtain ⟨D, hD⟩ := (Pa.tendsto_disp K q).bddAbove_range
  exact ⟨max D 0, le_max_right _ _, fun n => (hD (mem_range_self n)).trans (le_max_left _ _)⟩

theorem norm_le_of_sub {x y : Space d} {R D : ℝ} (hx : ‖x‖ ≤ R) (h : ‖y - x‖ ≤ D) : ‖y‖ ≤ R + D := by
  have := norm_add_le x (y - x)
  rw [add_sub_cancel] at this
  linarith

/-- **`GoodBands` is stable under errors `o(n)` on balls.** -/
theorem goodBands_of_close {f H : ℕ → Space d → ℝ} {a : ℝ} (h : GoodBands H a) (hf : ∀ n, Continuous (f n)) (hc : CloseTo f H) : GoodBands f a where
  cont := hf
  osc R K q := by
    obtain ⟨e, he, h1⟩ := h.osc R K q
    obtain ⟨D, hD0, hD⟩ := exists_disp_bound K q
    obtain ⟨e', he', -, h0, h2⟩ := hc.exists_error hf h.cont (R + D)
    refine ⟨fun n => e n + 2 * e' n, Pa.small_add he (Pa.small_const_mul 2 he'), fun n x y hx hxy => ?_⟩
    have h3 := abs_le.1 (h1 n x y hx hxy)
    have h4 := abs_le.1 (h2 n x (hx.trans (by linarith)))
    have h5 := abs_le.1 (h2 n y (norm_le_of_sub hx (by rw [norm_sub_rev]; exact hxy.trans (hD n))))
    exact abs_le.2 ⟨by linarith [h3.1, h4.1, h5.2], by linarith [h3.2, h4.2, h5.1]⟩
  routes R := by
    obtain ⟨K, q, e, p, n₀, he, h1⟩ := h.routes R
    obtain ⟨D, hD0, hD⟩ := exists_disp_bound K q
    obtain ⟨e', he', hm, h0, h2⟩ := hc.exists_error hf h.cont (R + D)
    refine ⟨K, q, fun n => e n + 2 * e' (2 * n), p, n₀, Pa.small_add he (Pa.small_const_mul 2 (Pa.small_comp_mul he' 2)), fun n hn x hx => ?_⟩
    obtain ⟨h3, h4, γ, hγ⟩ := h1 n hn x hx
    have hup : ∀ k ≤ 2 * n, f k x ≤ H k x + e' (2 * n) := fun k hk => by
      have := (abs_le.1 (h2 k x (hx.trans (by linarith)))).2
      linarith [hm hk]
    have hlow : ∀ j ≤ 2 * n, ∀ z, ∀ k, ‖z - x‖ ≤ disp K q k → H j z ≤ f j z + e' (2 * n) := fun j hj z k hz => by
      have := (abs_le.1 (h2 j z (norm_le_of_sub hx (hz.trans (hD k))))).1
      linarith [hm hj]
    refine ⟨h3, fun y hy hxy => ?_, γ, fun t => ?_⟩
    · obtain ⟨γ, hγ⟩ := h4 y hy hxy
      refine ⟨γ, fun t => ⟨(hγ t).1, fun j hj => ?_⟩⟩
      linarith [(hγ t).2 j hj, hup n (by omega), hlow j hj.2 _ n (hγ t).1]
    · obtain ⟨k, hk, h5, h6⟩ := hγ t
      refine ⟨k, hk, h5, fun j hj => ?_⟩
      linarith [h6 j hj, hup k hk.2, hlow j hj.2 _ k h5]

end ThickPoints.Os
