import ThickPoints.SkelRT3
import PositiveQMetric.Prelim.E21PolynomialOscillation
import NonposCharge.Proofs.S16PolExp

/-!
# E4 and E5: one error `o(n)`, and the oscillation of the bands

E4 is a diagonal choice; monotonicity of `Φ` is not needed (`exists_small`). E5 is the Gaussian tail of the oscillation at polynomial distance, Borel–Cantelli for countably many radii and errors, and E4; the finitely many small `n` are repaired by continuity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge

namespace ThickPoints.Od

open RT3 (disp Osc)

/-! ### E4 -/

/-- E4 without monotonicity. -/
theorem exists_small (Φ : ℕ → ℝ → Prop) (h : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Φ n (n / (m + 1))) : ∃ e, RT3.Small e ∧ ∀ᶠ n in atTop, Φ n (e n) := by
  classical
  choose N hN using fun m => eventually_atTop.1 (h m)
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N m ≤ n) n
  have hk : Tendsto k atTop atTop := tendsto_atTop.2 fun m => by
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  refine ⟨fun n => n / ((k n : ℝ) + 1), ?_, ?_⟩
  · refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [Function.comp]
    field_simp
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN _ n (Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le n) hn)

theorem main_E4 : RT3.StE4 := fun Φ _ h => exists_small Φ h

/-- The finitely many small `n` can be repaired, if some error exists for each `n`. -/
theorem small_all {Φ : ℕ → ℝ → Prop} (h : ∃ e, RT3.Small e ∧ ∀ᶠ n in atTop, Φ n (e n)) (h' : ∀ n, ∃ η, Φ n η) : ∃ e, RT3.Small e ∧ ∀ n, Φ n (e n) := by
  classical
  obtain ⟨e, he, h⟩ := h
  choose b hb using h'
  refine ⟨fun n => if Φ n (e n) then e n else b n, he.congr' ?_, fun n => ?_⟩
  · filter_upwards [h] with n hn
    rw [ite_eq_left hn]
  · show Φ n (if Φ n (e n) then e n else b n)
    split_ifs with h1
    exacts [h1, hb n]

/-! ### E5 -/

variable {d : ℕ}

/-- `disp` is monotone in the constant. -/
theorem disp_mono {C C' : ℝ} (h : C ≤ C') (q n : ℕ) : disp C q n ≤ disp C' q n := by
  unfold disp; gcongr

/-- Oscillation from a countable family of bounds, for one sequence of continuous functions. -/
theorem osc_of_eventually {H : ℕ → Space d → ℝ} (hc : ∀ n, Continuous (H n))
    (h : ∀ R C q m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x y : Space d, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |H n x - H n y| ≤ n / ((m : ℝ) + 1)) : Osc H := by
  intro R C q
  obtain ⟨R', hR⟩ := exists_nat_ge R
  obtain ⟨C', hC⟩ := exists_nat_ge C
  refine small_all (Φ := fun n η => ∀ x y : Space d, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |H n x - H n y| ≤ η) (exists_small (fun n η => ∀ x y : Space d, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |H n x - H n y| ≤ η) fun m => ?_) fun n => ?_
  · filter_upwards [h R' C' q m] with n hn x y hx hxy
    exact hn x y (hx.trans hR) (hxy.trans (disp_mono hC q n))
  · obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space d) (R + disp C q n)).exists_bound_of_continuousOn (hc n).continuousOn
    refine ⟨B + B, fun x y hx hxy => (abs_sub _ _).trans (add_le_add (hB x ?_) (hB y ?_))⟩
    · rw [mem_closedBall_zero_iff]; linarith [(norm_nonneg _).trans hxy]
    · rw [mem_closedBall_zero_iff]
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith

variable [NeZero d]

/-- The oscillation at polynomial distance is at most `δ n` for all large `n`, almost surely. -/
theorem ae_osc_le (K : NoiseKernel d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R C q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x y : Space d, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |S.H 0 n x ω - S.H 0 n y ω| ≤ δ * n := by
  obtain ⟨A, c, hA, hc, h⟩ := sharp_field_polynomial_oscillation_tail K.2 (by positivity : (0 : ℝ) ≤ C * 2 ^ q) R.cast_nonneg q.cast_nonneg hδ (0 : Space d)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  have hs := NonposCharge.Proofs.summable_exp_log hc A 0
  simp only [zero_mul, Real.exp_zero, one_mul] at hs
  let F : ℕ → Set Ω := fun n => {ω | ¬ ∀ x y : Space d, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |S.H 0 n x ω - S.H 0 n y ω| ≤ δ * n}
  have hF : ∀ n ≥ n₀, P (F n) ≤ ENNReal.ofReal (A * Real.exp (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))) := fun n hn => by
    have hb := S.band_le (s := 0) (t := n) n.cast_nonneg
    rw [neg_zero, Real.rpow_zero] at hb
    refine (measure_mono fun ω hω => ?_).trans (hn₀ n hn S.whiteNoise hb)
    rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, y, hx, hxy, hlt⟩ := hω
    have hr : disp C q n ≤ (C * 2 ^ q : ℝ) * ((1 + (n : ℝ)) ^ (q : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) := by
      rw [Real.rpow_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, ← mul_assoc, mul_assoc (C : ℝ), ← mul_pow]
      unfold disp
      gcongr
      linarith [n.cast_nonneg (α := ℝ)]
    refine ⟨x, fun i => ?_, x, fun i => ?_, y, fun i => ?_, hlt⟩
    · rw [PiLp.zero_apply, sub_zero]; exact (PiLp.norm_apply_le x i).trans hx
    · rw [sub_self, abs_zero]; positivity
    · rw [abs_sub_comm]; exact ((PiLp.norm_apply_le (x - y) i).trans hxy).trans hr
  have hsum : ∑' n, P (F (n + n₀)) ≠ ⊤ :=
    ne_top_of_le_ne_top ((summable_nat_add_iff n₀).2 hs).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => hF (n + n₀) (Nat.le_add_left _ _))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨m, hm⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (m + n₀)] with n hn
  have h1 := hm (n - n₀) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h1
  exact not_not.1 h1

theorem main_E5 : RT3.StE5 := by
  intro d _ K Ω _ P S
  have h : ∀ᵐ ω ∂P, ∀ R C q m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x y : Space d, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |S.H 0 n x ω - S.H 0 n y ω| ≤ 1 / ((m : ℝ) + 1) * n :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun C => ae_all_iff.2 fun q => ae_all_iff.2 fun m => ae_osc_le K S R C q (by positivity)
  filter_upwards [h] with ω h
  refine osc_of_eventually (fun n => (S.continuous_H n.cast_nonneg ω).neg) fun R C q m => ?_
  filter_upwards [h R C q m] with n hn x y hx hxy
  have := hn x y hx hxy
  rwa [← abs_neg, one_div_mul_eq_div, neg_sub, ← neg_sub_neg] at this

end ThickPoints.Od
