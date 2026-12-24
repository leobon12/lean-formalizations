import ChargeContinuity.Q6Bd
import ChargeContinuity.Q6Cut
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The smooth extension `W̃` of the weight of a trial ball (p. 30, step 4)

`w` is a weight on the unit ball as in (1.3): smooth, `≥ 1`, `(1 - |x|)^{-p}` near the boundary. `exists_flat`: for the ball `B(o,r)`, `r ≤ 1`, and `κ > 0` there is a smooth `W̃ ≥ 1` on the whole space which is `W(z) = w((z - o)/r)` on the closed ball of radius `r - κ`, at most `W` on `B(o,r)`,
with all derivatives up to order `n` (order `0` included: the supremum) at most `C (1 + 1/κ)^N`; `C`, `N` depend on `w`, `n` only.
For the central ball of `StQ3`: `r = r'`, `κ = a_*/5`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Function Filter Topology
open scoped ContDiff Nat

namespace ChargeContinuity.Q6

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- the derivatives of `u ↦ u^{-p}` -/
theorem abs_iteratedDeriv_rpow_le (p : ℝ) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ i ≤ n, |iteratedDeriv i (fun u : ℝ => u ^ (-p)) u| ≤ C * (1 / u) ^ (⌈p⌉₊ + n) := by
  refine ⟨1 + ∑ k ∈ Finset.range (n + 1), |(descPochhammer ℝ k).eval (-p)|, by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (n + 1)) => abs_nonneg ((descPochhammer ℝ k).eval (-p))], fun u hu hu1 i hi => ?_⟩
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, abs_mul]
  have h1 : 1 ≤ 1 / u := by rw [le_div_iff₀ hu]; linarith
  have h2 := Finset.single_le_sum (f := fun k => |(descPochhammer ℝ k).eval (-p)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega : i < n + 1))
  refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by linarith [abs_nonneg ((descPochhammer ℝ i).eval (-p))])
  rw [abs_of_pos (Real.rpow_pos_of_pos hu _), ← Real.rpow_natCast, one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
  refine Real.rpow_le_rpow_of_exponent_ge hu hu1 ?_
  have h3 := Nat.le_ceil p
  have h4 : (i : ℝ) ≤ n := by exact_mod_cast hi
  push_cast; linarith

/-- the derivatives of the weight in the unit ball -/
theorem weight_bound [FiniteDimensional ℝ V] {w : V → ℝ} {p : ℝ} (hw : ContDiffOn ℝ ∞ w (ball 0 1)) (hb : ∃ ε > 0, ∀ x ∈ ball (0 : V) 1, 1 - ‖x‖ < ε → w x = (1 - ‖x‖) ^ (-p)) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ x ∈ ball (0 : V) 1, ∀ j ≤ n, ‖iteratedFDeriv ℝ j w x‖ ≤ C * (1 / (1 - ‖x‖)) ^ N := by
  obtain ⟨ε, hε, hb⟩ := hb
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨B, hB1, hB⟩ := exists_compact_bound isOpen_ball hw (isCompact_closedBall (0 : V) (1 - δ)) (closedBall_subset_ball (by linarith)) n
  have hf : ContDiffOn ℝ ∞ (fun x : V => 1 - ‖x‖) {0}ᶜ := fun x hx => (contDiffAt_const.sub (contDiffAt_norm ℝ hx)).contDiffWithinAt
  obtain ⟨D, hD1, hD⟩ := exists_compact_bound (K := closedBall (0 : V) 1 \ ball 0 (1 / 2)) isOpen_compl_singleton hf ((isCompact_closedBall _ _).diff isOpen_ball) (fun x hx h0 => hx.2 (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self (by norm_num))) n
  obtain ⟨C, hC1, hC⟩ := abs_iteratedDeriv_rpow_le p n
  have hn : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have hDn : 1 ≤ D ^ n := one_le_pow₀ hD1
  refine ⟨B + n ! * C * D ^ n, ⌈p⌉₊ + n, by nlinarith [one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hC1) hDn], fun x hx j hj => ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hu : 0 < 1 - ‖x‖ := by linarith
  have h1 : 1 ≤ 1 / (1 - ‖x‖) := by rw [le_div_iff₀ hu]; linarith [norm_nonneg x]
  have hN : 1 ≤ (1 / (1 - ‖x‖)) ^ (⌈p⌉₊ + n) := one_le_pow₀ h1
  have hpos : 0 ≤ n ! * C * D ^ n := by positivity
  rcases le_or_gt ‖x‖ (1 - δ) with h | h
  · refine (hB j hj x (by simpa using h)).trans ?_
    nlinarith
  · let S : Set V := ball 0 1 ∩ (closedBall 0 (1 - δ))ᶜ
    have hS : IsOpen S := isOpen_ball.inter isClosed_closedBall.isOpen_compl
    have hSn : ∀ y ∈ S, 1 - δ < ‖y‖ ∧ ‖y‖ < 1 := fun y hy => ⟨by simpa using hy.2, by simpa using hy.1⟩
    have hxS : x ∈ S := ⟨hx, by simpa using h⟩
    have he : w =ᶠ[𝓝 x] (fun u : ℝ => u ^ (-p)) ∘ fun x : V => 1 - ‖x‖ := by
      filter_upwards [hS.mem_nhds hxS] with y hy
      exact hb y hy.1 (by linarith [(hSn y hy).1, min_le_left ε (1 / 2)])
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    have h3 := comp_bound (g := fun u : ℝ => u ^ (-p)) (f := fun x : V => 1 - ‖x‖) (S := S) (T := Ioi 0) hS isOpen_Ioi
      (fun u hu => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hu)).contDiffWithinAt) (hf.mono fun y hy h0 => by have := (hSn y hy).1; rw [mem_singleton_iff.1 h0, norm_zero] at this; linarith)
      (fun y hy => by have := (hSn y hy).2; exact sub_pos.2 this) hxS (n := j) hD1 (fun i hi => hC _ hu (by linarith [norm_nonneg x]) i (hi.trans hj))
      fun i hi => hD i (hi.trans hj) x ⟨by simpa using hx1.le, by simp only [mem_ball, dist_zero_right, not_lt]; linarith⟩
    refine h3.trans ?_
    have h4 : (j ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hj
    have h5 : D ^ j ≤ D ^ n := pow_le_pow_right₀ hD1 hj
    calc _ ≤ (n ! : ℝ) * (C * (1 / (1 - ‖x‖)) ^ (⌈p⌉₊ + n)) * D ^ n := by gcongr
      _ = n ! * C * D ^ n * (1 / (1 - ‖x‖)) ^ (⌈p⌉₊ + n) := by ring
      _ ≤ _ := by gcongr; linarith

/-- the unit ball -/
theorem exists_flat_unit [FiniteDimensional ℝ V] {w : V → ℝ} {p : ℝ} (hw : ContDiffOn ℝ ∞ w (ball 0 1)) (h1 : ∀ x ∈ ball (0 : V) 1, 1 ≤ w x)
    (hb : ∃ ε > 0, ∀ x ∈ ball (0 : V) 1, 1 - ‖x‖ < ε → w x = (1 - ‖x‖) ^ (-p)) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ W : V → ℝ, (∀ x, 1 ≤ W x) ∧ (∀ x ∈ closedBall (0 : V) (1 - δ), W x = w x) ∧ (∀ x ∈ ball (0 : V) 1, W x ≤ w x) ∧ Bd n (C * (1 / δ) ^ N) W := by
  obtain ⟨C, N, hC1, hC⟩ := weight_bound hw hb n
  obtain ⟨c, hc1, hc⟩ := exists_cutoff (V := V)
  let c' := ∑ j ∈ Finset.range (n + 1), c j
  have hcc : ∀ j ≤ n, c j ≤ c' := fun j hj => Finset.single_le_sum (f := c) (fun i _ => by linarith [hc1 i]) (Finset.mem_range.2 (by omega))
  have hc'1 : 1 ≤ c' := (hc1 0).trans (hcc 0 (Nat.zero_le _))
  refine ⟨1 + 2 ^ n * (c' * 2 ^ n) * (C * 2 ^ N + 1), n + N, le_add_of_nonneg_right (by positivity), fun δ hδ hδ1 => ?_⟩
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0, hχb⟩ := hc (closedBall 0 (1 - δ)) (ball 0 (1 - δ / 2))ᶜ (δ / 2) (by linarith) fun x hx y hy => by
    simp only [mem_closedBall, dist_zero_right, mem_compl_iff, mem_ball, not_lt] at hx hy
    have := norm_sub_norm_le y x
    rw [dist_comm, dist_eq_norm]; linarith
  have h1δ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hχb' : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ c' * 2 ^ n * (1 / δ) ^ n := fun j hj x => by
    refine (hχb j x).trans ?_
    calc c j / (δ / 2) ^ j = c j * (2 * (1 / δ)) ^ j := by rw [div_eq_mul_inv, ← inv_pow]; congr 2; field_simp
      _ ≤ c' * (2 * (1 / δ)) ^ n := mul_le_mul (hcc j hj) (pow_le_pow_right₀ (by linarith) hj) (by positivity) (by linarith)
      _ = _ := by rw [mul_pow]; ring
  -- the function `χ (w - 1)`
  let G : V → ℝ := fun x => χ x * (w x - 1)
  have hwb : ContDiffOn ℝ ∞ (fun x => w x - 1) (ball 0 1) := hw.sub contDiffOn_const
  have hG0 : ∀ x : V, 1 - δ / 2 < ‖x‖ → G =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    have : χ y = 0 := hχ0 y (by simpa using (le_of_lt hy))
    simp [G, this]
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_or_ge ‖x‖ 1 with h | h
    · exact hχ.contDiffAt.mul (hwb.contDiffAt (isOpen_ball.mem_nhds (by simpa using h)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hG0 x (by linarith))
  have hGb : Bd n (2 ^ n * (c' * 2 ^ n) * (C * 2 ^ N + 1) * (1 / δ) ^ (n + N)) G := by
    refine ⟨hGs, fun j hj x => ?_⟩
    rcases lt_or_ge (1 - δ / 2) ‖x‖ with h | h
    · rw [((hG0 x h).iteratedFDeriv ℝ j).eq_of_nhds]
      have := (Bd.const (V := V) n 0).2 j hj x
      rw [abs_zero] at this
      exact this.trans (by positivity)
    · have hxb : x ∈ ball (0 : V) 1 := by simp only [mem_ball, dist_zero_right]; linarith
      have hu : δ / 2 ≤ 1 - ‖x‖ := by linarith
      have hwj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => w x - 1) x‖ ≤ (C * 2 ^ N + 1) * (1 / δ) ^ N := fun i hi => by
        have hle : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
        have h2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := x) (f := w) (g := fun _ => (1 : ℝ)) ((hw.contDiffAt (isOpen_ball.mem_nhds hxb)).of_le hle) contDiffAt_const
        change ‖iteratedFDeriv ℝ i (w - fun _ => (1 : ℝ)) x‖ ≤ _
        rw [h2]
        have h3 := (Bd.const (V := V) n 1).2 i hi x
        rw [abs_one] at h3
        have h4 : (1 / (1 - ‖x‖)) ^ N ≤ 2 ^ N * (1 / δ) ^ N := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (one_div_nonneg.2 (by linarith)) ?_ N
          calc 1 / (1 - ‖x‖) ≤ 1 / (δ / 2) := one_div_le_one_div_of_le (by linarith) hu
            _ = 2 * (1 / δ) := by field_simp
        have h5 : 1 ≤ (1 / δ) ^ N := one_le_pow₀ h1δ
        calc _ ≤ C * (1 / (1 - ‖x‖)) ^ N + 1 := (norm_sub_le _ _).trans (add_le_add (hC x hxb i hi) h3)
          _ ≤ C * (2 ^ N * (1 / δ) ^ N) + (1 / δ) ^ N := by gcongr
          _ = _ := by ring
      have h6 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ∞) hχ.contDiffOn hwb isOpen_ball.uniqueDiffOn hxb (n := j) (by exact_mod_cast le_top)
      simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hxb] at h6
      refine h6.trans ((choose_sum_le hj (fun i hi => hχb' i hi x) hwj (fun _ => norm_nonneg _) (by positivity) (by positivity)).trans (le_of_eq ?_))
      rw [pow_add]; ring
  refine ⟨fun x => 1 + G x, fun x => ?_, fun x hx => ?_, fun x hx => ?_, ((Bd.const n 1).add hGb).mono ?_⟩
  · rcases lt_or_ge ‖x‖ 1 with h | h
    · linarith [show 0 ≤ G x from mul_nonneg (hχ01 x).1 (by linarith [h1 x (by simpa using h)])]
    · linarith [(hG0 x (by linarith)).self_of_nhds]
  · simp [G, hχ1 x hx]
  · have : G x ≤ w x - 1 := mul_le_of_le_one_left (by linarith [h1 x hx]) (hχ01 x).2
    linarith
  · rw [abs_one]
    have h5 : 1 ≤ (1 / δ) ^ (n + N) := one_le_pow₀ h1δ
    linarith

/-- **The extension of the weight**, p. 30 step 4. -/
theorem exists_flat [FiniteDimensional ℝ V] {w : V → ℝ} {p : ℝ} (hw : ContDiffOn ℝ ∞ w (ball 0 1)) (h1 : ∀ x ∈ ball (0 : V) 1, 1 ≤ w x)
    (hb : ∃ ε > 0, ∀ x ∈ ball (0 : V) 1, 1 - ‖x‖ < ε → w x = (1 - ‖x‖) ^ (-p)) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (o : V) (r κ : ℝ), 0 < r → r ≤ 1 → 0 < κ → ∃ W : V → ℝ, (∀ z, 1 ≤ W z) ∧ (∀ z ∈ closedBall o (r - κ), W z = w (r⁻¹ • (z - o))) ∧
      (∀ z ∈ ball o r, W z ≤ w (r⁻¹ • (z - o))) ∧ Bd n (C * (1 + 1 / κ) ^ N) W := by
  obtain ⟨C, N, hC1, hC⟩ := exists_flat_unit hw h1 hb n
  refine ⟨C, N + n, hC1, fun o r κ hr hr1 hκ => ?_⟩
  have hκ1 : 1 ≤ 1 + 1 / κ := by linarith [one_div_pos.2 hκ]
  have hr0 : 0 < r⁻¹ := inv_pos.2 hr
  have hnorm : ∀ z, ‖r⁻¹ • (z - o)‖ = r⁻¹ * dist z o := fun z => by rw [norm_smul, Real.norm_of_nonneg hr0.le, dist_eq_norm]
  have hball : ∀ z ∈ ball o r, r⁻¹ • (z - o) ∈ ball (0 : V) 1 := fun z hz => by
    rw [mem_ball_zero_iff, hnorm, ← inv_mul_cancel₀ hr.ne']; exact mul_lt_mul_of_pos_left hz hr0
  rcases lt_or_ge r κ with h | h
  · refine ⟨fun _ => 1, fun _ => le_rfl, fun z hz => ?_, fun z hz => h1 _ (hball z hz), (Bd.const n 1).mono ?_⟩
    · exact absurd (dist_nonneg.trans (mem_closedBall.1 hz)) (by linarith)
    · rw [abs_one]; exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hκ1)
  · obtain ⟨W, hW1, hW2, hW3, hW4⟩ := hC (κ / r) (div_pos hκ hr) ((div_le_one hr).2 h)
    refine ⟨fun z => W (r⁻¹ • (z - o)), fun z => hW1 _, fun z hz => hW2 _ ?_, fun z hz => hW3 _ (hball z hz), hW4.1.comp ((contDiff_id.sub contDiff_const).const_smul _), fun j hj z => ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm]
      calc r⁻¹ * dist z o ≤ r⁻¹ * (r - κ) := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz) hr0.le
        _ = 1 - κ / r := by field_simp
    · refine (norm_iteratedFDeriv_scale_le hW4.1 o hr0.le j z).trans ?_
      have h3 : r⁻¹ ≤ 1 + 1 / κ := by
        rw [← one_div]; linarith [one_div_le_one_div_of_le hκ h]
      have h4 : 1 / (κ / r) ≤ 1 + 1 / κ := by
        rw [one_div_div, div_eq_mul_one_div]
        have := mul_le_mul_of_nonneg_right hr1 (one_div_pos.2 hκ).le
        linarith
      calc _ ≤ (1 + 1 / κ) ^ n * (C * (1 + 1 / κ) ^ N) := by
            refine mul_le_mul ((pow_le_pow_left₀ hr0.le h3 j).trans (pow_le_pow_right₀ hκ1 hj)) ((hW4.2 j hj _).trans ?_) (norm_nonneg _) (by positivity)
            gcongr
        _ = _ := by rw [pow_add]; ring

/-- the distance to the complement of the unit ball, for the form of the hypothesis in `Skel.IsBdyWeight` -/
theorem infDist_compl_ball [Nontrivial V] {x : V} (hx : x ∈ ball (0 : V) 1) : infDist x (ball (0 : V) 1)ᶜ = 1 - ‖x‖ := by
  have hx1 : ‖x‖ < 1 := by simpa using hx
  obtain ⟨e, he, hxe⟩ : ∃ e : V, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
    rcases eq_or_ne x 0 with rfl | h
    · obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
      exact ⟨e, he, by simp⟩
    · exact ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)], by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]⟩
  have hem : e ∈ (ball (0 : V) 1)ᶜ := by simp [he]
  refine le_antisymm ((infDist_le_dist_of_mem hem).trans (le_of_eq ?_)) ((le_infDist ⟨e, hem⟩).2 fun y hy => ?_)
  · have : x - e = (‖x‖ - 1) • e := by rw [sub_smul, one_smul, ← hxe]
    rw [dist_eq_norm, this, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  · have hy1 : 1 ≤ ‖y‖ := by simpa using hy
    rw [dist_comm, dist_eq_norm]; linarith [norm_sub_norm_le y x]

end ChargeContinuity.Q6
