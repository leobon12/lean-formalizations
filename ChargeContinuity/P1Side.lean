import ChargeContinuity.A7Skel

/-!
# `StP1`, part 1: one path, its first exits from concentric bands, and the number of unbalanced levels, (5.4)

`Q : [0,ℓ] → V` is parametrized by length and starts at `p`; `r_i = A⁻¹ ^ i`, `A ≥ 2`; the centres `z_i` are within `r_i/1000` of `p`. `hit Q ℓ z c` is the first time at which `Q` is at distance `≥ c` from `z` (`ℓ` if there is none).

* `count_bad`: `b_i ≤ a_i`, `a_{i+1} ≤ b_i` and `m ≤ b_N` give `m ≤ θ^{#{i : b_i < θ a_i}} a_n`.
* `card_unbalanced`: at most `n/8` of the levels in `[n,2n]` whose outer sphere is left have no arm `Q|_[s,t]` with `θ t ≤ s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (Sh gau cband IsPath IsArm)
open scoped ENNReal

namespace ChargeContinuity.P1
variable {d : ℕ}

/-! ### Counting -/

theorem count_bad {a b : ℕ → ℝ} {θ m : ℝ} (hθ : 0 < θ) {N : ℕ} (hba : ∀ i, b i ≤ a i) (hab : ∀ i, i < N → a (i + 1) ≤ b i) (hm : m ≤ b N) :
    ∀ k n : ℕ, n + k = N → m ≤ θ ^ ((Finset.Icc n N).filter fun i => b i < θ * a i).card * a n := by
  have hstep : ∀ (n : ℕ) (T : Finset ℕ), n ∉ T → ∀ c : ℝ, m ≤ θ ^ (T.filter fun i => b i < θ * a i).card * c → c ≤ b n →
      m ≤ θ ^ ((insert n T).filter fun i => b i < θ * a i).card * a n := fun n T hn c h1 h2 => by
    rw [Finset.filter_insert]
    have hp : 0 < θ ^ (T.filter fun i => b i < θ * a i).card := by positivity
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun h' => hn (Finset.mem_filter.1 h').1), pow_succ, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h.le) hp.le)
    · exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hba n)) hp.le)
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = N := hn
    have h := hstep n ∅ (Finset.notMem_empty _) (b n) (by simpa using hm) le_rfl
    rwa [show Finset.Icc n n = insert n ∅ by simp]
  | succ k ih =>
    intro n hn
    have h := hstep n (Finset.Icc (n + 1) N) (by simp) (a (n + 1)) (ih (n + 1) (by omega)) (hab n (by omega))
    rwa [Finset.insert_Icc_add_one_left_eq_Icc (by omega)] at h

/-! ### First hits -/

/-- the first time in `[0,ℓ]` at which `Q` is at distance `≥ c` from `z`; `ℓ` if there is none -/
def hit (Q : ℝ → Space d) (ℓ : ℝ) (z : Space d) (c : ℝ) : ℝ := sInf {t | t ∈ Icc 0 ℓ ∧ (c ≤ ‖Q t - z‖ ∨ t = ℓ)}

theorem hit_spec {Q : ℝ → Space d} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hQ : ContinuousOn Q (Icc 0 ℓ)) (z : Space d) (c : ℝ) :
    hit Q ℓ z c ∈ Icc 0 ℓ ∧ (c ≤ ‖Q (hit Q ℓ z c) - z‖ ∨ hit Q ℓ z c = ℓ) ∧ ∀ t ∈ Icc 0 ℓ, (c ≤ ‖Q t - z‖ ∨ t = ℓ) → hit Q ℓ z c ≤ t := by
  have hcl : IsClosed {t | t ∈ Icc 0 ℓ ∧ (c ≤ ‖Q t - z‖ ∨ t = ℓ)} := by
    have h1 : IsClosed (Icc 0 ℓ ∩ (fun t => ‖Q t - z‖) ⁻¹' Ici c) := (hQ.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h2 : IsClosed (Icc 0 ℓ ∩ {ℓ}) := isClosed_Icc.inter isClosed_singleton
    convert h1.union h2 using 1
    ext t; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ici, mem_singleton_iff]; tauto
  have hbd : BddBelow {t | t ∈ Icc 0 ℓ ∧ (c ≤ ‖Q t - z‖ ∨ t = ℓ)} := ⟨0, fun t ht => ht.1.1⟩
  have hmem := hcl.csInf_mem ⟨ℓ, right_mem_Icc.2 hℓ, Or.inr rfl⟩ hbd
  exact ⟨hmem.1, hmem.2, fun t ht h => csInf_le hbd ⟨ht, h⟩⟩

/-! ### Radii -/

section Radii
variable {A : ℝ}

theorem rad_pos (hA : 2 ≤ A) (i : ℕ) : 0 < A⁻¹ ^ i := by positivity

theorem rad_half (hA : 2 ≤ A) {i j : ℕ} (h : i < j) : A⁻¹ ^ j ≤ A⁻¹ ^ i / 2 := by
  have h1 : A⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hA
  have h0 : 0 ≤ A⁻¹ := by positivity
  calc A⁻¹ ^ j ≤ A⁻¹ ^ (i + 1) := pow_le_pow_of_le_one h0 (h1.trans (by norm_num)) h
    _ = A⁻¹ ^ i * A⁻¹ := pow_succ _ _
    _ ≤ A⁻¹ ^ i * (1 / 2) := by gcongr
    _ = A⁻¹ ^ i / 2 := by ring

theorem rad_le (hA : 2 ≤ A) {i j : ℕ} (h : i ≤ j) : A⁻¹ ^ j ≤ A⁻¹ ^ i := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · linarith [rad_half hA h, rad_pos hA i]

end Radii

theorem norm_shift (q a b : Space d) : ‖q - a‖ ≤ ‖q - b‖ + ‖a - b‖ := by
  have h := norm_sub_le (q - b) (a - b)
  rwa [sub_sub_sub_cancel_right] at h

/-! ### Balanced arms -/

/-- there is an arm of the band `6r, 7r` about `z` on `Q`, after the time `s > 0`, whose end `t` satisfies `θ t ≤ s` -/
def BalArm (G : ExtMetric (Space d)) (Q : ℝ → Space d) (ℓ : ℝ) (z : Space d) (r θ : ℝ) : Prop :=
  ∃ s t, 0 < s ∧ s < t ∧ t ≤ ℓ ∧ θ * t ≤ s ∧ IsArm .round G z r 6 7 Q s t

theorem balArm_of_hit {G : ExtMetric (Space d)} (hG : Reg G) {V : Set (Space d)} {Q : ℝ → Space d} {ℓ θ r : ℝ} {z : Space d} (hθ : 0 < θ) (hr : 0 < r) (hQ : IsArc G V Q ℓ)
    (h0 : ‖Q 0 - z‖ < 6 * r) (h1 : 7 * r ≤ ‖Q ℓ - z‖) (h : θ * hit Q ℓ z (7 * r) ≤ hit Q ℓ z (6 * r)) : BalArm G Q ℓ z r θ := by
  have hc := hQ.continuousOn hG
  obtain ⟨s, t, hs, hst, ht, h2, h3, h4, h5⟩ := A7.exists_arm (A7.continuous_gau .round z) hc hQ.nonneg (p := r * 6) (q := r * 7) (by linarith)
    (show ‖Q 0 - z‖ ≤ r * 6 by linarith) (show r * 7 ≤ ‖Q ℓ - z‖ by linarith)
  change ‖Q s - z‖ = r * 6 at h2
  have hs0 : 0 < s := hs.lt_of_ne (by rintro rfl; rw [h2] at h0; linarith)
  obtain ⟨ha1, ha2, -⟩ := hit_spec hQ.nonneg hc z (7 * r)
  have hta : t ≤ hit Q ℓ z (7 * r) := by
    by_contra hlt
    have hlt := not_le.1 hlt
    rcases ha2 with h6 | h6
    · have h7 : ‖Q (hit Q ℓ z (7 * r)) - z‖ < r * 7 := h5 _ ⟨ha1.1, hlt⟩
      linarith
    · linarith
  have hbs : hit Q ℓ z (6 * r) ≤ s := (hit_spec hQ.nonneg hc z (6 * r)).2.2 s ⟨hs, hst.le.trans ht⟩ (Or.inl (by rw [h2, mul_comm]))
  refine ⟨s, t, hs0, hst, ht, (mul_le_mul_of_nonneg_left hta hθ.le).trans (h.trans hbs), A7.isPath_sub (A7.isPath_of_arc hQ) hs hst.le ht, fun x hx => ?_, Or.inl ⟨h2, h3⟩⟩
  change r * 6 ≤ gau .round (Q x - z) ∧ gau .round (Q x - z) ≤ r * 7
  rcases hx.1.eq_or_lt with rfl | hx1
  · exact ⟨h2.ge, h2.le.trans (by linarith)⟩
  rcases hx.2.eq_or_lt with rfl | hx2
  · exact ⟨le_trans (by linarith) h3.ge, h3.le⟩
  · exact ⟨(h4 x ⟨hx1, hx2⟩).1.le, (h4 x ⟨hx1, hx2⟩).2.le⟩

/-- the constant `θ` of the balance, `log(1/θ) = 8(2C₇+1)` -/
def th (C₇ : ℝ) : ℝ := Real.exp (-(8 * (2 * C₇ + 1)))

theorem th_pos (C₇ : ℝ) : 0 < th C₇ := Real.exp_pos _
theorem th_le {C₇ : ℝ} (h : 0 ≤ C₇) : th C₇ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

open Classical in
/-- **(5.4)**: a path from `p` of length `≤ e^{(C₇+1)n}`, whose way to distance `r_{2n}` costs at least `e^{-C₇n}`, has at most `n/8` levels `i ∈ [n,2n]` whose outer sphere separates its ends and at which there is no balanced arm. -/
theorem card_unbalanced {G : ExtMetric (Space d)} (hG : Reg G) {V : Set (Space d)} {Q : ℝ → Space d} {ℓ A C₇ : ℝ} {n : ℕ} {z : ℕ → Space d} (hA : 2 ≤ A) (hC : 0 ≤ C₇) (hQ : IsArc G V Q ℓ)
    (hz : ∀ i, ‖z i - Q 0‖ ≤ A⁻¹ ^ i / 1000) (hexit : ∀ y ∈ V, A⁻¹ ^ (2 * n) ≤ ‖y - Q 0‖ → ENNReal.ofReal (Real.exp (-(C₇ * n))) ≤ intDist G V (Q 0) y)
    (hℓ : ℓ ≤ Real.exp ((C₇ + 1) * n)) :
    8 * ((Finset.Icc n (2 * n)).filter fun i => 7 * A⁻¹ ^ i ≤ ‖Q ℓ - z i‖ ∧ ¬ BalArm G Q ℓ (z i) (A⁻¹ ^ i) (th C₇)).card ≤ n := by
  have hc := hQ.continuousOn hG
  by_cases hfar : 7 * A⁻¹ ^ (2 * n) ≤ ‖Q ℓ - z (2 * n)‖
  swap
  · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]; · omega
    rintro i hi ⟨h1, -⟩
    refine hfar ?_
    rcases (Finset.mem_Icc.1 hi).2.eq_or_lt with rfl | h2
    · exact h1
    · have h3 := norm_shift (Q ℓ) (z i) (Q 0)
      have h4 := norm_shift (Q ℓ) (Q 0) (z (2 * n))
      rw [norm_sub_rev (Q 0)] at h4
      linarith [hz i, hz (2 * n), rad_half hA h2, rad_pos hA i]
  set b : ℕ → ℝ := fun i => hit Q ℓ (z i) (6 * A⁻¹ ^ i) with hb
  set a : ℕ → ℝ := fun i => hit Q ℓ (z i) (7 * A⁻¹ ^ i) with ha
  have hbs := fun i => hit_spec hQ.nonneg hc (z i) (6 * A⁻¹ ^ i)
  have has := fun i => hit_spec hQ.nonneg hc (z i) (7 * A⁻¹ ^ i)
  have hba : ∀ i, b i ≤ a i := fun i => (hbs i).2.2 _ (has i).1 ((has i).2.1.imp_left fun h => by linarith [rad_pos hA i])
  have hab : ∀ i, i < 2 * n → a (i + 1) ≤ b i := fun i _ => (has (i + 1)).2.2 _ (hbs i).1 ((hbs i).2.1.imp_left fun h => by
    have h3 := norm_shift (Q (b i)) (z i) (Q 0)
    have h4 := norm_shift (Q (b i)) (Q 0) (z (i + 1))
    rw [norm_sub_rev (Q 0)] at h4
    change 7 * A⁻¹ ^ (i + 1) ≤ ‖Q (b i) - z (i + 1)‖
    change 6 * A⁻¹ ^ i ≤ ‖Q (b i) - z i‖ at h
    linarith [hz i, hz (i + 1), rad_half hA (Nat.lt_add_one i), rad_pos hA i])
  have hm : Real.exp (-(C₇ * n)) ≤ b (2 * n) := by
    have h1 : 6 * A⁻¹ ^ (2 * n) ≤ ‖Q (b (2 * n)) - z (2 * n)‖ := (hbs (2 * n)).2.1.elim id fun h => by
      change b (2 * n) = ℓ at h
      rw [h]; linarith [rad_pos hA (2 * n)]
    have hmem : b (2 * n) ∈ Icc 0 ℓ := (hbs (2 * n)).1
    have h3 := norm_shift (Q (b (2 * n))) (z (2 * n)) (Q 0)
    have h2 := (hexit _ (hQ.mapsTo hmem) (by linarith [hz (2 * n), rad_pos hA (2 * n)])).trans (hQ.intDist_le (left_mem_Icc.2 hQ.nonneg) hmem)
    rwa [zero_sub, abs_neg, abs_of_nonneg hmem.1, ENNReal.ofReal_le_ofReal_iff hmem.1] at h2
  have hcount := count_bad (th_pos C₇) hba hab hm n n (by omega)
  have hsub : ((Finset.Icc n (2 * n)).filter fun i => 7 * A⁻¹ ^ i ≤ ‖Q ℓ - z i‖ ∧ ¬ BalArm G Q ℓ (z i) (A⁻¹ ^ i) (th C₇)).card ≤ ((Finset.Icc n (2 * n)).filter fun i => b i < th C₇ * a i).card := by
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨h1, not_le.1 fun h => h3 (balArm_of_hit hG (th_pos _) (rad_pos hA i) hQ ?_ h2 h)⟩
    rw [norm_sub_rev]; linarith [hz i, rad_pos hA i]
  refine (Nat.mul_le_mul_left 8 hsub).trans ?_
  set k := ((Finset.Icc n (2 * n)).filter fun i => b i < th C₇ * a i).card
  have h1 : Real.exp (-(C₇ * n)) ≤ Real.exp (k * (-(8 * (2 * C₇ + 1))) + (C₇ + 1) * n) := by
    rw [Real.exp_add, Real.exp_nat_mul]
    exact hcount.trans (mul_le_mul_of_nonneg_left ((has n).1.2.trans hℓ) (pow_nonneg (th_pos _).le _))
  have h2 := Real.exp_le_exp.1 h1
  have h3 : (2 * C₇ + 1) * (8 * (k : ℝ)) ≤ (2 * C₇ + 1) * n := by linarith
  exact_mod_cast le_of_mul_le_mul_left h3 (by linarith)

end ChargeContinuity.P1
