import ChargeContinuity.C4Near
import ChargeContinuity.C4Prob

/-!
# `StC4`, part 5: one value of the noise

* `point`: one graph, one ball, a finite set of good scales.
* `ball_bound`: the bound of `StC4` for all `ζ`, `G`, `x` at once, on the event that the many good bands and the Hölder lower bound (through `near`) hold.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge (Setup)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C4
variable {d : ℕ}

theorem msh_inv (m : ℕ) : (msh m)⁻¹ = (2 : ℝ) ^ (m : ℝ) := by rw [msh, inv_pow, inv_inv, Real.rpow_natCast]

/-- **One noise value, one graph, one ball.** `δ = 8dλm2^{m-k/4}` bounds the lost sections. -/
theorem point [NeZero d] {Q : Par d} {x : St d} {G : Gr d} (hD : Reg (Q.E x)) {p : ℝ} (hw : IsBdyWeight (V3 d) Q.w p (Pl3 d)) (hl : 1 ≤ Q.lam) (hm : 2 ≤ Q.m) (hT : Q.T.Ok) (hG : IsGr (Q.E x) (V3 d) G)
    {ζ ρ cw q₀ δ κ₀ ε : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (hg : Q.g x < Q.cap) (hobj : Q.obj x G ≤ ENNReal.ofReal (1 + ζ) * Q.F x) (hcw : 0 < cw) (hq₀ : 0 ≤ q₀) (hδ1 : δ ≤ 1 / 4)
    (hnear : G.mass (Q.E x) Q.w univ ≤ ENNReal.ofReal (2 * Real.exp Q.cap) → (∃ q ∈ G.im, ‖q‖ ≤ 3 * √d) → ∀ y₀ ∈ G.im, ∀ y, ‖y - y₀‖ ≤ κ₀ → y ∈ V3 d ∧ Q.w y ≤ cw * Q.w y₀ ∧ Q.w y₀ ≤ cw * Q.w y)
    {o : Space d} {J : Finset ℤ} (hJ : J.Nonempty) {z : ℤ → Space d} {r : ℤ → ℝ} (hr : ∀ j ∈ J, 0 < r j ∧ ‖z j - o‖ ≤ r j / 4 ∧ ρ ≤ r j / 4 ∧ r j ≤ ε) (hε : 4 * ε ≤ κ₀) (hεδ : Q.lam * (Q.m * (4 * d * (2 * ε) / msh Q.m)) ≤ δ)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → 4 * r j ≤ r i) (hjoin : ∀ j ∈ J, Good (Q.E x) q₀ (z j) (r j)) :
    G.mass (Q.E x) Q.w (Metric.closedBall o ρ) ≤ ENNReal.ofReal (2 * (cw ^ 2 * q₀) / J.card + 2 * δ + ζ) * Q.obj x G := by
  have hl0 : 0 ≤ Q.lam := by linarith
  have hm2 : (2 : ℝ) ≤ Q.m := by exact_mod_cast hm
  have hlm : 2 ≤ Q.lam * Q.m := by nlinarith
  have hM : 0 < 2 * Real.exp Q.cap := by positivity
  have hF := Q.lt_exp_of_g_lt le_rfl hg
  have hO : Q.obj x G ≤ ENNReal.ofReal (2 * Real.exp Q.cap) := by
    rw [ENNReal.ofReal_mul zero_le_two]
    exact hobj.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [hζ.2])) hF.le)
  have hlog : Real.log (2 * Real.exp Q.cap) = Real.log 2 + Q.lam * Q.m / 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, Par.cap]
  have hpen := (bounds_of_obj (G := G) hM hO 0).2
  rw [hlog] at hpen
  have hl2 := Real.log_two_lt_d9
  -- the graph meets the plateau
  have hpl : ∃ q ∈ G.im, ‖q‖ ≤ 3 * √d := by
    by_contra hno
    push Not at hno
    have h1 := le_pen Q.al Q.m Q.T 0 x.2 (A := G.im) (z := 0) (ρ := 0) le_rfl fun y hy => by
      exfalso
      refine (hno y hy.1).not_ge ?_
      rw [mul_comm]
      refine NonposCharge.Proofs.norm_le_of_forall_abs_le (by norm_num) fun k => ?_
      have h2 : |y k - Q.T.z 0 k| ≤ 2 * msh Q.m := hy.2 k
      have h3 : |Q.T.z 0 k - (0 : Space d) k| ≤ 5 / 2 := hT.mem 0 k
      rw [PiLp.zero_apply, sub_zero] at h3
      have h4 : msh Q.m ≤ 1 / 4 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (by norm_num)
      have h5 := abs_add_le (y k - Q.T.z 0 k) (Q.T.z 0 k)
      rw [sub_add_cancel] at h5; linarith
    simp only [mul_zero, zero_div, add_zero] at h1
    linarith [mul_le_mul_of_nonneg_left h1 hl0]
  have hnear := hnear (bounds_of_obj (G := G) hM hO 0).1 hpl
  have hfin : Q.obj x G ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hO
  have hms := msh_pos Q.m
  have hloss : ∀ j ∈ J, Q.lam * (Q.m * (4 * d * (2 * r j) / msh Q.m)) ≤ δ := fun j hj => le_trans (by have := (hr j hj).2.2.2; gcongr) hεδ
  have hδ : 0 ≤ δ := by
    obtain ⟨j, hj⟩ := hJ
    have := (hr j hj).1
    exact le_trans (by positivity) (hloss j hj)
  by_cases hdis : Disjoint (Metric.closedBall o ρ) G.im
  · rw [mass_eq_zero hD Q.w hG Metric.isClosed_closedBall.measurableSet hdis]; exact zero_le
  obtain ⟨y₀, hy₀, hy₀G⟩ := not_disjoint_iff.1 hdis
  refine det hD (A6.bdy_cont hw) (A6.bdy_pos hw) hl0 hG hfin hy₀G (by rw [← dist_eq_norm]; exact hy₀) hcw hq₀ hζ.1 hδ (by linarith) (hnear y₀ hy₀G) hJ
    (fun j hj => ⟨(hr j hj).1, (hr j hj).2.1, (hr j hj).2.2.1, by linarith [(hr j hj).2.2.2], hloss j hj⟩) hsep hjoin hobj fun j hj => ?_
  by_contra hno
  push Not at hno
  have h1 := le_pen Q.al Q.m Q.T 0 x.2 (A := G.im) (z := z j) (ρ := 2 * r j) (by linarith [(hr j hj).1]) fun y hy => hno y hy.1
  have h2 := mul_le_mul_of_nonneg_left h1 hl0
  rw [mul_add] at h2
  linarith [hloss j hj]

theorem scale_step {J₀ : ℕ} (hJ₀ : 2 ≤ J₀) {i j : ℤ} (hij : i < j) : 4 * ((2 : ℝ) ^ J₀) ^ (-j) ≤ ((2 : ℝ) ^ J₀) ^ (-i) := by
  have hA : (4 : ℝ) ≤ (2 : ℝ) ^ J₀ := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two hJ₀
  have h4 : ((2 : ℝ) ^ J₀) ^ (-j) * (2 : ℝ) ^ J₀ ≤ ((2 : ℝ) ^ J₀) ^ (-i) := by
    rw [← zpow_add_one₀ (by positivity)]
    exact zpow_le_zpow_right₀ (by linarith) (by omega)
  have h5 : (0 : ℝ) < ((2 : ℝ) ^ J₀) ^ (-j) := by positivity
  nlinarith

/-- **One noise value, all graphs and all balls.** `n = ⌊k/(4J₀)⌋ ≥ 1`; `κ₀` the radius of `near`. -/
theorem ball_bound [NeZero d] {Q : Par d} {x : St d} (hD : Reg (Q.E x)) {p : ℝ} (hw : IsBdyWeight (V3 d) Q.w p (Pl3 d)) (hl : 1 ≤ Q.lam) (hm : 2 ≤ Q.m) (hT : Q.T.Ok) (hg : Q.g x < Q.cap)
    {C' Cg cw c C R κ₀ : ℝ} {J₀ k : ℕ} (hJ₀ : 2 ≤ J₀) (hC' : 0 < C') (hCg : 0 < Cg) (hcw : 0 < cw) (hR : 0 < R) (hc4 : c ≤ 1 / 4) (hC1 : 32 * J₀ * cw ^ 2 * Cg ≤ C) (hC2 : 32 * d ≤ C) (hn : 1 ≤ k / (4 * J₀))
    (hn1 : 4 * (2 : ℝ) ^ (-(k / 4 : ℝ)) ≤ κ₀) (hn2 : C' * msh k ≤ (2 : ℝ) ^ (-(k / 2 : ℝ)) / 4)
    (hnear : ∀ G : Gr d, IsGr (Q.E x) (V3 d) G → G.mass (Q.E x) Q.w univ ≤ ENNReal.ofReal (2 * Real.exp Q.cap) → (∃ q ∈ G.im, ‖q‖ ≤ 3 * √d) → ∀ y₀ ∈ G.im, ∀ y, ‖y - y₀‖ ≤ κ₀ → y ∈ V3 d ∧ Q.w y ≤ cw * Q.w y₀ ∧ Q.w y₀ ≤ cw * Q.w y)
    (hgood : ∀ o : Space d, ‖o‖ ≤ 6 * √d + C' → ∃ (J : Finset ℤ) (z : ℤ → Space d), J ⊆ Finset.Icc (((k / (4 * J₀) : ℕ) : ℤ) + 1) (2 * (k / (4 * J₀) : ℕ)) ∧ ((k / (4 * J₀) : ℕ) : ℝ) / 2 ≤ J.card ∧
      ∀ j ∈ J, ‖z j - o‖ ≤ ((2 : ℝ) ^ J₀) ^ (-j) / 4 ∧ Good (Q.E x) (R * Cg) (z j) (((2 : ℝ) ^ J₀) ^ (-j)))
    {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) {G : Gr d} (hG : IsGr (Q.E x) (V3 d) G) (hobj : Q.obj x G ≤ ENNReal.ofReal (1 + ζ) * Q.F x) (o : Space d) :
    G.mass (Q.E x) Q.w (Metric.closedBall o (C' * msh k)) ≤ ENNReal.ofReal (C * R / k + C * Q.lam * Q.m * (2 : ℝ) ^ ((Q.m : ℝ) - c * k) + ζ) * Q.obj x G := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hm0 : (2 : ℝ) ≤ Q.m := by exact_mod_cast hm
  have hJr : (2 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC2
  have hnk : (k : ℝ) < 4 * J₀ * ((k / (4 * J₀) : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ k (show 0 < 4 * J₀ by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hn)
  have hn0 : (1 : ℝ) ≤ (k / (4 * J₀) : ℕ) := by exact_mod_cast hn
  have hlm : 0 < Q.lam * Q.m := by positivity
  set X : ℝ := Q.lam * Q.m * (2 : ℝ) ^ ((Q.m : ℝ) - k / 4) with hX
  have hX0 : 0 < X := by positivity
  have hXc : X ≤ Q.lam * Q.m * (2 : ℝ) ^ ((Q.m : ℝ) - c * k) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) hlm.le
  have hCX : 32 * d * X ≤ C * Q.lam * Q.m * (2 : ℝ) ^ ((Q.m : ℝ) - c * k) := by
    calc _ ≤ C * (Q.lam * Q.m * (2 : ℝ) ^ ((Q.m : ℝ) - c * k)) := mul_le_mul hC2 hXc hX0.le hC0.le
      _ = _ := by ring
  have hCR : 0 ≤ C * R / k := by positivity
  rcases lt_or_ge (1 / 4) (8 * d * X) with hbig | hsmall
  · -- the claim is trivial
    refine ((measure_mono (subset_univ _)).trans mass_le_obj).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_))
    linarith [hζ.1]
  by_cases hx : ‖o‖ ≤ 6 * √d + C'
  swap
  · have hdis : Disjoint (Metric.closedBall o (C' * msh k)) G.im := disjoint_left.2 fun y hy hy' => hx (by
      have h3 : ‖y‖ < 6 * √d := mem_ball_zero_iff.1 (hG.sub hy')
      have h4 : ‖y - o‖ ≤ C' * msh k := by rw [← dist_eq_norm]; exact hy
      have h5 : C' * msh k ≤ C' := mul_le_of_le_one_right hC'.le (msh_le_one k)
      rw [norm_sub_rev] at h4
      linarith [norm_sub_norm_le o y])
    rw [mass_eq_zero hD Q.w hG Metric.isClosed_closedBall.measurableSet hdis]; exact zero_le
  obtain ⟨J, z, hJs, hJc, hJ⟩ := hgood o hx
  have hJc0 : (0 : ℝ) < J.card := by linarith
  have hJne : J.Nonempty := Finset.card_pos.1 (by exact_mod_cast hJc0)
  have hsc := fun j (hj : j ∈ J) => scales hJ₀ (hJs hj)
  have hloss : Q.lam * (Q.m * (4 * d * (2 * (2 : ℝ) ^ (-(k / 4 : ℝ))) / msh Q.m)) = 8 * d * X := by
    rw [div_eq_mul_inv, msh_inv, hX, sub_eq_add_neg, Real.rpow_add two_pos]; ring
  have key := point hD hw hl hm hT hG hζ hg hobj hcw (mul_pos hR hCg).le hsmall (hnear G hG) hJne (ρ := C' * msh k) (o := o) (z := z) (r := fun j => ((2 : ℝ) ^ J₀) ^ (-j))
    (fun j hj => ⟨by positivity, (hJ j hj).1, hn2.trans (div_le_div_of_nonneg_right (hsc j hj).1 (by norm_num)), (hsc j hj).2⟩) hn1 hloss.le (fun i _ j _ hij => scale_step hJ₀ hij) fun j hj => (hJ j hj).2
  refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have h3 : 2 * (cw ^ 2 * (R * Cg)) / J.card ≤ C * R / k := by
    have h4 : (k : ℝ) ≤ 16 * J₀ * J.card := by nlinarith
    calc _ ≤ 2 * (cw ^ 2 * (R * Cg)) / (k / (16 * J₀)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          rw [div_le_iff₀ (by positivity)]; linarith
      _ = 32 * J₀ * cw ^ 2 * Cg * R / k := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hR.le) hk0.le
  linarith [mul_pos hd0 hX0]

end ChargeContinuity.C4
