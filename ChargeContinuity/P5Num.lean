import ChargeContinuity.P5Det

/-!
# `StP5`, part 2: one realization

`one_omega`: a trimmed minimizing path, the clearance of `StP4`, the good levels of `StD6` with the test: one good level `i ∈ [m,2m]` gives the crossing, `exists_crossing`. Here the weight is compared with `w(P(q))` on the balls `B(z_j,8r_j)`, `j > i - ⌊m/3⌋`, by `A6.log_weight_lip`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.P5
variable {d : ℕ} {D E : ExtMetric (Space d)} {w : Space d → ℝ} {U : Set (Space d)} {P : ℝ → Space d} {u v : ℝ}

theorem tri (x y c : Space d) : ‖x - y‖ ≤ ‖c - x‖ + ‖y - c‖ := by
  rw [norm_sub_rev c x, norm_sub_rev y c]; exact norm_sub_le_norm_sub_add_norm_sub x c y

/-- the points of the trimmed path before a later different point are far from both ends -/
theorem trim_far {ρ u' v' q e : ℝ} (hP : ContinuousOn P (Icc u v)) (h : IsTrim P u v ρ u' v') (hq : u' ≤ q) (hqe : q ≤ e) (he : e ≤ v') (hne : P q ≠ P e) : ρ ≤ ‖P q - P u‖ ∧ ρ ≤ ‖P q - P v‖ := by
  have hlt : q < e := lt_of_le_of_ne hqe fun h' => hne (by rw [h'])
  have hqv : q < v' := hlt.trans_le he
  refine ⟨?_, (h.far_right q (h.left.trans hq) hqv).le⟩
  rcases hq.eq_or_lt with rfl | h1
  · have hc : ContinuousWithinAt (fun s => ‖P s - P u‖) (Ioc u' v') u' :=
      ((hP u' ⟨h.left, h.le.trans h.right⟩).mono fun s hs => ⟨h.left.trans hs.1.le, hs.2.trans h.right⟩).sub continuousWithinAt_const |>.norm
    have : (𝓝[Ioc u' v'] u').NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hqv.ne]
      exact left_mem_Icc.2 hqv.le
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun s hs => (h.far_left s hs.1 hs.2).le)
  · exact (h.far_left q h1 hqv.le).le

/-- the radii of the levels in use -/
theorem rad_le {A : ℝ} (hA : 2 ≤ A) {m j : ℕ} (h : 2 * m ≤ 3 * j) : Lvl.rad A j ≤ Real.exp (-(m / 3)) := by
  have h1 : Lvl.rad A j = Real.exp (-(j * Real.log A)) := by
    rw [Lvl.rad, zpow_neg, zpow_natCast, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
  rw [h1]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h2 : (2 * m : ℝ) ≤ 3 * j := by exact_mod_cast h
  have h3 : 1 / 2 ≤ Real.log A := by linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hA]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem one_omega {p : ℝ} {Pl : Set (Space d)} (hw : IsBdyWeight U w p Pl) (hD : Reg D)
    {Cw : ℝ} (hCw : 1 ≤ Cw) (hosc : ∀ x ∈ U, ∀ y : Space d, ‖x - y‖ ≤ A6.clr U x / 2 → |Real.log (w x) - Real.log (w y)| ≤ Cw * ‖x - y‖ / A6.clr U x)
    {w₀ A : ℝ} (hw₀ : 0 < w₀) (hw₀' : d * w₀ ≤ 1 / 1000) (hA : 2 ≤ A) {m : ℕ} {N : ℝ} {C₁₀ σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4)
    (hn1 : 9 * Cw * Real.exp (-(m / 3)) * Real.exp (C₁₀ * N) ≤ σ) (hn2 : 9 * Real.exp (-(m / 3)) ≤ Real.exp (-N)) (hn3 : 2 * Real.exp N ≤ Real.exp (2 * m))
    (hP : IsMin D w U P u v) (hcost : wdist D w U (P u) (P v) ≤ ENNReal.ofReal (Real.exp N)) (hclr : ∀ q ∈ Icc u v, Real.exp (-(C₁₀ * N)) ≤ Metric.infDist (P q) Uᶜ)
    {u' v' : ℝ} (htr : IsTrim P u v (Real.exp (-N)) u' v') {q e : ℝ} (hq : u' ≤ q) (hqe : q ≤ e) (he : e ≤ v') (hfar : 4 * A⁻¹ ^ m < ‖P q - P e‖)
    {i : ℕ} (hi : i ∈ Finset.Icc m (2 * m)) {S bs Ms b' : ℝ}
    (harm : ENNReal.ofReal (bs * S) ≤ armCost .round D (ctr w₀ A m i (P q)) (Lvl.rad A i) 1 2)
    (hrun : ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsSpanRun D w₀ A 2 8 m i (P q) γ ℓ s₀ s₁ → rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w₀ A m i (P q)) (5 * Lvl.rad A i)) ≤ Ms * S)
    (htest : HTestAt D E (ctr w₀ A m i (P q)) (Lvl.rad A i) (Ms * S) b') :
    ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ e ∧ wlen D w P q q₁ ≤ ENNReal.ofReal (w (P q) / 2 * (Ms * S)) ∧ wlen D w P s₁ s₂ ≤ wlen D w P q q₁ ∧
      ENNReal.ofReal (Real.exp (-σ) * w (P q) * (bs * S)) ≤ wlen D w P s₁ s₂ ∧ wdist E w U (P s₁) (P s₂) ≤ ENNReal.ofReal (Real.exp (2 * σ) * b') * wlen D w P s₁ s₂ := by
  have hA0 : 0 < A := by linarith
  have hcw := A6.bdy_cont hw
  have hpos := A6.bdy_pos hw
  have hc : ContinuousOn P (Icc u v) := NonposCharge.Proofs.isCurve_continuousOn hD hP.curve
  have hqu : u ≤ q := htr.left.trans hq
  have hev : e ≤ v := he.trans htr.right
  have hqv : q ≤ v := hqe.trans hev
  have hPq : P q ∈ U := hP.mapsTo ⟨hqu, hqv⟩
  have hlam : 1 ≤ w (P q) := hw.one_le _ hPq
  have hlam0 : 0 < w (P q) := by linarith
  have hr : ∀ j, 0 < Lvl.rad A j := fun j => zpow_pos hA0 _
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  -- the centres
  have hctr : ∀ j ≤ 2 * m, ‖ctr w₀ A m j (P q) - P q‖ ≤ Lvl.rad A j / 1000 := fun j hj => by
    refine (Sep.norm_site_sub_le hw₀ (by linarith) (by exact_mod_cast hj) (P q)).trans ?_
    change d * w₀ * Lvl.rad A j ≤ _
    nlinarith [hr j]
  have hclr0 : Real.exp (-(C₁₀ * N)) ≤ A6.clr U (P q) := hclr q ⟨hqu, hqv⟩
  have hclrpos : 0 < A6.clr U (P q) := (Real.exp_pos _).trans_le hclr0
  -- the oscillation of the weight
  have hee : Real.exp (-(C₁₀ * N)) * Real.exp (C₁₀ * N) = 1 := by rw [← Real.exp_add]; simp
  have hloc : ∀ j ≤ 2 * m, 2 * m ≤ 3 * j → ∀ y, ‖y - ctr w₀ A m j (P q)‖ < 8 * Lvl.rad A j → y ∈ U ∧ Real.exp (-σ) * w (P q) ≤ w y ∧ w y ≤ Real.exp σ * w (P q) := fun j hj hj' y hy => by
    have h1 : ‖P q - y‖ ≤ 9 * Real.exp (-(m / 3)) := by
      have h2 := tri (P q) y (ctr w₀ A m j (P q))
      linarith [hctr j hj, rad_le hA hj', hr j]
    set ζ := Real.exp (-(C₁₀ * N))
    have hζ : 0 < ζ := Real.exp_pos _
    have h3 : Cw * (9 * Real.exp (-(m / 3))) ≤ σ * ζ := by
      calc Cw * (9 * Real.exp (-(m / 3))) = 9 * Cw * Real.exp (-(m / 3)) * Real.exp (C₁₀ * N) * ζ := by rw [mul_assoc _ (Real.exp (C₁₀ * N)), mul_comm (Real.exp (C₁₀ * N)), hee]; ring
        _ ≤ σ * ζ := mul_le_mul_of_nonneg_right hn1 hζ.le
    have h9 : 0 ≤ 9 * Real.exp (-(m / 3)) := by positivity
    have h4 : ‖P q - y‖ ≤ A6.clr U (P q) / 2 := by nlinarith
    have hyU : y ∈ U := A6.mem_of_clr_pos (by linarith [A6.clr_le_add U (P q) y])
    have h5 : |Real.log (w (P q)) - Real.log (w y)| ≤ σ := by
      refine (hosc _ hPq y h4).trans ?_
      rw [div_le_iff₀ hclrpos]
      calc Cw * ‖P q - y‖ ≤ Cw * (9 * Real.exp (-(m / 3))) := by gcongr
        _ ≤ σ * ζ := h3
        _ ≤ _ := by gcongr
    have hwy := hpos y hyU
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    refine ⟨hyU, ?_, ?_⟩
    · rw [← Real.exp_log hwy]; nth_rw 1 [← Real.exp_log hlam0]
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_log hwy]; nth_rw 1 [← Real.exp_log hlam0]
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hlo : 1 / 2 ≤ Real.exp (-σ) := by linarith [Real.add_one_le_exp (-σ)]
  have hhi : Real.exp σ ≤ 2 := by
    have h1 : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos σ]
  -- far from the ends
  obtain ⟨f1, f2⟩ := trim_far hc htr hq hqe he fun h => by rw [h, sub_self, norm_zero] at hfar; exact absurd hfar (not_lt.2 (by positivity))
  have hends : ∀ x, Real.exp (-N) ≤ ‖P q - x‖ → ∀ j ≤ 2 * m, 2 * m ≤ 3 * j → 8 * Lvl.rad A j ≤ ‖x - ctr w₀ A m j (P q)‖ := fun x hx j hj hj' => by
    have h2 := tri (P q) x (ctr w₀ A m j (P q))
    linarith [hctr j hj, rad_le hA hj', hr j]
  have hlev : ∀ j ∈ Finset.Ioc (i - m / 3) i, j ≤ 2 * m ∧ 2 * m ≤ 3 * j := fun j hj => by
    have := Finset.mem_Ioc.1 hj; omega
  have hsp := hrun P _ u v (isSpanRun (s₀ := w₀) (A := A) (n := m) (i := i) (x := P q) (C₄ := 2) hD hcw hpos hP hlam0 hA0
    (fun j hj y hy => by
      obtain ⟨g1, g2, g3⟩ := hloc j (hlev j hj).1 (hlev j hj).2 y hy
      exact ⟨g1, by nlinarith, by nlinarith⟩)
    (fun j hj => ⟨hends _ f1 j (hlev j hj).1 (hlev j hj).2, hends _ f2 j (hlev j hj).1 (hlev j hj).2⟩) (by
      have h1 : (wlen D w P u v).toReal ≤ Real.exp N := by rw [hP.eq]; exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hcost
      have h2 : 2 / w (P q) ≤ 2 := div_le_self two_pos.le hlam
      calc _ ≤ 2 * Real.exp N := mul_le_mul h2 h1 ENNReal.toReal_nonneg two_pos.le
        _ ≤ _ := hn3))
  have hi3 : 2 * m ≤ 3 * i := by omega
  have hri : Lvl.rad A i ≤ A⁻¹ ^ m := by
    rw [Lvl.rad, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (inv_pos.2 hA0).le (inv_le_one_of_one_le₀ (by linarith)) hi1
  have hz := hctr i hi2
  refine exists_crossing hD hcw hpos hP hqu hqe hev (hr i) hlam0 hσ' (fun y hy => hloc i hi2 hi3 y (by linarith [hr i])) (by rw [norm_sub_rev]; linarith [hr i]) ?_ ?_ harm htest
  · have h2 := tri (P q) (P e) (ctr w₀ A m i (P q))
    linarith [hr i]
  · intro q₁ hq₁ hm
    exact wlen_le_span hD hcw hpos hP hlam0 hsp hqu hq₁.1 (hq₁.2.trans hev) (hm (left_mem_Icc.2 hq₁.1)) (hm (right_mem_Icc.2 hq₁.1))

/-! ### Numbers -/

/-- the conditions on `m` and `N` -/
theorem num {Cw C₀ C₁₀ ε : ℝ} (hCw : 1 ≤ Cw) (hC₀ : 1 ≤ C₀) (hε : 0 < ε) (hε' : ε < 1 / 4) {N m : ℕ} (hN : 1 + Real.log (1 / ε) ≤ N) (hm : 3 * (C₁₀ + 432 * Cw * C₀ + 2) * N ≤ m) (hC₁₀ : 0 < C₁₀) :
    1 ≤ m ∧ 9 * Cw * Real.exp (-(m / 3)) * Real.exp (C₁₀ * N) ≤ ε / (48 * C₀) ∧ 9 * Real.exp (-(m / 3 : ℝ)) ≤ Real.exp (-(N : ℝ)) ∧ 2 * Real.exp N ≤ Real.exp (2 * m) := by
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε (by linarith))
  have hN1 : (1 : ℝ) ≤ N := by linarith
  set k := 432 * Cw * C₀ with hk
  have hk1 : 432 ≤ k := by nlinarith
  have hkN : k ≤ k * N := by nlinarith
  have hke : k ≤ Real.exp (k * N) := by linarith [Real.add_one_le_exp (k * N)]
  have h1 : C₁₀ * N - m / 3 ≤ -(k * N) - 2 * N := by nlinarith
  have h0 : 0 < C₁₀ * N := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  · have h2 : Real.exp (-(m / 3)) * Real.exp (C₁₀ * N) ≤ Real.exp (-(k * N)) * ε := by
      rw [← Real.exp_add]; nth_rw 1 [← Real.exp_log hε]; rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [one_div, Real.log_inv] at hN
      linarith
    have h3 : k * Real.exp (-(k * N)) ≤ 1 := by rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).2 hke
    rw [le_div_iff₀ (by positivity)]
    calc 9 * Cw * Real.exp (-(m / 3)) * Real.exp (C₁₀ * N) * (48 * C₀) = k * (Real.exp (-(m / 3)) * Real.exp (C₁₀ * N)) := by rw [hk]; ring
      _ ≤ k * (Real.exp (-(k * N)) * ε) := by gcongr
      _ = k * Real.exp (-(k * N)) * ε := by ring
      _ ≤ 1 * ε := by gcongr
      _ = ε := one_mul ε
  · have h2 : 9 ≤ Real.exp (k * N) := by linarith
    calc 9 * Real.exp (-(m / 3 : ℝ)) ≤ Real.exp (k * N) * Real.exp (-(m / 3 : ℝ)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp N ≤ Real.exp 1 * Real.exp N := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

/-- `e^{3σ}b' ≤ b' + ε/6` for `σ = ε/(48C₀)`, `b' ≤ C₀` -/
theorem num_coef {C₀ ε b' : ℝ} (hC₀ : 1 ≤ C₀) (hε : 0 < ε) (hε' : ε < 1 / 4) (hb : 1 ≤ b') (hb' : b' ≤ C₀) : Real.exp (2 * (ε / (48 * C₀))) * (b' * Real.exp (ε / (48 * C₀))) ≤ b' + ε / 6 := by
  set σ := ε / (48 * C₀) with hσ
  have h1 : σ * (48 * C₀) = ε := by rw [hσ]; field_simp
  have h0 : 0 < σ := by positivity
  have h2 : σ ≤ ε / 48 := by rw [hσ]; gcongr; nlinarith
  have h3 : Real.exp (2 * σ) * (b' * Real.exp σ) = b' * Real.exp (3 * σ) := by rw [show 3 * σ = 2 * σ + σ by ring, Real.exp_add]; ring
  have h4 : Real.exp (3 * σ) ≤ 1 + 6 * σ := by
    have h5 : Real.exp (3 * σ) * Real.exp (-(3 * σ)) = 1 := by rw [← Real.exp_add]; simp
    have h6 := Real.add_one_le_exp (-(3 * σ))
    have h7 := Real.exp_pos (3 * σ)
    have h8 : Real.exp (3 * σ) * (1 - 3 * σ) ≤ 1 := by nlinarith
    nlinarith
  rw [h3]
  nlinarith

/-- **the ratio of the units**, from the size of one unit and the Lipschitz bound for `χ` -/
theorem num_unit {a t s χt χs Λ L lA C₅ μ κ : ℝ} {i m : ℕ} (ha : 0 < a) (hat : a ≤ t) (hlA : 0 ≤ lA) (hi : i ≤ 2 * m) (hL : 0 ≤ L) (hΛ : |χt| ≤ Λ) (hχ : |χt - χs| ≤ L * |t - s|)
    (h1 : -(C₅ * m) ≤ t * μ - χt * (i * lA)) (h2 : t * μ - χt * (i * lA) ≤ C₅ * m) (hκ : (2 * L * lA + (C₅ + 2 * Λ * lA) / a) * (|t - s| * m) ≤ κ) :
    s * μ - χs * (i * lA) ≤ κ + (t * μ - χt * (i * lA)) := by
  have hi' : (i : ℝ) ≤ 2 * m := by exact_mod_cast hi
  have hil : 0 ≤ i * lA := by positivity
  have hil' : i * lA ≤ 2 * m * lA := by gcongr
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  have e1 : |χt * (i * lA)| ≤ Λ * (2 * m * lA) := by rw [abs_mul, abs_of_nonneg hil]; exact mul_le_mul hΛ hil' hil hΛ0
  have e2 : t * |μ| ≤ (C₅ + 2 * Λ * lA) * m := by
    have h3 : |t * μ| ≤ (C₅ + 2 * Λ * lA) * m := by
      obtain ⟨e3, e4⟩ := abs_le.1 e1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_pos (ha.trans_le hat)] at h3
  have e3 : |μ| ≤ (C₅ + 2 * Λ * lA) / a * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [abs_nonneg μ]
  have e4 : (s - t) * μ ≤ |t - s| * ((C₅ + 2 * Λ * lA) / a * m) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm s t]; gcongr
  have e5 : (χt - χs) * (i * lA) ≤ L * |t - s| * (2 * m * lA) := (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hil]; exact mul_le_mul hχ hil' hil (by positivity))
  nlinarith

end ChargeContinuity.P5
