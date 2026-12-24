import ChargeContinuity.R2Span

/-!
# `StR2`, numbers: the unit of a good site is small; the threshold for `n`; the ratio of the units

`unit_small`: by `StD4`(a) the crossing cost `a₀σ` of a visited site is at most `(20r)^{c₁} U`. `exists_threshold`: all conditions `n ≥ n₀`.
-/

set_option autoImplicit false
noncomputable section
open Set PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R2
variable {d : ℕ} {M : ExtMetric (Space d)} {w₀ : Space d → ℝ} {P : ℝ → Space d} {u₁ u₂ pw : ℝ}

theorem far_ends (hc : Collars (P u₁) (P u₂)) {x : Space d} (hx : 139 / 100 ≤ ‖x‖ ∧ ‖x‖ ≤ 161 / 100) : 1 / 4 ≤ ‖P u₁ - x‖ ∧ 1 / 4 ≤ ‖P u₂ - x‖ := by
  have h4 := abs_le.1 hc.1
  have h5 := abs_le.1 hc.2
  have h6 := norm_sub_norm_le x (P u₁)
  have h7 := norm_sub_norm_le (P u₂) x
  rw [norm_sub_rev] at h6
  constructor <;> linarith

theorem unit_small (hM : Reg M) (hw₀ : IsBdyWeight (annA d) w₀ pw (platA d)) (hP : IsMin M w₀ (annA d) P u₁ u₂) (hcol : Collars (P u₁) (P u₂)) {U : ℝ} (hU : 0 ≤ U) (hcost : wlen M w₀ P u₁ u₂ ≤ ENNReal.ofReal U)
    {τ : ℝ} (hτ : τ ∈ Icc u₁ u₂) (hx : 14 / 10 ≤ ‖P τ‖ ∧ ‖P τ‖ ≤ 16 / 10) {z : Space d} {r a₀ σ c₁ : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 20) (hz : ‖z - P τ‖ ≤ r / 1000) (harm : ENNReal.ofReal (a₀ * σ) ≤ armCost .round M z r (1 / 2) 1)
    (h4 : ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun M (Metric.ball (P τ) (1 / 10)) (Metric.ball (P τ) (1 / 10)) 1 γ ℓ s₀ s₁ → 1 / 10 ≤ ‖γ s₀ - P τ‖ → 1 / 10 ≤ ‖γ s₁ - P τ‖ →
      rspan γ ℓ s₀ s₁ (Metric.closedBall (P τ) (2 * r)) ≤ (2 * r / (1 / 10)) ^ c₁ * rspan γ ℓ s₀ s₁ (Metric.closedBall (P τ) (1 / 10))) : a₀ * σ ≤ (20 * r) ^ c₁ * U := by
  have e : weylMet M (fun _ => 1) = M := NonposCharge.Proofs.weylMet_one hM
  have hP' : IsMin (weylMet M fun _ => 1) w₀ (annA d) P u₁ u₂ := by rwa [e]
  have hball : Metric.ball (P τ) (1 / 10) ⊆ platA d := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have e3 := norm_sub_norm_le y (P τ)
    have e4 := norm_sub_norm_le (P τ) y
    rw [norm_sub_rev] at e4
    exact mem_platA.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrun := isRun_plateau hM continuous_const (fun _ => one_pos) hw₀ hP' Subset.rfl hball fun _ _ => rfl
  have hcost' := rspan_le_cost hM continuous_const (fun _ => one_pos) hw₀ hP' hU (by rwa [e]) (Metric.closedBall (P τ) (1 / 10))
  obtain ⟨f1, f2⟩ := far_ends hcol (x := P τ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have key := h4 _ _ _ _ hrun (by linarith) (by linarith)
  have hf : Continuous fun x : Space d => ‖x - z‖ := A7.continuous_gau .round z
  have hz' : ‖P τ - z‖ ≤ r / 1000 := by rwa [norm_sub_rev]
  have hend : r ≤ ‖P u₂ - z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (P u₂) z (P τ)
    linarith
  obtain ⟨s, t, h1, h2, h3, hs, ht, hst, -⟩ := A7.exists_arm hf (hrun.cont.mono (Icc_subset_Icc hτ.1 le_rfl)) hτ.2 (p := r / 2) (q := r) (by linarith) (by linarith) hend
  have hs0 : u₁ ≤ s := hτ.1.trans h1
  have hin : ∀ q ∈ Icc s t, r / 2 ≤ ‖P q - z‖ ∧ ‖P q - z‖ ≤ r := fun q hq => by
    rcases hq.1.eq_or_lt with rfl | g1
    · exact ⟨hs.ge, by rw [hs]; linarith⟩
    rcases hq.2.eq_or_lt with rfl | g2
    · exact ⟨by rw [ht]; linarith, ht.le⟩
    · exact ⟨(hst q ⟨g1, g2⟩).1.le, (hst q ⟨g1, g2⟩).2.le⟩
  have hA : IsArm .round M z r (1 / 2) 1 P s t := ⟨A7.isPath_sub hP.toIsPath hs0 h2.le h3, fun q hq => ⟨by change r * (1 / 2) ≤ ‖P q - z‖; linarith [(hin q hq).1], by change ‖P q - z‖ ≤ r * 1; linarith [(hin q hq).2]⟩,
    Or.inl ⟨by change ‖P s - z‖ = _; rw [hs]; ring, by change ‖P t - z‖ = _; rw [ht]; ring⟩⟩
  have hvis : ∀ q ∈ Icc s t, q ∈ visits P u₁ u₂ (Metric.closedBall (P τ) (2 * r)) := fun q hq => by
    refine ⟨⟨hs0.trans hq.1, hq.2.trans h3⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (P q) z (P τ)
    linarith [(hin q hq).2]
  have h5 : ENNReal.ofReal (a₀ * σ) ≤ ENNReal.ofReal (rspan P (P5.wl (weylMet M fun _ => 1) w₀ P u₁) u₁ u₂ (Metric.closedBall (P τ) (2 * r))) := by
    refine (harm.trans (iInf₂_le_of_le P s (iInf₂_le_of_le t hA le_rfl))).trans ?_
    have h6 : M.len P s t ≤ wlen (weylMet M fun _ => 1) w₀ P s t := by
      rw [e]
      refine le_trans (le_of_eq ?_) (A6.le_wlen hA.toIsPath (c := 1) fun q hq => hw₀.one_le _ (hP.mapsTo (hvis q hq).1))
      rw [ENNReal.ofReal_one, one_mul]
    refine h6.trans ?_
    rw [(P5.wl_spec (by rwa [e]) (A6.bdy_cont hw₀) (A6.bdy_pos hw₀) hP' s t hs0 h2.le h3).2]
    exact ENNReal.ofReal_le_ofReal (DSeam.le_rspan hrun.mono (hvis s (left_mem_Icc.2 h2.le)) (hvis t (right_mem_Icc.2 h2.le)))
  rw [ENNReal.ofReal_le_ofReal_iff (rspan_nonneg hrun.mono _)] at h5
  refine h5.trans (key.trans ?_)
  rw [show 2 * r / (1 / 10) = 20 * r by ring]
  exact mul_le_mul_of_nonneg_left hcost' (by positivity)

/-! ### Numbers -/

theorem rad_exp {A : ℝ} (hA : 0 < A) (i : ℕ) : Skel.rad A i = Real.exp (-(i * Real.log A)) := by
  rw [Skel.rad, ← Real.rpow_intCast, Real.rpow_def_of_pos hA]; congr 1; push_cast; ring

/-- all conditions on `n`; `θ = c₁ log A/(2 log 2)` -/
theorem exists_threshold {A U c₁ a₀ C δ : ℝ} (hA : 2 ≤ A) (hU : 1 ≤ U) (hc₁ : 0 < c₁) (ha₀ : 0 < a₀) (hδ : 0 < δ) (hCδ : C * δ ≤ Real.log A / 2) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 24 ≤ n ∧ U ≤ Real.exp (1 * n) ∧ 1 ≤ δ * n ∧
    ∀ i : ℕ, n ≤ i → 2 * Skel.rad A i ≤ Real.exp (-(C * (δ * n))) ∧ (2 * Skel.rad A i) ^ (7 / 8 : ℝ) ≤ 1 / 10 ∧ (20 * Skel.rad A i) ^ c₁ * U / a₀ ≤ (2 : ℝ) ^ (-(c₁ * Real.log A / (2 * Real.log 2) * n)) := by
  have hA0 : 0 < A := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log A := Real.log_pos (by linarith)
  set L := Real.log A with hL
  have hcL : 0 < c₁ * L := by positivity
  have t1 : 0 ≤ 1 / δ := by positivity
  have t2 : 0 ≤ 2 * Real.log 2 / L := by positivity
  have t3 : 0 ≤ 16 * Real.log 10 / (7 * L) := by positivity
  have t4 : 0 ≤ 2 * (c₁ * Real.log 20 + |Real.log (U / a₀)|) / (c₁ * L) := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (24 + U + 1 / δ + 2 * Real.log 2 / L + 16 * Real.log 10 / (7 * L) + 2 * (c₁ * Real.log 20 + |Real.log (U / a₀)|) / (c₁ * L))
  refine ⟨n₀, fun n hn => ?_⟩
  have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have k1 : 1 / δ ≤ n := by linarith
  have k2 : 2 * Real.log 2 / L ≤ n := by linarith
  have k3 : 16 * Real.log 10 / (7 * L) ≤ n := by linarith
  have k4 : 2 * (c₁ * Real.log 20 + |Real.log (U / a₀)|) / (c₁ * L) ≤ n := by linarith
  rw [div_le_iff₀ (by positivity)] at k1 k2 k3 k4
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by exact_mod_cast (show (24 : ℝ) ≤ n by linarith), ?_, by linarith, fun i hi => ?_⟩
  · rw [one_mul]; linarith [Real.add_one_le_exp (n : ℝ)]
  have hi' : (n : ℝ) ≤ i := by exact_mod_cast hi
  have hiL : n * L ≤ i * L := by gcongr
  have e2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  have e20 : (20 : ℝ) = Real.exp (Real.log 20) := (Real.exp_log (by norm_num)).symm
  have r1 : 2 * Skel.rad A i ≤ Real.exp (-(n * L / 2)) := by
    rw [rad_exp hA0, e2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [← e2]; linarith)
  refine ⟨r1.trans (Real.exp_le_exp.2 (neg_le_neg ?_)), ?_, ?_⟩
  · calc C * (δ * n) = C * δ * n := by ring
      _ ≤ L / 2 * n := by gcongr
      _ = _ := by ring
  · have hr := Skel.rad_pos hA0 i
    calc (2 * Skel.rad A i) ^ (7 / 8 : ℝ) ≤ Real.exp (-(n * L / 2)) ^ (7 / 8 : ℝ) := by gcongr
      _ = Real.exp (-(n * L / 2) * (7 / 8)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (-Real.log 10) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · have hUa : 0 < U / a₀ := by positivity
    have r2 : 20 * Skel.rad A i ≤ Real.exp (Real.log 20 - n * L) := by
      rw [rad_exp hA0, Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv, ← Real.exp_neg]
      gcongr
    have hr := Skel.rad_pos hA0 i
    calc (20 * Skel.rad A i) ^ c₁ * U / a₀ = (20 * Skel.rad A i) ^ c₁ * (U / a₀) := by ring
      _ ≤ Real.exp (Real.log 20 - n * L) ^ c₁ * Real.exp (Real.log (U / a₀)) := by rw [Real.exp_log hUa]; gcongr
      _ = Real.exp ((Real.log 20 - n * L) * c₁ + Real.log (U / a₀)) := by rw [← Real.exp_mul, ← Real.exp_add]
      _ ≤ Real.exp (-(c₁ * L * n / 2)) := Real.exp_le_exp.2 (by linarith [le_abs_self (Real.log (U / a₀))])
      _ = _ := by rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp

/-- `e^{v/2} ≤ 1 + v` -/
theorem exp_half_le {v : ℝ} (hv : 0 < v) (hv1 : v < 1 / 100) : Real.exp (v / 2) ≤ 1 + v := by
  have h1 := Real.one_sub_le_exp_neg (v / 2)
  have h2 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 1 ≤ (1 + v) * (1 - v / 2) := by nlinarith
  have h4 := Real.exp_pos (v / 2)
  have h5 : Real.exp (v / 2) * (1 - v / 2) ≤ 1 := (mul_le_mul_of_nonneg_left h1 h4.le).trans_eq h2
  nlinarith

end ChargeContinuity.R2
