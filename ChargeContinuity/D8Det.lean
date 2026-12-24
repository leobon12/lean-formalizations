import ChargeContinuity.P4Det
import ChargeContinuity.SkelDTest

/-!
# `StD8`, part 1: the deterministic facts about an optimizing path of `Z`

* `isMin_of_isOpt`: an optimizing path minimizes the weighted length between its ends.
* `prefix_le`, `suffix_le`: (4.10), the weighted length between an end and a point `z` of the path is `≤ Z P 2^{P-1} |z - p|`.
* `exists_exit`: a point close to one of the ends has a cheap exit along the path.
* `exists_ball`: a ball of radius `e^{-BN}` on which the weight varies by a factor `≤ 2`, from the clearance `e^{-AN}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D8
variable {d : ℕ} [NeZero d] {M : ExtMetric (Space d)} {w : Space d → ℝ} {γ : ℝ → Space d} {u v s Pw Z p : ℝ} {Pl : Set (Space d)}

theorem isMin_of_isOpt (h : IsOpt M w Pw γ u v) : IsMin M w (Metric.ball 0 1) γ u v where
  toIsPath := h.toIsPath
  mapsTo := h.mapsTo
  eq := le_antisymm (h.attained.trans_le (Zt_mul_le M w Pw (h.mapsTo (left_mem_Icc.2 h.curve.1)) (h.mapsTo (right_mem_Icc.2 h.curve.1)) h.lt)) (A6.wdist_le h.toIsPath h.mapsTo)

/-- the first coordinates of points of the unit ball differ by at most `2` -/
theorem coord_sub_le {x y : Space d} : y 0 - x 0 ≤ ‖y - x‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le (y - x) 0)

/-- `Δ^P - Δ'^P ≤ P 2^{P-1} (Δ - Δ')` for `0 ≤ Δ' ≤ Δ ≤ 2` -/
theorem rpow_sub_le {a b : ℝ} (hP : 1 ≤ Pw) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (hb2 : b ≤ 2) : b ^ Pw - a ^ Pw ≤ Pw * 2 ^ (Pw - 1) * (b - a) := by
  have h1 := one_add_mul_self_le_rpow_one_add (s := (a - b) / b) (by rw [le_div_iff₀ hb]; linarith) hP
  have e1 : 1 + (a - b) / b = a / b := by field_simp; ring
  rw [e1, Real.div_rpow ha hb.le, le_div_iff₀ (Real.rpow_pos_of_pos hb _)] at h1
  have e2 : b ^ Pw = b ^ (Pw - 1) * b := by rw [← Real.rpow_add_one hb.ne']; congr 1; ring
  have h2 : b ^ (Pw - 1) ≤ 2 ^ (Pw - 1) := Real.rpow_le_rpow hb.le hb2 (by linarith)
  have e3 : (1 + Pw * ((a - b) / b)) * b ^ Pw = b ^ Pw - Pw * b ^ (Pw - 1) * (b - a) := by
    rw [e2]; field_simp; ring
  rw [e3] at h1
  have h3 : Pw * b ^ (Pw - 1) * (b - a) ≤ Pw * 2 ^ (Pw - 1) * (b - a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) (by linarith)
  linarith

/-- the subtraction in (4.10) -/
theorem part_le {A B Zt' : ℝ≥0∞} {a b l : ℝ} (hP : 1 ≤ Pw) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (hb2 : b ≤ 2) (hl : b - a ≤ l) (hZ : Zt' ≤ ENNReal.ofReal Z) (hZ0 : 0 ≤ Z) (hB : B ≠ ∞)
    (h1 : A + B = Zt' * ENNReal.ofReal (b ^ Pw)) (h2 : Zt' * ENNReal.ofReal (a ^ Pw) ≤ B) : A ≤ ENNReal.ofReal (Z * (Pw * 2 ^ (Pw - 1)) * l) := by
  have h3 : a ^ Pw ≤ b ^ Pw := Real.rpow_le_rpow ha hab (by linarith)
  have e : ENNReal.ofReal (b ^ Pw) = ENNReal.ofReal (b ^ Pw - a ^ Pw) + ENNReal.ofReal (a ^ Pw) := by
    rw [← ENNReal.ofReal_add (by linarith) (Real.rpow_nonneg ha _), sub_add_cancel]
  rw [e, mul_add] at h1
  have h4 : A ≤ Zt' * ENNReal.ofReal (b ^ Pw - a ^ Pw) := (ENNReal.add_le_add_iff_right hB).1 (h1.trans_le (by gcongr))
  refine h4.trans ((mul_le_mul_left hZ _).trans ?_)
  rw [← ENNReal.ofReal_mul hZ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := rpow_sub_le hP ha hb hab hb2
  have h6 : Pw * 2 ^ (Pw - 1) * (b - a) ≤ Pw * 2 ^ (Pw - 1) * l := mul_le_mul_of_nonneg_left hl (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h5.trans h6) hZ0

theorem width_le (h : IsOpt M w Pw γ u v) : γ v 0 - γ u 0 ≤ 2 := by
  have h1 := h.mapsTo (left_mem_Icc.2 h.curve.1)
  have h2 := h.mapsTo (right_mem_Icc.2 h.curve.1)
  rw [mem_ball_zero_iff] at h1 h2
  exact coord_sub_le.trans ((norm_sub_le _ _).trans (by linarith))

/-- `Z` is a lower bound also for pairs with equal first coordinates -/
theorem Zt_mul_le' (hP : 1 ≤ Pw) {x y : Space d} (hx : x ∈ Metric.ball (0 : Space d) 1) (hy : y ∈ Metric.ball (0 : Space d) 1) (h : x 0 ≤ y 0) :
    Zt M w Pw * ENNReal.ofReal ((y 0 - x 0) ^ Pw) ≤ wdist M w (Metric.ball 0 1) x y := by
  rcases h.eq_or_lt with h | h
  · rw [h, sub_self, Real.zero_rpow (by linarith), ENNReal.ofReal_zero, mul_zero]; exact bot_le
  · exact Zt_mul_le M w Pw hx hy h

/-- **(4.10)**, the prefix -/
theorem prefix_le (hM : Reg M) (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (h : IsOpt M w Pw γ u v) (hP : 1 ≤ Pw) (hZ : Zt M w Pw ≤ ENNReal.ofReal Z) (hZ0 : 0 ≤ Z) (hb : γ u 0 ≤ γ s 0 ∧ γ s 0 ≤ γ v 0) (hs : s ∈ Icc u v) :
    wlen M w γ u s ≤ ENNReal.ofReal (Z * (Pw * 2 ^ (Pw - 1)) * ‖γ s - γ u‖) := by
  have h1 := A7.isPath_sub h.toIsPath hs.1 hs.2 le_rfl
  have h2 : MapsTo γ (Icc s v) (Metric.ball 0 1) := h.mapsTo.mono_left (Icc_subset_Icc hs.1 le_rfl)
  refine part_le (a := γ v 0 - γ s 0) (b := γ v 0 - γ u 0) hP (by linarith) (by linarith [h.lt]) (by linarith) (width_le h) (le_trans (le_of_eq (by ring)) coord_sub_le) hZ hZ0 (A6.wlen_lt_top hM (A6.bdy_cont hw) h1 h2).ne
    ((A6.wlen_add hM (A6.bdy_cont hw) (A6.bdy_pos hw) h.toIsPath h.mapsTo le_rfl hs.1 hs.2 le_rfl).trans h.attained) ?_
  exact (Zt_mul_le' hP (h.mapsTo hs) (h.mapsTo (right_mem_Icc.2 h.curve.1)) hb.2).trans (A6.wdist_le h1 h2)

/-- **(4.10)**, the suffix -/
theorem suffix_le (hM : Reg M) (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (h : IsOpt M w Pw γ u v) (hP : 1 ≤ Pw) (hZ : Zt M w Pw ≤ ENNReal.ofReal Z) (hZ0 : 0 ≤ Z) (hb : γ u 0 ≤ γ s 0 ∧ γ s 0 ≤ γ v 0) (hs : s ∈ Icc u v) :
    wlen M w γ s v ≤ ENNReal.ofReal (Z * (Pw * 2 ^ (Pw - 1)) * ‖γ v - γ s‖) := by
  have h1 := A7.isPath_sub h.toIsPath le_rfl hs.1 hs.2
  have h2 : MapsTo γ (Icc u s) (Metric.ball 0 1) := h.mapsTo.mono_left (Icc_subset_Icc le_rfl hs.2)
  refine part_le (a := γ s 0 - γ u 0) (b := γ v 0 - γ u 0) hP (by linarith) (by linarith [h.lt]) (by linarith) (width_le h) (le_trans (le_of_eq (by ring)) coord_sub_le) hZ hZ0 (A6.wlen_lt_top hM (A6.bdy_cont hw) h1 h2).ne
    ((add_comm _ _).trans ((A6.wlen_add hM (A6.bdy_cont hw) (A6.bdy_pos hw) h.toIsPath h.mapsTo le_rfl hs.1 hs.2 le_rfl).trans h.attained)) ?_
  exact (Zt_mul_le' hP (h.mapsTo (left_mem_Icc.2 h.curve.1)) (h.mapsTo hs) hb.1).trans (A6.wdist_le h1 h2)

omit [NeZero d] in
/-- `w ≥ 1`: the length is at most the weighted length -/
theorem len_le_wlen (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) {a b : ℝ} (h : IsPath M γ a b) (hm : MapsTo γ (Icc a b) (Metric.ball 0 1)) : M.len γ a b ≤ wlen M w γ a b := by
  simpa using A6.le_wlen (c := 1) h fun t ht => hw.one_le _ (hm ht)

omit [NeZero d] in
/-- the reversed path -/
theorem isPath_rev {a b : ℝ} (h : IsPath M γ a b) : IsPath M (fun r => γ (a + b - r)) a b ∧ M.len (fun r => γ (a + b - r)) a b = M.len γ a b := by
  have h1 := Bind.len_reverse' M γ (a + b) h.curve.1
  rw [show a + b - b = a by ring, show a + b - a = b by ring] at h1
  exact ⟨⟨Bind.isCurve_reverse h.curve, by rw [h1]; exact h.finite⟩, h1⟩

/-- **A point near one of the ends has a cheap exit**, along the path: to distance `m`, `m ≤ r`, `2m ≤ |p₊ - p₋|`. -/
theorem exists_exit (hM : Reg M) (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (h : IsOpt M w Pw γ u v) (hP : 1 ≤ Pw) (hZ : Zt M w Pw ≤ ENNReal.ofReal Z) (hZ0 : 0 ≤ Z) (hb : ∀ s ∈ Icc u v, γ u 0 ≤ γ s 0 ∧ γ s 0 ≤ γ v 0) (hs : s ∈ Icc u v)
    {m r : ℝ} (hm : 0 < m) (hmr : m ≤ r) (h2 : 2 * m ≤ ‖γ v - γ u‖) (hn : ‖γ s - γ u‖ ≤ r ∨ ‖γ v - γ s‖ ≤ r) :
    ∃ (Q : ℝ → Space d) (a b : ℝ), IsPath M Q a b ∧ Q a = γ s ∧ m ≤ ‖Q b - γ s‖ ∧ M.len Q a b ≤ ENNReal.ofReal (Z * (Pw * 2 ^ (Pw - 1)) * (2 * r)) := by
  have hG : 0 ≤ Z * (Pw * 2 ^ (Pw - 1)) := by positivity
  have hc : ContinuousOn γ (Icc u v) := isCurve_continuousOn hM h.curve
  have hf : Continuous fun y : Space d => ‖y - γ s‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  have hsub : ∀ {a b : ℝ}, u ≤ a → a ≤ b → b ≤ v → IsPath M γ a b ∧ M.len γ a b ≤ wlen M w γ a b := fun ha hab hb =>
    have h3 := A7.isPath_sub h.toIsPath ha hab hb
    ⟨h3, len_le_wlen hw h3 (h.mapsTo.mono_left (Icc_subset_Icc ha hb))⟩
  have hmono : ∀ {a b a' b' : ℝ}, u ≤ a → a ≤ a' → a' ≤ b' → b' ≤ b → b ≤ v → wlen M w γ a' b' ≤ wlen M w γ a b := fun h1 h2 h3 h4 h5 =>
    A6.wlen_sub_le hM (A6.bdy_cont hw) (A6.bdy_pos hw) (hsub h1 (h2.trans (h3.trans h4)) h5).1 (h.mapsTo.mono_left (Icc_subset_Icc h1 h5)) h2 h3 h4
  have hrev : ∀ {a : ℝ}, u ≤ a → a ≤ s → m ≤ ‖γ a - γ s‖ → wlen M w γ a s ≤ ENNReal.ofReal (Z * (Pw * 2 ^ (Pw - 1)) * (2 * r)) →
      ∃ (Q : ℝ → Space d) (a b : ℝ), IsPath M Q a b ∧ Q a = γ s ∧ m ≤ ‖Q b - γ s‖ ∧ M.len Q a b ≤ ENNReal.ofReal (Z * (Pw * 2 ^ (Pw - 1)) * (2 * r)) := fun {a} ha has hma hl => by
    obtain ⟨h3, h4⟩ := hsub ha has hs.2
    obtain ⟨h5, h6⟩ := isPath_rev h3
    exact ⟨_, a, s, h5, by simp, by simpa using hma, h6.trans_le (h4.trans hl)⟩
  rcases hn with hn | hn
  · by_cases hm' : m ≤ ‖γ u - γ s‖
    · refine hrev le_rfl hs.1 hm' ((prefix_le hM hw h hP hZ hZ0 (hb s hs) hs).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hG)))
    · have h3 : m ≤ ‖γ v - γ s‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (γ v) (γ s) (γ u)
        rw [norm_sub_rev (γ s) (γ u)] at this; linarith
      obtain ⟨e, he, a1, -⟩ := A7.exists_first_level hf (hc.mono (Icc_subset_Icc hs.1 le_rfl)) (q := m) (by simpa using hm.le) ⟨v, right_mem_Icc.2 hs.2, h3⟩
      obtain ⟨h4, h5⟩ := hsub hs.1 he.1 he.2
      have heI : e ∈ Icc u v := ⟨hs.1.trans he.1, he.2⟩
      refine ⟨γ, s, e, h4, rfl, a1.ge, h5.trans ((hmono le_rfl hs.1 he.1 le_rfl he.2).trans ((prefix_le hM hw h hP hZ hZ0 (hb e heI) heI).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hG))))⟩
      have := norm_sub_le_norm_sub_add_norm_sub (γ e) (γ s) (γ u)
      have a1' : ‖γ e - γ s‖ = m := a1
      rw [norm_sub_rev (γ s) (γ u)] at this; linarith
  · by_cases hm' : m ≤ ‖γ v - γ s‖
    · obtain ⟨h4, h5⟩ := hsub hs.1 hs.2 le_rfl
      exact ⟨γ, s, v, h4, rfl, hm', h5.trans ((suffix_le hM hw h hP hZ hZ0 (hb s hs) hs).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hG)))⟩
    · have h3 : m ≤ ‖γ u - γ s‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (γ v) (γ s) (γ u)
        rw [norm_sub_rev (γ s) (γ u)] at this; linarith
      have hc' : ContinuousOn (fun q => γ (u + s - q)) (Icc u s) := hc.comp (continuousOn_const.sub continuousOn_id) fun q hq => ⟨by linarith [hq.2], by linarith [hq.1, hs.2]⟩
      obtain ⟨e, he, a1, -⟩ := A7.exists_first_level hf hc' (q := m) (by simpa using hm.le) ⟨s, right_mem_Icc.2 hs.1, by simpa using h3⟩
      have a1' : ‖γ (u + s - e) - γ s‖ = m := a1
      have he1 : u ≤ u + s - e := by linarith [he.2]
      have he2 : u + s - e ≤ s := by linarith [he.1]
      have heI : u + s - e ∈ Icc u v := ⟨he1, he2.trans hs.2⟩
      refine hrev he1 he2 a1'.ge ((hmono he1 le_rfl he2 hs.2 le_rfl).trans ((suffix_le hM hw h hP hZ hZ0 (hb _ heI) heI).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hG))))
      have := norm_sub_le_norm_sub_add_norm_sub (γ v) (γ s) (γ (u + s - e))
      rw [norm_sub_rev (γ s) (γ (u + s - e))] at this; linarith

/-- the clearance in the unit ball -/
theorem le_clr {x : Space d} {c : ℝ} (h : c ≤ 1 - ‖x‖) : c ≤ Metric.infDist x (Metric.ball (0 : Space d) 1)ᶜ := by
  refine (Metric.le_infDist ⟨EuclideanSpace.single 0 1, by simp⟩).2 fun y hy => ?_
  have h1 : 1 ≤ ‖y‖ := by simpa using hy
  have h2 := norm_sub_norm_le y x
  rw [dist_eq_norm, norm_sub_rev]; linarith

omit [NeZero d] in
/-- **a ball on which the weight varies by a factor `≤ 2`** -/
theorem exists_ball (hw : IsBdyWeight (Metric.ball 0 1) w p Pl) (hp : 0 < p) {A : ℝ} (hA : 0 < A) : ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℝ, 1 ≤ N → ∀ x : Space d, Real.exp (-(A * N)) ≤ Metric.infDist x (Metric.ball (0 : Space d) 1)ᶜ → ∀ r : ℝ, r ≤ Real.exp (-(B * N)) →
    Metric.ball x r ⊆ Metric.ball 0 1 ∧ ∀ y ∈ Metric.ball x r, w x / 2 ≤ w y ∧ w y ≤ 2 * w x := by
  obtain ⟨C₂, hC₂, hlip⟩ := A6.log_weight_lip Metric.isOpen_ball Metric.isBounded_ball hw hp
  refine ⟨A + (2 * C₂ + 1), by linarith, fun N hN x h1 r hr => ?_⟩
  have h0 : 0 < Metric.infDist x (Metric.ball (0 : Space d) 1)ᶜ := (Real.exp_pos _).trans_le h1
  have hxU := A6.mem_of_clr_pos h0
  have h8 : C₂ * Real.exp (-((A + (2 * C₂ + 1)) * N)) ≤ Metric.infDist x (Metric.ball (0 : Space d) 1)ᶜ / 2 := by
    have h9 : Real.exp (-((A + (2 * C₂ + 1)) * N)) = Real.exp (-(A * N)) * Real.exp (-((2 * C₂ + 1) * N)) := by rw [← Real.exp_add]; congr 1; ring
    have h10 : Real.exp (-((2 * C₂ + 1) * N)) ≤ Real.exp (-(2 * C₂)) := Real.exp_le_exp.2 (by nlinarith)
    have h11 : C₂ * Real.exp (-(2 * C₂)) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (2 * C₂)]
    calc C₂ * Real.exp (-((A + (2 * C₂ + 1)) * N)) ≤ Real.exp (-(A * N)) * (C₂ * Real.exp (-(2 * C₂))) := by
          rw [h9]; nlinarith [mul_le_mul_of_nonneg_left h10 (mul_nonneg (by linarith : 0 ≤ C₂) (Real.exp_pos (-(A * N))).le)]
      _ ≤ Real.exp (-(A * N)) * (1 / 2) := mul_le_mul_of_nonneg_left h11 (Real.exp_pos _).le
      _ ≤ _ := by linarith
  have key : ∀ y ∈ Metric.ball x r, y ∈ Metric.ball (0 : Space d) 1 ∧ |Real.log (w x) - Real.log (w y)| ≤ 1 / 2 := fun y hy => by
    rw [mem_ball_iff_norm, norm_sub_rev] at hy
    have h12 : C₂ * ‖x - y‖ ≤ Metric.infDist x (Metric.ball (0 : Space d) 1)ᶜ / 2 := (mul_le_mul_of_nonneg_left (hy.le.trans hr) (by linarith)).trans h8
    have h13 := (le_mul_of_one_le_left (norm_nonneg (x - y)) hC₂).trans h12
    refine ⟨A6.mem_of_clr_pos (by linarith [A6.clr_le_add (Metric.ball (0 : Space d) 1) x y]), (hlip _ hxU y h13).trans ?_⟩
    rw [div_le_iff₀ h0]; linarith
  refine ⟨fun y hy => (key y hy).1, fun y hy => ?_⟩
  obtain ⟨hyU, h14⟩ := key y hy
  obtain ⟨h15, h16⟩ := abs_le.1 h14
  have h17 := Real.log_two_gt_d9
  have hx := A6.bdy_pos hw _ hxU
  have hy' := A6.bdy_pos hw _ hyU
  have h18 : w y ≤ 2 * w x := by
    rw [← Real.log_le_log_iff hy' (by positivity), Real.log_mul two_ne_zero hx.ne']; linarith
  have h19 : w x ≤ 2 * w y := by
    rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul two_ne_zero hy'.ne']; linarith
  exact ⟨by linarith, h18⟩

end ChargeContinuity.D8
