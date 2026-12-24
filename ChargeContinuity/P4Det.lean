import ChargeContinuity.SkelPJoin2
import ChargeContinuity.A6Log
import ChargeContinuity.A6Ex
import ChargeContinuity.A6Min

/-!
# `StP4`, part 1: the deterministic facts

* `far_of_trim`: every point of the trimmed path `P*` has distance `≥ ρ` from both ends of `P`.
* `wdist_sub`: a subpath of a minimizing path is minimizing.
* `isRun_ball`: near a point `x`, where the weight varies by a factor `≤ 2`, a minimizing path is a guarded path (`IsRun`) with `K = 8` for the length `(2/w(x)) ∫ w ds`.
* `exists_rates`: clearance `e^{-AN}` and a ball of radius `e^{-BN}` on which the weight varies by a factor `≤ 2`, with `A`, `B` fixed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight IsMin IsTrim IsRun IsPen)
open scoped ENNReal

namespace ChargeContinuity.P4
variable {d : ℕ} {D : ExtMetric (Space d)} {U Pl Kc : Set (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {u v u' v' ρ p b₁ r : ℝ} {x : Space d}

/-- the points of `P*` are at distance `≥ ρ` from the ends of `P` -/
theorem far_of_trim (hP : ContinuousOn P (Icc u v)) (h : IsTrim P u v ρ u' v') (hd : 2 * ρ < ‖P u - P v‖) : ∀ q ∈ Icc u' v', ρ ≤ ‖P u - P q‖ ∧ ρ ≤ ‖P v - P q‖ := by
  have hsub : Icc u' v' ⊆ Icc u v := Icc_subset_Icc h.left h.right
  have hne : u' ≠ v' := fun he => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (P u) (P u') (P v)
    rw [norm_sub_rev (P u) (P u')] at h1
    have h2 := h.near_left
    have h3 := h.near_right
    rw [← he] at h3
    linarith
  have key : ∀ (y : Space d) (T : Set ℝ), closure T = Icc u' v' → (∀ q ∈ T, ρ ≤ ‖y - P q‖) → T ⊆ Icc u' v' → ∀ q ∈ Icc u' v', ρ ≤ ‖y - P q‖ := fun y T hT h1 _ q hq => by
    have hc : ContinuousOn (fun q => ‖y - P q‖) (closure T) := hT ▸ (continuousOn_const.sub (hP.mono hsub)).norm
    exact le_on_closure h1 continuousOn_const hc (hT ▸ hq)
  refine fun q hq => ⟨key (P u) (Ioc u' v') (closure_Ioc hne) (fun s hs => ?_) Ioc_subset_Icc_self q hq, key (P v) (Ico u' v') (closure_Ico hne) (fun s hs => ?_) Ico_subset_Icc_self q hq⟩
  · rw [norm_sub_rev]; exact (h.far_left s hs.1 hs.2).le
  · rw [norm_sub_rev]; exact (h.far_right s (h.left.trans hs.1) hs.2).le

/-- **a subpath of a minimizing path is minimizing** -/
theorem wdist_sub (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsMin D w U P u v) {q e : ℝ} (hq : u ≤ q) (hqe : q ≤ e) (he : e ≤ v) : wlen D w P q e = wdist D w U (P q) (P e) := by
  have hle : ∀ {s t : ℝ}, u ≤ s → s ≤ t → t ≤ v → wdist D w U (P s) (P t) ≤ wlen D w P s t := fun hs hst ht =>
    A6.wdist_le (A7.isPath_sub hP.toIsPath hs hst ht) (hP.mapsTo.mono_left (Icc_subset_Icc hs ht))
  have hfin : ∀ {s t : ℝ}, u ≤ s → s ≤ t → t ≤ v → wlen D w P s t ≠ ∞ := fun hs hst ht =>
    (A6.wlen_lt_top hD hw (A7.isPath_sub hP.toIsPath hs hst ht) (hP.mapsTo.mono_left (Icc_subset_Icc hs ht))).ne
  refine le_antisymm ?_ (hle hq hqe he)
  have h1 := A6.wlen_add hD hw hpos hP.toIsPath hP.mapsTo le_rfl hq hqe he
  have h2 := A6.wlen_add hD hw hpos hP.toIsPath hP.mapsTo le_rfl (hq.trans hqe) he le_rfl
  have h3 : wdist D w U (P u) (P v) ≤ wlen D w P u q + wdist D w U (P q) (P e) + wlen D w P e v :=
    ((A6.wdist_triangle hD hw hpos _ (P e) _).trans (add_le_add (A6.wdist_triangle hD hw hpos _ (P q) _) le_rfl)).trans (add_le_add (add_le_add (hle le_rfl hq (hqe.trans he)) le_rfl) (hle (hq.trans hqe) he le_rfl))
  rw [← hP.eq, ← h2, ← h1] at h3
  exact (ENNReal.add_le_add_iff_left (hfin le_rfl hq (hqe.trans he))).1 ((ENNReal.add_le_add_iff_right (hfin (hq.trans hqe) he le_rfl)).1 h3)

/-- comparison of the weighted distance with the distance in a set on which `w ≤ c` -/
theorem wdist_le_mul {F : Set (Space d)} (hFU : F ⊆ U) {c : ℝ} (hc : 0 < c) (h : ∀ y ∈ F, w y ≤ c) (x y : Space d) : wdist D w U x y ≤ ENNReal.ofReal c * intDist D F x y := by
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt fun a ha => ?_
  obtain ⟨Q, L, hQ, rfl, rfl, hL⟩ := Tkt.exists_arc_lt ha
  refine lt_of_le_of_lt ?_ hL
  rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← hQ.len]
  exact (A6.wdist_le (A7.isPath_of_arc hQ) (hQ.mapsTo.mono_right hFU)).trans (A6.wlen_le (A7.isPath_of_arc hQ) fun t ht => h _ (hQ.mapsTo ht))

/-- the length used in `StD4` -/
def lng (D : ExtMetric (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u lam : ℝ) (q : ℝ) : ℝ := 2 / lam * (wlen D w P u q).toReal

/-- **near `x` a minimizing path is a guarded path**, `K = 8` -/
theorem isRun_ball (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsMin D w U P u v) (hx : 0 < w x) (hB : Metric.ball x r ⊆ U) (hr : ∀ y ∈ Metric.ball x r, w x / 2 ≤ w y ∧ w y ≤ 2 * w x) :
    IsRun D (Metric.ball x r) (Metric.ball x r) 8 P (lng D w P u (w x)) u v := by
  have hfin : ∀ {t : ℝ}, u ≤ t → t ≤ v → wlen D w P u t ≠ ∞ := fun hut ht =>
    (A6.wlen_lt_top hD hw (A7.isPath_sub hP.toIsPath le_rfl hut ht) (hP.mapsTo.mono_left (Icc_subset_Icc le_rfl ht))).ne
  refine Skel.PJoin.isRun_of_isMin (len := fun q => (wlen D w P u q).toReal) hP (isCurve_continuousOn hD hP.curve) hx Subset.rfl (fun q e hq hqe he => ?_) (fun q e hq hqe he => wdist_sub hD hw hpos hP hq hqe he)
    (fun q e hq hqe he hm => A6.le_wlen (A7.isPath_sub hP.toIsPath hq hqe he) fun t ht => (hr _ (hm ht)).1) (wdist_le_mul hB (by positivity) fun y hy => (hr y hy).2)
  have h1 := A6.wlen_add hD hw hpos hP.toIsPath hP.mapsTo le_rfl hq hqe he
  have h2 := hfin (hq.trans hqe) he
  have h3 : wlen D w P q e ≠ ∞ := ne_top_of_le_ne_top h2 (h1 ▸ le_add_self)
  refine ⟨ENNReal.toReal_mono h2 (h1 ▸ le_self_add), ?_⟩
  rw [← h1, ENNReal.toReal_add (hfin hq (hqe.trans he)) h3, add_sub_cancel_left, ENNReal.ofReal_toReal h3]

/-- the whole length is at most `2M` if `w ≥ 1` and the cost is at most `M` -/
theorem lng_le {M : ℝ} (hM : 0 ≤ M) (hx : 1 ≤ w x) (h : wlen D w P u v ≤ ENNReal.ofReal M) : lng D w P u (w x) v - lng D w P u (w x) u ≤ 2 * M := by
  have h1 : 0 ≤ lng D w P u (w x) u := mul_nonneg (div_nonneg two_pos.le (by linarith)) ENNReal.toReal_nonneg
  have h2 : lng D w P u (w x) v ≤ 2 * M := mul_le_mul ((div_le_iff₀ (by linarith)).2 (by linarith)) (ENNReal.toReal_le_of_le_ofReal hM h) ENNReal.toReal_nonneg two_pos.le
  linarith

/-- **The rates.** `A`, `B` depend on `U`, `w`, `p`, `Kc`, `b₁`, `E` only. -/
theorem exists_rates (hU : IsPen U w p Pl Kc) (hb : 0 < b₁) (hbp : b₁ < p) {E : ℝ} (hE : 0 ≤ E) : ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ D : ExtMetric (Space d), Reg D → A6.LowB D U (Real.exp (-(E * N))) b₁ →
    ∀ (P : ℝ → Space d) (u v : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → P u ∈ Kc → wlen D w P u v ≤ ENNReal.ofReal (Real.exp N) → ∀ q ∈ Icc u v,
      Real.exp (-(A * N)) ≤ Metric.infDist (P q) Uᶜ ∧ Metric.ball (P q) (Real.exp (-(B * N))) ⊆ U ∧ ∀ y ∈ Metric.ball (P q) (Real.exp (-(B * N))), w (P q) / 2 ≤ w y ∧ w y ≤ 2 * w (P q) := by
  obtain ⟨hUo, hUb⟩ := A6.isDom_isOpen hU.dom
  obtain ⟨C₁, hC₁, hcl⟩ := A6.clearance_compact hUo hU.weight hb.le hbp hU.compact hU.subset
  obtain ⟨C₂, hC₂, hlip⟩ := A6.log_weight_lip hUo hUb hU.weight (hb.trans hbp)
  refine ⟨C₁ + (E + 2) * C₁, C₁ + (E + 2) * C₁ + (2 * C₂ + 1), by positivity, by nlinarith [mul_nonneg (by linarith : 0 ≤ E + 2) (by linarith : 0 ≤ C₁)], fun N hN D hD hlow P u v hP hPU hPu hL q hq => ?_⟩
  set A := C₁ + (E + 2) * C₁
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.exp (-(A * N)) ≤ Metric.infDist (P q) Uᶜ := by
    refine le_trans ?_ (hcl D _ hD (Real.exp_pos _) hlow P u v _ hP hPU (Real.exp_pos _).le hL ⟨u, left_mem_Icc.2 hP.curve.1, hPu⟩ q hq)
    have h2 : 1 + Real.exp N / Real.exp (-(E * N)) ≤ Real.exp ((E + 2) * N) := by
      have h3 : Real.exp ((E + 2) * N) = Real.exp ((1 + E) * N) * Real.exp N := by rw [← Real.exp_add]; congr 1; ring
      have h4 : (N : ℝ) + E * N = (1 + E) * N := by ring
      rw [← Real.exp_sub, sub_neg_eq_add, h3, h4]
      have h5 : 1 ≤ Real.exp ((1 + E) * N) := Real.one_le_exp (by positivity)
      nlinarith [Real.add_one_le_exp (N : ℝ)]
    have h6 : (1 + Real.exp N / Real.exp (-(E * N))) ^ C₁ ≤ Real.exp ((E + 2) * C₁ * N) := by
      refine (Real.rpow_le_rpow (by positivity) h2 (by linarith)).trans_eq ?_
      rw [← Real.exp_mul]; congr 1; ring
    have h7 : C₁ ≤ Real.exp (C₁ * N) := by nlinarith [Real.add_one_le_exp (C₁ * N)]
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ((mul_le_mul h7 h6 (by positivity) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have h0 : 0 < Metric.infDist (P q) Uᶜ := (Real.exp_pos _).trans_le h1
  have h8 : C₂ * Real.exp (-((A + (2 * C₂ + 1)) * N)) ≤ Metric.infDist (P q) Uᶜ / 2 := by
    have h9 : Real.exp (-((A + (2 * C₂ + 1)) * N)) = Real.exp (-(A * N)) * Real.exp (-((2 * C₂ + 1) * N)) := by rw [← Real.exp_add]; congr 1; ring
    have h10 : Real.exp (-((2 * C₂ + 1) * N)) ≤ Real.exp (-(2 * C₂)) := Real.exp_le_exp.2 (by nlinarith)
    have h11 : C₂ * Real.exp (-(2 * C₂)) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (2 * C₂)]
    calc C₂ * Real.exp (-((A + (2 * C₂ + 1)) * N)) ≤ Real.exp (-(A * N)) * (C₂ * Real.exp (-(2 * C₂))) := by
          rw [h9]; nlinarith [mul_le_mul_of_nonneg_left h10 (mul_nonneg (by linarith : 0 ≤ C₂) (Real.exp_pos (-(A * N))).le)]
      _ ≤ Real.exp (-(A * N)) * (1 / 2) := mul_le_mul_of_nonneg_left h11 (Real.exp_pos _).le
      _ ≤ _ := by linarith
  have hxU : P q ∈ U := hPU hq
  have key : ∀ y ∈ Metric.ball (P q) (Real.exp (-((A + (2 * C₂ + 1)) * N))), y ∈ U ∧ |Real.log (w (P q)) - Real.log (w y)| ≤ 1 / 2 := fun y hy => by
    rw [mem_ball_iff_norm, norm_sub_rev] at hy
    have h12 : C₂ * ‖P q - y‖ ≤ Metric.infDist (P q) Uᶜ / 2 := (mul_le_mul_of_nonneg_left hy.le (by linarith)).trans h8
    have h13 : ‖P q - y‖ ≤ Metric.infDist (P q) Uᶜ / 2 := (le_mul_of_one_le_left (norm_nonneg _) hC₂).trans h12
    refine ⟨A6.mem_of_clr_pos (by linarith [A6.clr_le_add U (P q) y]), (hlip _ hxU y h13).trans ?_⟩
    rw [div_le_iff₀ h0]; linarith
  refine ⟨h1, fun y hy => (key y hy).1, fun y hy => ?_⟩
  obtain ⟨hyU, h14⟩ := key y hy
  obtain ⟨h15, h16⟩ := abs_le.1 h14
  have h17 := Real.log_two_gt_d9
  have hx := A6.bdy_pos hU.weight _ hxU
  have hy' := A6.bdy_pos hU.weight _ hyU
  have h18 : w y ≤ 2 * w (P q) := by
    rw [← Real.log_le_log_iff hy' (by positivity), Real.log_mul two_ne_zero hx.ne']; linarith
  have h19 : w (P q) ≤ 2 * w y := by
    rw [← Real.log_le_log_iff hx (by positivity), Real.log_mul two_ne_zero hy'.ne']; linarith
  exact ⟨by linarith, h18⟩

end ChargeContinuity.P4
