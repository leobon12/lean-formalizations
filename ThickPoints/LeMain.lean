import ThickPoints.LeDet
import ThickPoints.LeEvent
import ThickPoints.LdMain

/-!
# L3: point to point, charge `> 0`, all real `β` at once

`Good a b`: there is a bounded open `V ⊆ U` such that almost surely for all `β` the distance of `a` and `b` in `V` for the inserted field is at most of order `-1 - ξ min{-Q,β}`.
This relation is symmetric and transitive. Every `a ∈ U` is related to all near points: if `a` is not `x` or `y`, by one edge at depth `0` in a ball away from `x` and `y`;
for `a = x` and `b = x + e` by the edges `x + r_k e → x + r_{k+1} e` in `x + r_k B(¾e, ½|e|)`, `k < n`, and a last segment. So `x` and `y` are related, since `U` is connected.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Le

variable {d : ℕ} [NeZero d]

theorem ins_apply {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β : ℝ) (n : ℕ) (x y z : Space d) (ω : Ω) :
    S.insertedB β (n : ℝ≥0) x y ω z = S.H 0 n z ω - β * S.bandCov 0 n z x - β * S.bandCov 0 n z y := by
  change S.H 0 ((n : ℝ≥0) : ℝ) z ω - β * S.bandCov 0 ((n : ℝ≥0) : ℝ) z x - β * S.bandCov 0 ((n : ℝ≥0) : ℝ) z y = _
  rw [NNReal.coe_natCast]

/-- The relation of the proof. -/
def Good.{w} (K : NoiseKernel d) (ξ : ℝ) (U : Set (Space d)) (x y a b : Space d) : Prop :=
  ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧ ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ β : ℝ,
    AtMost (fun n => weightedDistanceIn ξ (S.insertedB β (n : ℝ≥0) x y ω) V a b) (-1 - ξ * min (-charge K ξ) β)

variable {K : NoiseKernel d} {ξ : ℝ} {U : Set (Space d)} {x y a b c : Space d}

theorem Good.symm.{w} (h : Good.{w} K ξ U x y a b) : Good.{w} K ξ U x y b a := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  refine ⟨V, h1, h2, h3, fun S => (h4 S).mono fun ω h5 β => (h5 β).mono fun n => ?_⟩
  rw [weightedDistanceIn_comm ξ (S.insertedB β (n : ℝ≥0) x y ω).continuous]

theorem Good.swap.{w} (h : Good.{w} K ξ U x y a b) : Good.{w} K ξ U y x a b := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  refine ⟨V, h1, h2, h3, fun S => (h4 S).mono fun ω h5 β => (h5 β).mono fun n => ?_⟩
  have : S.insertedB β (n : ℝ≥0) y x ω = S.insertedB β (n : ℝ≥0) x y ω := by
    ext z; rw [ins_apply, ins_apply]; ring
  rw [this]

theorem Good.trans.{w} (h : Good.{w} K ξ U x y a b) (h' : Good.{w} K ξ U x y b c) : Good.{w} K ξ U x y a c := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  obtain ⟨V', h1', h2', h3', h4'⟩ := h'
  refine ⟨V ∪ V', union_subset h1 h1', h2.union h2', h3.union h3', fun S => ?_⟩
  filter_upwards [h4 S, h4' S] with ω h5 h6 β
  refine ((h5 β).add (h6 β)).mono fun n => ?_
  refine (weightedDistanceIn_triangle ξ (S.insertedB β (n : ℝ≥0) x y ω).continuous _ a b c).trans ?_
  exact add_le_add (weightedDistanceIn_anti ξ _ subset_union_left _ _) (weightedDistanceIn_anti ξ _ subset_union_right _ _)

/-- The exponent of one edge at depth `k`, `s = t_k ≤ t = t_n`. -/
theorem exponent_le {Q β s t : ℝ} (hξ : 0 < ξ) (hs : 0 ≤ s) (hst : s ≤ t) : -(ξ * β * s) - t + ξ * Q * (t - s) ≤ (-1 - ξ * min (-Q) β) * t := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (-Q) β) (mul_nonneg hξ.le hs)
  have h2 := mul_le_mul_of_nonneg_left (min_le_left (-Q) β) (mul_nonneg hξ.le (sub_nonneg.2 hst))
  linarith

/-- The choice of the error `δ` for `ε`. -/
theorem exists_delta (hξ : 0 < ξ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ξ * (δ * n) + δ * n * Real.log 2 = ε * bandTime n := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ε * Real.log 2 / (ξ + Real.log 2), by positivity, fun n => ?_⟩
  rw [bandTime]; field_simp

theorem near_regular.{w} (hd : 3 ≤ d) (hξ : 0 < ξ) (hQ : 0 < charge K ξ) (hU : IsOpen U) (ha : a ∈ U) (hax : a ≠ x) (hay : a ≠ y) :
    ∀ᶠ b in 𝓝 a, Good.{w} K ξ U x y a b := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU a ha
  have hx : 0 < ‖a - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hax)
  have hy : 0 < ‖a - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hay)
  obtain ⟨R, hR, hR1, hRr, hRx, hRy⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ R ≤ r ∧ 2 * R ≤ ‖a - x‖ ∧ 2 * R ≤ ‖a - y‖ := by
    refine ⟨min (min 1 r) (min (‖a - x‖ / 2) (‖a - y‖ / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · linarith [(min_le_right (min 1 r) (min (‖a - x‖ / 2) (‖a - y‖ / 2))).trans (min_le_left _ _)]
    · linarith [(min_le_right (min 1 r) (min (‖a - x‖ / 2) (‖a - y‖ / 2))).trans (min_le_right _ _)]
  filter_upwards [Metric.ball_mem_nhds a hR] with b hb
  refine ⟨Metric.ball a R, (Metric.ball_subset_ball hRr).trans hrU, Metric.isOpen_ball, Metric.isBounded_ball, fun {Ω _ P} S => ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_cov_bounds.{w} K
  filter_upwards [ae_edges hd K hξ hQ Metric.isOpen_ball Metric.isBounded_ball (convex_ball a R) (Metric.mem_ball_self hR) hb 0 S] with ω h1 β
  set M' := Real.log (1 / R) + M with hM'
  refine atMost_of fun ε hε => ⟨2 * ξ * |β| * M', ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_delta hξ hε
  filter_upwards [h1 δ hδ] with n h2
  have h3 := h2 0 (Nat.zero_le n)
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_smul, zero_add, image_id', sub_zero, two_rpow] at h3
  have hpot : ∀ z ∈ Metric.ball a R, ∀ q : Space d, 2 * R ≤ ‖a - q‖ → |S.bandCov 0 n z q| ≤ M' := fun z hz q hq => by
    have h4 := hM S n z q
    rw [abs_of_nonneg h4.1]
    refine h4.2.2.1 R hR hR1 ?_
    have h5 := norm_sub_le_norm_sub_add_norm_sub a z q
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
    linarith
  refine (edge_le hξ (g := fun w => S.H 0 n w ω) (c := 0 - β * 0 + 2 * |β| * M') Subset.rfl (fun z hz => ?_) h3).trans ?_
  · rw [ins_apply]
    exact inserted_le β (h' := 0) (zero_add _).symm (by simp) (by simpa using hpot z hz x hRx) (hpot z hz y hRy)
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (le_mul_of_one_le_left (zero_le) (by exact_mod_cast Nat.succ_pos n))
    have h4 := exponent_le (Q := charge K ξ) (β := β) hξ le_rfl (bandTime_nonneg n)
    have h5 := hδε n
    have h6 : 0 ≤ ξ * (δ * n) := by positivity
    simp only [bandTime] at h4 h5 ⊢
    linarith

theorem near_root.{w} (hd : 3 ≤ d) (hξ : 0 < ξ) (hQ : 0 < charge K ξ) (hU : IsOpen U) (hx : x ∈ U) (hxy : x ≠ y) :
    ∀ᶠ b in 𝓝 x, Good.{w} K ξ U x y b x := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  obtain ⟨R, hR, hR1, hRr, hRy⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ R ≤ r ∧ 2 * R ≤ ‖x - y‖ :=
    ⟨min (min 1 r) (‖x - y‖ / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), by
      linarith [min_le_right (min 1 r) (‖x - y‖ / 2)]⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos hR)] with b hb
  refine ⟨Metric.ball x R, (Metric.ball_subset_ball hRr).trans hrU, Metric.isOpen_ball, Metric.isBounded_ball, fun {Ω _ P} S => ?_⟩
  rcases eq_or_ne b x with rfl | hbx
  · refine ae_of_all _ fun ω β ε _ => Eventually.of_forall fun n => ?_
    simp only [weightedDistanceIn_self ξ _ (Metric.mem_ball_self hR)]; exact zero_le
  obtain ⟨e, rfl⟩ : ∃ e, b = x + e := ⟨b - x, by abel⟩
  have he0 : 0 < ‖e‖ := norm_pos_iff.2 fun h => hbx (by rw [h, add_zero])
  have heR : ‖e‖ < R / 2 := by simpa [dist_eq_norm] using hb
  obtain ⟨M, hM0, hM⟩ := exists_cov_bounds.{w} K
  have hV : ∀ q ∈ Metric.ball ((3 / 4 : ℝ) • e) (‖e‖ / 2), ‖e‖ / 4 ≤ ‖q‖ ∧ ‖q‖ ≤ 5 / 4 * ‖e‖ := fun q hq => by
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have h1 : ‖(3 / 4 : ℝ) • e‖ = 3 / 4 * ‖e‖ := by rw [norm_smul]; norm_num
    have h2 := abs_le.1 ((abs_norm_sub_norm_le q ((3 / 4 : ℝ) • e)).trans hq.le)
    rw [h1] at h2
    constructor <;> linarith [h2.1, h2.2]
  have hin : ∀ s : ℝ, |s - 3 / 4| < 1 / 2 → s • e ∈ Metric.ball ((3 / 4 : ℝ) • e) (‖e‖ / 2) := fun s hs => by
    rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    nlinarith
  have hu : e ∈ Metric.ball ((3 / 4 : ℝ) • e) (‖e‖ / 2) := by simpa using hin 1 (by norm_num [abs_of_pos])
  have hv := hin (1 / 2) (by rw [abs_lt]; constructor <;> norm_num)
  filter_upwards [ae_edges hd K hξ hQ Metric.isOpen_ball Metric.isBounded_ball (convex_ball ((3 / 4 : ℝ) • e) (‖e‖ / 2)) hu hv x S,
    Ld.ae_coarse_setup S x, ae_split S] with ω h1 h2 h3 β
  have hlR : 0 ≤ Real.log (1 / R) := Real.log_nonneg (by rw [le_div_iff₀ hR]; linarith)
  have hle : 0 ≤ Real.log (4 / ‖e‖) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  set M' := Real.log (1 / R) + Real.log (4 / ‖e‖) + M with hM'
  refine atMost_of fun ε hε => ⟨2 * ξ * |β| * M', ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_delta hξ hε
  filter_upwards [h1 δ hδ, h2 2 δ hδ] with n h4 h5
  have hpos : ∀ k : ℕ, 0 < (2 : ℝ) ^ (-(k : ℝ)) := fun k => Proofs.scale_pos _
  have hle1 : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := fun k => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  have hpoty : ∀ z ∈ Metric.ball x R, |S.bandCov 0 n z y| ≤ M' := fun z hz => by
    have h6 := hM S n z y
    rw [abs_of_nonneg h6.1]
    refine (h6.2.2.1 R hR hR1 ?_).trans (by linarith)
    have h7 := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
    linarith
  have hδn := hδε n
  have hbt : ∀ k ≤ n, bandTime k ≤ bandTime n := fun k hk => mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Real.log_pos one_lt_two).le
  have hp0 : x + e = x + (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) • e := by simp
  rw [hp0]
  refine chain_le ξ (S.insertedB β (n : ℝ≥0) x y ω).continuous (fun k : ℕ => x + (2 : ℝ) ^ (-(k : ℝ)) • e) ?_ x n _ (fun k hk => ?_) ?_
  · rw [← hp0, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  · -- the edge at depth `k`
    have hstep : x + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) • e = x + (2 : ℝ) ^ (-(k : ℝ)) • ((1 / 2 : ℝ) • e) := by
      rw [smul_smul]; congr 2; push_cast
      rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; norm_num
    have h6 := h4 k hk.le
    rw [two_rpow (_ + _)] at h6
    have hz : ∀ z ∈ (fun q => x + (2 : ℝ) ^ (-(k : ℝ)) • q) '' Metric.ball ((3 / 4 : ℝ) • e) (‖e‖ / 2),
        (2 : ℝ) ^ (-(k : ℝ)) * (‖e‖ / 4) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ (2 : ℝ) ^ (-(k : ℝ)) * (5 / 4 * ‖e‖) := by
      rintro _ ⟨q, hq, rfl⟩
      simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos k).le]
      exact ⟨mul_le_mul_of_nonneg_left (hV q hq).1 (hpos k).le, mul_le_mul_of_nonneg_left (hV q hq).2 (hpos k).le⟩
    have hsub : (fun q => x + (2 : ℝ) ^ (-(k : ℝ)) • q) '' Metric.ball ((3 / 4 : ℝ) • e) (‖e‖ / 2) ⊆ Metric.ball x R := fun z hz' => by
      rw [Metric.mem_ball, dist_eq_norm]
      have h7 := mul_le_mul_of_nonneg_right (hle1 k) (by positivity : 0 ≤ 5 / 4 * ‖e‖)
      linarith [(hz z hz').2]
    simp only [hstep]
    refine (edge_le hξ (c := δ * n - β * bandTime k + 2 * |β| * M') hsub (fun z hz' => ?_) h6).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · have h7 : ‖z - x‖ ≤ 2 * (2 : ℝ) ^ (-(k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 5 / 4 * ‖e‖ ≤ 2) (hpos k).le
        linarith [(hz z hz').2]
      have h8 := hM S n z x
      rw [ins_apply]
      refine inserted_le β (h3 k n hk.le z) (h5 k hk.le z h7) (abs_le.2 ⟨?_, ?_⟩) (hpoty z (hsub hz'))
      · linarith [h8.2.2.2 k hk.le h7]
      · have h9 := h8.2.2.1 ((2 : ℝ) ^ (-(k : ℝ)) * (‖e‖ / 4)) (by have := hpos k; positivity)
          (by have := mul_le_mul_of_nonneg_right (hle1 k) (by positivity : 0 ≤ ‖e‖ / 4); linarith) (hz z hz').1
        have h10 : Real.log (1 / ((2 : ℝ) ^ (-(k : ℝ)) * (‖e‖ / 4))) = bandTime k + Real.log (4 / ‖e‖) := by
          rw [show 1 / ((2 : ℝ) ^ (-(k : ℝ)) * (‖e‖ / 4)) = ((2 : ℝ) ^ (-(k : ℝ)))⁻¹ * (4 / ‖e‖) by have := (hpos k).ne'; field_simp,
            Real.log_mul (inv_ne_zero (hpos k).ne') (by positivity), Real.log_inv, Real.log_rpow two_pos, bandTime]; ring
        linarith
    · have h7 := exponent_le (Q := charge K ξ) (β := β) hξ (bandTime_nonneg k) (hbt k hk.le)
      simp only [bandTime] at h7 hδn ⊢
      linarith
  · -- the last segment
    have hA : Metric.ball x (2 * ‖e‖ * (2 : ℝ) ^ (-(n : ℝ))) ⊆ Metric.ball x R :=
      Metric.ball_subset_ball (by have := mul_le_mul_of_nonneg_left (hle1 n) (by positivity : 0 ≤ 2 * ‖e‖); linarith)
    have hpA : x + (2 : ℝ) ^ (-(n : ℝ)) • e ∈ Metric.ball x (2 * ‖e‖ * (2 : ℝ) ^ (-(n : ℝ))) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos n).le]
      have := mul_pos (hpos n) he0
      linarith
    have h6 : weightedDistanceIn ξ (fun _ => 0) (Metric.ball x (2 * ‖e‖ * (2 : ℝ) ^ (-(n : ℝ)))) (x + (2 : ℝ) ^ (-(n : ℝ)) • e) x ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ) * Real.log 2)) := by
      refine (zero_dist_le ξ (convex_ball _ _) hpA (Metric.mem_ball_self (by have := hpos n; positivity))).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← two_rpow, norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos n).le]
      exact mul_le_of_le_one_right (hpos n).le (by linarith)
    refine (edge_le hξ (c := δ * n - β * bandTime n + 2 * |β| * M') hA (fun z hz => ?_) h6).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · have h7 : ‖z - x‖ ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
        have h9 := (Metric.mem_ball.1 hz).le
        rw [dist_eq_norm] at h9
        exact h9.trans (mul_le_mul_of_nonneg_right (by linarith) (hpos n).le)
      have h8 := hM S n z x
      rw [ins_apply]
      exact inserted_le β (add_zero _).symm (h5 n le_rfl z h7) (abs_le.2 ⟨by linarith [h8.2.2.2 n le_rfl h7], by linarith [h8.2.1]⟩) (hpoty z (hA hz))
    · have h7 := exponent_le (Q := charge K ξ) (β := β) hξ (bandTime_nonneg n) le_rfl
      have h8 : 0 ≤ δ * n * Real.log 2 := mul_nonneg (by positivity) (Real.log_pos one_lt_two).le
      simp only [bandTime] at h7 hδn ⊢
      linarith

/-- L3 for probability spaces in any universe. -/
theorem main_L3u.{w} : StL3u.{w} := by
  intro d _ hd K ξ hξ hQ U hU hUc x hx y hy hxy
  refine hUc.isPreconnected.induction₂ (Good.{w} K ξ U x y) (fun a ha => mem_nhdsWithin_of_mem_nhds ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
  rcases eq_or_ne a x with rfl | hax
  · exact (near_root hd hξ hQ hU hx hxy).mono fun _ h => h.symm
  rcases eq_or_ne a y with rfl | hay
  · exact (near_root hd hξ hQ hU hy hxy.symm).mono fun _ h => h.swap.symm
  exact near_regular hd hξ hQ hU ha hax hay

/-- **L3.** Point to point, charge `> 0`, all real `β` at once. -/
theorem main_L3 : StL3 := main_L3u

end ThickPoints.Le
