import NonposCharge.Proofs.S11FinA

/-!
# Lemma 11.10 (`lem:finite`), parts (a) and (b)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- A point of a path with small `g_ℓ`, between two levels of `φ`. -/
theorem exists_time_g_le {ξ q : ℝ} (hξ : 0 < ξ) {L l : ℕ} {η : ℕ → Space d → ℝ} {D E X : ExtMetric (Space d)}
    (hX : IsLocallyRegular X) (hc : Certified ξ q L ⊤ η D E) (hDE : X = D ∨ X = E) (hl : L ≤ l) {φ : Space d → ℝ}
    (hφ : ∀ (y z : Space d) (r : ℝ), z ∈ cbox y r → |φ y - φ z| ≤ r) {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b)
    (hm : MapsTo P (Icc a b) annA) (hL : X.len P a b ≠ ∞) {α β : ℝ} (hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ β - α) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Icc a b) (h₂ : t₂ ∈ Icc a b) (hα : φ (P t₁) ≤ α) (hβ : β ≤ φ (P t₂)) :
    ∃ s ∈ Icc a b, φ (P s) ∈ Icc α β ∧
      gFun ξ q η ⊤ l (P s) ≤ ENNReal.ofReal (2 * certConst d * L) * (X.len P a b / ENNReal.ofReal (β - α)) := by
  obtain ⟨x, h⟩ := exists_isLevelPath hX hφ hP hm hL hlong h₁ h₂ hα hβ
  obtain ⟨τ, hτ, h1⟩ := exists_level_g_le hξ hX hc hDE hl le_top h
  obtain ⟨s, hs, hsτ, hxs, -⟩ := h.first τ hτ
  refine ⟨s, hs, hsτ ▸ hτ, ?_⟩
  rw [← hxs]
  refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hC := one_le_certConst d
  refine mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  linarith

/-- All scales which are used are small for large `ℓ`. -/
theorem exists_scale {δ : ℝ} (hδ : 0 < δ) (L : ℕ) : ∃ l : ℕ, L ≤ l ∧ (2 : ℝ) ^ (5 - (l : ℝ)) ≤ δ ∧ (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ δ ∧
    (2 : ℝ) ^ (-(l : ℝ)) ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 32 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have e : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [e] at hn
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : ∀ y : ℝ, y ≤ -(n : ℝ) → (2 : ℝ) ^ y ≤ δ / 32 := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hy).trans hn.le
  refine ⟨L + 2 * n, by omega, ?_, ?_, ?_⟩ <;> push_cast
  · rw [show 5 - ((L : ℝ) + 2 * n) = 5 + (-((L : ℝ) + 2 * n)) by ring, Real.rpow_add (by norm_num)]
    have := key (-((L : ℝ) + 2 * n)) (by linarith)
    norm_num at this ⊢
    linarith
  · have := key (-((L : ℝ) + 2 * n) / 2) (by linarith); linarith
  · have := key (-((L : ℝ) + 2 * n)) (by linarith); linarith

/-- **Lemma 11.10(a)**. -/
theorem finite_point_on_path (hd : 0 < d) {ξ q : ℝ} (hξ : 0 < ξ) {L : ℕ} {η : ℕ → Space d → ℝ} {D E X : ExtMetric (Space d)}
    (hX : IsLocallyRegular X) (hc : Certified ξ q L ⊤ η D E) (hDE : X = D ∨ X = E) {Q : ℝ → Space d} {a b : ℝ}
    (hQ : X.IsCurve Q a b) (hL : X.len Q a b < ∞) (hm : MapsTo Q (Icc a b) annA) (hne : ∃ s ∈ Icc a b, Q s ≠ Q a) :
    ∃ s ∈ Icc a b, IsFinitePt ξ q η (Q s) := by
  obtain ⟨s, hs, hsa⟩ := hne
  have hδ := supD_pos hsa
  obtain ⟨l, hl, h1, -, -⟩ := exists_scale hδ L
  obtain ⟨t, ht, -, h2⟩ := exists_time_g_le hξ hX hc hDE hl (supD_lip hd (Q a)) hQ hm hL.ne (α := 0) (β := supD (Q a) (Q s))
    (by rwa [sub_zero]) (left_mem_Icc.2 hQ.1) hs (supD_self _).le le_rfl
  refine ⟨t, ht, isFinitePt_of_lt (h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top hL.ne ?_)))⟩
  rw [sub_zero]
  exact (ENNReal.ofReal_pos.2 hδ).ne'

/-- A compact connected set in an open set has a cover as in (C3) and (C5) in the open set. -/
theorem exists_cover_in {K Y : Set (Space d)} (hK : IsConnected K) (hKc : IsCompact K) (hY : IsOpen Y) (hKY : K ⊆ Y) {ε : ℝ}
    (hε : 0 < ε) (L : ℕ) : ∃ l : ℕ, L ≤ l ∧ (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ ε ∧ ∃ T : Set (Space d), IsCubeUnion l T ∧ IsConnected T ∧
      K ⊆ T ∧ supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ Y := by
  obtain ⟨δ, hδ, h1⟩ := hKc.exists_thickening_subset_open hY hKY
  obtain ⟨ϱ, hϱ, h2⟩ := exists_obox_sub (d := d) hδ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, K ⊆ cbox 0 M := by
    obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
    refine ⟨M, fun x hx i => ?_⟩
    simpa using (PiLp.norm_apply_le x i).trans (hM x hx)
  obtain ⟨l, hl, -, h3, h4⟩ := exists_scale (lt_min hε (show 0 < ϱ / 3 by positivity)) L
  obtain ⟨T, hT, hTc, hKT, h5⟩ := exists_cubeCover hK hM l
  refine ⟨l, hl, h3.trans (min_le_left _ _), T, hT, hTc, hKT, fun p ⟨t, ht, hp⟩ => h1 ?_⟩
  obtain ⟨k, hk, htk⟩ := h5 t ht
  refine Metric.mem_thickening_iff.2 ⟨k, hk, h2 k p fun i => ?_⟩
  have e1 := h3.trans (min_le_right _ _)
  have e2 := h4.trans (min_le_right _ _)
  calc |p i - k i| ≤ |p i - t i| + |t i - k i| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ (-(l : ℝ) / 2) + (2 : ℝ) ^ (-(l : ℝ)) := add_le_add (hp i) (htk i)
    _ < ϱ := by linarith

/-- **Lemma 11.10(b)**, first part. -/
theorem intDist_finite_points {ξ q : ℝ} {L : ℕ} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (hc : Certified ξ q L ⊤ η D E) {Y : Set (Space d)} (hY : IsOpen Y) (hYc : IsConnected Y) (hYA : Y ⊆ annA) {y y' : Space d}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (hf : IsFinitePt ξ q η y) (hf' : IsFinitePt ξ q η y') : intDist E Y y y' < ∞ := by
  obtain ⟨γ, hγ⟩ := (hY.isConnected_iff_isPathConnected.1 hYc).joinedIn y hy y' hy'
  obtain ⟨l, hl, -, T, hT, hTc, hKT, hTY⟩ := exists_cover_in (isConnected_range γ.continuous) (isCompact_range γ.continuous) hY
    (range_subset_iff.2 hγ) one_pos L
  have h := hc.connect l hl le_top T hT hTc (hTY.trans hYA) y (hKT ⟨0, γ.source⟩) y' (hKT ⟨1, γ.target⟩)
  refine (intDist_anti E hTY y y').trans_lt (h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩))
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.add_lt_top.2
    ⟨(gFun_anti_S11Fin ξ q η (Nat.zero_le l) y).trans_lt hf, (gFun_anti_S11Fin ξ q η (Nat.zero_le l) y').trans_lt hf'⟩)

/-- (C5) gives a path between two different points. -/
theorem exists_path_of_coarse {ξ q : ℝ} {L l : ℕ} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (hc : Certified ξ q L ⊤ η D E) (hl : L ≤ l) {T : Set (Space d)} (hT : IsCubeUnion l T) (hTc : IsConnected T)
    (hTA : supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ annA) {x y : Space d} (hx : x ∈ T) (hy : y ∈ T) :
    ∃ (P : ℝ → Space d) (b : ℝ), E.IsCurve P 0 b ∧ MapsTo P (Icc 0 b) (supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2))) ∧
      E.len P 0 b ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l) + 1) ∧ P 0 ∈ cbox x ((2 : ℝ) ^ (-(l : ℝ) / 2)) ∧
      P b ∈ cbox y ((2 : ℝ) ^ (-(l : ℝ) / 2)) := by
  have h := (hc.coarse l hl le_top T hT hTc hTA x hx y hy).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by have := tpos ((L : ℝ) * l); positivity)).2 (lt_add_one _))
  simp only [intSetDist, iInf_lt_iff] at h
  obtain ⟨u, hu, v, hv, h⟩ := h
  obtain ⟨b, P, hb, hP, hP0, hPb, hlt, hlip⟩ := exists_unit_path h
  have hLip := lip_iff.2 hlip
  refine ⟨P, b, ⟨hb, hLip.continuousOn⟩, hP, (len_le_of_lip hLip).trans ?_, hP0 ▸ hu, hPb ▸ hv⟩
  rw [sub_zero]
  exact hlt.le

/-- **Lemma 11.10(b)**, second part. -/
theorem exists_finite_point (hd : 0 < d) {ξ q : ℝ} (hξ : 0 < ξ) {L : ℕ} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (hE : IsLocallyRegular E) (hc : Certified ξ q L ⊤ η D E) {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty)
    (hUA : U ⊆ annA) : ∃ y ∈ U, IsFinitePt ξ q η y := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
  set i₀ : Fin d := ⟨0, hd⟩
  set p' : Space d := p + EuclideanSpace.single i₀ (ε / 2) with hp'
  have hdist : dist p' p < ε := by
    rw [hp', dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hseg : segment ℝ p p' ⊆ Metric.ball p ε := (convex_ball p ε).segment_subset (Metric.mem_ball_self hε) hdist
  have hsegc : IsConnected (segment ℝ p p') := ⟨⟨p, left_mem_segment ℝ p p'⟩, (convex_segment p p').isPreconnected⟩
  have hcomp : IsCompact (segment ℝ p p') := by
    rw [← Path.range_segment]
    exact isCompact_range (Path.segment p p').continuous
  obtain ⟨l, hl, hsmall, T, hT, hTc, hKT, hTY⟩ := exists_cover_in hsegc hcomp Metric.isOpen_ball hseg
    (show 0 < ε / 8 by positivity) L
  obtain ⟨P, b, hP, hPm, hlen, h0, hb⟩ := exists_path_of_coarse hc hl hT hTc ((hTY.trans hball).trans hUA)
    (hKT (left_mem_segment ℝ p p')) (hKT (right_mem_segment ℝ p p'))
  obtain ⟨s, hs, hfin⟩ := finite_point_on_path hd hξ hE hc (Or.inr rfl) hP (hlen.trans_lt ENNReal.ofReal_lt_top)
    (fun t ht => hUA (hball (hTY (hPm ht)))) ⟨b, right_mem_Icc.2 hP.1, fun he => by
      have h1 := abs_le.1 (h0 i₀)
      have h2 := abs_le.1 (hb i₀)
      have h3 : p' i₀ = p i₀ + ε / 2 := by simp [hp']
      rw [he, h3] at h2
      linarith [h1.1, h1.2, h2.1, h2.2]⟩
  exact ⟨P s, hball (hTY (hPm hs)), hfin⟩

end NonposCharge.Proofs
