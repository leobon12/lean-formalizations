import ChargeContinuity.A6Defs

/-!
# `StA6`, part 2: clearance, (1.4) of the paper

* `cross_cost`: a path in `U` which goes from clearance `≥ 2r` to clearance `≤ r` (or back) has `w`-length `≥ 2^{-p} m r^{b₁-p}`.
* `clearance`: a path in `U` of `w`-length `≤ M` with a point of clearance `ζ` keeps clearance `≥ c₁ min{ζ, 1, (1+M/m)^{-1/(p-b₁)}}`; `c₁` depends only on `(U,w,p,b₁)`, not on `D`, `m`, `M` or the path.
* `clearance'`: the same with `(m/(1+M))^{1/(p-b₁)}`, formula (1.4). `clearance_compact`: the form used later, `κ⁻¹ ≤ C(1+M/m)^C`, for paths which meet a compact set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight)
open scoped ENNReal

namespace ChargeContinuity.A6
variable {d : ℕ} {D : ExtMetric (Space d)} {U V S K : Set (Space d)} {w w' : Space d → ℝ} {P : ℝ → Space d} {u v s t κ p m b₁ ε r : ℝ} {x y z : Space d} {Pl : Set (Space d)}

/-- **The cost of going from clearance `2r` to clearance `r`**, in either direction. -/
theorem cross_cost (hD : Reg D) (hw : IsBdyWeight U w p Pl) (hp : 0 ≤ p) (hb : 0 ≤ b₁) (hm : 0 ≤ m) (hlow : LowB D U m b₁)
    (hε : ∀ x ∈ U, Metric.infDist x Uᶜ < ε → w x = Metric.infDist x Uᶜ ^ (-p)) (hr : 0 < r) (hr1 : r ≤ 1) (hrε : 2 * r < ε)
    (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) (h : (2 * r ≤ clr U (P u) ∧ clr U (P v) ≤ r) ∨ (clr U (P u) ≤ r ∧ 2 * r ≤ clr U (P v))) :
    ENNReal.ofReal (2 ^ (-p) * m * r ^ (b₁ - p)) ≤ wlen D w P u v := by
  have hc := isCurve_continuousOn hD hP.curve
  have h2 : r < 2 * r := by linarith
  obtain ⟨s, t, hs, hst, ht, hband, hdiff⟩ : ∃ s t, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ (∀ x ∈ Icc s t, r ≤ clr U (P x) ∧ clr U (P x) ≤ 2 * r) ∧ r ≤ ‖P s - P t‖ := by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · obtain ⟨s, t, hs, hst, ht, e1, e2, h3, -⟩ := A7.exists_arm' (continuous_clr U) hc hP.curve.1 h2 h0 h1
      refine ⟨s, t, hs, hst.le, ht, fun x hx => ?_, by linarith [clr_le_add U (P s) (P t)]⟩
      rcases hx.1.eq_or_lt with rfl | hx1
      · exact ⟨by linarith, e1.le⟩
      rcases hx.2.eq_or_lt with rfl | hx2
      · exact ⟨e2.ge, by linarith⟩
      · exact ⟨(h3 x ⟨hx1, hx2⟩).1.le, (h3 x ⟨hx1, hx2⟩).2.le⟩
    · obtain ⟨s, t, hs, hst, ht, e1, e2, h3, -⟩ := A7.exists_arm (continuous_clr U) hc hP.curve.1 h2 h0 h1
      refine ⟨s, t, hs, hst.le, ht, fun x hx => ?_, by linarith [clr_le_add U (P t) (P s), norm_sub_rev (P s) (P t)]⟩
      rcases hx.1.eq_or_lt with rfl | hx1
      · exact ⟨e1.ge, by linarith⟩
      rcases hx.2.eq_or_lt with rfl | hx2
      · exact ⟨by linarith, e2.le⟩
      · exact ⟨(h3 x ⟨hx1, hx2⟩).1.le, (h3 x ⟨hx1, hx2⟩).2.le⟩
  have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hs ht
  have hPst := A7.isPath_sub hP hs hst ht
  -- the distance
  have hdist : ENNReal.ofReal (m * r ^ b₁) ≤ D.len P s t := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hlow _ (hPU (hsub (left_mem_Icc.2 hst))) _ (hPU (hsub (right_mem_Icc.2 hst)))).trans (D.le_len P hst))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (le_min hdiff hr1) hb) hm
  -- the weight
  have hwt : ∀ x ∈ Icc s t, (2 * r) ^ (-p) ≤ w (P x) := fun x hx => by
    obtain ⟨h3, h4⟩ := hband x hx
    rw [hε _ (hPU (hsub hx)) (h4.trans_lt hrε)]
    exact Real.rpow_le_rpow_of_nonpos (hr.trans_le h3) h4 (by linarith)
  refine le_trans ?_ (wlen_sub_le hD (bdy_cont hw) (bdy_pos hw) hP hPU hs hst ht)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right hdist (ENNReal.ofReal ((2 * r) ^ (-p)))).trans (le_wlen hPst hwt))
  rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow two_pos.le hr.le, sub_eq_add_neg, Real.rpow_add hr]
  congr 1; ring

/-- **Clearance**, (1.4). `c₁` depends only on `U`, `w`, `p`, `b₁`. The point `P s` of known clearance is any point of the path, for example one of the two ends. -/
theorem clearance (hU : IsOpen U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ (D : ExtMetric (Space d)) (m : ℝ), Reg D → 0 < m → LowB D U m b₁ →
      ∀ (P : ℝ → Space d) (u v M : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → 0 ≤ M → wlen D w P u v ≤ ENNReal.ofReal M →
        ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, c₁ * min (min (clr U (P s)) 1) ((1 + M / m) ^ (-(1 / (p - b₁)))) ≤ clr U (P t) := by
  have hp : 0 < p := hb.trans_lt hbp
  have hq : 0 < p - b₁ := sub_pos.2 hbp
  obtain ⟨ε, hε, hbd⟩ := hw.boundary
  have hc0 : 0 < (2 : ℝ) ^ (-(p / (p - b₁))) := Real.rpow_pos_of_pos two_pos _
  refine ⟨min (ε / 4) (min (1 / 2) (2 ^ (-(p / (p - b₁))))), by positivity, (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num)), ?_⟩
  set c₁ : ℝ := min (ε / 4) (min (1 / 2) (2 ^ (-(p / (p - b₁)))))
  have hc : 0 < c₁ := by positivity
  have hcε : c₁ ≤ ε / 4 := min_le_left _ _
  have hc2 : c₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcp : c₁ ^ (p - b₁) ≤ 2 ^ (-p) := by
    refine (Real.rpow_le_rpow hc.le ((min_le_right _ _).trans (min_le_right _ _)) hq.le).trans_eq ?_
    rw [← Real.rpow_mul two_pos.le, neg_mul, div_mul_cancel₀ _ hq.ne']
  intro D m hD hm hlow P u v M hP hPU hM hL s hs t ht
  have hζ : 0 < clr U (P s) := clr_pos' hU hp.ne' hw (hPU hs)
  have hB : 0 < 1 + M / m := by positivity
  have hA : 0 < (1 + M / m) ^ (-(1 / (p - b₁))) := Real.rpow_pos_of_pos hB _
  set r : ℝ := c₁ * min (min (clr U (P s)) 1) ((1 + M / m) ^ (-(1 / (p - b₁))))
  have hr : 0 < r := by positivity
  have hr1 : r ≤ c₁ := mul_le_of_le_one_right hc.le ((min_le_left _ _).trans (min_le_right _ _))
  have hr2 : 2 * r ≤ clr U (P s) := by
    have h1 : r ≤ c₁ * clr U (P s) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hc.le
    nlinarith
  have hr3 : r ≤ c₁ * (1 + M / m) ^ (-(1 / (p - b₁))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
  by_contra hcon
  have hcon' : clr U (P t) ≤ r := (not_le.1 hcon).le
  have key : ENNReal.ofReal (2 ^ (-p) * m * r ^ (b₁ - p)) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ hL
    rcases le_total s t with hst | hst
    · exact (cross_cost hD hw hp.le hb hm.le hlow hbd hr (by linarith) (by linarith) (A7.isPath_sub hP hs.1 hst ht.2) (hPU.mono_left (Icc_subset_Icc hs.1 ht.2)) (Or.inl ⟨hr2, hcon'⟩)).trans
        (wlen_sub_le hD (bdy_cont hw) (bdy_pos hw) hP hPU hs.1 hst ht.2)
    · exact (cross_cost hD hw hp.le hb hm.le hlow hbd hr (by linarith) (by linarith) (A7.isPath_sub hP ht.1 hst hs.2) (hPU.mono_left (Icc_subset_Icc ht.1 hs.2)) (Or.inr ⟨hcon', hr2⟩)).trans
        (wlen_sub_le hD (bdy_cont hw) (bdy_pos hw) hP hPU ht.1 hst hs.2)
  rw [ENNReal.ofReal_le_ofReal_iff hM] at key
  have h1 : r ^ (p - b₁) ≤ 2 ^ (-p) * (1 + M / m)⁻¹ := by
    refine (Real.rpow_le_rpow hr.le hr3 hq.le).trans ?_
    rw [Real.mul_rpow hc.le hA.le, ← Real.rpow_mul hB.le, neg_mul, one_div_mul_cancel hq.ne', Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right hcp (by positivity)
  have hrq : 0 < r ^ (p - b₁) := Real.rpow_pos_of_pos hr _
  have h2 : r ^ (b₁ - p) = (r ^ (p - b₁))⁻¹ := by rw [← Real.rpow_neg hr.le, neg_sub]
  have h3 : 0 < (2 : ℝ) ^ (-p) := Real.rpow_pos_of_pos two_pos _
  rw [h2, ← div_eq_mul_inv, div_le_iff₀ hrq] at key
  have h4 : M * r ^ (p - b₁) ≤ M * (2 ^ (-p) * (1 + M / m)⁻¹) := mul_le_mul_of_nonneg_left h1 hM
  have h5 : M * (1 + M / m)⁻¹ < m := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hB]
    have : m * (1 + M / m) = m + M := by field_simp
    linarith
  nlinarith

/-- **Formula (1.4)**: clearance at least `c₁ min{ζ, 1, (m/(1+M))^{1/(p-b₁)}}`. -/
theorem clearance' (hU : IsOpen U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ (D : ExtMetric (Space d)) (m : ℝ), Reg D → 0 < m → LowB D U m b₁ →
      ∀ (P : ℝ → Space d) (u v M : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → 0 ≤ M → wlen D w P u v ≤ ENNReal.ofReal M →
        ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, c₁ * min (min (clr U (P s)) 1) ((m / (1 + M)) ^ (1 / (p - b₁))) ≤ clr U (P t) := by
  have hq : 0 < 1 / (p - b₁) := one_div_pos.2 (sub_pos.2 hbp)
  obtain ⟨c₁, hc, hc1, h⟩ := clearance hU hw hb hbp
  set q : ℝ := 1 / (p - b₁)
  have h2 : 0 < (2 : ℝ) ^ (-q) := Real.rpow_pos_of_pos two_pos _
  have h21 : (2 : ℝ) ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  refine ⟨c₁ * 2 ^ (-q), by positivity, (mul_le_of_le_one_right hc.le h21).trans hc1, fun D m hD hm hlow P u v M hP hPU hM hL s hs t ht => ?_⟩
  refine le_trans ?_ (h D m hD hm hlow P u v M hP hPU hM hL s hs t ht)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h0 : 0 ≤ min (clr U (P s)) 1 := le_min (clr_nonneg _ _) zero_le_one
  have hx : 0 ≤ m / (1 + M) := by positivity
  have hy : 0 ≤ min (min (clr U (P s)) 1) ((m / (1 + M)) ^ q) := le_min h0 (Real.rpow_nonneg hx _)
  refine le_min ((mul_le_of_le_one_left hy h21).trans (min_le_left _ _)) ?_
  have h3 : min (min (clr U (P s)) 1) ((m / (1 + M)) ^ q) ≤ (min 1 (m / (1 + M))) ^ q := by
    rcases le_total 1 (m / (1 + M)) with h4 | h4
    · rw [min_eq_left h4, Real.one_rpow]; exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [min_eq_right h4]; exact min_le_right _ _
  refine (mul_le_mul_of_nonneg_left h3 h2.le).trans ?_
  have hB : 0 < 1 + M / m := by positivity
  have h5 : min 1 (m / (1 + M)) ≤ 2 * (1 + M / m)⁻¹ := by
    have h6 : (1 + M / m)⁻¹ = m / (m + M) := by field_simp
    have h7 : 0 < m + M := by positivity
    rw [h6, mul_div_assoc', le_div_iff₀ h7]
    rcases le_total m (1 + M) with h8 | h8
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h7.le).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) h7.le).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h5 hq.le) h2.le).trans_eq ?_
  rw [Real.mul_rpow two_pos.le (by positivity), ← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul, Real.inv_rpow hB.le, Real.rpow_neg hB.le]

/-- **The form used later**: paths which meet the compact set `K₀ ⊂ U` keep clearance `≥ κ` with `κ⁻¹ ≤ C(1+M/m)^C`. `C` depends on `U`, `w`, `p`, `b₁`, `K₀` only. -/
theorem clearance_compact (hU : IsOpen U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ExtMetric (Space d)) (m : ℝ), Reg D → 0 < m → LowB D U m b₁ →
      ∀ (P : ℝ → Space d) (u v M : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → 0 ≤ M → wlen D w P u v ≤ ENNReal.ofReal M →
        (∃ s ∈ Icc u v, P s ∈ K) → ∀ t ∈ Icc u v, (C * (1 + M / m) ^ C)⁻¹ ≤ clr U (P t) := by
  have hp : 0 < p := hb.trans_lt hbp
  have hq : 0 < 1 / (p - b₁) := one_div_pos.2 (sub_pos.2 hbp)
  obtain ⟨c₁, hc, hc1, h⟩ := clearance hU hw hb hbp
  obtain ⟨κ, hκ, hKκ⟩ := exists_core (fun x hx => clr_pos' hU hp.ne' hw hx) hK hKU
  set q : ℝ := 1 / (p - b₁)
  have ha : 0 < c₁ * min κ 1 := by positivity
  have ha1 : c₁ * min κ 1 ≤ 1 := (mul_le_of_le_one_right hc.le (min_le_right _ _)).trans hc1
  refine ⟨max (c₁ * min κ 1)⁻¹ q, (one_le_inv₀ ha |>.2 ha1).trans (le_max_left _ _), fun D m hD hm hlow P u v M hP hPU hM hL hs t ht => ?_⟩
  obtain ⟨s, hs, hsK⟩ := hs
  set C : ℝ := max (c₁ * min κ 1)⁻¹ q
  have hB1 : 1 ≤ 1 + M / m := by have : 0 ≤ M / m := by positivity
                                 linarith
  have hB : 0 < 1 + M / m := by linarith
  have hC : 0 < C := (inv_pos.2 ha).trans_le (le_max_left _ _)
  refine le_trans ?_ (h D m hD hm hlow P u v M hP hPU hM hL s hs t ht)
  have hA1 : (1 + M / m) ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB1 (by linarith)
  have hA0 : 0 < (1 + M / m) ^ (-q) := Real.rpow_pos_of_pos hB _
  have h1 : c₁ * min κ 1 * (1 + M / m) ^ (-q) ≤ c₁ * min (min (clr U (P s)) 1) ((1 + M / m) ^ (-q)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc.le
    · exact (mul_le_of_le_one_right (by positivity) hA1).trans (min_le_min_right _ (hKκ hsK))
    · exact mul_le_of_le_one_left hA0.le (min_le_right _ _)
  refine le_trans ?_ h1
  rw [mul_inv, ← Real.rpow_neg hB.le]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hB1 (neg_le_neg (le_max_right _ _))) (by positivity) ha.le
  exact inv_le_of_inv_le₀ ha (le_max_left _ _)

end ChargeContinuity.A6
