import NonposCharge.Proofs.S11FinA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Proposition 10.11 (`prop:saving`), first part: tools

`le_of_small_intervals`: a Lipschitz function with small increments on short intervals around every point (in place of the Vitali covering of the text).
`ncard_unbalanced_le`: the balance `T'_j ≥ θ₀ T_j` holds for most `j` (Step 2). `exists_geodesic`: a minimal path parametrized by length; it is injective.
`exists_near`: an injective path is close to a point only at times close to its time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sav

variable {d : ℕ}

theorem le_of_small_intervals {f : ℝ → ℝ} {C : ℝ≥0} {l m : ℝ} (hl : 0 ≤ l) (hf : LipschitzOnWith C f (Icc 0 l))
    (h : ∀ t ∈ Ioo 0 l, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ l ∧ a < b ∧ b - a < ε ∧ f b - f a ≤ m * (b - a)) :
    f l - f 0 ≤ m * l := by
  have hac : AbsolutelyContinuousOnInterval f 0 l := (hf.mono (by rw [uIcc_of_le hl])).absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  have h1 : ∀ᵐ t, t ∈ Ioo 0 l → deriv f t ≤ m := by
    filter_upwards [hac.ae_differentiableAt] with t ht htl
    have hder := (ht (by rw [uIcc_of_le hl]; exact Ioo_subset_Icc_self htl)).hasDerivAt
    by_contra! hcon
    set D := deriv f t
    have hη : 0 < (D - m) / 2 := by linarith
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hder).def hη)
    obtain ⟨a, b, -, hat, htb, -, hab, hlen, hle⟩ := h t htl ε hε
    have ha := hball (y := a) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hb := hball (y := b) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    simp only [smul_eq_mul, Real.norm_eq_abs] at ha hb
    rw [abs_of_nonpos (by linarith : a - t ≤ 0)] at ha
    rw [abs_of_nonneg (by linarith : 0 ≤ b - t)] at hb
    have ha' := abs_le.1 ha
    have hb' := abs_le.1 hb
    nlinarith [ha'.2, hb'.1]
  have h2 : ∫ t in (0 : ℝ)..l, deriv f t ≤ ∫ _t in (0 : ℝ)..l, m := by
    refine intervalIntegral.integral_mono_ae_restrict hl hac.intervalIntegrable_deriv intervalIntegrable_const ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 h1
  simpa [mul_comm] using h2

theorem sum_shift (a : ℕ → ℝ) (J n : ℕ) : ∑ i ∈ Finset.range n, (a (J + i + 3) - a (J + i)) =
    a (J + n) + a (J + n + 1) + a (J + n + 2) - (a J + a (J + 1) + a (J + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show J + (n + 1) = J + n + 1 by ring, show J + n + 1 + 1 = J + n + 2 by ring, show J + n + 1 + 2 = J + n + 3 by ring]
    ring

theorem ncard_unbalanced_le {T T' : ℕ → ℝ} (hT : Antitone T) (hTT : ∀ j, T (j + 3) ≤ T' j) {J : ℕ} (hJ : 3 ≤ J) {c : ℝ} (hc : 0 < c)
    (h1 : T J ≤ 1) (h2 : (2 : ℝ) ^ (-(c * (2 * J + 4))) ≤ T (2 * J + 3)) :
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ T' j < (2 : ℝ) ^ (-(1000 * (c + 1))) * T j} : ℝ) ≤ J / 100 := by
  classical
  have hJ' : (3 : ℝ) ≤ J := by exact_mod_cast hJ
  have hpos0 : 0 < T (2 * J + 3) := (Real.rpow_pos_of_pos two_pos _).trans_le h2
  have hpos : ∀ j, j ≤ 2 * J + 3 → 0 < T j := fun j hj => hpos0.trans_le (hT hj)
  set a : ℕ → ℝ := fun j => -Real.logb 2 (T j) with ha
  have hmono : ∀ i j, i ≤ j → j ≤ 2 * J + 3 → a i ≤ a j := fun i j hij hj =>
    neg_le_neg (Real.logb_le_logb_of_le one_lt_two (hpos j hj) (hT hij))
  set F := (Finset.range (J + 1)).filter fun i => T' (J + i) < (2 : ℝ) ^ (-(1000 * (c + 1))) * T (J + i) with hF
  have hset : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ T' j < (2 : ℝ) ^ (-(1000 * (c + 1))) * T j} = ((F.image fun i => J + i : Finset ℕ) : Set ℕ) := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨j - J, ⟨by omega, by rwa [Nat.add_sub_cancel' h3]⟩, Nat.add_sub_cancel' h3⟩
    · rintro ⟨i, ⟨h3, h4⟩, rfl⟩
      exact ⟨by omega, by omega, h4⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective J)]
  have hge : ∀ i ∈ F, 1000 * (c + 1) ≤ a (J + i + 3) - a (J + i) := fun i hi => by
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hi
    have h3 := Finset.mem_range.1 h3
    have h5 := Real.logb_le_logb_of_le one_lt_two (hpos (J + i + 3) (by omega)) ((hTT (J + i)).trans h4.le)
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (hpos _ (by omega)).ne', Real.logb_rpow two_pos (by norm_num)] at h5
    simp only [ha]; linarith
  have h3 : (F.card : ℝ) * (1000 * (c + 1)) ≤ ∑ i ∈ Finset.range (J + 1), (a (J + i + 3) - a (J + i)) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum F _ _ hge).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => ?_)
    have := Finset.mem_range.1 hi
    exact sub_nonneg.2 (hmono _ _ (by omega) (by omega))
  rw [sum_shift] at h3
  have h4 : ∀ j, J ≤ j → 0 ≤ a J := fun j _ => neg_nonneg.2 (Real.logb_nonpos one_lt_two (hpos J (by omega)).le h1)
  have h5 : a (2 * J + 3) ≤ c * (2 * J + 4) := by
    have := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) h2
    rw [Real.logb_rpow two_pos (by norm_num)] at this
    simp only [ha]; linarith
  have e1 := hmono (J + (J + 1)) (2 * J + 3) (by omega) le_rfl
  have e2 := hmono (J + (J + 1) + 1) (2 * J + 3) (by omega) le_rfl
  have e3 := hmono (J + (J + 1) + 2) (2 * J + 3) (by omega) le_rfl
  have e4 := h4 J le_rfl
  have e5 := hmono J (J + 1) (by omega) (by omega)
  have e6 := hmono J (J + 2) (by omega) (by omega)
  have h6 : (F.card : ℝ) * (1000 * (c + 1)) ≤ (J / 100) * (1000 * (c + 1)) := by nlinarith
  exact le_of_mul_le_mul_right h6 (by positivity)

/-- A geodesic of a compact set, parametrized by length. -/
structure Geo (D : ExtMetric (Space d)) (Γ : ℝ → Space d) (l : ℝ) : Prop where
  pos : 0 < l
  curve : D.IsCurve Γ 0 l
  len : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ l → D.len Γ s s' = ENNReal.ofReal (s' - s)
  inj : InjOn Γ (Icc 0 l)

theorem Geo.dist_le {D : ExtMetric (Space d)} {Γ : ℝ → Space d} {l : ℝ} (h : Geo D Γ l) {s s' : ℝ} (hs : s ∈ Icc 0 l) (hs' : s' ∈ Icc 0 l) :
    D (Γ s, Γ s') ≤ ENNReal.ofReal |s - s'| := by
  rcases le_total s s' with h1 | h1
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), ← h.len s s' hs.1 h1 hs'.2]
    exact D.le_len _ h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1), ← h.len s' s hs'.1 h1 hs.2, D.comm]
    exact D.le_len _ h1

theorem exists_geodesic {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {F : Set (Space d)} (hF : IsCompact F) {x y : Space d}
    (hxy : x ≠ y) (h : intDist D F x y < ∞) :
    ∃ (Γ : ℝ → Space d) (l : ℝ), Geo D Γ l ∧ MapsTo Γ (Icc 0 l) F ∧ Γ 0 = x ∧ Γ l = y ∧ ENNReal.ofReal l = intDist D F x y := by
  obtain ⟨P, a, b, hP, hPF, hPa, hPb, hlen⟩ := exists_geodesic_compact hD hF h
  have hL : D.len P a b ≠ ∞ := hlen ▸ h.ne
  obtain ⟨Q, σ, hQ, hσ, himg, heq, hs⟩ := exists_length_param D hP hL
  set l := (D.len P a b).toReal with hl
  have hlo : ENNReal.ofReal l = intDist D F x y := by rw [hl, ENNReal.ofReal_toReal hL, hlen]
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hQF : MapsTo Q (Icc 0 l) F := fun u hu => by
    rw [← himg] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have := hPF ht
    rwa [heq ht] at this
  have hab := hP.1
  have h0 : σ a = 0 := by
    obtain ⟨t, ht, ht0⟩ : (0 : ℝ) ∈ σ '' Icc a b := himg ▸ left_mem_Icc.2 hl0
    refine le_antisymm (ht0 ▸ hσ (left_mem_Icc.2 hab) ht ht.1) ?_
    exact (himg ▸ mem_image_of_mem σ (left_mem_Icc.2 hab) : σ a ∈ Icc 0 l).1
  have h1 : σ b = l := by
    obtain ⟨t, ht, ht0⟩ : l ∈ σ '' Icc a b := himg ▸ right_mem_Icc.2 hl0
    refine le_antisymm ?_ (ht0 ▸ hσ ht (right_mem_Icc.2 hab) ht.2)
    exact (himg ▸ mem_image_of_mem σ (right_mem_Icc.2 hab) : σ b ∈ Icc 0 l).2
  have hQ0 : Q 0 = x := by rw [← h0, ← hPa]; exact (heq (left_mem_Icc.2 hab)).symm
  have hQl : Q l = y := by rw [← h1, ← hPb]; exact (heq (right_mem_Icc.2 hab)).symm
  have hlpos : 0 < l := lt_of_le_of_ne hl0 fun h2 => hxy (by rw [← hQ0, ← hQl, ← h2])
  refine ⟨Q, l, ⟨hlpos, hQ, hs, ?_⟩, hQF, hQ0, hQl, hlo⟩
  have key : ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, s < s' → Q s ≠ Q s' := by
    intro s hs1 s' hs2 hlt he
    have k1 := intDist_le_len (D := D) (U := F) (P := Q) (a := 0) (b := s) ⟨hs1.1, hQ.2.mono (Icc_subset_Icc le_rfl hs1.2)⟩
      (hQF.mono_left (Icc_subset_Icc le_rfl hs1.2))
    have k2 := intDist_le_len (D := D) (U := F) (P := Q) (a := s') (b := l) ⟨hs2.2, hQ.2.mono (Icc_subset_Icc hs2.1 le_rfl)⟩
      (hQF.mono_left (Icc_subset_Icc hs2.1 le_rfl))
    rw [hs 0 s le_rfl hs1.1 hs1.2, hQ0, he] at k1
    rw [hs s' l hs2.1 hs2.2 le_rfl, hQl] at k2
    have k3 : intDist D F x y ≤ intDist D F x (Q s') + intDist D F (Q s') y := internalEDist_triangle _ _ _ _
    rw [← hlo] at k3
    have k4 := k3.trans (add_le_add k1 k2)
    rw [← ENNReal.ofReal_add (by linarith [hs1.1]) (by linarith [hs2.2]), ENNReal.ofReal_le_ofReal_iff (by linarith [hs1.1, hs2.2])] at k4
    linarith
  intro s hs1 s' hs2 he
  rcases lt_trichotomy s s' with h2 | h2 | h2
  exacts [absurd he (key s hs1 s' hs2 h2), h2, absurd he.symm (key s' hs2 s hs1 h2)]

theorem exists_near (hd : 0 < d) {Γ : ℝ → Space d} {l : ℝ} (hc : ContinuousOn Γ (Icc 0 l)) (hi : InjOn Γ (Icc 0 l)) {t : ℝ} (ht : t ∈ Icc 0 l)
    {ε : ℝ} (hε : 0 < ε) : ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ s ∈ Icc 0 l, Γ s ∈ obox (Γ t) ϱ → |s - t| < ε := by
  have hφ : Continuous (supD (Γ t)) := continuous_of_lip fun y z r h => supD_lip hd _ y z r h
  have hK : IsCompact (Icc 0 l ∩ {s | ε ≤ |s - t|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  rcases (Icc 0 l ∩ {s | ε ≤ |s - t|}).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    by_contra h1
    exact (h0 ▸ ⟨hs, not_lt.1 h1⟩ : s ∈ (∅ : Set ℝ))
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn h0 (hφ.comp_continuousOn (hc.mono inter_subset_left))
    have hne : Γ u ≠ Γ t := fun he => by
      have h1 : ε ≤ |u - t| := hu.2
      rw [hi hu.1 ht he, sub_self, abs_zero] at h1
      linarith
    refine ⟨supD (Γ t) (Γ u), supD_pos hne, fun s hs h1 => ?_⟩
    by_contra h2
    exact absurd ((supD_lt_iff (supD_pos hne)).2 h1) (not_lt.2 (hmin ⟨hs, not_lt.1 h2⟩))

end NonposCharge.Proofs.Sav
