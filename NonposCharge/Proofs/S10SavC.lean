import NonposCharge.Proofs.S10SavB

/-!
# Proposition 10.11 (`prop:saving`), third part: the two cases, and the times at which a geodesic visits the cubes

`exists_interval`: Steps 3 and 4 for one label. `tA`, `tB`: the first and the last time of `Γ` in a cube. `tT_*`: the inequalities between the lengths `T_j`, `T'_j`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox isClosed_cbox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sav

variable {d : ℕ}

/-- Steps 3 and 4: at a good label there is an interval around `t` with a saving. `H + e·2T/s` is the bound of `shortcut`. -/
theorem exists_interval {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hle : ∀ x y : Space d, E (x, y) ≤ ENNReal.ofReal c₀ * D (x, y)) {sD sE r : PosReal} {z : Space d} {Γ : ℝ → Space d} {l : ℝ} (hΓ : Geo D Γ l)
    {ϱ θ H e m : ℝ} (hϱ : (sE : ℝ) = ϱ * sD) (hϱc : ϱ ≤ c₀) (hθ : 0 < θ) (hH : 0 < H) (he : 0 ≤ e) (heθ : 2 * e ≤ θ / 8)
    (hm1 : c₀ / 2 ≤ m) (hm2 : c₀ - δ / (4 * θ⁻¹ * H) ≤ m)
    {α β u v t : ℝ} (hα : 0 ≤ α) (hαu : α ≤ u) (hut : u ≤ t) (htv : t ≤ v) (hvβ : v ≤ β) (hβ : β ≤ l) (hT : 0 < β - α) (hbal : θ * (β - α) ≤ v - u)
    (hΓu : Γ u ∈ cbox z (2 * r)) (hΓ0 : Γ 0 ∉ obox z (8 * r)) (hαβ : ∀ s ∈ Icc 0 l, Γ s ∈ cbox z (8 * r) → s ∈ Icc α β)
    (hS : ∃ s s' : ℝ, 0 ≤ s ∧ α ≤ s ∧ s ≤ u ∧ v ≤ s' ∧ s' ≤ β ∧ s' ≤ l ∧ E (Γ s, Γ s') ≤ ENNReal.ofReal (sE * (H + e * (2 * (β - α) / sD))))
    (hNS : ¬ NoSaving (4 * θ⁻¹ * H) ϱ c₀ δ (affMet sD⁻¹ r z D) (affMet sE⁻¹ r z E)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ l ∧ a < b ∧ b - a ≤ β - α ∧ E (Γ a, Γ b) ≤ ENNReal.ofReal (m * (b - a)) := by
  have hsD : (0 : ℝ) < sD := sD.2
  have hϱ0 : 0 < ϱ := pos_of_mul_pos_left (hϱ ▸ sE.2) hsD.le
  have hA : 0 < 4 * θ⁻¹ * H := by positivity
  rcases lt_or_ge ((4 * θ⁻¹ * H) * sD) (β - α) with h | h
  · obtain ⟨s, s', h1, h2, h3, h4, h5, h6, h7⟩ := hS
    have hpos : 0 < v - u := (mul_pos hθ hT).trans_le hbal
    refine ⟨s, s', h1, h3.trans hut, htv.trans h4, h6, by linarith, by linarith, h7.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have e1 : (sE : ℝ) * (H + e * (2 * (β - α) / sD)) = ϱ * (H * sD + 2 * e * (β - α)) := by rw [hϱ]; field_simp
    have e2 : H * sD ≤ θ / 4 * (β - α) := by
      have : θ / 4 * ((4 * θ⁻¹ * H) * sD) = H * sD := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
    have e3 : 2 * e * (β - α) ≤ θ / 8 * (β - α) := mul_le_mul_of_nonneg_right heθ hT.le
    have e4 : 0 ≤ H * sD + 2 * e * (β - α) := by positivity
    rw [e1]
    calc ϱ * (H * sD + 2 * e * (β - α)) ≤ c₀ * (H * sD + 2 * e * (β - α)) := mul_le_mul_of_nonneg_right hϱc e4
      _ ≤ c₀ * (θ / 2 * (β - α)) := mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hθ hT]) hc₀.le
      _ = c₀ / 2 * (θ * (β - α)) := by ring
      _ ≤ c₀ / 2 * (s' - s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ m * (s' - s) := mul_le_mul_of_nonneg_right hm1 (by linarith)
  · have hul : u ≤ l := by linarith
    obtain ⟨s, s', h1, h2, h3, h4, h5⟩ := arm_saving hD hΓ (hα.trans hαu) hul hΓu hΓ0 hαβ hc₀ hϱ h hNS
    refine ⟨α, β, hα, by linarith, by linarith, hβ, by linarith, le_rfl, ?_⟩
    have hlip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ l → E (Γ a, Γ b) ≤ ENNReal.ofReal (c₀ * (b - a)) := fun a b ha hab hb => by
      refine (hle _ _).trans ?_
      rw [ENNReal.ofReal_mul hc₀.le, ← hΓ.len a b ha hab hb]
      exact mul_le_mul' le_rfl (D.le_len _ hab)
    have hδs : 0 < δ * sD := mul_pos hδ hsD
    have h6 : δ * sD ≤ c₀ * (s' - s) := by
      have h7 : ENNReal.ofReal (δ * sD) ≤ ENNReal.ofReal (c₀ * (s' - s)) := le_add_self.trans h5
      exact (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h7).resolve_right (not_le.2 hδs)
    have h8 : E (Γ s, Γ s') ≤ ENNReal.ofReal (c₀ * (s' - s) - δ * sD) := by
      rw [ENNReal.ofReal_sub _ hδs.le]
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h5
    refine ((E.triangle _ (Γ s) _).trans (add_le_add (hlip α s hα h2 (by linarith)) ((E.triangle _ (Γ s') _).trans
      (add_le_add h8 (hlip s' β (by linarith) (by linarith) hβ))))).trans ?_
    rw [← ENNReal.ofReal_add (sub_nonneg.2 h6) (mul_nonneg hc₀.le (by linarith)),
      ← ENNReal.ofReal_add (mul_nonneg hc₀.le (by linarith)) (add_nonneg (sub_nonneg.2 h6) (mul_nonneg hc₀.le (by linarith)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 : δ / (4 * θ⁻¹ * H) * (β - α) ≤ δ * sD := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm2 hT.le]

/-! ### Times -/

/-- The times of `Γ` in `C_ρ(z)`. -/
def visits (Γ : ℝ → Space d) (l : ℝ) (z : Space d) (ρ : ℝ) : Set ℝ := {s | s ∈ Icc 0 l ∧ Γ s ∈ cbox z ρ}

/-- The length `T` of the smallest interval which contains them. -/
def span (Γ : ℝ → Space d) (l : ℝ) (z : Space d) (ρ : ℝ) : ℝ := sSup (visits Γ l z ρ) - sInf (visits Γ l z ρ)

variable {Γ : ℝ → Space d} {l : ℝ}

theorem isCompact_visits (hc : ContinuousOn Γ (Icc 0 l)) (z : Space d) (ρ : ℝ) : IsCompact (visits Γ l z ρ) :=
  isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_cbox z ρ)) fun _ h => h.1

theorem mem_visits (hc : ContinuousOn Γ (Icc 0 l)) {z : Space d} {ρ s : ℝ} (hs : s ∈ visits Γ l z ρ) :
    s ∈ Icc (sInf (visits Γ l z ρ)) (sSup (visits Γ l z ρ)) :=
  ⟨csInf_le (isCompact_visits hc z ρ).bddBelow hs, le_csSup (isCompact_visits hc z ρ).bddAbove hs⟩

theorem ends_mem (hc : ContinuousOn Γ (Icc 0 l)) {z : Space d} {ρ s : ℝ} (hs : s ∈ visits Γ l z ρ) :
    sInf (visits Γ l z ρ) ∈ visits Γ l z ρ ∧ sSup (visits Γ l z ρ) ∈ visits Γ l z ρ :=
  ⟨(isCompact_visits hc z ρ).sInf_mem ⟨s, hs⟩, (isCompact_visits hc z ρ).sSup_mem ⟨s, hs⟩⟩

theorem span_mono (hc : ContinuousOn Γ (Icc 0 l)) {z z' : Space d} {ρ ρ' s : ℝ} (hs : s ∈ visits Γ l z ρ) (h : cbox z ρ ⊆ cbox z' ρ') :
    span Γ l z ρ ≤ span Γ l z' ρ' := by
  obtain ⟨h1, h2⟩ := ends_mem hc hs
  have h3 := mem_visits hc (z := z') (ρ := ρ') ⟨h1.1, h h1.2⟩
  have h4 := mem_visits hc (z := z') (ρ := ρ') ⟨h2.1, h h2.2⟩
  exact sub_le_sub h4.2 h3.1

/-- `2^{-j}`. -/
def rad (j : ℕ) : PosReal := twoPow (-(j : ℝ))

theorem rad_add (j k : ℕ) : (rad (j + k) : ℝ) = rad j * (2 : ℝ) ^ (-(k : ℝ)) := by
  change (2 : ℝ) ^ (-((j + k : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) * _
  rw [← Real.rpow_add two_pos]; push_cast; ring_nf

theorem center_mem (j : ℕ) (x : Space d) {ρ : ℝ} (hρ : 1 ≤ ρ) : x ∈ cbox (centerAt j x) (ρ * rad j) := fun i => by
  have h := centerAt_near j x i
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := (rad j).2
  refine h.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hρ) h2.le)
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)

theorem center_sub (j k : ℕ) (x : Space d) {ρ ρ' : ℝ} (h : ρ * (2 : ℝ) ^ (-(k : ℝ)) + 1 ≤ ρ') :
    cbox (centerAt (j + k : ℕ) x) (ρ * rad (j + k)) ⊆ cbox (centerAt j x) (ρ' * rad j) := fun p hp i => by
  have h1 := hp i
  have h2 : |x i - centerAt ((j + k : ℕ) : ℤ) x i| ≤ _ := centerAt_near ((j + k : ℕ) : ℤ) x i
  have h3 : |x i - centerAt (j : ℤ) x i| ≤ _ := centerAt_near (j : ℤ) x i
  have hr : (0 : ℝ) < rad j := (rad j).2
  have e1 : (2 : ℝ) ^ (-(10 : ℝ)) ≤ 1 / 4 := by
    rw [show (-(10 : ℝ)) = ((-10 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have e2 : (rad (j + k) : ℝ) ≤ rad j := by
    rw [rad_add]
    exact mul_le_of_le_one_right hr.le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp))
  have e3 : (2 : ℝ) ^ (-(((j : ℕ) : ℤ) : ℝ)) = rad j := by rw [Int.cast_natCast]; rfl
  have e4 : (2 : ℝ) ^ (-(((j + k : ℕ) : ℤ) : ℝ)) = rad (j + k) := by rw [Int.cast_natCast]; rfl
  rw [e3] at h3
  rw [e4] at h2
  have h0 : (0 : ℝ) ≤ rad (j + k) := (rad (j + k)).2.le
  have h4 := abs_sub_le (p i) (centerAt ((j + k : ℕ) : ℤ) x i) (centerAt (j : ℤ) x i)
  have h5 := abs_sub_le (centerAt ((j + k : ℕ) : ℤ) x i) (x i) (centerAt (j : ℤ) x i)
  rw [abs_sub_comm (centerAt ((j + k : ℕ) : ℤ) x i) (x i)] at h5
  have h6 : (2 : ℝ) ^ (-(10 : ℝ)) * rad (j + k) ≤ 1 / 4 * rad (j + k) := mul_le_mul_of_nonneg_right e1 h0
  have h7 : (2 : ℝ) ^ (-(10 : ℝ)) * rad j ≤ 1 / 4 * rad j := mul_le_mul_of_nonneg_right e1 hr.le
  have h8 : ρ * rad (j + k) + rad j ≤ ρ' * rad j := by
    rw [rad_add]; nlinarith [mul_le_mul_of_nonneg_right h hr.le]
  refine h4.trans ((add_le_add h1 (h5.trans (add_le_add (h2.trans h6) (h3.trans h7)))).trans ?_)
  clear h1 h2 h3 h4 h5 h6 h7 e1 e3 e4
  linarith

theorem self_mem (Γ : ℝ → Space d) {t : ℝ} (ht : t ∈ Icc 0 l) (j : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) : t ∈ visits Γ l (centerAt j (Γ t)) (ρ * rad j) :=
  ⟨ht, center_mem j _ hρ⟩

theorem antitone_span (hc : ContinuousOn Γ (Icc 0 l)) {t : ℝ} (ht : t ∈ Icc 0 l) :
    Antitone fun j : ℕ => span Γ l (centerAt j (Γ t)) (8 * rad j) :=
  antitone_nat_of_succ_le fun j => span_mono hc (self_mem Γ ht (j + 1) (by norm_num)) (center_sub j 1 _ (by norm_num))

theorem span_add_three_le (hc : ContinuousOn Γ (Icc 0 l)) {t : ℝ} (ht : t ∈ Icc 0 l) (j : ℕ) :
    span Γ l (centerAt (j + 3 : ℕ) (Γ t)) (8 * rad (j + 3)) ≤ span Γ l (centerAt j (Γ t)) (2 * rad j) :=
  span_mono hc (self_mem Γ ht (j + 3) (by norm_num)) (center_sub j 3 _ (by
    rw [show (-((3 : ℕ) : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num))

/-- The lower bound for `T_j`, from a bound for `D(x,y)`, `|x-y|_∞ ≥ 2·2^{-j}`. -/
theorem le_span {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hΓ : Geo D Γ l) {t : ℝ} (ht : t ∈ Icc 0 l) {j : ℕ} {c : ℝ}
    (h0 : Γ 0 ∉ obox (centerAt j (Γ t)) (8 * rad j)) (hlow : ∀ s ∈ Icc 0 l, ∀ y, y ∉ obox (Γ s) (2 * rad j) → ENNReal.ofReal c ≤ D (Γ s, y)) :
    c ≤ span Γ l (centerAt j (Γ t)) (8 * rad j) := by
  have hr : (0 : ℝ) < rad j := (rad j).2
  have hc := continuousOn_of_isCurve hD hΓ.curve
  set z := centerAt j (Γ t)
  obtain ⟨a, ha, b, hb, hab, hin, hends⟩ := exists_arm (P := Γ) (u := 0) (v := t) (hc.mono (Icc_subset_Icc le_rfl ht.2)) z
    (r₁ := 2 * rad j) (r₂ := 8 * rad j) (by positivity) (by linarith) ⟨t, right_mem_Icc.2 ht.1, center_mem j _ (by norm_num)⟩
    ⟨0, left_mem_Icc.2 ht.1, h0⟩
  have ha' : a ∈ Icc 0 l := ⟨ha.1, ha.2.trans ht.2⟩
  have hb' : b ∈ Icc 0 l := ⟨hb.1, hb.2.trans ht.2⟩
  have h1 := mem_visits hc (z := z) (ρ := 8 * rad j) ⟨ha', (hin a (left_mem_Icc.2 hab.le)).1⟩
  have h2 := mem_visits hc (z := z) (ρ := 8 * rad j) ⟨hb', (hin b (right_mem_Icc.2 hab.le)).1⟩
  have hfar : ∀ p p' : Space d, p ∈ lsph z (2 * rad j) → p' ∈ lsph z (8 * rad j) → p' ∉ obox p (2 * rad j) := fun p p' hp hp' h => hp'.2 fun i => by
    have h3 := hp.1 i; have h4 := h i
    linarith [abs_sub_le (p' i) (p i) (z i)]
  have h3 : ENNReal.ofReal c ≤ ENNReal.ofReal (b - a) := by
    have h4 := hΓ.dist_le hb' ha'
    rw [abs_of_nonneg (sub_nonneg.2 hab.le)] at h4
    refine le_trans ?_ h4
    rcases hends with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [D.comm]; exact hlow a ha' _ (hfar _ _ h5 h6)
    · exact hlow b hb' _ (hfar _ _ h6 h5)
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h3
  change c ≤ sSup _ - sInf _
  linarith [h1.1, h2.2]

/-- For large `j` the times in `C_8` of the label are close to `t`. -/
theorem eventually_visits (hd : 0 < d) (hc : ContinuousOn Γ (Icc 0 l)) (hi : InjOn Γ (Icc 0 l)) {t : ℝ} (ht : t ∈ Icc 0 l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ s ∈ visits Γ l (centerAt j (Γ t)) (8 * rad j), |s - t| < ε := by
  obtain ⟨ϱ, hϱ, h⟩ := exists_near hd hc hi ht hε
  have hlim : Tendsto (fun j : ℕ => 9 * (rad j : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun j : ℕ => 9 * (rad j : ℝ)) = fun j : ℕ => 9 * (1 / 2 : ℝ) ^ j := funext fun j => by
      change 9 * (2 : ℝ) ^ (-(j : ℝ)) = _
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    rw [h2]; simpa using h1.const_mul 9
  filter_upwards [hlim.eventually_lt_const hϱ] with j hj s hs
  refine h s hs.1 fun i => ?_
  have h1 := hs.2 i
  have h2 := center_mem j (Γ t) le_rfl i
  rw [abs_sub_comm] at h2
  linarith [abs_sub_le (Γ s i) (centerAt j (Γ t) i) (Γ t i)]

end NonposCharge.Proofs.Sav
