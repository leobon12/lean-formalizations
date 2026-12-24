import ThickPoints.LfDefs
import ThickPoints.StatementBCheckPath

/-! Step L7a: a path of height `m` which is not too short has length at least `r e^{-ξ(m+o)}`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped unitInterval ENNReal

namespace ThickPoints.Lf

/-- The first time at which `g` has the value `r`. -/
theorem exists_first {g : ℝ → ℝ} (hg : Continuous g) {a b r : ℝ} (hab : a ≤ b) (ha : g a ≤ r) (hb : r ≤ g b) :
    ∃ τ ∈ Icc a b, g τ = r ∧ ∀ s ∈ Icc a τ, g s ≤ r := by
  have hne : (Icc a b ∩ g ⁻¹' {r}).Nonempty := by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc hab hg.continuousOn ⟨ha, hb⟩
    exact ⟨t, ht, h⟩
  obtain ⟨τ, ⟨hτ, hτr⟩, hmin⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hg)).exists_isLeast hne
  refine ⟨τ, hτ, hτr, fun s hs => ?_⟩
  by_contra! hlt
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hs.1 hg.continuousOn ⟨ha, hlt.le⟩
  have h3 : τ ≤ t := hmin ⟨⟨ht.1, ht.2.trans (hs.2.trans hτ.2)⟩, h⟩
  have h4 : s = τ := le_antisymm hs.2 (h3.trans ht.2)
  rw [h4, show g τ = r from hτr] at hlt
  exact lt_irrefl _ hlt

/-- The last time at which `g` has the value `r`. -/
theorem exists_last {g : ℝ → ℝ} (hg : Continuous g) {a b r : ℝ} (hab : a ≤ b) (ha : r ≤ g a) (hb : g b ≤ r) :
    ∃ τ ∈ Icc a b, g τ = r ∧ ∀ s ∈ Icc τ b, g s ≤ r := by
  obtain ⟨τ, hτ, h1, h2⟩ := exists_first (g := fun s => g (-s)) (hg.comp continuous_neg) (neg_le_neg hab) (by simpa using hb) (by simpa using ha)
  refine ⟨-τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, h1, fun s hs => ?_⟩
  simpa using h2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

variable {d : ℕ}

/-- **L7a for every radius `r > 0`**, and with the oscillation of `f` on the path only. -/
theorem le_passageLength {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} (hf : Continuous f) (P : Curve d) {r o : ℝ} (hr : 0 < r)
    (hP : ∃ s t : I, 2 * r ≤ ‖P s - P t‖) (ho : ∀ s t : I, ‖P s - P t‖ ≤ r → |f (P s) - f (P t)| ≤ o) :
    ENNReal.ofReal (r * Real.exp (-ξ * (height f P + o))) ≤ passageLength ξ f P := by
  obtain ⟨t₀, ht₀⟩ := ST.exists_height_eq hf P
  set p : ℝ → Space d := IccExtend zero_le_one P with hp
  have hpc : Continuous p := P.continuous.Icc_extend'
  have hpe : ∀ t : I, p t = P t := fun t => IccExtend_val _ _ t
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : I, r ≤ ‖p t₁ - p t₀‖ := by
    obtain ⟨s, t, hst⟩ := hP
    by_contra! h
    have h1 := h s
    have h2 := h t
    rw [hpe, hpe] at h1 h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (P s) (P t₀) (P t)
    rw [norm_sub_rev (P t₀)] at h3
    linarith
  have hg : Continuous fun s => ‖p s - p t₀‖ := (hpc.sub continuous_const).norm
  have h0 : ‖p t₀ - p t₀‖ ≤ r := by simpa using hr.le
  -- the piece of the path in the ball
  obtain ⟨u, v, hu, huv, hv, hball, hends⟩ : ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧ (∀ s ∈ Icc u v, ‖p s - p t₀‖ ≤ r) ∧ ‖p u - p v‖ = r := by
    rcases le_total (t₀ : ℝ) t₁ with h | h
    · obtain ⟨τ, hτ, h1, h2⟩ := exists_first hg h h0 ht₁
      exact ⟨t₀, τ, t₀.2.1, hτ.1, hτ.2.trans t₁.2.2, h2, by rw [norm_sub_rev]; exact h1⟩
    · obtain ⟨τ, hτ, h1, h2⟩ := exists_last hg h ht₁ h0
      exact ⟨τ, t₀, t₁.2.1.trans hτ.1, hτ.2, t₀.2.2, h2, h1⟩
  have hw : ∀ s ∈ Icc u v, Real.exp (-ξ * (height f P + o)) ≤ Real.exp (-ξ * f (p s)) := fun s hs => by
    have hs' : s ∈ I := ⟨hu.trans hs.1, hs.2.trans hv⟩
    have e : p s = P ⟨s, hs'⟩ := hpe ⟨s, hs'⟩
    have h1 := hball s hs
    rw [e, hpe] at h1
    have h2 := (abs_le.1 (ho _ _ h1)).2
    rw [e, ht₀]
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hξ.le)
  calc ENNReal.ofReal (r * Real.exp (-ξ * (height f P + o)))
      = ENNReal.ofReal (Real.exp (-ξ * (height f P + o))) * edist (p u) (p v) := by
        rw [mul_comm, ENNReal.ofReal_mul (Real.exp_nonneg _), edist_dist, dist_eq_norm, hends]
    _ ≤ ENNReal.ofReal (Real.exp (-ξ * (height f P + o))) * curveLength p u v := mul_le_mul' le_rfl (edist_le_curveLength p huv)
    _ ≤ weightedLength (fun z => Real.exp (-ξ * f z)) p u v := ofReal_mul_curveLength_le_weightedLength huv hw
    _ ≤ passageLength ξ f P := weightedLength_mono_interval hu huv hv

/-- **L7a.** -/
theorem main_L7a : StL7a := fun f P hξ hr hf hP ho =>
  le_passageLength hξ hf P hr hP fun s t h => ho s (P t) h

/-- A crossing has two points at distance at least `1`. -/
theorem one_le_of_crossing {P : Curve d} (hP : P ∈ crossings d) : 1 ≤ ‖P 1 - P 0‖ := by
  obtain ⟨-, h0, h1⟩ := hP
  obtain ⟨-, i, hi⟩ := (ST.mem_frontier_cube two_pos).1 h1
  have h2 : |(P 1 - P 0) i| ≤ ‖P 1 - P 0‖ := by simpa using PiLp.norm_apply_le (P 1 - P 0) i
  have h3 := abs_sub_abs_le_abs_sub (P 1 i) (P 0 i)
  have h4 : |P 0 i| ≤ 1 := h0 i
  have h5 : (P 1 - P 0) i = P 1 i - P 0 i := rfl
  rw [h5] at h2
  linarith

/-- **The form for L8b: `A_n^ξ ≤ A_n + o`**, for `n ≥ 1`, with the oscillation `o` of `f` on `Q_2` at distance `r_n`. -/
theorem passageHeight_le (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} (hf : Continuous f) {n : ℕ} (hn : 1 ≤ n) {o : ℝ}
    (ho : ∀ z ∈ cube (d := d) 2, ∀ w ∈ cube (d := d) 2, ‖z - w‖ ≤ (2 : ℝ)⁻¹ ^ n → |f z - f w| ≤ o) :
    passageHeight ξ n f (crossings d) ≤ annularHeight f + o := by
  obtain ⟨-, hfin⟩ := ST2.passageDist_crossings_pos_lt_top hd hf ξ
  have hr : (2 : ℝ)⁻¹ ^ n ≤ 2⁻¹ := by simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hn
  have h1 : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (annularHeight f + o))) ≤ passageDist ξ f (crossings d) := by
    refine le_iInf₂ fun P hP => le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_passageLength hξ hf P (r := (2 : ℝ)⁻¹ ^ n) (o := o) (by positivity) ⟨1, 0, by linarith [one_le_of_crossing hP]⟩
        fun s t h => ho _ (hP.1 s) _ (hP.1 t) h)
    have := ST.le_annularHeight hf hP
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hξ.le)
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 h1
  have h3 : Real.exp (-ξ * (annularHeight f + o)) ≤ 2 ^ n * (passageDist ξ f (crossings d)).toReal := by
    calc Real.exp (-ξ * (annularHeight f + o)) = 2 ^ n * ((2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (annularHeight f + o))) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      _ ≤ _ := by gcongr
  have h4 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h3)).2 h3
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hξ.le)
  rw [neg_mul, mul_neg, inv_mul_cancel_left₀ hξ.ne'] at h5
  rw [passageHeight, neg_mul]
  linarith

end ThickPoints.Lf
