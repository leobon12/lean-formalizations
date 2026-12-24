import ThickPoints.DfDefs

/-!
# D5 and D6: mass distribution principle and covering bound

* `le_dimH_of_ball_le`: in a metric space, if `μ A ≠ 0` and `μ (B(x, 2⁻ⁿ)) ≤ K 2^{-ns}` for all large `n`,
  for every `x ∈ A`, then `dimH A ≥ s`. `A` is any set, `μ` any measure.
* `le_dimH_of_ae_ball_le`: the same with "for `μ`-almost every `x ∈ A`" and for all exponents below `s`.
* `dimH_le_of_frequently_cover`: if every point of `A` is for infinitely many `n` within `C 2⁻ⁿ` of the
  finite set `F n`, and `∑ #F n 2^{-ns} < ∞`, then `dimH A ≤ s`.
* `main_D5`, `main_D6`: the statements of `DfDefs.lean`.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ThickPoints.Df

section Mass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- The local estimate: a small set has mass at most a constant times its diameter to the power `s`. -/
theorem measure_closure_inter_le (μ : Measure X) {s K : ℝ} (hs : 0 < s) (hK : 0 < K) (N : ℕ) (B : Set X)
    (hB : ∀ x ∈ B, ∀ n ≥ N, μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ n) ^ s))
    (E : Set X) (hE : Metric.ediam E ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 1))) :
    μ (closure E ∩ B) ≤ ENNReal.ofReal (K * 4 ^ s) * Metric.ediam E ^ s := by
  rcases (closure E ∩ B).eq_empty_or_nonempty with h | ⟨x, hxE, hxB⟩
  · simp [h]
  have key : ∀ n ≥ N, Metric.ediam E < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) →
      μ (closure E ∩ B) ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ n) ^ s) := by
    intro n hn hlt
    refine (measure_mono ?_).trans (hB x hxB n hn)
    rintro y ⟨hy, -⟩
    have h1 : edist y x ≤ Metric.ediam E := by
      rw [← Metric.ediam_closure]; exact Metric.edist_le_ediam_of_mem hy hxE
    have h2 := h1.trans_lt hlt
    rw [edist_dist] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h2
  have hfin : Metric.ediam E ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ Metric.ediam E = ENNReal.ofReal δ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm⟩
  rw [hδ] at hE key ⊢
  have hle : δ ≤ (1 / 2 : ℝ) ^ (N + 1) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
  rcases hδ0.eq_or_lt with h0 | hpos
  · -- diameter zero: let `n → ∞`
    have hr : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ n) ^ s)) atTop (𝓝 0) := by
      have h3 := ((hr.rpow_const (p := s) (Or.inr hs.le)).const_mul K)
      rw [Real.zero_rpow hs.ne', mul_zero] at h3
      simpa using ENNReal.tendsto_ofReal h3
    have : μ (closure E ∩ B) ≤ 0 := by
      refine ge_of_tendsto ht (eventually_atTop.2 ⟨N, fun n hn => key n hn ?_⟩)
      rw [← h0]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by positivity)
    exact this.trans zero_le
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (y := (1 / 2 : ℝ)) hpos
      (hle.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num) (by norm_num)
    have hNn : N < n := by
      have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1 (hn1.trans_le hle)
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpm : (0 : ℝ) < (1 / 2) ^ m := by positivity
    refine (key m (by omega) ((ENNReal.ofReal_lt_ofReal_iff hpm).2 ?_)).trans ?_
    · rw [pow_succ] at hn2; linarith
    · rw [ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
        ← Real.mul_rpow (by norm_num) hδ0]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpm.le ?_ hs.le) hK.le)
      rw [pow_succ, pow_succ] at hn1; linarith

/-- **Mass distribution principle.** `A` is any set, `μ` any measure, with a constant `K`. -/
theorem le_dimH_of_ball_le (μ : Measure X) {s K : ℝ} (hs : 0 < s) {A : Set X} (hA : μ A ≠ 0)
    (h : ∀ x ∈ A, ∀ᶠ n : ℕ in atTop,
      μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (K * ((1 / 2 : ℝ) ^ n) ^ s)) :
    ENNReal.ofReal s ≤ dimH A := by
  set L := max K 1
  have hL : 0 < L := lt_max_of_lt_right one_pos
  let B : ℕ → Set X := fun N => {x ∈ A | ∀ n ≥ N,
    μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (L * ((1 / 2 : ℝ) ^ n) ^ s)}
  have hcov : A ⊆ ⋃ N, B N := by
    intro x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h x hx)
    exact mem_iUnion.2 ⟨N, hx, fun n hn => (hN n hn).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩
  obtain ⟨N, hN⟩ : ∃ N, μ (B N) ≠ 0 := by
    by_contra! hc
    exact hA (measure_mono_null hcov (measure_iUnion_null hc))
  set c := ENNReal.ofReal (L * 4 ^ s)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hle : c⁻¹ • μ.restrict (B N) ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s _ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 1)))
      (ENNReal.ofReal_pos.2 (by positivity)) fun E hE => ?_
    calc (c⁻¹ • μ.restrict (B N)) E ≤ (c⁻¹ • μ.restrict (B N)) (closure E) := measure_mono subset_closure
      _ = c⁻¹ * μ (closure E ∩ B N) := by
          rw [Measure.smul_apply, Measure.restrict_apply isClosed_closure.measurableSet, smul_eq_mul]
      _ ≤ c⁻¹ * (c * Metric.ediam E ^ s) := by
          gcongr; exact measure_closure_inter_le μ hs hL N (B N) (fun x hx => hx.2) E hE
      _ = Metric.ediam E ^ s := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  have hpos : μH[s] A ≠ 0 := by
    intro h0
    have h1 : (c⁻¹ • μ.restrict (B N)) (B N) = 0 :=
      le_antisymm (((hle _).trans (measure_mono fun x hx => hx.1)).trans h0.le) zero_le
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_self] at h1
    exact (mul_ne_zero (ENNReal.inv_ne_zero.2 hct) hN) h1
  have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.le
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := s.toNNReal) (by rwa [hs'])

/-- The form used with a random measure: for `μ`-almost every point of `A`, every exponent `s < t`. -/
theorem le_dimH_of_ae_ball_le (μ : Measure X) {t : ℝ} {A : Set X} (hA : μ A ≠ 0)
    (h : ∀ s : ℝ, 0 < s → s < t → ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n : ℕ in atTop,
      μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)) :
    ENNReal.ofReal t ≤ dimH A := by
  have key : ∀ s : ℝ, 0 < s → s < t → ENNReal.ofReal s ≤ dimH A := by
    intro s hs hst
    set G := {x | x ∈ A → ∀ᶠ n : ℕ in atTop,
      μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)}
    have hG : μ Gᶜ = 0 := h s hs hst
    have hAG : μ (A ∩ G) ≠ 0 := by
      intro h0
      refine hA (measure_mono_null (t := (A ∩ G) ∪ Gᶜ) (fun x hx => ?_) (measure_union_null h0 hG))
      by_cases hx' : x ∈ G
      · exact Or.inl ⟨hx, hx'⟩
      · exact Or.inr hx'
    exact (le_dimH_of_ball_le (K := 1) μ hs hAG fun x hx => by simpa using hx.2 hx.1).trans
      (dimH_mono inter_subset_left)
  rcases le_or_gt t 0 with ht | ht
  · simp [ENNReal.ofReal_of_nonpos ht]
  · refine le_of_tendsto (x := 𝓝[<] t) ((ENNReal.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs using key s hs.1 hs.2

end Mass

section Cover

variable {X : Type*} [MetricSpace X]

/-- **Covering bound.** It is enough that every point of `A` is covered at infinitely many scales. -/
theorem dimH_le_of_frequently_cover {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (F : ℕ → Finset X)
    (hF : Summable fun n => ((F n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s) {A : Set X}
    (h : ∀ x ∈ A, ∃ᶠ n : ℕ in atTop, ∃ c ∈ F n, dist x c ≤ C * (1 / 2 : ℝ) ^ n) :
    dimH A ≤ ENNReal.ofReal s := by
  borelize X
  have hr : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- the cover number `N` consists of all balls of the scales `n + N`
  let t : ∀ N : ℕ, (Σ n : ℕ, F (n + N)) → Set X :=
    fun N i => Metric.closedBall (i.2 : X) (C * (1 / 2 : ℝ) ^ (i.1 + N))
  have hdiam : ∀ (N : ℕ) (i : Σ n : ℕ, F (n + N)),
      Metric.ediam (t N i) ≤ ENNReal.ofReal (2 * (C * (1 / 2 : ℝ) ^ (i.1 + N))) := by
    intro N i
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Metric.mem_closedBall.1 hx
    have h2 := Metric.mem_closedBall'.1 hy
    linarith [dist_triangle x (i.2 : X) y]
  have hmeas : μH[s] A ≤ liminf (fun N => ∑' i, Metric.ediam (t N i) ^ s) atTop := by
    refine Measure.hausdorffMeasure_le_liminf_tsum s A
      (fun N : ℕ => ENNReal.ofReal (2 * (C * (1 / 2 : ℝ) ^ N))) ?_ t ?_ ?_
    · simpa using ENNReal.tendsto_ofReal ((hr.const_mul C).const_mul 2)
    · refine Eventually.of_forall fun N i => (hdiam N i).trans (ENNReal.ofReal_le_ofReal ?_)
      have : (1 / 2 : ℝ) ^ (i.1 + N) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      gcongr
    · refine Eventually.of_forall fun N x hx => ?_
      obtain ⟨n, hn, c, hc, hxc⟩ := frequently_atTop.1 (h x hx) N
      obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      exact mem_iUnion.2 ⟨⟨m, ⟨c, hc⟩⟩, hxc⟩
  let a : ℕ → ℝ := fun n => (2 * C) ^ s * (((F n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s)
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have ha : ∑' n, ENNReal.ofReal (a n) ≠ ∞ := (hF.mul_left _).tsum_ofReal_ne_top
  have hsum : ∀ N, ∑' i, Metric.ediam (t N i) ^ s ≤ ∑' n, ENNReal.ofReal (a (n + N)) := by
    intro N
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun n => ?_
    calc ∑' c : F (n + N), Metric.ediam (t N ⟨n, c⟩) ^ s
        ≤ ∑' _ : F (n + N), ENNReal.ofReal ((2 * C) ^ s * ((1 / 2 : ℝ) ^ (n + N)) ^ s) := by
          refine ENNReal.tsum_le_tsum fun c => ?_
          rw [← Real.mul_rpow (by positivity) (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, mul_assoc]
          exact ENNReal.rpow_le_rpow (hdiam N ⟨n, c⟩) hs
      _ = ENNReal.ofReal (a (n + N)) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_nsmul]
          congr 1; simp only [a, nsmul_eq_mul]; ring
  have hlim : Tendsto (fun N => ∑' i, Metric.ediam (t N i) ^ s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add _ ha) (fun _ => zero_le) hsum
  rw [hlim.liminf_eq] at hmeas
  have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
  refine dimH_le_of_hausdorffMeasure_ne_top (d := s.toNNReal) ?_
  rw [hs']; exact ne_top_of_le_ne_top ENNReal.zero_ne_top hmeas

end Cover

/-- **D5**. -/
theorem main_D5 : StD5 := fun _ μ _ hs _ hA h =>
  le_dimH_of_ball_le (K := 1) μ hs hA (by simpa using h)

/-- **D6**. -/
theorem main_D6 : StD6 := fun _ _ _ hs hC F hF _ h =>
  dimH_le_of_frequently_cover hs.le hC.le F hF fun x hx => (h x hx).frequently

end ThickPoints.Df
