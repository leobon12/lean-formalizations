import GMCTilings.GMC.G0Bound

/-!
# No mass on hyperplanes and spheres (T1 Lemma 3.1, consequences)

`measure_eq_zero_of_thickening`: if `μ(B(y,r)) ≤ C r^{d-δ}` with `δ < 1`, and the `r`-neighbourhood of `Σ` has volume `≤ A r`, then `μ(Σ) = 0`. The proof is a Fubini computation: `μ(Σ) |B_r| = ∫ μ(Σ ∩ B(y,r)) dy`, in place of T1's
covering by `r`-separated sets. Hyperplanes and spheres satisfy the volume hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `(|y - x| < r)` is symmetric: the Fubini identity for the thickening. -/
theorem measure_mul_volume_ball_le {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {Z : Set (Rd d)} (hZ : MeasurableSet Z)
    {r : ℝ} {a : ℝ≥0∞} (ha : ∀ y ∈ thickening r Z, μ (ball y r) ≤ a) :
    μ Z * volume (ball (0 : Rd d) r) ≤ a * volume (thickening r Z) := by
  let f : Rd d → Rd d → ℝ≥0∞ := fun x y => (ball x r).indicator (fun _ => 1) y
  have hset : MeasurableSet {p : Rd d × Rd d | dist p.2 p.1 < r} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hfm : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = {p : Rd d × Rd d | dist p.2 p.1 < r}.indicator fun _ => 1 := by
      funext p
      simp only [Function.uncurry, f]
      by_cases hp : dist p.2 p.1 < r
      · rw [indicator_of_mem (show p.2 ∈ ball p.1 r from hp), indicator_of_mem (show p ∈ {p : Rd d × Rd d | dist p.2 p.1 < r} from hp)]
      · rw [indicator_of_notMem (show p.2 ∉ ball p.1 r from hp), indicator_of_notMem (show p ∉ {p : Rd d × Rd d | dist p.2 p.1 < r} from hp)]
    rw [this]
    exact measurable_const.indicator hset
  have hinner : ∀ x : Rd d, ∫⁻ y, f x y = volume (ball (0 : Rd d) r) := by
    intro x
    simp only [f]
    rw [lintegral_indicator_const isOpen_ball.measurableSet, one_mul, Measure.addHaar_ball_center]
  calc μ Z * volume (ball (0 : Rd d) r) = ∫⁻ x in Z, volume (ball (0 : Rd d) r) ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ = ∫⁻ x in Z, (∫⁻ y, f x y) ∂μ := setLIntegral_congr_fun hZ fun x _ => (hinner x).symm
    _ = ∫⁻ y, ∫⁻ x in Z, f x y ∂μ := lintegral_lintegral_swap hfm.aemeasurable
    _ ≤ ∫⁻ y, (thickening r Z).indicator (fun _ => a) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ thickening r Z
        · rw [indicator_of_mem hy]
          refine le_trans ?_ (ha y hy)
          calc ∫⁻ x in Z, f x y ∂μ ≤ ∫⁻ x, f x y ∂μ := setLIntegral_le_lintegral _ _
            _ = ∫⁻ x, (ball y r).indicator (fun _ => 1) x ∂μ := by
                refine lintegral_congr fun x => ?_
                simp only [f]
                by_cases hxy : x ∈ ball y r
                · rw [indicator_of_mem hxy, indicator_of_mem (mem_ball_comm.1 hxy)]
                · rw [indicator_of_notMem hxy, indicator_of_notMem (fun h' => hxy (mem_ball_comm.1 h'))]
            _ = μ (ball y r) := by
                rw [lintegral_indicator_const isOpen_ball.measurableSet, one_mul]
        · rw [indicator_of_notMem hy]
          refine le_of_eq ?_
          have h0 : ∀ x ∈ Z, f x y = 0 := by
            intro x hx
            refine indicator_of_notMem (fun hxy => hy ?_) _
            rw [mem_thickening_iff]
            exact ⟨x, hx, hxy⟩
          rw [setLIntegral_congr_fun hZ h0]
          simp
    _ = a * volume (thickening r Z) := by
        rw [lintegral_indicator isOpen_thickening.measurableSet, setLIntegral_const]

/-- **The volume criterion.** -/
theorem measure_eq_zero_of_thickening (hd : 1 ≤ d) {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {Z : Set (Rd d)}
    (hZ : MeasurableSet Z) {r₀ A C κ : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hvol : ∀ r, 0 < r → r < r₀ → volume (thickening r Z) ≤ ENNReal.ofReal (A * r))
    (hμ : ∀ r, 0 < r → r < r₀ → ∀ y ∈ thickening r Z, μ (ball y r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 1 + κ))) : μ Z = 0 := by
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  set v := (volume (ball (0 : Rd d) 1)).toReal with hv
  have hvol1 : volume (ball (0 : Rd d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hvpos : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' hvol1
  have hbound : ∀ r, 0 < r → r < r₀ → μ Z ≤ ENNReal.ofReal (A * C / v * r ^ κ) := by
    intro r hr hr'
    have h1 := measure_mul_volume_ball_le hZ (hμ r hr hr')
    have hb : volume (ball (0 : Rd d) r) = ENNReal.ofReal (r ^ d * v) := by
      rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_rd, ← ENNReal.ofReal_toReal hvol1, ← ENNReal.ofReal_mul (by positivity)]
    have hdp : 0 < r ^ d * v := by positivity
    have h2 : μ Z * ENNReal.ofReal (r ^ d * v) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 1 + κ)) * ENNReal.ofReal (A * r) := by
      rw [← hb]
      exact h1.trans (mul_le_mul' le_rfl (hvol r hr hr'))
    rw [← ENNReal.ofReal_mul (by positivity)] at h2
    have h3 : μ Z ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 1 + κ) * (A * r)) / ENNReal.ofReal (r ^ d * v) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hdp)) (Or.inl ENNReal.ofReal_ne_top)).2 h2
    refine h3.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hdp]
    congr 1
    have e1 : r ^ ((d : ℝ) - 1 + κ) * r = r ^ d * r ^ κ := by
      rw [← Real.rpow_add_one hr.ne', ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 1
      ring
    have hrd : r ^ d ≠ 0 := (pow_pos hr d).ne'
    calc C * r ^ ((d : ℝ) - 1 + κ) * (A * r) / (r ^ d * v) = C * A * (r ^ ((d : ℝ) - 1 + κ) * r) / (r ^ d * v) := by ring
      _ = _ := by
          rw [e1]
          field_simp
  -- letting `r ↓ 0`
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (A * C / v * r ^ κ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ κ) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto
      rw [Real.zero_rpow hκ.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := h1.const_mul (A * C / v)
    rw [mul_zero] at h2
    have h3 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    rw [ENNReal.ofReal_zero] at h3
    exact h3
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ Z ≤ ENNReal.ofReal (A * C / v * r ^ κ) := by
    have hmem : Ioo 0 r₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr₀
    filter_upwards [hmem] with r hr using hbound r hr.1 hr.2
  exact le_antisymm (ge_of_tendsto hlim hev) bot_le

/-! ### The volume of the thickening -/

/-- A thin slab in a ball has small volume: by disjoint translates. -/
theorem volume_slab_le {e : Rd d} (he : ‖e‖ = 1) (b R : ℝ) {r : ℝ} (hr : 0 < r) :
    volume {x : Rd d | ‖x‖ ≤ R ∧ |inner ℝ e x - b| < r} ≤
      ENNReal.ofReal (2 * (volume (closedBall (0 : Rd d) (R + 4))).toReal * r) := by
  classical
  set A : Set (Rd d) := {x | ‖x‖ ≤ R ∧ |inner ℝ e x - b| < r} with hA
  have hAm : MeasurableSet A := by
    have h1 : MeasurableSet {x : Rd d | ‖x‖ ≤ R} := measurableSet_le measurable_norm measurable_const
    have hm : Measurable fun x : Rd d => |inner ℝ e x - b| :=
      ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable
    have h2 : MeasurableSet {x : Rd d | |inner ℝ e x - b| < r} := measurableSet_lt hm measurable_const
    exact h1.inter h2
  -- the translates
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (N : ℝ) * (2 * r) ≤ 2 ∧ 1 ≤ ((N : ℝ) + 1) * r := by
    refine ⟨⌊r⁻¹⌋₊, ?_, ?_⟩
    · have h1 : (⌊r⁻¹⌋₊ : ℝ) ≤ r⁻¹ := Nat.floor_le (by positivity)
      have h2 : (⌊r⁻¹⌋₊ : ℝ) * r ≤ r⁻¹ * r := mul_le_mul_of_nonneg_right h1 hr.le
      rw [inv_mul_cancel₀ hr.ne'] at h2
      linarith
    · have h1 : r⁻¹ < (⌊r⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 hr
      rw [inv_mul_cancel₀ hr.ne'] at h2
      exact h2.le
  let T : ℕ → Rd d := fun k => ((k : ℝ) * (2 * r)) • e
  let B : ℕ → Set (Rd d) := fun k => (fun x => x + -T k) ⁻¹' A
  have hBm : ∀ k, MeasurableSet (B k) := fun k => (measurable_id.add_const _) hAm
  have hBvol : ∀ k, volume (B k) = volume A := fun k => measure_preimage_add_right volume _ A
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) B := by
    intro k _ l _ hkl
    refine Set.disjoint_left.2 fun x hxk hxl => hkl ?_
    have h1 : |inner ℝ e (x + -T k) - b| < r := hxk.2
    have h2 : |inner ℝ e (x + -T l) - b| < r := hxl.2
    have hin : ∀ m : ℕ, inner ℝ e (x + -T m) = inner ℝ e x - (m : ℝ) * (2 * r) := by
      intro m
      simp only [T, inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    rw [hin] at h1 h2
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 h2
    have h5 : ((k : ℝ) - l) * (2 * r) < 2 * r := by nlinarith [h3.1, h3.2, h4.1, h4.2]
    have h6 : ((l : ℝ) - k) * (2 * r) < 2 * r := by nlinarith [h3.1, h3.2, h4.1, h4.2]
    have h7 : (k : ℝ) - l < 1 := by
      have : (0 : ℝ) < 2 * r := by positivity
      exact (mul_lt_iff_lt_one_left this).1 h5 |>.trans_le (le_refl _)
    have h8 : (l : ℝ) - k < 1 := by
      have : (0 : ℝ) < 2 * r := by positivity
      exact (mul_lt_iff_lt_one_left this).1 h6 |>.trans_le (le_refl _)
    have h9 : (k : ℤ) - l < 1 := by exact_mod_cast h7
    have h10 : (l : ℤ) - k < 1 := by exact_mod_cast h8
    omega
  have hsub : ⋃ k ∈ Finset.range (N + 1), B k ⊆ closedBall (0 : Rd d) (R + 4) := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range, exists_prop] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    have h1 : ‖x + -T k‖ ≤ R := hxk.1
    have h2 : ‖T k‖ ≤ 4 := by
      simp only [T, norm_smul, he, mul_one, Real.norm_eq_abs]
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_of_nonneg (by positivity)]
      have : (k : ℝ) * (2 * r) ≤ (N : ℝ) * (2 * r) := mul_le_mul_of_nonneg_right hk' (by positivity)
      linarith
    rw [mem_closedBall_zero_iff]
    have h3 : ‖x‖ ≤ ‖x + -T k‖ + ‖T k‖ := by
      have := norm_add_le (x + -T k) (T k)
      simpa using this
    linarith
  have hsum : ((N : ℝ≥0∞) + 1) * volume A ≤ volume (closedBall (0 : Rd d) (R + 4)) := by
    calc ((N : ℝ≥0∞) + 1) * volume A = ∑ k ∈ Finset.range (N + 1), volume (B k) := by
          simp only [hBvol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rfl
      _ = volume (⋃ k ∈ Finset.range (N + 1), B k) := (measure_biUnion_finset hdisj fun k _ => hBm k).symm
      _ ≤ _ := measure_mono hsub
  have hVfin : volume (closedBall (0 : Rd d) (R + 4)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hAfin : volume A ≠ ⊤ := by
    refine ne_top_of_le_ne_top hVfin ?_
    refine le_trans ?_ hsum
    calc volume A = 1 * volume A := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (by simp) le_rfl
  rw [← ENNReal.ofReal_toReal hAfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := ENNReal.toReal_mono hVfin hsum
  rw [ENNReal.toReal_mul] at h1
  have e1 : ((N : ℝ≥0∞) + 1).toReal = (N : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  rw [e1] at h1
  set V := (volume (closedBall (0 : Rd d) (R + 4))).toReal with hV
  set a := (volume A).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have h2 : a ≤ V * r := by
    have h3 : 1 / ((N : ℝ) + 1) ≤ r := by
      rw [div_le_iff₀ hpos]
      linarith
    have h4 : a ≤ V / ((N : ℝ) + 1) := by
      rw [le_div_iff₀ hpos]
      linarith
    calc a ≤ V / ((N : ℝ) + 1) := h4
      _ = V * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ V * r := mul_le_mul_of_nonneg_left h3 hV0
  have h5 : 0 ≤ V * r := by positivity
  linarith

/-- **No mass on hyperplanes.** -/
theorem measure_hyperplane_eq_zero (hd : 1 ≤ d) {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → μ (ball z r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 1 + κ)))
    {u : Rd d} (hu : u ≠ 0) (a : ℝ) : μ {x | inner ℝ u x = a} = 0 := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : Rd d := ‖u‖⁻¹ • u with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hinn : ∀ x : Rd d, inner ℝ e x = ‖u‖⁻¹ * inner ℝ u x := by
    intro x
    rw [he, real_inner_smul_left]
  set H : Set (Rd d) := {x | inner ℝ u x = a} with hH
  have hHm : MeasurableSet H :=
    measurableSet_eq_fun (continuous_const.inner continuous_id).measurable measurable_const
  have hun2 : H = ⋃ n : ℕ, H ∩ closedBall 0 (n : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact ⟨n, hx, hn⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  rw [hun2]
  refine measure_iUnion_null fun n => ?_
  obtain ⟨C, hC, hCb⟩ := hb (n + 1)
  refine measure_eq_zero_of_thickening hd (hHm.inter measurableSet_closedBall) (r₀ := 1)
    (A := 2 * (volume (closedBall (0 : Rd d) ((n : ℝ) + 1 + 4))).toReal) (C := C) (κ := κ) one_pos hC hκ ?_ ?_
  · intro r hr hr1
    refine le_trans (measure_mono ?_) (volume_slab_le hen (‖u‖⁻¹ * a) ((n : ℝ) + 1) hr)
    intro y hy
    obtain ⟨s, hs, hys⟩ := mem_thickening_iff.1 hy
    have hsH : inner ℝ u s = a := hs.1
    have hsn : ‖s‖ ≤ n := by simpa [mem_closedBall_zero_iff] using hs.2
    rw [dist_eq_norm] at hys
    refine ⟨?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' y s
      linarith
    · have e1 : inner ℝ e y - ‖u‖⁻¹ * a = inner ℝ e (y - s) := by
        rw [inner_sub_right, hinn s, hsH]
      rw [e1]
      refine (abs_real_inner_le_norm e (y - s)).trans_lt ?_
      rw [hen, one_mul]
      exact hys
  · intro r hr hr1 y hy
    obtain ⟨s, hs, hys⟩ := mem_thickening_iff.1 hy
    have hsn : ‖s‖ ≤ n := by simpa [mem_closedBall_zero_iff] using hs.2
    rw [dist_eq_norm] at hys
    refine hCb y ?_ r hr hr1.le
    have := norm_le_norm_add_norm_sub' y s
    push_cast
    linarith

/-- **No mass on spheres.** -/
theorem measure_sphere_eq_zero (hd : 1 ≤ d) {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → μ (ball z r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 1 + κ)))
    (y : Rd d) {ρ : ℝ} (hρ : 0 < ρ) : μ (sphere y ρ) = 0 := by
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    infer_instance
  obtain ⟨n, hn⟩ := exists_nat_ge (‖y‖ + ρ + 1)
  obtain ⟨C, hC, hCb⟩ := hb n
  set v := (volume (ball (0 : Rd d) 1)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hvfin : volume (ball (0 : Rd d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine measure_eq_zero_of_thickening hd isClosed_sphere.measurableSet (r₀ := min ρ 1)
    (A := ((m : ℝ) + 1) * (ρ + 1) ^ m * 2 * v) (C := C) (κ := κ) (lt_min hρ one_pos) hC hκ ?_ ?_
  · intro r hr hr1
    have hrρ : r < ρ := hr1.trans_le (min_le_left _ _)
    have hr1' : r < 1 := hr1.trans_le (min_le_right _ _)
    have hsub : thickening r (sphere y ρ) ⊆ closedBall y (ρ + r) \ ball y (ρ - r) := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_thickening_iff.1 hx
      have hs' : ‖s - y‖ = ρ := by rwa [mem_sphere, dist_eq_norm] at hs
      rw [dist_eq_norm] at hxs
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        have := norm_le_norm_add_norm_sub' (x - y) (s - y)
        simp only [sub_sub_sub_cancel_right] at this
        linarith
      · rw [mem_ball, dist_eq_norm, not_lt]
        have := norm_le_norm_add_norm_sub' (s - y) (x - y)
        simp only [sub_sub_sub_cancel_right] at this
        rw [norm_sub_rev s x] at this
        linarith
    refine (measure_mono hsub).trans ?_
    have hbs : ball y (ρ - r) ⊆ closedBall y (ρ + r) := ball_subset_ball (by linarith) |>.trans ball_subset_closedBall
    rw [measure_sdiff hbs isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall volume y (r := ρ + r) (by linarith),
      Measure.addHaar_ball volume y (r := ρ - r) (by linarith), finrank_rd]
    have hρr : 0 ≤ ρ - r := by linarith
    rw [← ENNReal.ofReal_toReal hvfin, ← hv,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := pow_sub_pow_le_mul (t := ρ - r) (s := ρ + r) (by linarith) (by linarith) m
    have h2 : (ρ + r) ^ m ≤ (ρ + 1) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have h3 : (ρ + r) ^ (m + 1) - (ρ - r) ^ (m + 1) ≤ ((m : ℝ) + 1) * (ρ + 1) ^ m * (2 * r) := by
      refine h1.trans ?_
      have e : ρ + r - (ρ - r) = 2 * r := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 hv0
    have e1 : ((ρ + r) ^ (m + 1) - (ρ - r) ^ (m + 1)) * v = (ρ + r) ^ (m + 1) * v - (ρ - r) ^ (m + 1) * v := by ring
    have e2 : ((m : ℝ) + 1) * (ρ + 1) ^ m * (2 * r) * v = ((m : ℝ) + 1) * (ρ + 1) ^ m * 2 * v * r := by ring
    rw [e1, e2] at h4
    exact h4
  · intro r hr hr1 x hx
    have hr1' : r < 1 := hr1.trans_le (min_le_right _ _)
    obtain ⟨s, hs, hxs⟩ := mem_thickening_iff.1 hx
    have hs' : ‖s - y‖ = ρ := by rwa [mem_sphere, dist_eq_norm] at hs
    rw [dist_eq_norm] at hxs
    refine hCb x ?_ r hr hr1'.le
    have h1 := norm_le_norm_add_norm_sub' x s
    have h2 : ‖s‖ ≤ ‖y‖ + ‖s - y‖ := norm_le_norm_add_norm_sub' s y
    linarith

end GMCTilings
