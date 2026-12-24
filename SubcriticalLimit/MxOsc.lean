import SubcriticalLimit.MxLevy

/-! # For Lemma 2.1: the oscillation without conditioning, over a countable dense set of points -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ}

/-! ### A countable dense set of the box -/

theorem mem_cbox_self (z : Space d) {r : ℝ} (hr : 0 ≤ r) : z ∈ cbox z r := fun i => by rw [sub_self, abs_zero]; exact hr

/-- a dense sequence in the box; it depends on nothing else -/
def pts (z : Space d) (r : ℝ) (i : ℕ) : Space d := by
  classical
  exact if h : 0 ≤ r then
    haveI : Nonempty (cbox z r) := ⟨⟨z, mem_cbox_self z h⟩⟩
    (TopologicalSpace.denseSeq (cbox z r) i : cbox z r) else z

theorem pts_mem (z : Space d) {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : pts z r i ∈ cbox z r := by
  rw [pts, dite_eq_left hr]; exact Subtype.coe_prop _

theorem exists_pts {z : Space d} {r : ℝ} (hr : 0 ≤ r) {h : Space d → ℝ} (hh : Continuous h) {u : ℝ} (hu : ∃ w ∈ cbox z r, u < h w) : ∃ i, u < h (pts z r i) := by
  obtain ⟨w, hw, h1⟩ := hu
  have : Nonempty (cbox z r) := ⟨⟨z, mem_cbox_self z hr⟩⟩
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (cbox z r)).exists_mem_open ((isOpen_lt continuous_const hh).preimage (continuous_subtype_val (p := fun x => x ∈ cbox z r)))
    ⟨⟨w, hw⟩, h1⟩
  refine ⟨i, ?_⟩
  rw [pts, dite_eq_left hr]; exact hi

theorem iSup_cbox (z : Space d) {r : ℝ} (hr : 0 ≤ r) {h : Space d → ℝ} (hh : Continuous h) :
    ⨆ w ∈ cbox z r, ENNReal.ofReal (h w) = ⨆ i : ℕ, ENNReal.ofReal (h (pts z r i)) := by
  refine le_antisymm (iSup₂_le fun w hw => ?_) (iSup_le fun i => le_iSup₂ (f := fun w (_ : w ∈ cbox z r) => ENNReal.ofReal (h w)) _ (pts_mem z hr i))
  refine le_of_forall_lt fun c hc => ?_
  have hct : c ≠ ∞ := (hc.trans_le le_top).ne
  rw [← ENNReal.ofReal_toReal hct] at hc ⊢
  obtain ⟨i, hi⟩ := exists_pts hr hh ⟨w, hw, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hc⟩
  exact lt_iSup_iff.2 ⟨i, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hi⟩

theorem norm_le_of_mem_cbox' {z w : Space d} {r : ℝ} (hr : 0 ≤ r) (hw : w ∈ cbox z r) : ‖w - z‖ ≤ √(d : ℝ) * r := HigherDimLFPP.Osc.norm_sub_le_of_mem_box hr hw

/-! ### The kernel vectors of the differences -/

/-- the vector of `H_t(w) - H_t(z)` -/
def dvec (K : NoiseKernel d) (t : ℝ) (z w : Space d) : WhiteNoiseIndex d := hvec K t w - hvec K t z

/-- `s_t(w) = Cov(H_t(w) - H_t(z), H_n(z)) / n` -/
def slp (K : NoiseKernel d) (n t : ℝ) (z w : Space d) : ℝ := ⟪dvec K t z w, hvec K n z⟫ / n

theorem slp_bound (K : NoiseKernel d) {R : ℝ} (hR : 0 < R) : ∃ D : ℝ, 0 < D ∧ ∀ n : ℝ, 1 ≤ n → ∀ t ∈ Icc 0 n, ∀ z : Space d, ∀ w ∈ cbox z (R * Real.exp (-n)), |slp K n t z w| ≤ D / n := by
  obtain ⟨L, hL, h1, -⟩ := exists_covInt_close K
  refine ⟨L * (√(d : ℝ) * R) ^ 2 + 1, by positivity, fun n hn t ht z w hw => ?_⟩
  have hn0 : 0 < n := one_pos.trans_le hn
  rw [slp, abs_div, abs_of_pos hn0]
  refine div_le_div_of_nonneg_right ?_ hn0.le
  rw [dvec, inner_sub_left, inner_hvec K ht.1 ht.2, inner_hvec_self K ht.1 hn0.le, min_eq_left ht.2]
  have h2 := norm_le_of_mem_cbox' (by positivity) hw
  have h3 : ‖w - z‖ ^ 2 * Real.exp t ^ 2 ≤ (√(d : ℝ) * R) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc ‖w - z‖ * Real.exp t ≤ √(d : ℝ) * (R * Real.exp (-n)) * Real.exp n := by gcongr; exact ht.2
      _ = √(d : ℝ) * R := by rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h4 := h1 (w - z) t ht.1
  rw [mul_assoc] at h4
  linarith [mul_le_mul_of_nonneg_left h3 hL.le]

theorem continuous_hvec (K : NoiseKernel d) {t : ℝ} (ht : 0 ≤ t) : Continuous (hvec K t) := by
  obtain ⟨L, hL, -, h⟩ := exists_covInt_close K
  refine (LipschitzWith.of_dist_le_mul (K := (L * Real.exp t).toNNReal) fun x y => ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  exact (h x y t ht).trans_eq (by ring)

theorem continuous_slp (K : NoiseKernel d) (n : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : Space d) : Continuous (slp K n t z) :=
  (((continuous_hvec K ht).sub continuous_const).inner continuous_const).div_const _

/-- the residual is orthogonal to `H_n(z)` -/
theorem inner_resid (K : NoiseKernel d) {n : ℝ} (hn : 1 ≤ n) (t : ℝ) (z w : Space d) : ⟪dvec K t z w - slp K n t z w • hvec K n z, hvec K n z⟫ = 0 := by
  have hn0 : 0 < n := one_pos.trans_le hn
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_hvec_sq K hn0.le, slp, div_mul_cancel₀ _ hn0.ne', sub_self]

variable [NeZero d]

theorem ae_dvec {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {t : ℝ} (ht : 0 ≤ t) (z w : Space d) :
    (fun ω => Ht S t w ω - Ht S t z ω) =ᵐ[P] S.W (dvec K t z w) := by
  filter_upwards [Ht_ae S ht w, Ht_ae S ht z, S.whiteNoise.sub_ae (hvec K t w) (hvec K t z)] with ω h1 h2 h3
  rw [dvec, h3, h1, h2]

theorem slope_eq {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {n t : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (z w : Space d) :
    slope S n t z w = slp K n t z w := by
  rw [slope, slp, HigherDimLFPP.covariance_congr_ae (ae_dvec S ht z w) (Ht_ae S hn z), S.whiteNoise.cov_eq]

/-- **The oscillation at all times**, without conditioning: `P[∃ t ∈ T, ∃ i, |H_t(x_i) - H_t(z)| > u] ≤ C e^{-c u²}`. -/
theorem osc_tail (K : NoiseKernel d) {R : ℝ} (hR : 0 < R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℝ), 0 ≤ n → ∀ (z : Space d) (T : Set ℝ), T.Countable → T ⊆ Icc 0 n → ∀ u : ℝ, 0 ≤ u →
      P {ω | ∃ t ∈ T, ∃ i, u < |Ht S t (pts z (R * Real.exp (-n)) i) ω - Ht S t z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  obtain ⟨L, hL, -, hLip⟩ := exists_covInt_close K
  obtain ⟨c, C, hc, hC, h⟩ := exists_sup_tail d hL hR.le
  refine ⟨c, 2 * C, hc, by positivity, fun {Ω _ P} S n hn z T hT hTn u hu => ?_⟩
  have := S.isProbabilityMeasure
  have he : 0 < Real.exp (-n) := Real.exp_pos _
  have hr : 0 ≤ R * Real.exp (-n) := by positivity
  set x := pts z (R * Real.exp (-n)) with hx
  -- time `n`, by scaling
  have hend : P {ω | ∃ i, u < |S.W (dvec K n z (x i)) ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
    have h1 := h S.whiteNoise (fun y => dvec K n z (z + Real.exp (-n) • y)) (fun y ω => Ht S n (z + Real.exp (-n) • y) ω - Ht S n z ω)
      (fun ω => by have hcω := continuous_Ht S hn ω; fun_prop)
      (fun y => ae_dvec S hn z _) (fun y _ y' _ => by
        rw [dvec, dvec, sub_sub_sub_cancel_right]
        refine (hLip _ _ n hn).trans_eq ?_
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg he.le, Real.exp_neg]
        field_simp) (by rw [dvec, smul_zero, add_zero, sub_self, norm_zero]; exact hL.le) u hu
    refine (measure_mono_ae ?_).trans h1
    filter_upwards [ae_all_iff.2 fun i => ae_dvec S hn z (x i)] with ω hω
    rintro ⟨i, hi⟩
    have hy : z + Real.exp (-n) • ((Real.exp (-n))⁻¹ • (x i - z)) = x i := by rw [smul_inv_smul₀ he.ne', add_sub_cancel]
    refine ⟨(Real.exp (-n))⁻¹ • (x i - z), fun j => ?_, ?_⟩
    · have h2 := pts_mem z hr i j
      change |(Real.exp (-n))⁻¹ * (x i j - z j) - 0| ≤ R
      rw [sub_zero, abs_mul, abs_of_pos (inv_pos.2 he), inv_mul_le_iff₀ he, mul_comm]
      exact h2
    · rw [hy]
      have h3 : Ht S n (x i) ω - Ht S n z ω = S.W (dvec K n z (x i)) ω := hω i
      rw [h3]; exact hi
  have hfin : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ Icc 0 n → P {ω | ∃ t ∈ F, ∃ i, u < |Ht S t (x i) ω - Ht S t z ω|} ≤ ENNReal.ofReal (2 * C * Real.exp (-c * u ^ 2)) := fun F hF => by
    have h1 := levy S.whiteNoise F (fun t i => dvec K t z (x i)) (fun i => dvec K n z (x i)) (fun k hk j hj hjk i i' => by
      have a := (hF hj).1; have b := (hF hk).2
      have e : dvec K n z (x i) - dvec K k z (x i) = (hvec K n (x i) - hvec K k (x i)) - (hvec K n z - hvec K k z) := by rw [dvec, dvec]; abel
      rw [e, dvec]
      simp only [inner_sub_left, inner_sub_right, inner_hvec K a hjk, inner_hvec K a (hjk.trans b)]
      ring) u
    refine (measure_mono_ae ?_).trans (h1.trans ((mul_le_mul_right hend 2).trans_eq ?_))
    · filter_upwards [ae_all_iff.2 fun t : F => ae_all_iff.2 fun i => ae_dvec S (hF t.2).1 z (x i)] with ω hω
      rintro ⟨t, ht, i, hi⟩
      refine ⟨t, ht, i, ?_⟩
      have h3 : Ht S t (x i) ω - Ht S t z ω = S.W (dvec K t z (x i)) ω := hω ⟨t, ht⟩ i
      change u < |S.W (dvec K t z (x i)) ω|
      rw [← h3]; exact hi
    · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  -- countable sets of times
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨τ, rfl⟩ := hT.exists_eq_range hne
  classical
  have hmono : Monotone fun N : ℕ => {ω | ∃ t ∈ (Finset.range N).image τ, ∃ i, u < |Ht S t (x i) ω - Ht S t z ω|} := fun N N' hN ω ⟨t, ht, hi⟩ =>
    ⟨t, Finset.image_subset_image (Finset.range_mono hN) ht, hi⟩
  have hU : {ω | ∃ t ∈ range τ, ∃ i, u < |Ht S t (x i) ω - Ht S t z ω|} = ⋃ N : ℕ, {ω | ∃ t ∈ (Finset.range N).image τ, ∃ i, u < |Ht S t (x i) ω - Ht S t z ω|} := by
    ext ω
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, hi⟩
      exact mem_iUnion.2 ⟨m + 1, τ m, Finset.mem_image_of_mem _ (Finset.self_mem_range_succ m), hi⟩
    · intro hω
      obtain ⟨N, t, ht, hi⟩ := mem_iUnion.1 hω
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨_, mem_range_self m, hi⟩
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun N => hfin _ fun t ht => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ht
  exact hTn (mem_range_self m)

end SubcriticalLimit.Mx
