import ThickPoints.StatementCheckKernel

/-!
# F6: the Gram matrix of the band vectors of a kernel of Section 2

* `inner_bandVec`: `⟪k_{a,b,z}, k_{a',b',w}⟫ = ∫ q((z-w)/t) dt/t` over the common scales;
* `inner_eq_zero_of_scales`: it is `0` for disjoint scale intervals; `inner_eq_zero_of_far`: and for points at a distance `> 2b`;
* `inner_sim`: a similarity of ratio `r` turns the scales `(a,b)` into `(a/r,b/r)`;
* `bandVec_add`: `k_{a,c,z} = k_{a,b,z} + k_{b,c,z}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (scaleKernel bandKernel bandVec)
open scoped RealInnerProductSpace

namespace ThickPoints.Nd

variable {d : ℕ} {K : Space d → ℝ}

theorem slice {a a' : ℝ} (ha : 0 < a) (b b' : ℝ) (z w : Space d) (t : ℝ) :
    ∫ y : Space d, bandKernel K a b z (t, y) * bandKernel K a' b' w (t, y) = (Ioo (max a a') (min b b')).indicator (fun t => overlap K (t⁻¹ • (z - w)) / t) t := by
  simp only [HigherDimLFPP.bandKernel_mul_apply]
  by_cases ht : t ∈ Ioo (max a a') (min b b')
  · simp only [indicator_of_mem ht]; exact HigherDimLFPP.integral_scaleKernel_mul ((lt_max_of_lt_left ha).trans ht.1) z w
  · simp only [indicator_of_notMem ht, integral_zero]

/-- The Gram matrix of two bands. -/
theorem inner_bandVec (hK : IsBandKernel K) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (b b' : ℝ) (z w : Space d) :
    ⟪bandVec K a b z, bandVec K a' b' w⟫ = ∫ t in Ioo (max a a') (min b b'), overlap K (t⁻¹ • (z - w)) / t := by
  have h1 : ⟪bandVec K a b z, bandVec K a' b' w⟫ = ∫ p, bandKernel K a b z p * bandKernel K a' b' w p := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ST.coeFn_bandVec hK ha b z, ST.coeFn_bandVec hK ha' b' w] with p h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, mul_comm, RCLike.re_to_real]
  have h2 : Integrable (fun p => bandKernel K a b z p * bandKernel K a' b' w p) (volume.prod volume) := (ST.memLp_bandKernel hK ha b z).integrable_mul (ST.memLp_bandKernel hK ha' b' w)
  rw [h1, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ h2]
  simp only [slice ha b b' z w]
  rw [integral_indicator measurableSet_Ioo]

/-- Disjoint scales are orthogonal. -/
theorem inner_eq_zero_of_scales (hK : IsBandKernel K) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') {b b' : ℝ} (h : b' ≤ a ∨ b ≤ a') (z w : Space d) :
    ⟪bandVec K a b z, bandVec K a' b' w⟫ = 0 := by
  have h1 : min b b' ≤ max a a' := by
    rcases h with h | h
    · exact (min_le_right _ _).trans (h.trans (le_max_left _ _))
    · exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
  rw [inner_bandVec hK ha ha', Ioo_eq_empty (not_lt.2 h1), Measure.restrict_empty, integral_zero_measure]

/-- `q(v) = 0` for `|v| > 2`. -/
theorem overlap_eq_zero (hK : IsBandKernel K) {v : Space d} (hv : 2 < ‖v‖) : overlap K v = 0 := by
  unfold overlap
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : 1 < ‖y‖
  · simp only [hK.support y hy, zero_mul, Pi.zero_apply]
  · have h1 : ‖v‖ ≤ ‖y + v‖ + ‖y‖ := by simpa using norm_sub_le (y + v) y
    have h2 : 1 < ‖y + v‖ := by linarith [not_lt.1 hy]
    simp only [hK.support _ h2, mul_zero, Pi.zero_apply]

/-- Points at a distance `> 2 b₀`, scales `≤ b₀`: orthogonal. -/
theorem inner_eq_zero_of_far (hK : IsBandKernel K) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') {b b' b₀ : ℝ} (hb : b ≤ b₀) {z w : Space d} (h : 2 * b₀ < ‖z - w‖) :
    ⟪bandVec K a b z, bandVec K a' b' w⟫ = 0 := by
  rw [inner_bandVec hK ha ha']
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have h0 : 0 < t := (lt_max_of_lt_left ha).trans ht.1
  have h1 : t < b₀ := (ht.2.trans_le (min_le_left _ _)).trans_le hb
  rw [overlap_eq_zero hK, zero_div]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_eq_div, lt_div_iff₀ h0]
  linarith

/-- `q` is radial. -/
theorem overlap_isometry (hK : IsBandKernel K) (U : Space d ≃ₗᵢ[ℝ] Space d) (v : Space d) : overlap K (U v) = overlap K v := by
  unfold overlap
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show K (U y) * K (U y + U v) = K y * K (y + v)
  rw [← map_add, hK.radial (U y) y (U.norm_map y), hK.radial (U (y + v)) (y + v) (U.norm_map _)]

/-- **Similarity**: `(z ↦ x₀ + r U z)` and scales `(a,b)` against `(a/r,b/r)`. -/
theorem inner_sim (hK : IsBandKernel K) (U : Space d ≃ₗᵢ[ℝ] Space d) (x₀ : Space d) {r : ℝ} (hr : 0 < r) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (b b' : ℝ) (z w : Space d) :
    ⟪bandVec K a b (x₀ + r • U z), bandVec K a' b' (x₀ + r • U w)⟫ = ⟪bandVec K (a / r) (b / r) z, bandVec K (a' / r) (b' / r) w⟫ := by
  rw [inner_bandVec hK ha ha', inner_bandVec hK (div_pos ha hr) (div_pos ha' hr), max_div_div_right hr.le, min_div_div_right hr.le,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  set A := max a a'
  set B := min b b'
  have hA : 0 < A := lt_max_of_lt_left ha
  have h1 := Measure.integral_comp_mul_left (fun t => (Ioo A B).indicator (fun t => overlap K (t⁻¹ • (x₀ + r • U z - (x₀ + r • U w))) / t) t) r
  rw [abs_of_pos (inv_pos.2 hr), smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr.ne', ← integral_const_mul] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hm : r * t ∈ Ioo A B ↔ t ∈ Ioo (A / r) (B / r) := by
    simp only [mem_Ioo, div_lt_iff₀ hr, lt_div_iff₀ hr, mul_comm r t]
  by_cases ht : t ∈ Ioo (A / r) (B / r)
  · have h0 : 0 < t := (div_pos hA hr).trans ht.1
    simp only [indicator_of_mem ht, indicator_of_mem (hm.2 ht)]
    have e : (r * t)⁻¹ • (x₀ + r • U z - (x₀ + r • U w)) = U (t⁻¹ • (z - w)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, smul_smul, map_smul]
      congr 1; field_simp
    rw [e, overlap_isometry hK]
    field_simp
  · simp only [indicator_of_notMem ht, indicator_of_notMem (mt hm.1 ht), mul_zero]

/-- **The sum of two adjacent bands.** -/
theorem bandVec_add (hK : IsBandKernel K) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (z : Space d) :
    bandVec K a c z = bandVec K a b z + bandVec K b c z := by
  refine Lp.ext ?_
  have h0 : ∀ᵐ p : ℝ × Space d, p.1 ≠ b := by
    rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume b)
  filter_upwards [h0, ST.coeFn_bandVec hK ha c z, ST.coeFn_bandVec hK ha b z, ST.coeFn_bandVec hK (ha.trans_le hab) c z, Lp.coeFn_add (bandVec K a b z) (bandVec K b c z)] with p hp h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  simp only [bandKernel]
  rcases lt_or_gt_of_ne hp with h | h
  · have e : p.1 ∉ Ioo b c := fun h' => lt_asymm h h'.1
    rw [indicator_of_notMem e, add_zero]
    by_cases h5 : a < p.1
    · rw [indicator_of_mem (mem_Ioo.2 ⟨h5, h.trans_le hbc⟩), indicator_of_mem (mem_Ioo.2 ⟨h5, h⟩)]
    · rw [indicator_of_notMem fun h' : p.1 ∈ Ioo a c => h5 h'.1, indicator_of_notMem fun h' : p.1 ∈ Ioo a b => h5 h'.1]
  · have e : p.1 ∉ Ioo a b := fun h' => lt_asymm h h'.2
    rw [indicator_of_notMem e, zero_add]
    by_cases h5 : p.1 < c
    · rw [indicator_of_mem (mem_Ioo.2 ⟨hab.trans_lt h, h5⟩), indicator_of_mem (mem_Ioo.2 ⟨h, h5⟩)]
    · rw [indicator_of_notMem fun h' : p.1 ∈ Ioo a c => h5 h'.2, indicator_of_notMem fun h' : p.1 ∈ Ioo b c => h5 h'.2]

end ThickPoints.Nd
