import ThickPoints.NeSlice
import HigherDimLQGMetric.LGF.Exists

/-! # Step F9a, part 4: `V_f ∈ L²` and the inner products

For bounded measurable `f`, `g` of bounded support on `ℝ^j`: `⟨V_f, V_g⟩ = ∬ f(x) g(x') (c - log|x-x'| - A(ιx-ι0) - A(ιx'-ι0))`, and `= ∬ f(x) g(x') log(1/|x-x'|)` if `∫ f = ∫ g = 0`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (IsBddSupp logCovF)

namespace ThickPoints.Ne

variable {d j : ℕ} {K : Space d → ℝ} {ι : Space j →ᵃⁱ[ℝ] Space d} {f g : Space j → ℝ} {M M' D D' : ℝ}

theorem norm_map_sub (ι : Space j →ᵃⁱ[ℝ] Space d) (x x' : Space j) : ‖ι x - ι x'‖ = ‖x - x'‖ := by rw [← dist_eq_norm, ι.dist_map, dist_eq_norm]

theorem ae_ne [NeZero j] : ∀ᵐ q : Space j × Space j, q.1 ≠ q.2 := by
  have : Nontrivial (Space j) := by
    have : Nonempty (Fin j) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne j)⟩⟩
    infer_instance
  have hs : MeasurableSet {q : Space j × Space j | q.1 ≠ q.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [show (volume : Measure (Space j × Space j)) = volume.prod volume from rfl]
  refine (Measure.ae_prod_iff_ae_ae hs).2 (Eventually.of_forall fun x => ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure (Space j))) x)] with y hy h
  exact hy (h.symm)

/-- `A` is bounded on bounded sets. -/
theorem exists_farInt_le (hK : IsBandKernel K) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Space d, ‖w‖ ≤ R → |farInt K w| ≤ C := by
  obtain ⟨ν, C, hν, hC, -, h⟩ := exists_far_bound hK
  refine ⟨C * |R| ^ (2 * ν), by positivity, fun w hw => (h w).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hw.trans (le_abs_self R)) (by positivity)) hC

/-- The triple integrand is integrable. -/
theorem integrable_triple [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hf : IsBddSupp f M D) (hg : IsBddSupp g M' D') :
    Integrable (fun q : (ℝ × Space d) × (Space j × Space j) => (f q.2.1 * ker K ι q.2.1 q.1) * (g q.2.2 * ker K ι q.2.2 q.1)) (volume.prod volume) := by
  obtain ⟨c, hc⟩ := exists_gram hK
  obtain ⟨C, hC0, hC⟩ := exists_farInt_le hK (|D| + |D'|)
  have hk : ∀ a : (ℝ × Space d) × (Space j × Space j) → Space j, Measurable a → Measurable fun q => ker K ι (a q) q.1 := fun a ha => (measurable_ker hK).comp (ha.prodMk measurable_fst)
  have h1 : Measurable fun q : (ℝ × Space d) × (Space j × Space j) => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : (ℝ × Space d) × (Space j × Space j) => q.2.2 := measurable_snd.comp measurable_snd
  have hm : Measurable fun q : (ℝ × Space d) × (Space j × Space j) => (f q.2.1 * ker K ι q.2.1 q.1) * (g q.2.2 * ker K ι q.2.2 q.1) :=
    ((hf.measurable.comp h1).mul (hk _ h1)).mul ((hg.measurable.comp h2).mul (hk _ h2))
  have e : ∀ (q : Space j × Space j) (p : ℝ × Space d), (f q.1 * ker K ι q.1 p) * (g q.2 * ker K ι q.2 p) = f q.1 * g q.2 * (ker K ι q.1 p * ker K ι q.2 p) := fun q p => by ring
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_ne] with q hq
    simp only [e]
    exact (hc ι q.1 q.2 hq).1.const_mul _
  · have i1 := (HigherDimLQGMetric.integrable_logKer hf hg).norm
    have i2 : Integrable (fun q : Space j × Space j => ‖f q.1 * g q.2‖ * (|c| + 4 * C)) := ((hf.integrable.mul_prod hg.integrable).norm).mul_const _
    refine (i1.add i2).mono' ?_ ?_
    · exact (hm.norm.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure (ℝ × Space d)))).aestronglyMeasurable
    · filter_upwards [ae_ne] with q hq
      simp only [e, norm_mul (f q.1 * g q.2), Pi.add_apply]
      rw [integral_const_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun p => norm_nonneg _)), ← mul_add]
      by_cases h0 : f q.1 * g q.2 = 0
      · rw [h0, norm_zero, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ((hc ι q.1 q.2 hq).2.2.trans ?_) (norm_nonneg _)
      have n1 : ‖q.1‖ ≤ |D| := (not_lt.1 fun h => h0 (by rw [hf.eq_zero _ h, zero_mul])).trans (le_abs_self _)
      have n2 : ‖q.2‖ ≤ |D'| := (not_lt.1 fun h => h0 (by rw [hg.eq_zero _ h, mul_zero])).trans (le_abs_self _)
      have b1 := abs_le.1 (hC (ι q.1 - ι q.2) (by rw [norm_map_sub]; exact (norm_sub_le _ _).trans (add_le_add n1 n2)))
      have b2 := abs_le.1 (hC (ι q.1 - ι 0) (by rw [norm_map_sub, sub_zero]; linarith [abs_nonneg D']))
      have b3 := abs_le.1 (hC (ι q.2 - ι 0) (by rw [norm_map_sub, sub_zero]; linarith [abs_nonneg D]))
      rw [norm_neg, Real.norm_eq_abs]
      linarith [le_abs_self c, neg_abs_le (Real.log ‖q.1 - q.2‖)]

/-- For almost every `p` the integral which defines `V_f(p)` converges absolutely. -/
theorem ae_integrable_ker [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hf : IsBddSupp f M D) : ∀ᵐ p : ℝ × Space d, Integrable fun x => f x * ker K ι x p := by
  filter_upwards [(integrable_triple hK ι hf hf).prod_right_ae] with p hp
  rw [show (volume : Measure (Space j × Space j)) = volume.prod volume from rfl] at hp
  by_contra hn
  have h1 : ∀ᵐ x' : Space j, f x' * ker K ι x' p = 0 := by
    filter_upwards [hp.prod_left_ae] with x' hx'
    by_contra h0
    refine hn ((hx'.mul_const (f x' * ker K ι x' p)⁻¹).congr (Eventually.of_forall fun x => ?_))
    simp only
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
  exact hn ((integrable_zero _ _ _).congr (h1.mono fun x hx => hx.symm))

theorem measurable_traceFun (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hf : IsBddSupp f M D) : Measurable (RT1.traceFun K ι f) := by
  have h : Measurable fun q : Space j × (ℝ × Space d) => f q.1 * ker K ι q.1 q.2 := (hf.measurable.comp measurable_fst).mul (measurable_ker hK)
  rw [show RT1.traceFun K ι f = fun p => ∫ x, f x * ker K ι x p from funext (traceFun_eq f)]
  exact (h.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure (Space j)))).measurable

/-- `V_f V_g` is integrable, with its integral as an integral over the pairs of points. -/
theorem traceFun_mul [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hf : IsBddSupp f M D) (hg : IsBddSupp g M' D') :
    Integrable (fun p => RT1.traceFun K ι f p * RT1.traceFun K ι g p) ∧
      ∫ p, RT1.traceFun K ι f p * RT1.traceFun K ι g p = ∫ q : Space j × Space j, f q.1 * g q.2 * ∫ p, ker K ι q.1 p * ker K ι q.2 p := by
  have I := integrable_triple hK ι hf hg
  have e : ∀ p, ∫ q : Space j × Space j, (f q.1 * ker K ι q.1 p) * (g q.2 * ker K ι q.2 p) = RT1.traceFun K ι f p * RT1.traceFun K ι g p := fun p => by
    rw [traceFun_eq, traceFun_eq]
    exact integral_prod_mul (μ := (volume : Measure (Space j))) (ν := (volume : Measure (Space j))) (fun x => f x * ker K ι x p) fun x => g x * ker K ι x p
  refine ⟨I.integral_prod_left.congr (Eventually.of_forall e), ?_⟩
  simp only [← e]
  rw [integral_integral_swap I]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  rw [← integral_const_mul]
  congr 1; funext p; ring

/-- **`V_f ∈ L²`**. -/
theorem memLp_traceFun [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hf : IsBddSupp f M D) : MemLp (RT1.traceFun K ι f) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_traceFun hK ι hf).aestronglyMeasurable).2 ?_
  simp only [sq]
  exact (traceFun_mul hK ι hf hf).1

/-- **The covariance of the pinned field, without `∫ f = 0`**; the constant depends only on the kernel. -/
theorem exists_integral_traceFun_mul (hK : IsBandKernel K) : ∃ c : ℝ, ∀ {j : ℕ} [NeZero j] (ι : Space j →ᵃⁱ[ℝ] Space d) {f g : Space j → ℝ} {M M' D D' : ℝ}, IsBddSupp f M D → IsBddSupp g M' D' →
    ∫ p, RT1.traceFun K ι f p * RT1.traceFun K ι g p = ∫ q : Space j × Space j, f q.1 * g q.2 * (c - Real.log ‖q.1 - q.2‖ - farInt K (ι q.1 - ι 0) - farInt K (ι q.2 - ι 0)) := by
  obtain ⟨c, hc⟩ := exists_gram hK
  refine ⟨c, fun {j} _ ι {f g M M' D D'} hf hg => ?_⟩
  rw [(traceFun_mul hK ι hf hg).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne] with q hq
  rw [(hc ι q.1 q.2 hq).2.1]

/-- **`⟨V_f, V_g⟩ = ∬ f(x) g(y) log(1/|x-y|) dx dy` for `∫ f = ∫ g = 0`**. -/
theorem integral_traceFun_mul [NeZero j] (hK : IsBandKernel K) (ι : Space j →ᵃⁱ[ℝ] Space d) (hf : IsBddSupp f M D) (hg : IsBddSupp g M' D') (hf0 : ∫ x, f x = 0) (hg0 : ∫ x, g x = 0) :
    ∫ p, RT1.traceFun K ι f p * RT1.traceFun K ι g p = logCovF f g := by
  obtain ⟨c, hc⟩ := exists_integral_traceFun_mul hK
  have hA : ∀ {f : Space j → ℝ} {M D : ℝ}, IsBddSupp f M D → Integrable fun x => f x * farInt K (ι x - ι 0) := fun {f M D} hf => by
    obtain ⟨C, hC0, hC⟩ := exists_farInt_le hK D
    have hm : Measurable fun x => farInt K (ι x - ι 0) := (measurable_farInt hK).comp (ι.continuous.measurable.sub_const _)
    refine (hf.integrable.norm.mul_const C).mono' (hf.measurable.mul hm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    by_cases h : D < ‖x‖
    · rw [hf.eq_zero x h, norm_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hC _ (by rw [norm_map_sub, sub_zero]; exact not_lt.1 h)) (norm_nonneg _)
  have i1 := HigherDimLQGMetric.integrable_logKer hf hg
  have i2 : Integrable fun q : Space j × Space j => (c * f q.1) * g q.2 := (hf.integrable.const_mul c).mul_prod hg.integrable
  have i3 : Integrable fun q : Space j × Space j => (f q.1 * farInt K (ι q.1 - ι 0)) * g q.2 := (hA hf).mul_prod hg.integrable
  have i4 : Integrable fun q : Space j × Space j => f q.1 * (g q.2 * farInt K (ι q.2 - ι 0)) := hf.integrable.mul_prod (hA hg)
  have z : ∀ a b : Space j → ℝ, ∫ q : Space j × Space j, a q.1 * b q.2 = (∫ x, a x) * ∫ x, b x := fun a b => integral_prod_mul (μ := (volume : Measure (Space j))) (ν := (volume : Measure (Space j))) a b
  have e : ∀ q : Space j × Space j, f q.1 * g q.2 * (c - Real.log ‖q.1 - q.2‖ - farInt K (ι q.1 - ι 0) - farInt K (ι q.2 - ι 0)) =
      f q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖) + (c * f q.1) * g q.2 - (f q.1 * farInt K (ι q.1 - ι 0)) * g q.2 - f q.1 * (g q.2 * farInt K (ι q.2 - ι 0)) := fun q => by ring
  have i12 : Integrable fun q : Space j × Space j => f q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖) + (c * f q.1) * g q.2 := i1.add i2
  have i123 : Integrable fun q : Space j × Space j => f q.1 * g q.2 * (-Real.log ‖q.1 - q.2‖) + (c * f q.1) * g q.2 - (f q.1 * farInt K (ι q.1 - ι 0)) * g q.2 := i12.sub i3
  rw [hc ι hf hg]
  simp only [e]
  rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2, z (fun x => c * f x) g, z (fun x => f x * farInt K (ι x - ι 0)) g, z f fun x => g x * farInt K (ι x - ι 0), hf0, hg0]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  rfl

end ThickPoints.Ne
