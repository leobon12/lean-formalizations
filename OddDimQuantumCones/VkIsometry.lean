import OddDimQuantumCones.VkFubini

/-!
# Two isometries: the moving average and the one-sided convolution

* `integral_sq_kernelComb`: for `Σ c_i = 0`,
  `E (Σ c_i ∫_0^∞ k(u) B_{t_i-u} du)² = ∫ (Σ c_i kPrim k (t_i - x))² dx`;
* `integral_sq_oneSided`: for `t_i ≥ 0`,
  `E (Σ c_i ∫_0^{t_i} κ(t_i-v) W_v dv)² = ∫_0^∞ (Σ c_i kPrim κ (t_i - s))² ds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OddDimQuantumCones.Vk

open GMCTilings

/-- `∫_0^x k` for `x > 0`, and `0` for `x ≤ 0`. -/
noncomputable def kPrim (k : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioc 0 x, k u

lemma kPrim_of_nonpos (k : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : kPrim k x = 0 := by
  simp [kPrim, Ioc_eq_empty_of_le hx]

lemma kPrim_of_nonneg (k : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : kPrim k x = ∫ u in (0 : ℝ)..x, k u := by
  rw [kPrim, intervalIntegral.integral_of_le hx]

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω} {ι : Type*}

/-! ### The moving average -/

section Kernel

variable {k : ℝ → ℝ}

/-- The density of `∫_0^∞ k(u) B_{t-u} du` with respect to `B_v dv`. -/
noncomputable def shk (k : ℝ → ℝ) (t v : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator k (t - v)

lemma integrable_shk (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (t : ℝ) :
    Integrable fun v => shk k t v * (1 + |v|) := by
  have h0 : Integrable fun u => (Ioi (0 : ℝ)).indicator k u * (1 + |u|) := by
    refine ((integrable_indicator_iff measurableSet_Ioi).2 hk).congr (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [indicator, hu]
  have h1 : Integrable fun v => shk k t v * (1 + |t - v|) := h0.comp_sub_left t
  have hc : Continuous fun v : ℝ => (1 + |v|) * (1 + |t - v|)⁻¹ :=
    (by fun_prop : Continuous fun v : ℝ => 1 + |v|).mul
      ((by fun_prop : Continuous fun v : ℝ => 1 + |t - v|).inv₀ fun v => by positivity)
  have e : ∀ v, shk k t v * (1 + |t - v|) * ((1 + |v|) * (1 + |t - v|)⁻¹) = shk k t v * (1 + |v|) := fun v => by
    have : (1 + |t - v|) ≠ 0 := by positivity
    field_simp
  have hm : AEStronglyMeasurable (fun v => shk k t v * (1 + |v|)) volume :=
    (h1.1.mul hc.aestronglyMeasurable).congr (ae_of_all _ e)
  refine Integrable.mono' (h1.norm.const_mul (1 + |t|)) hm (ae_of_all _ fun v => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs (1 + |v|), Real.norm_eq_abs (1 + |t - v|),
    abs_of_pos (by positivity : 0 < 1 + |v|), abs_of_pos (by positivity : 0 < 1 + |t - v|)]
  have h2 : 1 + |v| ≤ (1 + |t|) * (1 + |t - v|) := by
    have : |v| ≤ |t| + |t - v| := by
      have := abs_sub t (t - v)
      rwa [sub_sub_cancel] at this
    nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (t - v))]
  calc ‖shk k t v‖ * (1 + |v|) ≤ ‖shk k t v‖ * ((1 + |t|) * (1 + |t - v|)) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

lemma integral_shk_mul (k φ : ℝ → ℝ) (t : ℝ) :
    ∫ v, shk k t v * φ v = ∫ u in Ioi (0 : ℝ), k u * φ (t - u) := by
  have h := integral_sub_left_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun u => k u * φ (t - u)) u) volume t
  rw [integral_indicator measurableSet_Ioi] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : t - v ∈ Ioi (0 : ℝ)
  · simp only [shk, indicator_of_mem hv, sub_sub_cancel]
  · simp only [shk, indicator_of_notMem hv, zero_mul]

lemma integral_shk_stp (hk : IntegrableOn k (Ioi 0)) (t x : ℝ) :
    ∫ v, shk k t v * stp x v = kPrim k (t - x) - (∫ u in Ioi (0 : ℝ), k u) * (if x < 0 then 1 else 0) := by
  rw [integral_shk_mul]
  have e : ∀ u, k u * stp x (t - u) = (Iio (t - x)).indicator k u - k u * (if x < 0 then 1 else 0) := fun u => by
    have : (x < t - u) ↔ u < t - x := by constructor <;> intro h <;> linarith
    by_cases hu : u < t - x <;> simp [stp, indicator, this, hu, mul_sub]
  simp_rw [e]
  have h1 : IntegrableOn ((Iio (t - x)).indicator k) (Ioi 0) := Integrable.indicator hk measurableSet_Iio
  rw [integral_sub h1 (Integrable.mul_const hk _), integral_mul_const, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo]
  rfl

lemma integrableOn_of_weight (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) :
    IntegrableOn k (Ioi 0) := by
  have h := integrable_shk hk 0
  have h1 : Integrable fun v => shk k 0 v := by
    refine Integrable.mono' h.norm (aestronglyMeasurable_of_weight h) (ae_of_all _ fun v => ?_)
    rw [norm_mul]
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + |v|)]
    linarith [abs_nonneg v]
  have h2 := h1.comp_sub_left 0
  refine (integrable_indicator_iff measurableSet_Ioi).1 (h2.congr (ae_of_all _ fun v => ?_))
  simp [shk]

/-- `u ↦ k(u) B_{t-u}` is integrable on `(0, ∞)`, almost surely. -/
lemma ae_integrableOn_kernel (hB : IsBMPath B P)
    (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (t : ℝ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun u => k u * B ω (t - u)) (Ioi 0) := by
  filter_upwards [ae_integrable_mul hB (integrable_shk hk t)] with ω hω
  refine (integrable_indicator_iff measurableSet_Ioi).1 ((hω.comp_sub_left t).congr (ae_of_all _ fun u => ?_))
  by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [shk, indicator, hu]

/-- The square integrability which belongs to `integral_sq_kernelComb` (no condition on `Σ c_i`). -/
theorem memLp_kernelComb (hB : IsBMPath B P)
    (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (s : Finset ι) (c t : ι → ℝ) :
    MemLp (fun ω => ∑ i ∈ s, c i * ∫ u in Ioi (0 : ℝ), k u * B ω (t i - u)) 2 P := by
  have := memLp_comb (s := s) (c := c) (f := fun i => shk k (t i)) hB fun i _ => integrable_shk hk (t i)
  simpa only [integral_shk_mul] using this

/-- The isometry for the moving average, for a finite set of indices. -/
theorem integral_sq_kernelComb_finset (hB : IsBMPath B P)
    (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (s : Finset ι) (c t : ι → ℝ)
    (hc : ∑ i ∈ s, c i = 0) :
    ∫ ω, (∑ i ∈ s, c i * ∫ u in Ioi (0 : ℝ), k u * B ω (t i - u)) ^ 2 ∂P =
      ∫ x, (∑ i ∈ s, c i * kPrim k (t i - x)) ^ 2 := by
  have h := integral_sq_comb (s := s) (c := c) (f := fun i => shk k (t i)) hB fun i _ => integrable_shk hk (t i)
  simp_rw [integral_shk_stp (integrableOn_of_weight hk)] at h
  simp only [integral_shk_mul] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hc, zero_mul, sub_zero]

/-- **The isometry for the moving average**, with a general kernel. -/
theorem integral_sq_kernelComb [Fintype ι] (hB : IsBMPath B P)
    (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (c t : ι → ℝ) (hc : ∑ i, c i = 0) :
    ∫ ω, (∑ i, c i * ∫ u in Ioi (0 : ℝ), k u * B ω (t i - u)) ^ 2 ∂P =
      ∫ x, (∑ i, c i * kPrim k (t i - x)) ^ 2 :=
  integral_sq_kernelComb_finset hB hk Finset.univ c t hc

/-- The case of one increment: the second moment does not depend on `t`. -/
theorem integral_sq_kernel_incr (hB : IsBMPath B P)
    (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (t r : ℝ) :
    ∫ ω, ((∫ u in Ioi (0 : ℝ), k u * B ω (t + r - u)) - ∫ u in Ioi (0 : ℝ), k u * B ω (t - u)) ^ 2 ∂P =
      ∫ x, (kPrim k (x + r) - kPrim k x) ^ 2 := by
  have h := integral_sq_kernelComb hB hk ![1, -1] ![t + r, t] (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, ← sub_eq_add_neg] at h
  rw [h, ← integral_sub_left_eq_self (fun x => (kPrim k (x + r) - kPrim k x) ^ 2) volume t]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [show t + r - x = t - x + r by ring]

/-- The same increment, with the integral of the increments of the path (the form of `GMCTilings.Sd`). -/
theorem integral_sq_kernel_incr' (hB : IsBMPath B P)
    (hk : Integrable (fun u => k u * (1 + |u|)) (volume.restrict (Ioi 0))) (t r : ℝ) :
    ∫ ω, (∫ u in Ioi (0 : ℝ), k u * (B ω (t + r - u) - B ω (t - u))) ^ 2 ∂P =
      ∫ x, (kPrim k (x + r) - kPrim k x) ^ 2 := by
  rw [← integral_sq_kernel_incr hB hk t r]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrableOn_kernel hB hk (t + r), ae_integrableOn_kernel hB hk t] with ω h1 h2
  rw [← integral_sub h1 h2]
  simp only [mul_sub]

end Kernel

/-! ### The one-sided convolution -/

section OneSided

variable {κ : ℝ → ℝ}

/-- The density of `∫_0^t κ(t-v) W_v dv` with respect to `W_v dv`. -/
noncomputable def osk (κ : ℝ → ℝ) (t v : ℝ) : ℝ := (Ioc 0 t).indicator (fun v => κ (t - v)) v

lemma integrable_osk {t : ℝ} (ht : 0 ≤ t) (hκ : IntervalIntegrable κ volume 0 t) :
    Integrable fun v => osk κ t v * (1 + |v|) := by
  have h1 : IntervalIntegrable (fun v => κ (t - v)) volume 0 t := by
    have := (hκ.comp_sub_left t).symm
    simpa using this
  have h2 : IntervalIntegrable (fun v => κ (t - v) * (1 + |v|)) volume 0 t :=
    h1.mul_continuousOn (by fun_prop)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h2
  refine ((integrable_indicator_iff measurableSet_Ioc).2 h2).congr (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ Ioc 0 t <;> simp [osk, indicator, hv]

lemma integral_osk_mul (κ φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v, osk κ t v * φ v = ∫ v in (0 : ℝ)..t, κ (t - v) * φ v := by
  rw [intervalIntegral.integral_of_le ht, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ Ioc 0 t <;> simp [osk, indicator, hv]

lemma integral_osk_stp (κ : ℝ → ℝ) (t x : ℝ) :
    ∫ v, osk κ t v * stp x v = (Ici (0 : ℝ)).indicator (fun x => kPrim κ (t - x)) x := by
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.2 hx)]
    have e : ∀ v, osk κ t v * stp x v = (Ioc x t).indicator (fun v => κ (t - v)) v := fun v => by
      by_cases h1 : x < v <;> by_cases h2 : v ≤ t
      · simp [osk, stp, indicator, h1, h2, hx.trans_lt h1, not_lt.2 hx]
      · simp [osk, indicator, h2]
      · simp [stp, indicator, h1, not_lt.2 hx]
      · simp [osk, indicator, h2]
    simp_rw [e]
    rw [integral_indicator measurableSet_Ioc]
    rcases le_total x t with h | h
    · rw [← intervalIntegral.integral_of_le h, kPrim_of_nonneg _ (sub_nonneg.2 h),
        intervalIntegral.integral_comp_sub_left (fun v => κ v) t, sub_self]
    · rw [kPrim_of_nonpos _ (sub_nonpos.2 h), Ioc_eq_empty_of_le h]
      simp
  · rw [indicator_of_notMem (by simpa using hx)]
    have hx' : x < 0 := not_le.1 hx
    have e : ∀ v, osk κ t v * stp x v = 0 := fun v => by
      by_cases hv : v ∈ Ioc 0 t
      · simp [stp, hx', hx'.trans hv.1]
      · simp [osk, indicator_of_notMem hv]
    simp [e]

/-- The square integrability which belongs to `integral_sq_oneSided`. -/
theorem memLp_oneSided (hW : IsBMPath B P) (s : Finset ι) (c t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hκ : ∀ i ∈ s, IntervalIntegrable κ volume 0 (t i)) :
    MemLp (fun ω => ∑ i ∈ s, c i * ∫ v in (0 : ℝ)..t i, κ (t i - v) * B ω v) 2 P := by
  have := memLp_comb (s := s) (c := c) (f := fun i => osk κ (t i)) hW fun i hi => integrable_osk (ht i hi) (hκ i hi)
  convert this using 2 with ω
  exact Finset.sum_congr rfl fun i hi => by rw [integral_osk_mul κ _ (ht i hi)]

/-- The one-sided isometry, for a finite set of indices. -/
theorem integral_sq_oneSided_finset (hW : IsBMPath B P) (s : Finset ι) (c t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hκ : ∀ i ∈ s, IntervalIntegrable κ volume 0 (t i)) :
    ∫ ω, (∑ i ∈ s, c i * ∫ v in (0 : ℝ)..t i, κ (t i - v) * B ω v) ^ 2 ∂P =
      ∫ x in Ioi (0 : ℝ), (∑ i ∈ s, c i * kPrim κ (t i - x)) ^ 2 := by
  have h := integral_sq_comb (s := s) (c := c) (f := fun i => osk κ (t i)) hW
    fun i hi => integrable_osk (ht i hi) (hκ i hi)
  have e1 : ∀ ω, ∑ i ∈ s, c i * ∫ v in (0 : ℝ)..t i, κ (t i - v) * B ω v =
      ∑ i ∈ s, c i * ∫ v, osk κ (t i) v * B ω v := fun ω =>
    Finset.sum_congr rfl fun i hi => by rw [integral_osk_mul κ _ (ht i hi)]
  have e2 : ∀ x, (∑ i ∈ s, c i * ∫ v, osk κ (t i) v * stp x v) ^ 2 =
      (Ici (0 : ℝ)).indicator (fun x => (∑ i ∈ s, c i * kPrim κ (t i - x)) ^ 2) x := fun x => by
    rw [Finset.sum_congr rfl fun i hi => by rw [integral_osk_stp κ (t i) x]]
    by_cases hx : x ∈ Ici (0 : ℝ)
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero, Finset.sum_const_zero]
      norm_num
  simp_rw [e1]
  rw [h]
  simp_rw [e2]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- **The one-sided isometry.** -/
theorem integral_sq_oneSided [Fintype ι] (hW : IsBMPath B P) (c t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hκ : ∀ i, IntervalIntegrable κ volume 0 (t i)) :
    ∫ ω, (∑ i, c i * ∫ v in (0 : ℝ)..t i, κ (t i - v) * B ω v) ^ 2 ∂P =
      ∫ x in Ioi (0 : ℝ), (∑ i, c i * kPrim κ (t i - x)) ^ 2 :=
  integral_sq_oneSided_finset hW Finset.univ c t (fun i _ => ht i) fun i _ => hκ i

end OneSided

end OddDimQuantumCones.Vk
