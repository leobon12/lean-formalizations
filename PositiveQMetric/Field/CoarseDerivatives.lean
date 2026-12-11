import PositiveQMetric.Field.Coarse
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Derivative integrands of the large-scale field -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped RealInnerProductSpace

namespace PositiveQMetric

/-- Any fixed directional coefficient of the `n`th derivative of `K`. -/
def kernelDerivative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (x : Space d) : ℝ := iteratedFDeriv ℝ n K.1 x v

theorem contDiff_kernelDerivative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kernelDerivative K n v) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Space d) ℝ v).contDiff.comp
    (K.2.contDiff.iteratedFDeriv_right (by simp))

theorem hasCompactSupport_kernelDerivative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) : HasCompactSupport (kernelDerivative K n v) := by
  exact (K.2.hasCompactSupport.iteratedFDeriv n).comp_left
    (g := fun f : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ => f v) (by simp)

/-- A positive-order differentiated integrand: differentiation contributes one factor `u⁻¹`
per derivative, making the infinite scale integral square-integrable. -/
def weightedScaleRepresentative {d : ℕ} (f : Space d → ℝ) (n : ℕ) (x : Space d)
    (p : ℝ × Space d) : ℝ :=
  (Ici (1 : ℝ)).indicator (fun u => u ^ (-((n + 1 : ℕ) : ℝ)) *
    HigherDimLFPP.scaleKernel f u (x - p.2)) p.1

theorem measurable_weightedScaleRepresentative_of_measurable {d : ℕ} {f : Space d → ℝ}
    (hf : Measurable f) (n : ℕ) (x : Space d) :
    Measurable (weightedScaleRepresentative f n x) := by
  unfold weightedScaleRepresentative
  simp only [indicator_apply]
  refine Measurable.ite (measurableSet_Ici.preimage measurable_fst) ?_ measurable_const
  unfold HigherDimLFPP.scaleKernel
  exact measurable_fst.pow_const _ |>.mul
    ((measurable_fst.pow_const _).mul
      (hf.comp (measurable_fst.inv.smul (measurable_const.sub measurable_snd))))

theorem measurable_weightedScaleRepresentative {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) (n : ℕ) (x : Space d) :
    Measurable (weightedScaleRepresentative f n x) :=
  measurable_weightedScaleRepresentative_of_measurable hf.measurable n x

theorem integrable_scaleKernel_sq_of_memLp {d : ℕ} {f : Space d → ℝ}
    (hf : MemLp f 2 volume) {u : ℝ} (hu : 0 < u)
    (x : Space d) : Integrable fun y => HigherDimLFPP.scaleKernel f u (x - y) ^ 2 := by
  have hi : Integrable fun y : Space d => (f (u⁻¹ • (x - y))) ^ 2 :=
    (hf.integrable_sq.comp_smul (inv_ne_zero hu.ne')).comp_sub_left x
  have hi' := hi.const_mul ((u ^ (-((d : ℝ) + 1) / 2)) ^ 2)
  convert hi' using 1
  funext y
  simp only [HigherDimLFPP.scaleKernel, mul_pow]

theorem integrable_scaleKernel_sq_of {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {u : ℝ} (hu : 0 < u)
    (x : Space d) : Integrable fun y => HigherDimLFPP.scaleKernel f u (x - y) ^ 2 := by
  exact integrable_scaleKernel_sq_of_memLp (hf.memLp_of_hasCompactSupport hfc) hu x

theorem integral_scaleKernel_sq {d : ℕ} (f : Space d → ℝ) {u : ℝ} (hu : 0 < u)
    (x : Space d) :
    ∫ y, HigherDimLFPP.scaleKernel f u (x - y) ^ 2 = (∫ y, f y ^ 2) / u := by
  simp_rw [sq]
  rw [HigherDimLFPP.integral_scaleKernel_mul hu, sub_self, smul_zero]
  simp only [HigherDimLFPP.autoCorr, add_zero]

theorem memLp_weightedScaleRepresentative_of_memLp {d : ℕ} {f : Space d → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 volume) (n : ℕ) (x : Space d) :
    MemLp (weightedScaleRepresentative f n x) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (measurable_weightedScaleRepresentative_of_measurable hfm n x).aestronglyMeasurable).2 ?_
  rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl,
    integrable_prod_iff
      ((measurable_weightedScaleRepresentative_of_measurable hfm n x).pow_const 2).aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ Ici (1 : ℝ)
    · simp only [weightedScaleRepresentative, indicator_of_mem hu, mul_pow]
      exact (integrable_scaleKernel_sq_of_memLp hf (zero_lt_one.trans_le hu) x).const_mul _
    · simp only [weightedScaleRepresentative, indicator_of_notMem hu, zero_pow
        (by norm_num : (2 : ℕ) ≠ 0)]
      change Integrable (0 : Space d → ℝ)
      exact integrable_zero _ _ _
  · have he : (fun u => ∫ y, ‖weightedScaleRepresentative f n x (u, y) ^ 2‖) =
        (Ici (1 : ℝ)).indicator
          (fun u => (∫ y, f y ^ 2) * u ^ (-2 * (n + 1 : ℕ) - 1 : ℝ)) := by
      funext u
      by_cases hu : u ∈ Ici (1 : ℝ)
      · have hu0 : 0 < u := zero_lt_one.trans_le hu
        simp only [weightedScaleRepresentative, indicator_of_mem hu]
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        simp only [mul_pow, integral_const_mul,
          integral_scaleKernel_sq f hu0]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one u, mul_left_comm,
          ← Real.rpow_add hu0]
        congr 2
        push_cast
        ring
      · simp only [weightedScaleRepresentative, indicator_of_notMem hu,
          zero_pow (by norm_num : (2 : ℕ) ≠ 0), norm_zero, integral_zero]
    rw [he, integrable_indicator_iff measurableSet_Ici]
    have hn : (-2 * (n + 1 : ℕ) - 1 : ℝ) < -1 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      linarith
    exact (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2
      ((integrableOn_Ioi_rpow_of_lt hn zero_lt_one).const_mul _)

theorem memLp_weightedScaleRepresentative {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (n : ℕ) (x : Space d) :
    MemLp (weightedScaleRepresentative f n x) 2 volume :=
  memLp_weightedScaleRepresentative_of_memLp hf.measurable
    (hf.memLp_of_hasCompactSupport hfc) n x

/-- A finite-volume spatial envelope for locally bounded families of derivative integrands. -/
def coarseEnvelope {d : ℕ} (ρ : ℝ) : ℝ × Space d → ℝ :=
  weightedScaleRepresentative ((closedBall (0 : Space d) ρ).indicator fun _ => (1 : ℝ)) 0 0

theorem memLp_coarseEnvelope {d : ℕ} (ρ : ℝ) :
    MemLp (coarseEnvelope (d := d) ρ) 2 volume := by
  exact memLp_weightedScaleRepresentative_of_memLp
    (measurable_const.indicator measurableSet_closedBall)
    (memLp_indicator_const 2 measurableSet_closedBall 1 (Or.inr measure_closedBall_lt_top.ne)) 0 0

theorem coarseEnvelope_nonneg {d : ℕ} (ρ : ℝ) (p : ℝ × Space d) :
    0 ≤ coarseEnvelope ρ p := by
  unfold coarseEnvelope weightedScaleRepresentative HigherDimLFPP.scaleKernel
  exact indicator_nonneg (fun u hu => mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hu).le _)
    (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hu).le _)
      (indicator_nonneg (fun _ _ => zero_le_one) _))) _

/-- The Hilbert-space envelope, without an off-domain branch. -/
def coarseEnvelopeVector {d : ℕ} (ρ : ℝ) : WhiteNoiseIndex d :=
  (memLp_coarseEnvelope ρ).toLp _

theorem coeFn_coarseEnvelopeVector {d : ℕ} (ρ : ℝ) :
    (coarseEnvelopeVector (d := d) ρ : ℝ × Space d → ℝ) =ᵐ[volume] coarseEnvelope ρ :=
  MemLp.coeFn_toLp _

theorem weightedScaleRepresentative_sub_le {d : ℕ} {f : Space d → ℝ} {L : NNReal}
    (hL : LipschitzWith L f) {ρ R : ℝ} (hρ : ∀ z, ρ ≤ ‖z‖ → f z = 0)
    (n : ℕ) {x x' : Space d} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R)
    (p : ℝ × Space d) :
    ‖weightedScaleRepresentative f n x p - weightedScaleRepresentative f n x' p‖ ≤
      (L : ℝ) * ‖x - x'‖ * coarseEnvelope (R + ρ) p := by
  by_cases hu : p.1 ∈ Ici (1 : ℝ)
  · have hu1 : 1 ≤ p.1 := hu
    have hu0 : 0 < p.1 := zero_lt_one.trans_le hu1
    have hui : 0 ≤ p.1⁻¹ := inv_nonneg.2 hu0.le
    have hui1 : p.1⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
    have hR : 0 ≤ R := (norm_nonneg x).trans hx
    have hxu : ∀ z : Space d, ‖z‖ ≤ R → ‖p.1⁻¹ • z‖ ≤ R := by
      intro z hz
      rw [norm_smul, Real.norm_of_nonneg hui]
      exact (mul_le_mul_of_nonneg_right hui1 (norm_nonneg z)).trans (by simpa using hz)
    have hzero : ∀ z : Space d, ‖z‖ ≤ R →
        p.1⁻¹ • (-p.2) ∉ closedBall (0 : Space d) (R + ρ) →
        f (p.1⁻¹ • (z - p.2)) = 0 := by
      intro z hz hball
      apply hρ
      have hy : R + ρ < ‖p.1⁻¹ • p.2‖ := by
        simpa only [mem_closedBall, dist_zero_right, smul_neg, norm_neg, not_le] using hball
      have ht : ‖p.1⁻¹ • p.2‖ ≤ ‖p.1⁻¹ • z‖ + ‖p.1⁻¹ • (z - p.2)‖ := by
        calc
          ‖p.1⁻¹ • p.2‖ = ‖p.1⁻¹ • z - p.1⁻¹ • (z - p.2)‖ := by
            congr 1
            rw [← smul_sub, sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      linarith [hxu z hz]
    by_cases hb : p.1⁻¹ • (-p.2) ∈ closedBall (0 : Space d) (R + ρ)
    · have hB : p.1 ^ (-((n + 1 : ℕ) : ℝ)) ≤ p.1⁻¹ := by
        rw [← Real.rpow_neg_one]
        apply Real.rpow_le_rpow_of_exponent_le hu1
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlip : ‖f (p.1⁻¹ • (x - p.2)) - f (p.1⁻¹ • (x' - p.2))‖ ≤
          (L : ℝ) * (p.1⁻¹ * ‖x - x'‖) := by
        have h := hL.dist_le_mul (p.1⁻¹ • (x - p.2)) (p.1⁻¹ • (x' - p.2))
        simpa only [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg hui] using h
      have hlip' : ‖f (p.1⁻¹ • (x - p.2)) - f (p.1⁻¹ • (x' - p.2))‖ ≤
          (L : ℝ) * ‖x - x'‖ := by
        apply hlip.trans
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) hui1) L.2
      simp only [weightedScaleRepresentative, coarseEnvelope, indicator_of_mem hu,
        HigherDimLFPP.scaleKernel, zero_sub, indicator_of_mem hb]
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_add, neg_mul, one_mul,
        Real.rpow_neg_one, mul_one]
      calc p.1 ^ (-((n + 1 : ℕ) : ℝ)) *
            (p.1 ^ (-((d : ℝ) + 1) / 2) *
              ‖f (p.1⁻¹ • (x - p.2)) - f (p.1⁻¹ • (x' - p.2))‖)
          ≤ p.1⁻¹ * (p.1 ^ (-((d : ℝ) + 1) / 2) * ((L : ℝ) * ‖x - x'‖)) := by
            gcongr
        _ = (L : ℝ) * ‖x - x'‖ * (p.1⁻¹ * p.1 ^ (-((d : ℝ) + 1) / 2)) := by ring
    · simp only [weightedScaleRepresentative, coarseEnvelope, indicator_of_mem hu,
        HigherDimLFPP.scaleKernel, zero_sub, indicator_of_notMem hb,
        hzero x hx hb, hzero x' hx' hb, mul_zero, sub_self, norm_zero, le_refl]
  · simp only [weightedScaleRepresentative, coarseEnvelope, indicator_of_notMem hu,
      sub_self, norm_zero, mul_zero, le_refl]

theorem weightedScaleRepresentative_norm_le {d : ℕ} {f : Space d → ℝ} {M ρ R : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (hρ : ∀ z, ρ ≤ ‖z‖ → f z = 0)
    (n : ℕ) {x : Space d} (hx : ‖x‖ ≤ R) (p : ℝ × Space d) :
    ‖weightedScaleRepresentative f n x p‖ ≤ M * coarseEnvelope (R + ρ) p := by
  by_cases hu : p.1 ∈ Ici (1 : ℝ)
  · have hu0 : 0 < p.1 := zero_lt_one.trans_le hu
    have hui : 0 ≤ p.1⁻¹ := inv_nonneg.2 hu0.le
    have hui1 : p.1⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    have hB : p.1 ^ (-((n + 1 : ℕ) : ℝ)) ≤ p.1⁻¹ := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hu
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    by_cases hb : p.1⁻¹ • (-p.2) ∈ closedBall (0 : Space d) (R + ρ)
    · simp only [weightedScaleRepresentative, coarseEnvelope, indicator_of_mem hu,
        HigherDimLFPP.scaleKernel, zero_sub, indicator_of_mem hb, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      norm_num only [Nat.cast_zero, Nat.cast_one, zero_add, neg_mul, one_mul,
        Real.rpow_neg_one, mul_one]
      calc
        p.1 ^ (-((n + 1 : ℕ) : ℝ)) *
            (p.1 ^ (-((d : ℝ) + 1) / 2) * ‖f (p.1⁻¹ • (x - p.2))‖)
          ≤ p.1⁻¹ * (p.1 ^ (-((d : ℝ) + 1) / 2) * M) := by gcongr; exact hM _
        _ = M * (p.1⁻¹ * p.1 ^ (-((d : ℝ) + 1) / 2)) := by ring
    · have hfx : f (p.1⁻¹ • (x - p.2)) = 0 := by
        apply hρ
        have hy : R + ρ < ‖p.1⁻¹ • p.2‖ := by
          simpa only [mem_closedBall, dist_zero_right, smul_neg, norm_neg, not_le] using hb
        have hxu : ‖p.1⁻¹ • x‖ ≤ R := by
          rw [norm_smul, Real.norm_of_nonneg hui]
          exact (mul_le_mul_of_nonneg_right hui1 (norm_nonneg _)).trans (by simpa using hx)
        have ht : ‖p.1⁻¹ • p.2‖ ≤ ‖p.1⁻¹ • x‖ + ‖p.1⁻¹ • (x - p.2)‖ := by
          calc
            ‖p.1⁻¹ • p.2‖ = ‖p.1⁻¹ • x - p.1⁻¹ • (x - p.2)‖ := by
              congr 1
              rw [← smul_sub, sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        linarith
      simp only [weightedScaleRepresentative, coarseEnvelope, indicator_of_mem hu,
        HigherDimLFPP.scaleKernel, zero_sub, indicator_of_notMem hb, hfx, mul_zero,
        norm_zero, le_refl]
  · simp only [weightedScaleRepresentative, coarseEnvelope, indicator_of_notMem hu,
      norm_zero, mul_zero, le_refl]

/-- The `L²` vector for an arbitrary directional derivative of positive order in (2.2). -/
def coarseDerivativeVector {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin (n + 1) → Space d) (x : Space d) : WhiteNoiseIndex d :=
  (memLp_weightedScaleRepresentative (contDiff_kernelDerivative K (n + 1) v).continuous
    (hasCompactSupport_kernelDerivative K (n + 1) v) n x).toLp _

theorem coeFn_coarseDerivativeVector {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin (n + 1) → Space d) (x : Space d) :
    (coarseDerivativeVector K n v x : ℝ × Space d → ℝ) =ᵐ[volume]
      weightedScaleRepresentative (kernelDerivative K (n + 1) v) n x :=
  MemLp.coeFn_toLp _

theorem exists_derivative_support_radius {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z, ρ ≤ ‖z‖ → kernelDerivative K n v z = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    (hasCompactSupport_kernelDerivative K n v).isCompact.isBounded
  refine ⟨max r 0 + 1, by positivity, fun z hz => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h := hr hmem
  rw [mem_closedBall, dist_zero_right] at h
  linarith [le_max_left r 0]

/-- Local Lipschitz control of every positive-order derivative in the white-noise Hilbert
space. The constant is independent of the two points inside the specified ball. -/
theorem exists_coarseDerivativeVector_local_bound {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin (n + 1) → Space d) :
    ∃ L : NNReal, ∃ ρ : ℝ, 0 < ρ ∧ ∀ (R : ℝ) (x y : Space d),
      ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖coarseDerivativeVector K n v x - coarseDerivativeVector K n v y‖ ≤
        (L : ℝ) * ‖x - y‖ * ‖coarseEnvelopeVector (d := d) (R + ρ)‖ := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_kernelDerivative K (n + 1) v)
    (contDiff_kernelDerivative K (n + 1) v)
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  obtain ⟨ρ, hρ0, hρ⟩ := exists_derivative_support_radius K (n + 1) v
  refine ⟨L, ρ, hρ0, fun R x y hx hy => ?_⟩
  rw [mul_assoc (L : ℝ) ‖x - y‖]
  have hB : ‖coarseDerivativeVector K n v x - coarseDerivativeVector K n v y‖ ≤
      ((L : ℝ) * ‖x - y‖) * ‖coarseEnvelopeVector (d := d) (R + ρ)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (coarseDerivativeVector K n v x)
        (coarseDerivativeVector K n v y), coeFn_coarseDerivativeVector K n v x,
        coeFn_coarseDerivativeVector K n v y, coeFn_coarseEnvelopeVector (d := d) (R + ρ)]
      with p h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Real.norm_of_nonneg (coarseEnvelope_nonneg _ _)]
    exact weightedScaleRepresentative_sub_le hL hρ n hx hy p
  simpa only [mul_assoc] using hB

end PositiveQMetric
