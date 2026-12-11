import PositiveQMetric.Field.CoarseDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Continuous difference quotients for the large-scale white-noise field

These are the same integral difference quotients used by the pinned planar white-noise
`C¹` construction. The compact kernel is handled by the `L²` cone envelope.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped RealInnerProductSpace

namespace PositiveQMetric

theorem kernelDerivative_cons {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) :
    kernelDerivative K (n + 1) (Fin.cons e v) x =
      fderiv ℝ (kernelDerivative K n v) x e := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedFDeriv ℝ n K.1) :=
    K.2.contDiff.iteratedFDeriv_right (by simp)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n K.1) := hcd.differentiable (by simp)
  change iteratedFDeriv ℝ (n + 1) K.1 x (Fin.cons e v) =
    fderiv ℝ (fun y => iteratedFDeriv ℝ n K.1 y v) x e
  simpa only [Fin.cons_zero, Fin.tail_cons] using
    hd.differentiableAt.iteratedFDeriv_succ_apply_left' (m := Fin.cons e v)

theorem kernelDerivative_add_smul_sub {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e z : Space d) (a : ℝ) :
    kernelDerivative K n v (z + a • e) - kernelDerivative K n v z =
      a * ∫ r in (0 : ℝ)..1, kernelDerivative K (n + 1) (Fin.cons e v) (z + (r * a) • e) := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => kernelDerivative K n v (z + (r * a) • e))
        (a * kernelDerivative K (n + 1) (Fin.cons e v) (z + (r * a) • e)) r := by
    intro r _
    have hl : HasDerivAt (fun r : ℝ => z + (r * a) • e) (a • e) r := by
      simpa using (((hasDerivAt_id r).mul_const a).smul_const e).const_add z
    have hf := (contDiff_kernelDerivative K n v).differentiable (by simp)
    have h := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt r hl
    rw [kernelDerivative_cons]
    simpa only [map_smul, smul_eq_mul, Function.comp_def] using h
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · exact (((contDiff_kernelDerivative K (n + 1) (Fin.cons e v)).continuous.comp
      (by fun_prop)).const_mul a).intervalIntegrable 0 1

theorem measurable_weightedScaleRepresentative_joint {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) (n : ℕ) :
    Measurable fun q : Space d × (ℝ × Space d) => weightedScaleRepresentative f n q.1 q.2 := by
  unfold weightedScaleRepresentative
  simp only [indicator_apply]
  refine Measurable.ite (measurableSet_Ici.preimage measurable_snd.fst) ?_ measurable_const
  unfold HigherDimLFPP.scaleKernel
  exact measurable_snd.fst.pow_const _ |>.mul
    ((measurable_snd.fst.pow_const _).mul
      (hf.measurable.comp
        (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd))))

/-- The segment-averaged derivative kernel, including the exact derivative at `h = 0`. -/
def coarseDQRepresentative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) (h : ℝ) (p : ℝ × Space d) : ℝ :=
  ∫ r in (0 : ℝ)..1, weightedScaleRepresentative
    (kernelDerivative K (n + 1) (Fin.cons e v)) n (x + (r * h) • e) p

/-- The deterministic scale integrand of an order-`n` derivative. At order zero only
anchored differences, as in (2.2), will be used as `L²` vectors. -/
def coarseJetRepresentative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (x : Space d) (p : ℝ × Space d) : ℝ :=
  (Ici (1 : ℝ)).indicator (fun u => u ^ (-(n : ℝ)) *
    HigherDimLFPP.scaleKernel (kernelDerivative K n v) u (x - p.2)) p.1

theorem coarseJetRepresentative_add_smul_sub {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) (h : ℝ) (p : ℝ × Space d) :
    coarseJetRepresentative K n v (x + h • e) p - coarseJetRepresentative K n v x p =
      h * coarseDQRepresentative K n v e x h p := by
  by_cases hu : p.1 ∈ Ici (1 : ℝ)
  · have hu0 : 0 < p.1 := zero_lt_one.trans_le hu
    have he : ∀ a : ℝ, p.1⁻¹ • (x + a • e - p.2) =
        p.1⁻¹ • (x - p.2) + (a / p.1) • e := by
      intro a
      rw [show x + a • e - p.2 = x - p.2 + a • e by abel,
        smul_add, smul_smul]
      congr 1
      rw [div_eq_mul_inv, mul_comm]
    have hn : p.1 ^ (-((n + 1 : ℕ) : ℝ)) = p.1 ^ (-(n : ℝ)) * p.1⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    simp only [coarseJetRepresentative, coarseDQRepresentative,
      weightedScaleRepresentative, indicator_of_mem hu, HigherDimLFPP.scaleKernel]
    simp_rw [he]
    have hf := kernelDerivative_add_smul_sub K n v e (p.1⁻¹ • (x - p.2)) (h / p.1)
    simp only [← mul_sub, ← intervalIntegral.integral_const_mul]
    rw [hf, hn]
    simp_rw [show ∀ r : ℝ, (r * h) / p.1 = r * (h / p.1) by intro r; ring]
    simp_rw [intervalIntegral.integral_const_mul]
    ring
  · simp only [coarseJetRepresentative, coarseDQRepresentative,
      weightedScaleRepresentative, indicator_of_notMem hu, sub_self,
      intervalIntegral.integral_zero, mul_zero]

theorem measurable_coarseDQRepresentative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) (h : ℝ) :
    Measurable (coarseDQRepresentative K n v e x h) := by
  have hi : Measurable fun q : (ℝ × Space d) × ℝ => weightedScaleRepresentative
      (kernelDerivative K (n + 1) (Fin.cons e v)) n (x + (q.2 * h) • e) q.1 := by
    unfold weightedScaleRepresentative
    simp only [indicator_apply]
    refine Measurable.ite (measurableSet_Ici.preimage measurable_fst.fst) ?_ measurable_const
    unfold HigherDimLFPP.scaleKernel
    have ha : Measurable fun q : (ℝ × Space d) × ℝ =>
        q.1.1⁻¹ • (x + (q.2 * h) • e - q.1.2) := by fun_prop
    exact (measurable_fst.fst.pow_const _).mul ((measurable_fst.fst.pow_const _).mul
      ((contDiff_kernelDerivative K (n + 1) (Fin.cons e v)).continuous.measurable.comp ha))
  have hh : Measurable fun p : ℝ × Space d =>
      ∫ r : ℝ, weightedScaleRepresentative
        (kernelDerivative K (n + 1) (Fin.cons e v)) n (x + (r * h) • e) p
        ∂(volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hi.stronglyMeasurable.integral_prod_right').measurable
  change Measurable (fun p : ℝ × Space d => coarseDQRepresentative K n v e x h p)
  simpa only [coarseDQRepresentative, intervalIntegral.integral_of_le zero_le_one] using hh

theorem coarseDQRepresentative_zero {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) :
    coarseDQRepresentative K n v e x 0 =
      weightedScaleRepresentative (kernelDerivative K (n + 1) (Fin.cons e v)) n x := by
  funext p
  simp [coarseDQRepresentative]

theorem norm_coarseDQRepresentative_le {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e : Space d) {M ρ R : ℝ}
    (hM : ∀ z, ‖kernelDerivative K (n + 1) (Fin.cons e v) z‖ ≤ M)
    (hρ : ∀ z, ρ ≤ ‖z‖ → kernelDerivative K (n + 1) (Fin.cons e v) z = 0)
    {x : Space d} {h : ℝ} (hxh : ‖x‖ + |h| * ‖e‖ ≤ R) (p : ℝ × Space d) :
    ‖coarseDQRepresentative K n v e x h p‖ ≤ M * coarseEnvelope (R + ρ) p := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * coarseEnvelope (R + ρ) p) fun r hr => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hr
  apply weightedScaleRepresentative_norm_le hM hρ
  calc
    ‖x + (r * h) • e‖ ≤ ‖x‖ + ‖(r * h) • e‖ := norm_add_le _ _
    _ ≤ ‖x‖ + |h| * ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg h) hr.2) (norm_nonneg e)]
    _ ≤ R := hxh

theorem memLp_coarseDQRepresentative {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) (h : ℝ) :
    MemLp (coarseDQRepresentative K n v e x h) 2 volume := by
  obtain ⟨M, hM⟩ := (contDiff_kernelDerivative K (n + 1) (Fin.cons e v)).continuous
    |>.bounded_above_of_compact_support (hasCompactSupport_kernelDerivative K (n + 1) (Fin.cons e v))
  obtain ⟨ρ, hρ0, hρ⟩ := exists_derivative_support_radius K (n + 1) (Fin.cons e v)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ((memLp_coarseEnvelope (d := d) (‖x‖ + |h| * ‖e‖ + ρ)).const_mul M).of_le
    (measurable_coarseDQRepresentative K n v e x h).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro p
  rw [Real.norm_of_nonneg (mul_nonneg hM0 (coarseEnvelope_nonneg _ _))]
  exact norm_coarseDQRepresentative_le K n v e hM hρ le_rfl p

/-- The genuine Hilbert-space averaged difference quotient. -/
def coarseDQVector {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) (h : ℝ) : WhiteNoiseIndex d :=
  (memLp_coarseDQRepresentative K n v e x h).toLp _

theorem coeFn_coarseDQVector {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) (h : ℝ) :
    (coarseDQVector K n v e x h : ℝ × Space d → ℝ) =ᵐ[volume]
      coarseDQRepresentative K n v e x h := MemLp.coeFn_toLp _

theorem continuous_weightedScaleRepresentative_point {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) (n : ℕ) (p : ℝ × Space d) :
    Continuous fun x => weightedScaleRepresentative f n x p := by
  unfold weightedScaleRepresentative HigherDimLFPP.scaleKernel
  by_cases hu : p.1 ∈ Ici (1 : ℝ)
  · simp only [indicator_of_mem hu]
    have hz : Continuous fun x : Space d => p.1⁻¹ • (x - p.2) := by fun_prop
    exact continuous_const.mul (continuous_const.mul
      (hf.comp hz))
  · simp only [indicator_of_notMem hu]
    exact continuous_const

theorem coarseDQRepresentative_sub_le {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e : Space d) {L : NNReal} {ρ R : ℝ}
    (hL : LipschitzWith L (kernelDerivative K (n + 1) (Fin.cons e v)))
    (hρ : ∀ z, ρ ≤ ‖z‖ → kernelDerivative K (n + 1) (Fin.cons e v) z = 0)
    {x x' : Space d} {h h' : ℝ} (hx : ‖x‖ + |h| * ‖e‖ ≤ R)
    (hx' : ‖x'‖ + |h'| * ‖e‖ ≤ R) (p : ℝ × Space d) :
    ‖coarseDQRepresentative K n v e x h p - coarseDQRepresentative K n v e x' h' p‖ ≤
      (L : ℝ) * (‖x - x'‖ + |h - h'| * ‖e‖) * coarseEnvelope (R + ρ) p := by
  have hc : ∀ z : Space d, ∀ a : ℝ, Continuous fun r : ℝ =>
      weightedScaleRepresentative (kernelDerivative K (n + 1) (Fin.cons e v)) n
        (z + (r * a) • e) p := fun z a =>
    (continuous_weightedScaleRepresentative_point
      (contDiff_kernelDerivative K (n + 1) (Fin.cons e v)).continuous n p).comp (by fun_prop)
  rw [coarseDQRepresentative, coarseDQRepresentative,
    ← intervalIntegral.integral_sub ((hc x h).intervalIntegrable 0 1)
      ((hc x' h').intervalIntegrable 0 1)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (L : ℝ) * (‖x - x'‖ + |h - h'| * ‖e‖) * coarseEnvelope (R + ρ) p)
    fun r hr => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hr
  have hxr : ∀ z : Space d, ∀ a : ℝ, ‖z‖ + |a| * ‖e‖ ≤ R → ‖z + (r * a) • e‖ ≤ R := by
    intro z a hza
    calc
      ‖z + (r * a) • e‖ ≤ ‖z‖ + ‖(r * a) • e‖ := norm_add_le _ _
      _ ≤ ‖z‖ + |a| * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (abs_nonneg a) hr.2) (norm_nonneg e)]
      _ ≤ R := hza
  have hdiff : ‖x + (r * h) • e - (x' + (r * h') • e)‖ ≤
      ‖x - x'‖ + |h - h'| * ‖e‖ := by
    have he : x + (r * h) • e - (x' + (r * h') • e) =
        (x - x') + (r * (h - h')) • e := by
      rw [mul_sub, sub_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg (h - h')) hr.2) (norm_nonneg e)]
  exact (weightedScaleRepresentative_sub_le hL hρ n (hxr x h hx) (hxr x' h' hx') p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff L.2)
      (coarseEnvelope_nonneg _ _))

theorem norm_coarseDQVector_sub_le {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e : Space d) {L : NNReal} {ρ R : ℝ}
    (hL : LipschitzWith L (kernelDerivative K (n + 1) (Fin.cons e v)))
    (hρ : ∀ z, ρ ≤ ‖z‖ → kernelDerivative K (n + 1) (Fin.cons e v) z = 0)
    {x x' : Space d} {h h' : ℝ} (hx : ‖x‖ + |h| * ‖e‖ ≤ R)
    (hx' : ‖x'‖ + |h'| * ‖e‖ ≤ R) :
    ‖coarseDQVector K n v e x h - coarseDQVector K n v e x' h'‖ ≤
      ((L : ℝ) * (‖x - x'‖ + |h - h'| * ‖e‖)) *
        ‖coarseEnvelopeVector (d := d) (R + ρ)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (coarseDQVector K n v e x h) (coarseDQVector K n v e x' h'),
    coeFn_coarseDQVector K n v e x h, coeFn_coarseDQVector K n v e x' h',
    coeFn_coarseEnvelopeVector (d := d) (R + ρ)] with p h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, Real.norm_of_nonneg (coarseEnvelope_nonneg _ _)]
  exact coarseDQRepresentative_sub_le K n v e hL hρ hx hx' p

theorem coarseRepresentative_eq_jet_sub {d : ℕ} (K : NoiseKernel d) (x : Space d)
    (p : ℝ × Space d) :
    coarseRepresentative K ⟨1, zero_lt_one⟩ x p =
      coarseJetRepresentative K 0 Fin.elim0 x p - coarseJetRepresentative K 0 Fin.elim0 0 p := by
  have h0 : kernelDerivative K 0 Fin.elim0 = K.1 := by
    funext z
    change iteratedFDeriv ℝ 0 K.1 z Fin.elim0 = K.1 z
    exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := K.1) (x := z) Fin.elim0
  simp only [coarseRepresentative, coarseJetRepresentative, h0,
    Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul,
    zero_sub, indicator_sub]

theorem coarseVector_add_smul_sub {d : ℕ} (K : NoiseKernel d) (e x : Space d) (h : ℝ) :
    coarseVector K ⟨1, zero_lt_one⟩ (x + h • e) - coarseVector K ⟨1, zero_lt_one⟩ x =
      h • coarseDQVector K 0 Fin.elim0 e x h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (coarseVector K ⟨1, zero_lt_one⟩ (x + h • e))
      (coarseVector K ⟨1, zero_lt_one⟩ x),
    coeFn_coarseVector K ⟨1, zero_lt_one⟩ (x + h • e),
    coeFn_coarseVector K ⟨1, zero_lt_one⟩ x,
    Lp.coeFn_smul h (coarseDQVector K 0 Fin.elim0 e x h),
    coeFn_coarseDQVector K 0 Fin.elim0 e x h] with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.smul_apply, h5, smul_eq_mul,
    coarseRepresentative_eq_jet_sub, coarseRepresentative_eq_jet_sub,
    sub_sub_sub_cancel_right, coarseJetRepresentative_add_smul_sub]

theorem coarseDerivativeVector_add_smul_sub {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin (n + 1) → Space d) (e x : Space d) (h : ℝ) :
    coarseDerivativeVector K n v (x + h • e) - coarseDerivativeVector K n v x =
      h • coarseDQVector K (n + 1) v e x h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (coarseDerivativeVector K n v (x + h • e))
      (coarseDerivativeVector K n v x), coeFn_coarseDerivativeVector K n v (x + h • e),
    coeFn_coarseDerivativeVector K n v x,
    Lp.coeFn_smul h (coarseDQVector K (n + 1) v e x h),
    coeFn_coarseDQVector K (n + 1) v e x h] with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.smul_apply, h5, smul_eq_mul]
  exact coarseJetRepresentative_add_smul_sub K (n + 1) v e x h p

theorem coarseDQVector_zero {d : ℕ} (K : NoiseKernel d) (n : ℕ)
    (v : Fin n → Space d) (e x : Space d) :
    coarseDQVector K n v e x 0 = coarseDerivativeVector K n (Fin.cons e v) x := by
  apply Lp.ext
  filter_upwards [coeFn_coarseDQVector K n v e x 0,
    coeFn_coarseDerivativeVector K n (Fin.cons e v) x] with p h1 h2
  rw [h1, h2, coarseDQRepresentative_zero]

end PositiveQMetric
