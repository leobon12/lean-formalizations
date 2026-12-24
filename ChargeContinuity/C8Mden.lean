import ChargeContinuity.C8Basis
import NonposCharge.Proofs.S08MeanKer
import NonposCharge.Proofs.S02Lip
import ChargeContinuity.C8Fub

/-!
# `StC8`, part 5: the mass part of the gradient as a function of the noise coordinate

`Mden K t L v ν q = t ∫ k_{0,L,y+v}(q) ν(dy)`: measurable, `0 ≤ · ≤ tB`, zero off a bounded region, and `∫ Mden(q) w(q) dq = t ∫ ⟨w(· - v), k_{0,L,z}⟩ ν(dz)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}

theorem measurable_Mden {Y : Type*} [MeasurableSpace Y] {ν : Y → Measure (Space d)} (hν : Measurable ν) (hν1 : ∀ y, ν y univ ≤ 1) (t : ℝ) (L : ℕ) :
    Measurable fun p : (Space d × Y) × (ℝ × Space d) => Mden K t L p.1.1 (ν p.1.2) p.2 := by
  exact (measurable_shift_integral hν hν1 (H := bk K L) (measurable_bk K L)).const_mul t

theorem Mden_nonneg {t : ℝ} (ht : 0 ≤ t) (L : ℕ) (v : Space d) (ν : Measure (Space d)) (q : ℝ × Space d) : 0 ≤ Mden K t L v ν q :=
  mul_nonneg ht (integral_nonneg fun _ => bk_nonneg _ _ _ _)

theorem Mden_le {t : ℝ} (ht : 0 ≤ t) {L : ℕ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z q, bk K L z q ≤ B) (v : Space d) {ν : Measure (Space d)} (hν : ν univ ≤ 1) (q : ℝ × Space d) : Mden K t L v ν q ≤ t * B := by
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  refine mul_le_mul_of_nonneg_left ?_ ht
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ fun y => ?_)).trans ?_)
  · rw [Real.norm_of_nonneg (bk_nonneg _ _ _ _)]; exact hB _ _
  · rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hB0 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one]))

/-- the region of the noise which is used -/
def reg (d L : ℕ) (R : ℝ) : Set (ℝ × Space d) := Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1 ×ˢ Metric.closedBall 0 (6 * √d + 1 + R)

theorem measurableSet_reg (L : ℕ) (R : ℝ) : MeasurableSet (reg d L R) := measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet

theorem volume_reg (L : ℕ) (R : ℝ) : volume (reg d L R) ≠ ∞ := by
  rw [reg, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne

theorem bk_reg {R : ℝ} (hR : IsKernelRadius K R) (L : ℕ) {z v : Space d} (hz : z ∈ V3c d) (hv : ‖v‖ ≤ 1) {q : ℝ × Space d} (hq : q ∉ reg d L R) : bk K L (z + v) q = 0 := by
  by_cases h1 : q.1 ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1
  · refine bk_eq_zero hR L ?_
    have h2 : 6 * √d + 1 + R < ‖q.2‖ := by
      by_contra h
      exact hq ⟨h1, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩
    have h3 : ‖z + v‖ ≤ 6 * √d + 1 := (_root_.norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 hz) hv)
    have h4 : ‖q.2‖ ≤ ‖z + v‖ + ‖z + v - q.2‖ := by
      have := norm_sub_le (z + v) (z + v - q.2); rwa [sub_sub_cancel] at this
    have h5 : R * q.1 ≤ R * 1 := mul_le_mul_of_nonneg_left h1.2.le (zero_le_one.trans hR.1)
    linarith
  · exact bk_of_notMem K L _ h1

theorem Mden_reg {R : ℝ} (hR : IsKernelRadius K R) (t : ℝ) (L : ℕ) {v : Space d} (hv : ‖v‖ ≤ 1) {ν : Measure (Space d)} (hν : ν (V3c d)ᶜ = 0) {q : ℝ × Space d} (hq : q ∉ reg d L R) : Mden K t L v ν q = 0 := by
  have h : ∀ᵐ y ∂ν, bk K L (y + v) q = 0 := by
    filter_upwards [show ∀ᵐ y ∂ν, y ∈ V3c d from hν] with y hy
    exact bk_reg hR L hy hv hq
  rw [Mden, integral_congr_ae h, integral_zero, mul_zero]

/-- **Fubini.** -/
theorem integral_Mden {R : ℝ} (hR : IsKernelRadius K R) (t : ℝ) (L : ℕ) {v : Space d} (hv : ‖v‖ ≤ 1) {ν : Measure (Space d)} (hν1 : ν univ ≤ 1) (hν : ν (V3c d)ᶜ = 0) (w : WhiteNoiseIndex d) :
    ∫ q, Mden K t L v ν q * w q = t * ∫ z, kf K (tr v w) L z ∂ν := by
  have : IsFiniteMeasure ν := ⟨hν1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨B, hB0, hB⟩ := exists_bk_bound K L
  have hV : ∀ᵐ z ∂ν, ∀ q ∉ reg d L R, bk K L (z + v) q = 0 := by
    filter_upwards [show ∀ᵐ y ∂ν, y ∈ V3c d from hν] with z hz q hq
    exact bk_reg hR L hz hv hq
  have h1 := fubini_shift (ν := ν) (H := bk K L) (measurable_bk K L) (bk_nonneg K L) hB hB0 v (measurableSet_reg L R) (volume_reg L R) hV (Lp.stronglyMeasurable w).measurable (Lp.memLp w)
  have h2 : ∀ z, ∫ q, bk K L (z + v) q * w q = kf K (tr v w) L z := fun z => by
    rw [kf_apply, inner_tr, inner_bandKer_eq_integral]
  simp only [h2] at h1
  rw [← h1, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun q => mul_assoc _ _ _)

/-- the same for a linear combination of finitely many directions -/
theorem sum_Mden {R : ℝ} (hR : IsKernelRadius K R) (t : ℝ) (L : ℕ) {v : Space d} (hv : ‖v‖ ≤ 1) {ν : Measure (Space d)} (hν1 : ν univ ≤ 1) (hν : ν (V3c d)ᶜ = 0) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (h : GSpace N) :
    ∑ i, h i * ∫ q, Mden K t L v ν q * e i q = t * ∫ z, kf K (tr v (Vb e h)) L z ∂ν := by
  have : IsFiniteMeasure ν := ⟨hν1.trans_lt ENNReal.one_lt_top⟩
  have h1 : ∀ i, Integrable (fun z => kf K (tr v (e i)) L z) ν := fun i => by
    refine (integrable_const (‖tr v (e i)‖ * ‖bandKer K 0 (L : ℝ) (0 : Space d)‖)).mono (kf K (tr v (e i)) L).continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖tr v (e i)‖ * ‖bandKer K 0 (L : ℝ) (0 : Space d)‖), kf_apply]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [norm_bandKer K (Nat.cast_nonneg L) z, norm_bandKer K (Nat.cast_nonneg L) 0]
  have h2 : ∀ z, kf K (tr v (Vb e h)) L z = ∑ i, h i * kf K (tr v (e i)) L z := fun z => by
    simp only [kf_apply, Vb_apply, map_sum, map_smul, sum_inner, real_inner_smul_left]
  simp only [h2, integral_Mden hR t L hv hν1 hν]
  rw [integral_finsetSum _ fun i _ => (h1 i).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring

end ChargeContinuity.C8
