import ChargeContinuity.SkelCDef
import NonposCharge.Proofs.S08MeanVar

/-!
# `StC7`, part 2: the mass part `M = t ∫ k_{0,L,y+v}(q) ν(dy)` of the gradient

`measurable_M`, `M_nonneg`, `M_le`, `M_zero_scale`, `M_zero_space`; `eLpNorm_M`: `‖M(σ,y)‖₁ ≤ C 2^{dm} t ∫K` (this is `b_u ≤ C2^{dm}e^{-du/2}` in the coordinate `σ = e^{-u}`, with the power `σ^{(d-1)/2} ≤ 1` dropped);
`lint_band`: `∫ E M(σ,y)² dy ≤ t² (sup K)(∫K) E[T]/σ`, if `ν(B̄(x,Rσ)) ≤ T` for all `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open NonposCharge.Proofs (scale_pos)
open NonposCharge.Proofs.Mean
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped NNReal ENNReal

namespace ChargeContinuity.C7

variable {d : ℕ} {K : NoiseKernel d} {L : ℕ} {t : ℝ}

section One
variable (ν : Measure (Space d)) [IsFiniteMeasure ν]

theorem integrable_bk (v : Space d) (q : ℝ × Space d) : Integrable (fun y => bk K L (y + v) q) ν := by
  obtain ⟨B, -, hB⟩ := exists_bk_bound K L
  refine Integrable.of_bound ((measurable_bk K L).comp ((measurable_id.add_const v).prodMk measurable_const)).aestronglyMeasurable B (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (bk_nonneg _ _ _ _)]; exact hB _ _

theorem ofReal_M (ht : 0 ≤ t) (v : Space d) (q : ℝ × Space d) : ENNReal.ofReal (Mden K t L v ν q) = ENNReal.ofReal t * ∫⁻ y, ENNReal.ofReal (bk K L (y + v) q) ∂ν := by
  rw [Mden, ENNReal.ofReal_mul ht, ofReal_integral_eq_lintegral_ofReal (integrable_bk ν v q) (ae_of_all _ fun y => bk_nonneg _ _ _ _)]

omit [IsFiniteMeasure ν] in
theorem M_nonneg (ht : 0 ≤ t) (v : Space d) (q : ℝ × Space d) : 0 ≤ Mden K t L v ν q := mul_nonneg ht (integral_nonneg fun _ => bk_nonneg _ _ _ _)

omit [IsFiniteMeasure ν] in
theorem M_zero_scale (v : Space d) {q : ℝ × Space d} (hq : q.1 ∉ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1) : Mden K t L v ν q = 0 := by
  simp [Mden, bk_of_notMem K L _ hq]

theorem M_le (hν : ν univ ≤ 1) (ht : 0 ≤ t) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z q, bk K L z q ≤ B) (v : Space d) (q : ℝ × Space d) : Mden K t L v ν q ≤ t * B := by
  refine mul_le_mul_of_nonneg_left ?_ ht
  refine (integral_mono (integrable_bk ν v q) (integrable_const B) fun y => hB _ _).trans ?_
  rw [integral_const, smul_eq_mul]
  refine mul_le_of_le_one_left hB0 ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν)

omit [IsFiniteMeasure ν] in
/-- bounded spatial support -/
theorem M_zero_space {R r : ℝ} (hR : IsKernelRadius K R) (h : ν (Metric.closedBall 0 r)ᶜ = 0) {v : Space d} (hv : ‖v‖ ≤ 1) {q : ℝ × Space d} (hq : q.2 ∉ Metric.closedBall (0 : Space d) (r + 1 + R)) :
    Mden K t L v ν q = 0 := by
  by_cases h1 : q.1 ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1
  · have h2 : (fun y => bk K L (y + v) q) =ᵐ[ν] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy
      rw [notMem_compl_iff, mem_closedBall_zero_iff] at hy
      rw [mem_closedBall_zero_iff, not_le] at hq
      refine bk_eq_zero hR L ?_
      have h4 : ‖q.2‖ ≤ ‖y + v‖ + ‖y + v - q.2‖ := by
        have := norm_sub_le (y + v) (y + v - q.2); rwa [sub_sub_cancel] at this
      have h5 : R * q.1 ≤ R * 1 := mul_le_mul_of_nonneg_left h1.2.le (zero_le_one.trans hR.1)
      linarith [norm_add_le y v]
    rw [Mden, integral_congr_ae h2]; simp
  · exact M_zero_scale ν v h1

/-- the pointwise bound by the mass of a ball -/
theorem M_le_ball (ht : 0 ≤ t) {R : ℝ} (hR : IsKernelRadius K R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B) (v : Space d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ x, ν (Metric.closedBall x (R * σ)) ≤ ENNReal.ofReal T) (y : Space d) : Mden K t L v ν (σ, y) ≤ t * (cs d σ * B * T) := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have hc := cs_nonneg (d := d) h0
  refine mul_le_mul_of_nonneg_left ?_ ht
  set E := Metric.closedBall (y - v) (R * σ) with hE
  have hEm : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  calc ∫ z, bk K L (z + v) (σ, y) ∂ν ≤ ∫ z, E.indicator (fun _ => cs d σ * B) z ∂ν := by
        refine integral_mono (integrable_bk ν v _) ((integrable_const _).indicator hEm) fun z => ?_
        by_cases hz : z ∈ E
        · rw [indicator_of_mem hz]; beta_reduce
          rw [bk_of_mem K L _ (q := (σ, y)) hσ]
          exact mul_le_mul_of_nonneg_left (hB _) hc
        · rw [indicator_of_notMem hz]
          refine (bk_eq_zero hR L ?_).le
          rw [hE, mem_closedBall_iff_norm, not_le] at hz
          rwa [show z + v - y = z - (y - v) by abel]
    _ = (ν E).toReal * (cs d σ * B) := by rw [integral_indicator_const _ hEm, smul_eq_mul]; rfl
    _ ≤ T * (cs d σ * B) := mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hT0 (hT _)) (by positivity)
    _ = _ := by ring

theorem lint_M_y (hν : ν univ ≤ 1) (ht : 0 ≤ t) (v : Space d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1) :
    ∫⁻ y, ENNReal.ofReal (Mden K t L v ν (σ, y)) ≤ ENNReal.ofReal (t * (cs d σ * (σ ^ d * Ki K))) := by
  simp only [ofReal_M ν ht]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (measurable_bk_y v σ).ennreal_ofReal.aemeasurable, ENNReal.ofReal_mul ht]
  simp only [lint_bk_y _ hσ]
  rw [lintegral_const]
  exact mul_le_mul_right (mul_le_of_le_one_right' hν) _

/-- **The band energy** for one outcome. -/
theorem lint_M_sq (hν : ν univ ≤ 1) (ht : 0 ≤ t) {R : ℝ} (hR : IsKernelRadius K R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B) (v : Space d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ x, ν (Metric.closedBall x (R * σ)) ≤ ENNReal.ofReal T) : ∫⁻ y, ENNReal.ofReal (Mden K t L v ν (σ, y) ^ 2) ≤ ENNReal.ofReal (t ^ 2 * (B * Ki K) * T / σ) := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have hc := cs_nonneg (d := d) h0
  have h1 : 0 ≤ t * (cs d σ * B * T) := by positivity
  calc ∫⁻ y, ENNReal.ofReal (Mden K t L v ν (σ, y) ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (t * (cs d σ * B * T)) * ENNReal.ofReal (Mden K t L v ν (σ, y)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul h1, sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (M_le_ball ν ht hR hB0 hB v hσ hT0 hT y) (M_nonneg ν ht _ _))
    _ ≤ ENNReal.ofReal (t * (cs d σ * B * T)) * ENNReal.ofReal (t * (cs d σ * (σ ^ d * Ki K))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right (lint_M_y ν hν ht v hσ) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul h1]
        congr 1
        rw [div_eq_mul_inv, ← cs_sq (d := d) h0]; ring
end One

/-! ### The translations -/

variable (d) in
/-- the volume of the ball of radius `1/(100d)` -/
def vb : ℝ := (volume (Metric.closedBall (0 : Space d) (1 / (100 * d)))).toReal

variable [NeZero d]

theorem vb_pos : 0 < vb d := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos d))))).ne' measure_closedBall_lt_top.ne

theorem tru_le (m : ℕ) : tru d m ≤ ENNReal.ofReal ((2 : ℝ) ^ (d * m) * (vb d)⁻¹) • volume := by
  have hv := vb_pos (d := d)
  have h1 : volume (Metric.closedBall (0 : Space d) (msh m / (100 * d))) = ENNReal.ofReal (msh m ^ d * vb d) := by
    rw [show msh m / (100 * (d : ℝ)) = msh m * (1 / (100 * d)) by ring, Measure.addHaar_closedBall_mul_of_pos _ _ (msh_pos m), finrank_euclideanSpace_fin, ENNReal.ofReal_mul (pow_nonneg (msh_pos m).le _), vb,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have h2 : (msh m ^ d * vb d)⁻¹ = (2 : ℝ) ^ (d * m) * (vb d)⁻¹ := by
    rw [mul_inv, msh, ← pow_mul, inv_pow, inv_inv, mul_comm m d]
  rw [tru, ProbabilityTheory.cond, h1, ← ENNReal.ofReal_inv_of_pos (mul_pos (pow_pos (msh_pos m) _) hv), h2]
  exact Measure.le_iff'.2 fun s => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

theorem tru_norm (m : ℕ) : ∀ᵐ v ∂(tru d m), ‖v‖ ≤ 1 := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with v hv
  refine (mem_closedBall_zero_iff.1 hv).trans ?_
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  exact div_le_one_of_le₀ ((msh_le_one m).trans (by linarith)) (by positivity)

section Two
variable {Y : Type} [MeasurableSpace Y] {ν : Y → Measure (Space d)}

omit [NeZero d] in
theorem measurable_M (hν : Measurable ν) (h1 : ∀ y, ν y univ ≤ 1) : Measurable fun p : (Space d × Y) × (ℝ × Space d) => Mden K t L p.1.1 (ν p.1.2) p.2 := by
  let κ : Kernel Y (Space d) := ⟨ν, hν⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  let κ' : Kernel ((Space d × Y) × (ℝ × Space d)) (Space d) := κ.comap (fun p => p.1.2) measurable_fst.snd
  have h2 : Measurable fun p : ((Space d × Y) × (ℝ × Space d)) × Space d => bk K L (p.2 + p.1.1.1) p.1.2 :=
    measurable_comp₂ (κ := bk K L) (measurable_bk K L) (measurable_snd.add measurable_fst.fst.fst) measurable_fst.snd
  exact ((h2.stronglyMeasurable.integral_kernel_prod_right' (κ := κ')).measurable).const_mul t

variable (μ : Measure Y) [IsProbabilityMeasure μ]

theorem memLp_M (hν : Measurable ν) (h1 : ∀ y, ν y univ ≤ 1) (ht : 0 ≤ t) (m : ℕ) (q : ℝ × Space d) : MemLp (fun p : Space d × Y => Mden K t L p.1 (ν p.2) q) 2 ((tru d m).prod μ) := by
  obtain ⟨B, hB0, hB⟩ := exists_bk_bound K L
  refine MemLp.of_bound ((measurable_M hν h1).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (t * B) (ae_of_all _ fun p => ?_)
  have : IsFiniteMeasure (ν p.2) := ⟨(h1 _).trans_lt ENNReal.one_lt_top⟩
  rw [Real.norm_of_nonneg (M_nonneg _ ht _ _)]
  exact M_le _ (h1 _) ht hB0 hB _ _

/-- **The `L¹` bound**, first half of (3.11). -/
theorem eLpNorm_M (hν : Measurable ν) (h1 : ∀ y, ν y univ ≤ 1) (ht : 0 ≤ t) (m : ℕ) {q : ℝ × Space d} (hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1) :
    eLpNorm (fun p : Space d × Y => Mden K t L p.1 (ν p.2) q) 1 ((tru d m).prod μ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (d * m) * (vb d)⁻¹ * (t * Ki K)) := by
  have h0 : 0 < q.1 := (scale_pos _).trans hq.1
  have hv := vb_pos (d := d)
  have hKi := Ki_nonneg K
  have hcs : cs d q.1 * q.1 ^ d ≤ 1 := by
    rw [cs, ← Real.rpow_natCast q.1 d, ← Real.rpow_add h0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    exact Real.rpow_le_one h0.le hq.2.le (by linarith)
  have h2 : Measurable fun p : Space d × Y => ENNReal.ofReal (Mden K t L p.1 (ν p.2) q) := ((measurable_M hν h1).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp only [Real.enorm_of_nonneg (M_nonneg _ ht _ _)]
  rw [lintegral_prod_symm _ h2.aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((2 : ℝ) ^ (d * m) * (vb d)⁻¹ * (t * Ki K))) fun y => ?_).trans (by simp)
  have : IsFiniteMeasure (ν y) := ⟨(h1 _).trans_lt ENNReal.one_lt_top⟩
  refine (lintegral_mono' (tru_le m) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (p := (2 : ℝ) ^ (d * m) * (vb d)⁻¹) (by positivity)]
  refine mul_le_mul_right ?_ _
  simp only [ofReal_M (ν y) ht]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (measurable_bk_u q).ennreal_ofReal.aemeasurable, ENNReal.ofReal_mul ht]
  refine mul_le_mul_right ?_ _
  simp only [lint_bk_u _ hq]
  rw [lintegral_const]
  refine (mul_le_of_le_one_right' (h1 y)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]; exact mul_le_of_le_one_left hKi hcs

/-- **The band energy**, second half of (3.11), and (3.12). -/
theorem lint_band (hν : Measurable ν) (h1 : ∀ y, ν y univ ≤ 1) (ht : 0 ≤ t) (m : ℕ) {R : ℝ} (hR : IsKernelRadius K R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B) {T : Y → ℝ} (hT0 : ∀ y, 0 ≤ T y)
    {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1) (hT : ∀ y x, ν y (Metric.closedBall x (R * σ)) ≤ ENNReal.ofReal (T y)) :
    ∫⁻ y, ∫⁻ p, ENNReal.ofReal (Mden K t L p.1 (ν p.2) (σ, y) ^ 2) ∂((tru d m).prod μ) ≤ ENNReal.ofReal (t ^ 2 * (B * Ki K) / σ) * ∫⁻ y, ENNReal.ofReal (T y) ∂μ := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have hKi := Ki_nonneg K
  have hc : 0 ≤ t ^ 2 * (B * Ki K) / σ := by positivity
  rw [lintegral_lintegral_swap (f := fun y (p : Space d × Y) => ENNReal.ofReal (Mden K t L p.1 (ν p.2) (σ, y) ^ 2))]
  · refine (lintegral_mono (g := fun p => ENNReal.ofReal (t ^ 2 * (B * Ki K) / σ) * ENNReal.ofReal (T p.2)) fun p => ?_).trans ?_
    · beta_reduce
      have : IsFiniteMeasure (ν p.2) := ⟨(h1 _).trans_lt ENNReal.one_lt_top⟩
      rw [← ENNReal.ofReal_mul hc]
      refine (lint_M_sq (ν p.2) (h1 _) ht hR hB0 hB p.1 hσ (hT0 p.2) (hT p.2)).trans_eq ?_
      congr 1; ring
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ((lintegral_prod_le _).trans ?_) _
      simp
  · have h2 : Measurable fun z : Space d × (Space d × Y) => (z.2, (σ, z.1)) := measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    exact (((measurable_M hν h1).comp h2).pow_const 2).ennreal_ofReal.aemeasurable
end Two

end ChargeContinuity.C7
