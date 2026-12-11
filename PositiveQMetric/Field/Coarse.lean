import PositiveQMetric.Field.Kernel
import HigherDimLQGMetric.WNSplit.Generic

/-! # The large-scale field in (2.2), for the paper's arbitrary kernel -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped RealInnerProductSpace

namespace PositiveQMetric

theorem coarse_pairable {d : ℕ} (K : NoiseKernel d) (b : Scale) (x y : Space d) :
    HigherDimLFPP.IsPairable K.1 (Ici b.1) (Measure.dirac x) (Measure.dirac y) := by
  refine HigherDimLFPP.isPairable_of_subset_Ici K.2 measurableSet_Ici b.2 subset_rfl
    _ _ (by rw [probReal_univ, probReal_univ]) (D := max ‖x‖ ‖y‖) ?_ ?_
  · exact (ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2
      (le_max_left _ _)
  · exact (ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2
      (le_max_right _ _)

/-- The genuine `L²` integrand of the coarse field anchored at the origin.
Pairability is proved before taking `toLp`; the definition has no fallback branch. -/
def coarseVector {d : ℕ} (K : NoiseKernel d) (b : Scale) (x : Space d) : WhiteNoiseIndex d :=
  (coarse_pairable K b x 0).toLp _

theorem coarseVector_eq_bandVecM {d : ℕ} (K : NoiseKernel d) (b : Scale) (x : Space d) :
    coarseVector K b x = HigherDimLFPP.bandVecM K.1 (Ici b.1) (Measure.dirac x)
      (Measure.dirac 0) := by
  rw [HigherDimLFPP.bandVecM, dite_eq_left (coarse_pairable K b x 0)]
  rfl

/-- The literal deterministic integrand in (2.2), with general lower cutoff `b`. -/
def coarseRepresentative {d : ℕ} (K : NoiseKernel d) (b : Scale) (x : Space d)
    (p : ℝ × Space d) : ℝ :=
  (Ici b.1).indicator (fun u => HigherDimLFPP.scaleKernel K.1 u (x - p.2) -
    HigherDimLFPP.scaleKernel K.1 u (-p.2)) p.1

theorem coeFn_coarseVector {d : ℕ} (K : NoiseKernel d) (b : Scale) (x : Space d) :
    (coarseVector K b x : ℝ × Space d → ℝ) =ᵐ[volume] coarseRepresentative K b x := by
  rw [coarseVector_eq_bandVecM]
  have h := HigherDimLFPP.coeFn_bandVecM (coarse_pairable K b x 0)
  filter_upwards [h] with p hp
  rw [hp]
  simp only [HigherDimLFPP.bandFun_apply, HigherDimLFPP.scaleConv, integral_dirac,
    Pi.sub_apply, zero_sub, coarseRepresentative, indicator_sub]

theorem measurable_coarseRepresentative {d : ℕ} (K : NoiseKernel d) (b : Scale) :
    Measurable fun q : Space d × (ℝ × Space d) => coarseRepresentative K b q.1 q.2 := by
  have h1 : Measurable fun q : Space d × (ℝ × Space d) =>
      HigherDimLFPP.scaleKernel K.1 q.2.1 (q.1 - q.2.2) := by
    unfold HigherDimLFPP.scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
      (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
  have h2 : Measurable fun q : Space d × (ℝ × Space d) =>
      HigherDimLFPP.scaleKernel K.1 q.2.1 (-q.2.2) := by
    unfold HigherDimLFPP.scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
      (measurable_snd.fst.inv.smul measurable_snd.snd.neg))
  simp only [coarseRepresentative, indicator_apply]
  exact Measurable.ite (measurableSet_Ici.preimage measurable_snd.fst) (h1.sub h2)
    measurable_const

theorem coarseVector_zero {d : ℕ} (K : NoiseKernel d) (b : Scale) :
    coarseVector K b 0 = 0 := by
  rw [coarseVector_eq_bandVecM, HigherDimLFPP.bandVecM_self]

theorem coarseVector_sub {d : ℕ} (K : NoiseKernel d) (b : Scale) (x y : Space d) :
    coarseVector K b x - coarseVector K b y =
      HigherDimLFPP.bandVecM K.1 (Ici b.1) (Measure.dirac x) (Measure.dirac y) := by
  rw [coarseVector_eq_bandVecM, coarseVector_eq_bandVecM,
    HigherDimLFPP.bandVecM_sub_bandVecM K.2 (coarse_pairable K b x 0)
      (coarse_pairable K b y 0),
    add_comm (Measure.dirac (0 : Space d)) (Measure.dirac y),
    HigherDimLFPP.bandVecM_add_right K.2]

theorem scalePair_dirac {d : ℕ} (K : NoiseKernel d) (t : ℝ) (x y : Space d) :
    HigherDimLFPP.scalePair K.1 t (Measure.dirac x) (Measure.dirac y) (Measure.dirac x)
      (Measure.dirac y) = 2 * (1 - kernelCovariance K (t⁻¹ • (x - y))) / t := by
  have e : t⁻¹ • (y - x) = -(t⁻¹ • (x - y)) := by rw [← smul_neg, neg_sub]
  simp only [HigherDimLFPP.scalePair, HigherDimLFPP.mixInt, Measure.dirac_prod_dirac,
    integral_dirac, sub_self, smul_zero, HigherDimLFPP.autoCorr_zero K.2, e,
    HigherDimLFPP.autoCorr_neg, kernelCovariance]
  ring

/-- The bound printed immediately after (2.2), uniformly in the lower cutoff. -/
theorem exists_norm_coarseVector_sub_sq_le {d : ℕ} (K : NoiseKernel d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : Scale, ∀ x y : Space d,
      ‖coarseVector K b x - coarseVector K b y‖ ^ 2 ≤ L * ‖x - y‖ ^ 2 / b.1 ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  refine ⟨L, hL0, fun b x y => ?_⟩
  have hS0 : Ici b.1 ⊆ Ioi 0 := fun t ht => b.2.trans_le ht
  have hp := coarse_pairable K b x y
  set c : ℝ := 2 * L * ‖x - y‖ ^ 2 with hc
  have hbound : ∀ t ∈ Ici b.1, HigherDimLFPP.scalePair K.1 t (Measure.dirac x)
      (Measure.dirac y) (Measure.dirac x) (Measure.dirac y) ≤ c * t ^ (-3 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := hS0 ht
    rw [scalePair_dirac, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_natCast]
    have h1 := (hL (t⁻¹ • (x - y))).2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)] at h1
    calc 2 * (1 - kernelCovariance K (t⁻¹ • (x - y))) / t
        ≤ 2 * (L * (t⁻¹ * ‖x - y‖) ^ 2) / t := by gcongr
      _ = c * (t ^ 3)⁻¹ := by rw [hc]; field_simp
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (-3 : ℝ)) (Ici b.1) := by
    exact (integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) b.2).const_mul c)
  have hval : ∫ t in Ici b.1, c * t ^ (-3 : ℝ) = L * ‖x - y‖ ^ 2 / b.1 ^ 2 := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) b.2,
      show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg b.2.le, Real.rpow_natCast, hc]
    field_simp
    ring
  rw [coarseVector_sub, ← HigherDimLFPP.scaleCov_self,
    HigherDimLFPP.scaleCov_eq_integral K.2 measurableSet_Ici hS0 hp hp, ← hval]
  exact setIntegral_mono_on
    (HigherDimLFPP.integrableOn_scalePair K.2 measurableSet_Ici hS0 hp hp)
    hint measurableSet_Ici hbound

theorem coarseVector_locally_bounded {d : ℕ} (K : NoiseKernel d) (b : Scale) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ x : Space d, ‖x‖ ≤ R → ‖coarseVector K b x‖ ^ 2 ≤ C := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  intro R
  refine ⟨L * (max R 0) ^ 2 / b.1 ^ 2, fun x hx => ?_⟩
  have h := hL b x 0
  rw [coarseVector_zero, sub_zero, sub_zero] at h
  exact h.trans (by gcongr; exact hx.trans (le_max_left _ _))

/-- The stochastic integral (2.2). -/
def coarseIntegral {d : ℕ} {Ω : Type*} (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (x : Space d) : Ω → ℝ :=
  W (coarseVector K ⟨1, zero_lt_one⟩ x)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- A continuous, pointwise measurable version of the literal integral (2.2). -/
structure IsCoarseVersion (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
    (K : NoiseKernel d) (g : Space d → Ω → ℝ) : Prop where
  continuous : ∀ ω, Continuous fun x => g x ω
  measurable : ∀ x, Measurable (g x)
  ae_eq : ∀ x, g x =ᵐ[P] coarseIntegral W K x

theorem measurable_coarseIntegral (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (x : Space d) : Measurable (coarseIntegral W K x) := hW.measurable _

theorem exists_coarseVersion (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ g : Space d → Ω → ℝ, IsCoarseVersion P W K g := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  have h1 : ∀ x y : Space d,
      ‖coarseVector K ⟨1, zero_lt_one⟩ x - coarseVector K ⟨1, zero_lt_one⟩ y‖ ^ 2 ≤
        L * ‖x - y‖ ^ 2 := by simpa using hL ⟨1, zero_lt_one⟩
  obtain ⟨g, hc, hm, he⟩ := HigherDimLQGMetric.wns_exists_version hW hL0 h1
  exact ⟨g, hc, hm, he⟩

namespace IsCoarseVersion

variable {K : NoiseKernel d} {g : Space d → Ω → ℝ}

theorem measurable_uncurry (hg : IsCoarseVersion P W K g) :
    Measurable (Function.uncurry g) :=
  measurable_uncurry_of_continuous_of_measurable hg.continuous hg.measurable

theorem isGaussianProcess (hg : IsCoarseVersion P W K g) (hW : IsWhiteNoise P W) :
    IsGaussianProcess g P :=
  (hW.isGaussianProcess_comp fun x => coarseVector K ⟨1, zero_lt_one⟩ x).congr
    fun x => (hg.ae_eq x).symm

theorem ae_zero (hg : IsCoarseVersion P W K g) (hW : IsWhiteNoise P W) :
    g 0 =ᵐ[P] 0 := by
  have h0 : W 0 =ᵐ[P] fun _ => (0 : ℝ) := by simpa using hW.sub_ae 0 0
  have he : g 0 =ᵐ[P] W 0 := by
    simpa only [coarseIntegral, coarseVector_zero] using hg.ae_eq 0
  exact he.trans h0

theorem ae_eq_forall {g' : Space d → Ω → ℝ} (hg : IsCoarseVersion P W K g)
    (hg' : IsCoarseVersion P W K g') : ∀ᵐ ω ∂P, ∀ x, g x ω = g' x ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Space d)
  have : Countable D := hDc.to_subtype
  have h : ∀ᵐ ω ∂P, ∀ x : D, g x ω = g' x ω :=
    ae_all_iff.2 fun x => (hg.ae_eq x).trans (hg'.ae_eq x).symm
  filter_upwards [h] with ω hω
  have heq := Continuous.ext_on hDd (hg.continuous ω) (hg'.continuous ω)
    fun x hx => hω ⟨x, hx⟩
  exact fun x => congrFun heq x

/-- Gaussian upper tail for the supremum of the coarse field on a fixed Euclidean ball. -/
theorem exists_ball_sup_tail (hg : IsCoarseVersion P W K g) (hW : IsWhiteNoise P W) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r t : ℝ), 0 ≤ r → 0 ≤ t →
      P {ω | ∃ x ∈ closedBall (0 : Space d) r,
        HigherDimLFPP.Osc.blockConst d L r + t < |g x ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (r ^ 2 * L)))) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  refine ⟨L, hL0, fun r t hr ht => ?_⟩
  have he : {ω | ∃ x ∈ closedBall (0 : Space d) r,
      HigherDimLFPP.Osc.blockConst d L r + t < |g x ω|} =ᵐ[P]
      {ω | ∃ x ∈ closedBall (0 : Space d) r,
      HigherDimLFPP.Osc.blockConst d L r + t < |g x ω - g 0 ω|} := by
    filter_upwards [hg.ae_zero hW] with ω hω
    simp only [hω, sub_zero, Pi.zero_apply]
  rw [measure_congr he]
  simpa using HigherDimLQGMetric.wns_block_tail hW hg.continuous hg.ae_eq
    (a := 1) zero_lt_one hL0 (hL ⟨1, zero_lt_one⟩) 0 hr ht

theorem exists_compact_sup_tail (hg : IsCoarseVersion P W K g) (hW : IsWhiteNoise P W)
    {V : Set (Space d)} (hV : IsCompact V) :
    ∃ (L r : ℝ), 0 ≤ L ∧ 0 ≤ r ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | ∃ x ∈ V, HigherDimLFPP.Osc.blockConst d L r + t < |g x ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (r ^ 2 * L)))) := by
  obtain ⟨L, hL0, hL⟩ := hg.exists_ball_sup_tail hW
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1 hV.isBounded
  refine ⟨L, max r 0, hL0, le_max_right _ _, fun t ht => ?_⟩
  refine le_trans (measure_mono ?_) (hL (max r 0) t (le_max_right _ _) ht)
  rintro ω ⟨x, hx, hxt⟩
  exact ⟨x, closedBall_subset_closedBall (le_max_left _ _) (hr hx), hxt⟩

end IsCoarseVersion

end PositiveQMetric
