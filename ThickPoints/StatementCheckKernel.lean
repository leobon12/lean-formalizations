import ThickPoints.StatementDefs
import HigherDimLFPP.Field.Version

/-!
# Checks of `StatementDefs.lean`: the bands of a kernel of Section 2

For every kernel `K` with `IsBandKernel K`, every white noise `W` and all real `s ≤ t`:

* `exists_isBand`, `exists_isBandSequence`: continuous versions of the bands exist, "We use continuous versions of finite bands";
* `isBand_ae_eq`: two versions are almost surely equal at all points at once;
* `covariance_isBand`: `E H_{s,t}(x) H_{s,t}(y) = C_{s,t}(x,y)`, the first equality in (2.2); `variance_isBand`: `E H_n(x)² = t_n = n log 2`, page 4;
* `isBand_self`: `H_{s,s} = 0`.

The library proves these facts for smooth kernels (`HigherDimLFPP.IsLFPPKernel`). Here `K` need not be continuous.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (scaleKernel bandKernel bandVec IsBandVersion autoCorr)
open scoped RealInnerProductSpace

namespace ThickPoints.ST

variable {d : ℕ} {K : Space d → ℝ}

theorem memLp_kernel (hK : IsBandKernel K) : MemLp K 2 volume := by
  refine (memLp_two_iff_integrable_sq hK.measurable.aestronglyMeasurable).2 ?_
  by_contra h
  have h1 := hK.norm_sq
  rw [integral_undef h] at h1
  exact zero_ne_one h1

theorem integrable_kernel_mul (hK : IsBandKernel K) (v : Space d) : Integrable fun y => K y * K (y + v) :=
  (memLp_kernel hK).integrable_mul ((memLp_kernel hK).comp_measurePreserving (measurePreserving_add_right volume v))

theorem overlap_zero (hK : IsBandKernel K) : overlap K 0 = 1 := by
  rw [← hK.norm_sq]; unfold overlap
  simp only [add_zero, sq]

/-- `2 (1 - q(v)) = ‖K(· + v) - K‖₂²`. -/
theorem two_mul_one_sub_overlap (hK : IsBandKernel K) (v : Space d) : 2 * (1 - overlap K v) = ∫ x, (K (x + v) - K x) ^ 2 := by
  have h1 : ∀ x, (K (x + v) - K x) ^ 2 = K (x + v) ^ 2 + K x ^ 2 - 2 * (K x * K (x + v)) := fun x => by ring
  have i1 : Integrable fun x => K x ^ 2 := (memLp_kernel hK).integrable_sq
  have i2 : Integrable fun x => K (x + v) ^ 2 := i1.comp_add_right v
  simp only [h1]
  have i3 : Integrable fun x => K (x + v) ^ 2 + K x ^ 2 := i2.add i1
  rw [integral_sub i3 ((integrable_kernel_mul hK v).const_mul 2), integral_add i2 i1, integral_const_mul, integral_add_right_eq_self (fun x => K x ^ 2) v, hK.norm_sq]
  unfold overlap; ring

theorem overlap_le_one (hK : IsBandKernel K) (v : Space d) : overlap K v ≤ 1 := by
  have h1 : 0 ≤ ∫ x, (K (x + v) - K x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [← two_mul_one_sub_overlap hK v] at h1; linarith

theorem overlap_nonneg (hK : IsBandKernel K) (v : Space d) : 0 ≤ overlap K v := integral_nonneg fun _ => mul_nonneg (hK.nonneg _) (hK.nonneg _)

/-! ### Square integrability -/

theorem integrable_scaleKernel_mul (hK : IsBandKernel K) {t : ℝ} (ht : 0 < t) (z w : Space d) : Integrable fun y => scaleKernel K t (z - y) * scaleKernel K t (w - y) := by
  have h : ∀ u : Space d, MemLp (fun y => scaleKernel K t (u - y)) 2 volume := fun u => by
    refine MemLp.const_mul ?_ _
    have hi : Integrable fun y => K (t⁻¹ • (u - y)) ^ 2 := ((memLp_kernel hK).integrable_sq.comp_smul (inv_ne_zero ht.ne')).comp_sub_left u
    exact (memLp_two_iff_integrable_sq (hK.measurable.comp ((measurable_const.sub measurable_id).const_smul t⁻¹)).aestronglyMeasurable).2 hi
  exact (h z).integrable_mul (h w)

theorem measurable_bandKernel (hK : IsBandKernel K) (a b : ℝ) (z : Space d) : Measurable (bandKernel K a b z) := by
  rw [HigherDimLFPP.bandKernel_eq_indicator]
  refine Measurable.indicator ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
  unfold scaleKernel
  exact (measurable_fst.pow_const _).mul (hK.measurable.comp (measurable_fst.inv.smul (measurable_const.sub measurable_snd)))

/-- The integrand of a band is square integrable, so `HigherDimLFPP.bandVec` is not its default value `0`. -/
theorem memLp_bandKernel (hK : IsBandKernel K) {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Space d) : MemLp (bandKernel K a b z) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_bandKernel hK a b z).aestronglyMeasurable).2 ?_
  have e : ∀ p : ℝ × Space d, bandKernel K a b z p ^ 2 = (Ioo a b).indicator (fun t => scaleKernel K t (z - p.2) * scaleKernel K t (z - p.2)) p.1 := fun p => by
    rw [sq, HigherDimLFPP.bandKernel_mul_apply, max_self, min_self]
  rw [show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integrable_prod_iff ((measurable_bandKernel hK a b z).pow_const 2).aestronglyMeasurable]
  simp only [e]
  constructor
  · refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Ioo a b
    · simp only [indicator_of_mem ht]; exact integrable_scaleKernel_mul hK (ha.trans ht.1) z z
    · simp only [indicator_of_notMem ht]; exact integrable_zero _ _ _
  · have hval : (fun t => ∫ y, ‖(Ioo a b).indicator (fun t => scaleKernel K t (z - y) * scaleKernel K t (z - y)) t‖) = (Ioo a b).indicator fun t => t⁻¹ := by
      funext t
      by_cases ht : t ∈ Ioo a b
      · simp only [indicator_of_mem ht, Real.norm_of_nonneg (mul_self_nonneg _)]
        rw [HigherDimLFPP.integral_scaleKernel_mul (ha.trans ht.1), sub_self, smul_zero, show autoCorr K 0 = 1 from overlap_zero hK, one_div]
      · simp only [indicator_of_notMem ht, norm_zero, integral_zero]
    rw [hval, integrable_indicator_iff measurableSet_Ioo]
    exact HigherDimLFPP.integrableOn_inv_Ioo ha b

/-! ### Covariances -/

theorem coeFn_bandVec (hK : IsBandKernel K) {a : ℝ} (ha : 0 < a) (b : ℝ) (z : Space d) : (bandVec K a b z : ℝ × Space d → ℝ) =ᵐ[volume] bandKernel K a b z := by
  rw [bandVec, dite_eq_left (memLp_bandKernel hK ha b z)]
  exact MemLp.coeFn_toLp _

theorem slice (a b : ℝ) (ha : 0 < a) (z w : Space d) (t : ℝ) : ∫ y : Space d, bandKernel K a b z (t, y) * bandKernel K a b w (t, y) = (Ioo a b).indicator (fun t => overlap K (t⁻¹ • (z - w)) / t) t := by
  simp only [HigherDimLFPP.bandKernel_mul_apply, max_self, min_self]
  by_cases ht : t ∈ Ioo a b
  · simp only [indicator_of_mem ht]; exact HigherDimLFPP.integral_scaleKernel_mul (ha.trans ht.1) z w
  · simp only [indicator_of_notMem ht, integral_zero]

/-- The integrand in (2.2) is integrable. -/
theorem integrableOn_overlap (hK : IsBandKernel K) {a : ℝ} (ha : 0 < a) (b : ℝ) (z w : Space d) : IntegrableOn (fun t => overlap K (t⁻¹ • (z - w)) / t) (Ioo a b) := by
  have h := ((memLp_bandKernel hK ha b z).integrable_mul (memLp_bandKernel hK ha b w)).integral_prod_left (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space d)))
  rw [← integrable_indicator_iff measurableSet_Ioo]
  exact h.congr (Eventually.of_forall fun t => slice a b ha z w t)

theorem inner_bandVec (hK : IsBandKernel K) {a : ℝ} (ha : 0 < a) (b : ℝ) (z w : Space d) : ⟪bandVec K a b z, bandVec K a b w⟫ = ∫ t in Ioo a b, overlap K (t⁻¹ • (z - w)) / t := by
  have h1 : ⟪bandVec K a b z, bandVec K a b w⟫ = ∫ p, bandKernel K a b z p * bandKernel K a b w p := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bandVec hK ha b z, coeFn_bandVec hK ha b w] with p h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, mul_comm, RCLike.re_to_real]
  have h2 : Integrable (fun p => bandKernel K a b z p * bandKernel K a b w p) (volume.prod volume) := (memLp_bandKernel hK ha b z).integrable_mul (memLp_bandKernel hK ha b w)
  rw [h1, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, integral_prod _ h2]
  simp only [slice a b ha z w]
  rw [integral_indicator measurableSet_Ioo]

/-- The increments of a band, from (2.1). -/
theorem exists_norm_sub_sq_le (hK : IsBandKernel K) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ ν c : ℝ, 0 < ν ∧ 0 ≤ c ∧ ∀ z w : Space d, ‖bandVec K a b z - bandVec K a b w‖ ^ 2 ≤ c * ‖z - w‖ ^ (2 * ν) := by
  obtain ⟨ν, C, hν, -, hC⟩ := hK.modulus
  refine ⟨ν, max C 0 * (a⁻¹) ^ (2 * ν) * a⁻¹ * volume.real (Ioo a b), hν, by positivity, fun z w => ?_⟩
  have h1 : ‖bandVec K a b z - bandVec K a b w‖ ^ 2 = ∫ t in Ioo a b, 2 * (1 - overlap K (t⁻¹ • (z - w))) / t := by
    have e : ∀ t : ℝ, 2 * (1 - overlap K (t⁻¹ • (z - w))) / t = 2 * t⁻¹ - 2 * (overlap K (t⁻¹ • (z - w)) / t) := fun t => by ring
    simp only [e]
    rw [integral_sub ((HigherDimLFPP.integrableOn_inv_Ioo ha b).const_mul 2) ((integrableOn_overlap hK ha b z w).const_mul 2), integral_const_mul, integral_const_mul, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_bandVec hK ha, inner_bandVec hK ha, inner_bandVec hK ha]
    simp only [sub_self, smul_zero, overlap_zero hK, one_div]
    ring
  rw [h1]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo a b) (f := fun t => 2 * (1 - overlap K (t⁻¹ • (z - w))) / t)
    (C := max C 0 * (a⁻¹) ^ (2 * ν) * a⁻¹ * ‖z - w‖ ^ (2 * ν)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) fun t ht => ?_
  · refine (le_abs_self _).trans (h2.trans_eq ?_); ring
  · have ht0 : 0 < t := ha.trans ht.1
    have h3 : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha ht.1.le
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (overlap_le_one hK _))) ht0.le), two_mul_one_sub_overlap hK, div_eq_mul_inv]
    have h4 : ∫ x, (K (x + t⁻¹ • (z - w)) - K x) ^ 2 ≤ max C 0 * ((a⁻¹) ^ (2 * ν) * ‖z - w‖ ^ (2 * ν)) := by
      refine (hC _).trans (mul_le_mul (le_max_left _ _) ((min_le_right _ _).trans ?_) (le_min zero_le_one (by positivity)) (le_max_right _ _))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), Real.mul_rpow (inv_nonneg.2 ht0.le) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (inv_nonneg.2 ht0.le) h3 (by positivity)) (by positivity)
    refine (mul_le_mul h4 h3 (inv_nonneg.2 ht0.le) (by positivity)).trans_eq ?_
    ring

/-! ### Versions -/

section Version
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- **Continuous versions of the bands exist**, for every kernel of Section 2 and every white noise. -/
theorem exists_isBand (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (s t : ℝ) : ∃ H : Space d → Ω → ℝ, IsBand P W K s t H := by
  have ha : (0 : ℝ) < 2 ^ (-t) := Real.rpow_pos_of_pos two_pos _
  set a : ℝ := 2 ^ (-t)
  set b : ℝ := 2 ^ (-s)
  obtain ⟨ν, c, hν, hc0, hc⟩ := exists_norm_sub_sq_le hK ha b
  obtain ⟨m, hm⟩ := exists_nat_gt ((d : ℝ) / (2 * ν))
  have hmd : (d : ℝ) < 2 * ν * m := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hmd; simp only [Nat.cast_zero, mul_zero] at hmd; exact absurd hmd (not_lt.2 (Nat.cast_nonneg d))
    · exact h
  set Z : (Fin d → ℝ) → Ω → ℝ := fun q => W (bandVec K a b (WithLp.toLp 2 q)) with hZ
  set M : ℝ := QuantumZipper.gaussianAbsMoment (2 * m) with hM
  have hM0 : 0 ≤ M := QuantumZipper.gaussianAbsMoment_nonneg _
  have hmom : ∀ R : ℕ, ∃ A, 0 ≤ A ∧ QuantumZipper.KolmG.MomentBoundG Z P (2 * m) (2 * ν * m) A R := by
    intro R
    refine ⟨(c * (√d) ^ (2 * ν)) ^ m * M, by positivity, fun q _ q' _ => ?_⟩
    have hlaw := hW.hasLaw_sub (bandVec K a b (WithLp.toLp 2 q)) (bandVec K a b (WithLp.toLp 2 q'))
    have hE := QuantumZipper.KolmG.lintegral_pow_two_mul_of_map_eq (P := P) ((hW.measurable _).sub (hW.measurable _)) m hlaw.map_eq
    simp only [Pi.sub_apply] at hE
    simp only [hZ]
    rw [hE, Real.coe_toNNReal _ (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hc (WithLp.toLp 2 q) (WithLp.toLp 2 q')
    rw [← WithLp.toLp_sub] at h1
    have h2 : ‖(WithLp.toLp 2 (q - q') : Space d)‖ ≤ √d * ‖q - q'‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact HigherDimLFPP.norm_toLp_sq_le_dim_mul (q - q')
    have h3 : ‖bandVec K a b (WithLp.toLp 2 q) - bandVec K a b (WithLp.toLp 2 q')‖ ^ 2 ≤ c * (√d) ^ (2 * ν) * ‖q - q'‖ ^ (2 * ν) := by
      refine h1.trans ?_
      rw [mul_assoc, ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h2 (by positivity)) hc0
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h3 m) hM0).trans_eq ?_
    rw [mul_pow, Real.rpow_mul (norm_nonneg _) (2 * ν) m, Real.rpow_natCast]
    ring
  obtain ⟨Y, hYc, hYm, hYZ⟩ := LQGMetric.WhiteNoise.exists_meas_continuous_modification_N (P := P) (Z := Z) (fun q => hW.measurable _) (p := 2 * m) (by omega) hmd hmom
  refine ⟨fun z ω => Y (WithLp.ofLp z) ω, ⟨fun ω => (hYc ω).comp (PiLp.continuous_ofLp 2 _), fun z => hYm _, fun z => ?_⟩⟩
  have h := hYZ (WithLp.ofLp z)
  simp only [hZ, WithLp.toLp_ofLp] at h
  exact h

theorem exists_isBandSequence (hK : IsBandKernel K) (hW : IsWhiteNoise P W) : ∃ H : ℕ → Space d → Ω → ℝ, IsBandSequence P W K H := by
  choose H hH using fun n : ℕ => exists_isBand hK hW 0 (n : ℝ)
  exact ⟨H, hH⟩

/-- Two versions of a band are almost surely the same function. -/
theorem isBand_ae_eq {s t : ℝ} {H H' : Space d → Ω → ℝ} (h : IsBand P W K s t H) (h' : IsBand P W K s t H') : ∀ᵐ ω ∂P, ∀ x, H x ω = H' x ω :=
  HigherDimLFPP.IsBandVersion.ae_eq_forall h h'

/-- **`E H_{s,t}(x) H_{s,t}(y) = C_{s,t}(x,y)`**, (2.2). -/
theorem covariance_isBand (hK : IsBandKernel K) (hW : IsWhiteNoise P W) {s t : ℝ} {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H) (x y : Space d) : cov[H x, H y; P] = bandCov K s t x y := by
  have h1 : cov[H x, H y; P] = cov[W (bandVec K (2 ^ (-t)) (2 ^ (-s)) x), W (bandVec K (2 ^ (-t)) (2 ^ (-s)) y); P] := by
    unfold covariance
    rw [integral_congr_ae (hH.ae_eq x), integral_congr_ae (hH.ae_eq y)]
    refine integral_congr_ae ?_
    filter_upwards [hH.ae_eq x, hH.ae_eq y] with ω h1 h2
    rw [h1, h2]
  rw [h1, hW.cov_eq, inner_bandVec hK (Real.rpow_pos_of_pos two_pos _)]
  rfl

/-- **`C_n(x,x) = t_n = n log 2`**, page 4. -/
theorem bandCov_self (hK : IsBandKernel K) {s t : ℝ} (hst : s ≤ t) (x : Space d) : bandCov K s t x x = (t - s) * Real.log 2 := by
  have h1 : (0 : ℝ) < 2 ^ (-t) := Real.rpow_pos_of_pos two_pos _
  have h2 : (0 : ℝ) < 2 ^ (-s) := Real.rpow_pos_of_pos two_pos _
  have h3 : (2 : ℝ) ^ (-t) ≤ 2 ^ (-s) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hst)
  unfold bandCov
  simp only [sub_self, smul_zero, overlap_zero hK, one_div]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h3, integral_inv_of_pos h1 h2, Real.log_div h2.ne' h1.ne', Real.log_rpow two_pos, Real.log_rpow two_pos]
  ring

/-- `H_{s,s} = 0`; in particular `A_0 = 0` and `a_0 = 0`. -/
theorem isBand_self {s : ℝ} {H : Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hK : IsBandKernel K) (hH : IsBand P W K s s H) (x : Space d) : H x =ᵐ[P] 0 := by
  have h0 : ‖bandVec K ((2 : ℝ) ^ (-s)) (2 ^ (-s)) x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_bandVec hK (Real.rpow_pos_of_pos two_pos _), Ioo_self, Measure.restrict_empty, integral_zero_measure]
  have h1 : bandVec K ((2 : ℝ) ^ (-s)) (2 ^ (-s)) x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  have h2 := hW.hasLaw_single (0 : WhiteNoiseIndex d)
  rw [norm_zero, zero_pow two_ne_zero, Real.toNNReal_zero, gaussianReal_zero_var] at h2
  have h3 := hH.ae_eq x
  rw [h1] at h3
  have h4 : ∀ᵐ r ∂(P.map (W 0)), r = 0 := by rw [h2.map_eq, ae_dirac_eq]; rfl
  exact h3.trans (ae_of_ae_map (hW.measurable 0).aemeasurable h4)

end Version

end ThickPoints.ST
