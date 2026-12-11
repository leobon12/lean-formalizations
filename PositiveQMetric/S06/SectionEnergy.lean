import PositiveQMetric.S06.KernelBound
import HigherDimLFPP.Upper.RecordLaw
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform energy of signed section-kernel averages

Step SV-06.9 of the corrected blueprint. The logarithmic covariance estimate
comes from `KernelBound`; its singularity is integrated over coordinate levels.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace PositiveQMetric

/-- The scalar, rescaled form of the layer-cake bound
`HigherDimLFPP.FieldAux.lintegral_log_inv_le`. Its constant is the length of
the interval of radius `r`. No finite cutoff enters this estimate. -/
theorem s06_lintegral_posLog_div_abs_sub_le {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (max (Real.log (r / |s - t|)) 0) ≤
      ENNReal.ofReal (2 * r) := by
  have hm : Measurable fun t : ℝ => max (Real.log (r / |s - t|)) 0 := by
    fun_prop
  rw [lintegral_eq_lintegral_meas_lt (f := fun t : ℝ =>
    max (Real.log (r / |s - t|)) 0) volume
    (Eventually.of_forall fun t => le_max_right _ _) hm.aemeasurable]
  have hsub : ∀ u > (0 : ℝ),
      {t : ℝ | u < max (Real.log (r / |s - t|)) 0} ⊆
        Icc (s - r * Real.exp (-u)) (s + r * Real.exp (-u)) := by
    intro u hu t ht
    change u < max (Real.log (r / |s - t|)) 0 at ht
    have hlog : u < Real.log (r / |s - t|) := by
      simpa only [lt_max_iff, not_lt.2 hu.le, or_false] using ht
    have hd : 0 < |s - t| := by
      by_contra h
      have hz : |s - t| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
      simp only [hz, div_zero, Real.log_zero] at hlog
      exact (not_lt.2 hu.le) hlog
    have hdiv := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (div_pos hr hd)] at hdiv
    have hdist : |s - t| < r * Real.exp (-u) := by
      rw [Real.exp_neg]
      have hmul := (lt_div_iff₀ hd).1 hdiv
      exact (lt_div_iff₀ (Real.exp_pos u)).2 (by nlinarith)
    have hh := abs_lt.mp hdist
    constructor <;> linarith
  calc
    ∫⁻ u in Ioi 0, volume {t : ℝ | u < max (Real.log (r / |s - t|)) 0}
        ≤ ∫⁻ u in Ioi 0, ENNReal.ofReal (2 * r * Real.exp (-u)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
      calc
        volume {t : ℝ | u < max (Real.log (r / |s - t|)) 0}
            ≤ volume (Icc (s - r * Real.exp (-u)) (s + r * Real.exp (-u))) :=
          measure_mono (hsub u hu)
        _ = ENNReal.ofReal (2 * r * Real.exp (-u)) := by
          rw [Real.volume_Icc]
          congr 1
          ring
    _ = ENNReal.ofReal (∫ u in Ioi 0, (2 * r) * Real.exp (-u)) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_neg_Ioi 0).const_mul (2 * r))]
      exact Eventually.of_forall fun u => by positivity
    _ = ENNReal.ofReal (2 * r) := by
      rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- The logarithmic singularity is Bochner integrable, including at its
single exceptional point, where the real-valued expression is zero. -/
theorem s06_integrable_posLog_div_abs_sub {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Integrable (fun t : ℝ => max (Real.log (r / |s - t|)) 0) := by
  refine ⟨(show Measurable (fun t : ℝ =>
    max (Real.log (r / |s - t|)) 0) by fun_prop).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (show ∀ᵐ t : ℝ,
    0 ≤ max (Real.log (r / |s - t|)) 0 from
      Eventually.of_forall fun t => le_max_right _ _)]
  exact (s06_lintegral_posLog_div_abs_sub_le hr s).trans_lt ENNReal.ofReal_lt_top

/-- A row of the logarithmic majorant has mass at most `2r`, even if the
coordinate interval is larger than its support. -/
theorem s06_integral_posLog_div_abs_sub_le {r : ℝ} (hr : 0 < r)
    (a b s : ℝ) :
    ∫ t in Icc a b, max (Real.log (r / |s - t|)) 0 ≤ 2 * r := by
  have hi := s06_integrable_posLog_div_abs_sub hr s
  have hn : ∀ᵐ t : ℝ, 0 ≤ max (Real.log (r / |s - t|)) 0 :=
    Eventually.of_forall fun t => le_max_right _ _
  have hfull : ∫ t : ℝ, max (Real.log (r / |s - t|)) 0 ≤ 2 * r := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * r)).1
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact s06_lintegral_posLog_div_abs_sub_le hr s
  exact (setIntegral_le_integral hi hn).trans hfull

/-- Hilbert-space integration of the off-diagonal logarithmic estimate.
The diagonal is discarded only through `Measure.ae_ne`, using atomlessness
of Lebesgue measure. -/
theorem s06_norm_integral_sq_le_of_log_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H} {a b r C : ℝ} (hab : a < b) (hr : 0 < r) (hC : 0 ≤ C)
    (hf : IntegrableOn f (Icc a b))
    (hcov : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t →
      |inner ℝ (f s) (f t)| ≤ C * (1 + max (Real.log (r / |s - t|)) 0)) :
    ‖∫ t in Icc a b, f t‖ ^ 2 ≤ (b - a) * (C * ((b - a) + 2 * r)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hfi : Integrable f μ := hf
  have hlen : μ.real univ = b - a := by
    simp [μ, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hrow (s : ℝ) (hs : s ∈ Icc a b) :
      ∫ t, inner ℝ (f s) (f t) ∂μ ≤ C * ((b - a) + 2 * r) := by
    have hlog : Integrable (fun t => max (Real.log (r / |s - t|)) 0) μ :=
      (s06_integrable_posLog_div_abs_sub hr s).integrableOn
    have hmajor : Integrable (fun t => C *
        (1 + max (Real.log (r / |s - t|)) 0)) μ :=
      ((integrable_const (1 : ℝ)).add hlog).const_mul C
    calc
      ∫ t, inner ℝ (f s) (f t) ∂μ
          ≤ ∫ t, C * (1 + max (Real.log (r / |s - t|)) 0) ∂μ := by
        refine integral_mono_ae (hfi.const_inner (f s)) hmajor ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (volume.ae_ne s)] with t ht hts
        exact (le_abs_self _).trans (hcov s hs t ht hts.symm)
      _ = C * ((b - a) + ∫ t in Icc a b,
          max (Real.log (r / |s - t|)) 0) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hlog,
          integral_const, hlen, smul_eq_mul, mul_one]
      _ ≤ C * ((b - a) + 2 * r) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (s06_integral_posLog_div_abs_sub_le hr a b s)) hC
  have houter : Integrable (fun s => ∫ t, inner ℝ (f s) (f t) ∂μ) μ := by
    simp_rw [integral_inner (𝕜 := ℝ) hfi]
    exact hfi.inner_const _
  calc
    ‖∫ t in Icc a b, f t‖ ^ 2 =
        ∫ s, ∫ t, inner ℝ (f s) (f t) ∂μ ∂μ := by
      simp_rw [integral_inner (𝕜 := ℝ) hfi]
      rw [show (fun s => inner ℝ (f s) (∫ t, f t ∂μ)) =
        (fun s => inner ℝ (∫ t, f t ∂μ) (f s)) from
          funext fun s => real_inner_comm _ _]
      rw [integral_inner (𝕜 := ℝ) hfi, real_inner_self_eq_norm_sq]
    _ ≤ ∫ _s, C * ((b - a) + 2 * r) ∂μ := by
      refine integral_mono_ae houter (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hrow s hs
    _ = (b - a) * (C * ((b - a) + 2 * r)) := by
      rw [integral_const, hlen, smul_eq_mul]

/-- The literal white-noise kernel of `H_k(x) - H_m(z)`. -/
def s06_barrierKernel {d : ℕ} (K : NoiseKernel d) (m : ℕ) (z : Space d)
    (k : ℕ) (x : Space d) : WhiteNoiseIndex d :=
  bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x -
    bandVector K (dyadicScale (m : ℝ≥0)) ⟨1, zero_lt_one⟩ z

theorem s06_stronglyMeasurable_signed_barrierKernel
    {d : ℕ} (K : NoiseKernel d) (m : ℕ) (z : Space d)
    {x : ℝ → Space d} {k : ℝ → ℕ} {σ : ℝ → ℝ}
    (hx : Measurable x) (hk : Measurable k) (hσ : Measurable σ) :
    StronglyMeasurable (fun t => σ t • s06_barrierKernel K m z (k t) (x t)) := by
  have hu : StronglyMeasurable (fun p : Space d × ℕ =>
      bandVector K (dyadicScale (p.2 : ℝ≥0)) ⟨1, zero_lt_one⟩ p.1) := by
    apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun x (k : ℕ) => bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x)
    · intro k
      simpa only [bandVector_eq_bandVec] using
        HigherDimLFPP.Upper.continuous_bandVec K.2 (dyadicScale (k : ℝ≥0)).2 1
    · intro x
      exact StronglyMeasurable.of_discrete
  exact hσ.stronglyMeasurable.smul
    ((hu.comp_measurable (hx.prodMk hk)).sub stronglyMeasurable_const)

/-- Finite-cutoff integrability requires only a bounded scale choice and
bounded signs. Its norm bound may depend on the cutoff; the subsequent
energy estimate does not. Signs of absolute value at most one include the
source's signs and its optional zero choice. -/
theorem s06_integrableOn_signed_barrierKernel
    {d : ℕ} (K : NoiseKernel d) (m n : ℕ) (z : Space d)
    {x : ℝ → Space d} {k : ℝ → ℕ} {σ : ℝ → ℝ} {a b : ℝ}
    (hx : Measurable x) (hk : Measurable k) (hσ : Measurable σ)
    (hkn : ∀ t ∈ Icc a b, k t ≤ n) (hσ1 : ∀ t ∈ Icc a b, |σ t| ≤ 1) :
    IntegrableOn (fun t => σ t • s06_barrierKernel K m z (k t) (x t)) (Icc a b) := by
  have hband (i : ℕ) (u : Space d) :
      ‖bandVector K (dyadicScale (i : ℝ≥0)) ⟨1, zero_lt_one⟩ u‖ ≤
        Real.sqrt ((i : ℝ) * Real.log 2) := by
    have hh := HigherDimLFPP.Upper.norm_bandVec_le K.2
      (dyadicScale (i : ℝ≥0)).2 (dyadicScale_le_one _) u
    rw [← bandVector_eq_bandVec K (dyadicScale (i : ℝ≥0)) ⟨1, zero_lt_one⟩ u,
      log_inv_dyadicScale] at hh
    exact hh
  apply Integrable.of_bound
    (s06_stronglyMeasurable_signed_barrierKernel K m z hx hk hσ).aestronglyMeasurable
    (Real.sqrt ((n : ℝ) * Real.log 2) + Real.sqrt ((m : ℝ) * Real.log 2))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc
    ‖σ t • s06_barrierKernel K m z (k t) (x t)‖
        = |σ t| * ‖s06_barrierKernel K m z (k t) (x t)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖s06_barrierKernel K m z (k t) (x t)‖ := by
      exact mul_le_of_le_one_left (norm_nonneg _) (hσ1 t ht)
    _ ≤ ‖bandVector K (dyadicScale (k t : ℝ≥0)) ⟨1, zero_lt_one⟩ (x t)‖ +
        ‖bandVector K (dyadicScale (m : ℝ≥0)) ⟨1, zero_lt_one⟩ z‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((k t : ℝ) * Real.log 2) + Real.sqrt ((m : ℝ) * Real.log 2) :=
      add_le_add (hband _ _) (hband _ _)
    _ ≤ Real.sqrt ((n : ℝ) * Real.log 2) + Real.sqrt ((m : ℝ) * Real.log 2) := by
      gcongr
      exact_mod_cast hkn t ht

/-- Integrable Hilbert-valued functions have an integrable covariance on the
product measure. -/
theorem s06_integrable_inner_prod
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {μ : Measure ℝ} [SFinite μ] (hf : Integrable f μ) :
    Integrable (fun p : ℝ × ℝ => inner ℝ (f p.1) (f p.2)) (μ.prod μ) := by
  exact hf.op_fst_snd (by fun_prop)
    ⟨1, fun u v => by simpa using norm_inner_le_norm (𝕜 := ℝ) u v⟩ hf

/-- Absolute double-covariance bound, with the diagonal removed by
atomlessness rather than by assigning it an infinite logarithm. -/
theorem s06_integral_abs_inner_prod_le_of_log_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {a b r C : ℝ} (hab : a < b) (hr : 0 < r) (hC : 0 ≤ C)
    (hf : IntegrableOn f (Icc a b))
    (hcov : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t →
      |inner ℝ (f s) (f t)| ≤ C * (1 + max (Real.log (r / |s - t|)) 0)) :
    ∫ p : ℝ × ℝ, |inner ℝ (f p.1) (f p.2)|
        ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) ≤
      (b - a) * (C * ((b - a) + 2 * r)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hfi : Integrable f μ := hf
  have hlen : μ.real univ = b - a := by
    simp [μ, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hprod : Integrable (fun p : ℝ × ℝ => |inner ℝ (f p.1) (f p.2)|)
      (μ.prod μ) := (s06_integrable_inner_prod hfi).norm
  rw [integral_prod _ hprod]
  calc
    ∫ s, ∫ t, |inner ℝ (f s) (f t)| ∂μ ∂μ
        ≤ ∫ _s, C * ((b - a) + 2 * r) ∂μ := by
      refine integral_mono_ae hprod.integral_prod_left (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hlog : Integrable (fun t => max (Real.log (r / |s - t|)) 0) μ :=
        (s06_integrable_posLog_div_abs_sub hr s).integrableOn
      have hrowInt : Integrable (fun t => |inner ℝ (f s) (f t)|) μ := by
        simpa only [Real.norm_eq_abs] using (hfi.const_inner (𝕜 := ℝ) (f s)).norm
      calc
        ∫ t, |inner ℝ (f s) (f t)| ∂μ
            ≤ ∫ t, C * (1 + max (Real.log (r / |s - t|)) 0) ∂μ := by
          refine integral_mono_ae hrowInt
            (((integrable_const (1 : ℝ)).add hlog).const_mul C) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (volume.ae_ne s)] with t ht hts
          exact hcov s hs t ht hts.symm
        _ = C * ((b - a) + ∫ t in Icc a b,
            max (Real.log (r / |s - t|)) 0) := by
          rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hlog,
            integral_const, hlen, smul_eq_mul, mul_one]
        _ ≤ C * ((b - a) + 2 * r) := mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (s06_integral_posLog_div_abs_sub_le hr a b s)) hC
    _ = (b - a) * (C * ((b - a) + 2 * r)) := by
      rw [integral_const, hlen, smul_eq_mul]

/-- Coordinate sections separate distinct levels by at least their level
distance. This transports the spatial covariance bound to scalar levels. -/
theorem s06_signed_section_covariance_le
    {d : ℕ} (K : NoiseKernel d) {CW C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ (m k ℓ : ℕ), m ≤ k → m ≤ ℓ → ∀ (z x y : Space d),
      ‖x - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ)) →
      ‖y - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ)) → x ≠ y →
      |inner ℝ (s06_barrierKernel K m z k x) (s06_barrierKernel K m z ℓ y)| ≤
        C * (1 + max (Real.log ((2 : ℝ) ^ (-(m : ℝ)) / ‖x - y‖)) 0))
    (m : ℕ) (z : Space d) (j : Fin d)
    {x : ℝ → Space d} {k : ℝ → ℕ} {σ : ℝ → ℝ} {a b : ℝ}
    (hkm : ∀ t ∈ Icc a b, m ≤ k t)
    (hσ1 : ∀ t ∈ Icc a b, |σ t| ≤ 1)
    (hsection : ∀ t ∈ Icc a b, x t j = t)
    (htarget : ∀ t ∈ Icc a b, ‖x t - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t →
      |inner ℝ (σ s • s06_barrierKernel K m z (k s) (x s))
        (σ t • s06_barrierKernel K m z (k t) (x t))| ≤
          C * (1 + max (Real.log ((2 : ℝ) ^ (-(m : ℝ)) / |s - t|)) 0) := by
  intro s hs t ht hst
  have hxy : x s ≠ x t := by
    intro hh
    exact hst (by simpa only [hsection s hs, hsection t ht] using congrArg (fun u => u j) hh)
  have hd : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
  have hsep : |s - t| ≤ ‖x s - x t‖ := by
    simpa only [PiLp.sub_apply, hsection s hs, hsection t ht, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x s - x t) j)
  have hlog : Real.log ((2 : ℝ) ^ (-(m : ℝ)) / ‖x s - x t‖) ≤
      Real.log ((2 : ℝ) ^ (-(m : ℝ)) / |s - t|) := by
    apply Real.log_le_log (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (norm_pos_iff.mpr
      (sub_ne_zero.mpr hxy)))
    exact div_le_div_of_nonneg_left (by positivity) hd hsep
  have hh := hbound m (k s) (k t) (hkm s hs) (hkm t ht) z (x s) (x t)
    (htarget s hs) (htarget t ht) hxy
  calc
    |inner ℝ (σ s • s06_barrierKernel K m z (k s) (x s))
        (σ t • s06_barrierKernel K m z (k t) (x t))|
        = |σ s| * (|σ t| * |inner ℝ (s06_barrierKernel K m z (k s) (x s))
          (s06_barrierKernel K m z (k t) (x t))|) := by
      rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul]
    _ ≤ |inner ℝ (s06_barrierKernel K m z (k s) (x s))
        (s06_barrierKernel K m z (k t) (x t))| := by
      exact (mul_le_of_le_one_left (by positivity) (hσ1 s hs)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (hσ1 t ht))
    _ ≤ C * (1 + max (Real.log ((2 : ℝ) ^ (-(m : ℝ)) / ‖x s - x t‖)) 0) := hh
    _ ≤ C * (1 + max (Real.log ((2 : ℝ) ^ (-(m : ℝ)) / |s - t|)) 0) := by
      gcongr

/-- SV-06.9: a single constant bounds the energy of every measurable signed
section-kernel average. The scale choice may depend measurably on the level.
Only the lower interval-length comparison is needed, so the theorem applies
in particular to every interval with the blueprint's two-sided comparison.
The absolute double covariance is bounded as well as the averaged norm. -/
theorem s06_exists_signed_section_energy_bound
    {d : ℕ} (K : NoiseKernel d) {CW cI : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (z : Space d) (j : Fin d)
      (a b : ℝ) (x : ℝ → Space d) (k : ℝ → ℕ) (σ : ℝ → ℝ),
      Measurable x → Measurable k → Measurable σ →
      (∀ t ∈ Icc a b, m ≤ k t) → (∀ t ∈ Icc a b, k t ≤ n) →
      (∀ t ∈ Icc a b, |σ t| ≤ 1) →
      (∀ t ∈ Icc a b, x t j = t) →
      (∀ t ∈ Icc a b, ‖x t - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) →
      cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ b - a →
      let f := fun t => σ t • s06_barrierKernel K m z (k t) (x t)
      let μ := volume.restrict (Icc a b)
      Integrable f μ ∧
      Integrable (fun p : ℝ × ℝ => inner ℝ (f p.1) (f p.2)) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ, |inner ℝ (f p.1) (f p.2)| ∂(μ.prod μ)) ≤ C * (b - a) ^ 2 ∧
      ‖(b - a)⁻¹ • ∫ t, f t ∂μ‖ ^ 2 ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ := s06_exists_dyadic_kernel_bound K hCW
  refine ⟨C₀ * (1 + 2 / cI), by positivity, ?_⟩
  intro m n z j a b x k σ hx hk hσ hkm hkn hσ1 hsection htarget hlen
  dsimp only
  let r : ℝ := (2 : ℝ) ^ (-(m : ℝ))
  let L : ℝ := b - a
  let f := fun t => σ t • s06_barrierKernel K m z (k t) (x t)
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hL : 0 < L := (mul_pos hcI hr).trans_le hlen
  have hab : a < b := sub_pos.mp hL
  have hf : Integrable f μ := s06_integrableOn_signed_barrierKernel K m n z hx hk hσ hkn hσ1
  have hcov : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t →
      |inner ℝ (f s) (f t)| ≤ C₀ * (1 + max (Real.log (r / |s - t|)) 0) :=
    s06_signed_section_covariance_le K hC₀.le hbound m z j hkm hσ1 hsection htarget
  have hrad : 2 * r ≤ (2 / cI) * L := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hcI).2
    change cI * r ≤ L at hlen
    nlinarith
  have hfactor : L * (C₀ * (L + 2 * r)) ≤ (C₀ * (1 + 2 / cI)) * L ^ 2 := by
    calc
      L * (C₀ * (L + 2 * r)) ≤ L * (C₀ * (L + (2 / cI) * L)) := by
        gcongr
      _ = (C₀ * (1 + 2 / cI)) * L ^ 2 := by ring
  refine ⟨hf, s06_integrable_inner_prod hf, ?_, ?_⟩
  · exact (s06_integral_abs_inner_prod_le_of_log_bound hab hr hC₀.le hf hcov).trans hfactor
  · have hn := s06_norm_integral_sq_le_of_log_bound hab hr hC₀.le hf hcov
    change ‖L⁻¹ • ∫ t, f t ∂μ‖ ^ 2 ≤ C₀ * (1 + 2 / cI)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL, mul_pow, inv_pow, ← div_eq_inv_mul,
      div_le_iff₀ (sq_pos_of_pos hL)]
    exact hn.trans hfactor

/-- Orthogonal coarse restriction contracts the already averaged vector.
It therefore preserves every energy bound supplied by SV-06.9. -/
theorem s06_norm_orthogonalProjection_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] (A : H) {C : ℝ}
    (hA : ‖A‖ ^ 2 ≤ C) : ‖S.orthogonalProjectionOnto A‖ ^ 2 ≤ C := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (S.norm_orthogonalProjectionOnto_apply_le A) 2).trans hA

end PositiveQMetric
