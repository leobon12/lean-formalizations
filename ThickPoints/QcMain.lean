import ThickPoints.QcKernel
import ThickPoints.QcFourier

/-! Step M3, part 3: the theorem. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff ComplexConjugate

namespace ThickPoints.Qc

variable {m : ℕ} {r : ℝ} {k : Space m → ℝ}

/-- Division: a smooth function with compact support is a combination of the transforms of the mixtures. -/
lemma exists_division (hr : 0 < r) (hr1 : r < 1) (hk : Continuous k) (hc : HasCompactSupport k) (h0 : ∫ x, k x ≠ 0)
    (F : 𝓢(Space m, ℂ)) (hF : HasCompactSupport F) :
    ∃ (n : ℕ) (β : Fin n → ℝ → ℝ) (ψ : Fin n → 𝓢(Space m, ℂ)), (∀ a, Continuous (β a)) ∧
      ∀ ζ, ∑ a, ψ a ζ * 𝓕 (fun y => (kap r k (β a) y : ℂ)) ζ = F ζ := by
  choose B hB hBne using fun ζ => exists_kap_ne hr hr1 hk hc h0 ζ
  have hsm := fun ζ => contDiff_fourier_kap hr hk hc (hB ζ)
  obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover (fun ζ => {η | 𝓕 (fun y => (kap r k (B ζ) y : ℂ)) η ≠ 0})
    (fun ζ => isOpen_ne_fun (hsm ζ).continuous continuous_const) fun η _ => mem_iUnion.2 ⟨η, hBne η⟩
  let e := t.equivFin.symm
  let K : Fin t.card → Space m → ℂ := fun a => 𝓕 fun y => (kap r k (B (e a)) y : ℂ)
  have hK : ∀ a, ContDiff ℝ ∞ (K a) := fun a => hsm (e a)
  let Q : Space m → ℂ := fun ζ => ∑ a, conj (K a ζ) * K a ζ
  have hQd : ContDiff ℝ ∞ Q := ContDiff.sum fun a _ => (Complex.conjCLE.contDiff.comp (hK a)).mul (hK a)
  have hQ : ∀ ζ ∈ tsupport F, Q ζ ≠ 0 := fun ζ hζ => by
    obtain ⟨η, hη, hne⟩ := by simpa using ht hζ
    have hq : Q ζ = ((∑ a, Complex.normSq (K a ζ) : ℝ) : ℂ) := by
      simp only [Q, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rw [hq]
    refine Complex.ofReal_ne_zero.2 (Finset.sum_pos' (fun a _ => Complex.normSq_nonneg _) ⟨e.symm ⟨η, hη⟩, Finset.mem_univ _, ?_⟩).ne'
    refine Complex.normSq_pos.2 ?_
    simpa [K] using hne
  let f : Fin t.card → Space m → ℂ := fun a ζ => F ζ * (conj (K a ζ) * (Q ζ)⁻¹)
  have hfs : ∀ a, HasCompactSupport (f a) := fun a => hF.mul_right
  have hfd : ∀ a, ContDiff ℝ ∞ (f a) := fun a => by
    refine contDiff_iff_contDiffAt.2 fun ζ => ?_
    by_cases hζ : ζ ∈ tsupport F
    · exact F.smooth'.contDiffAt.mul ((Complex.conjCLE.contDiff.comp (hK a)).contDiffAt.mul (hQd.contDiffAt.inv (hQ ζ hζ)))
    · have h : f a =ᶠ[𝓝 ζ] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hζ] with η hη
        simp [f, hη]
      exact contDiffAt_const.congr_of_eventuallyEq h
  refine ⟨t.card, fun a => B (e a), fun a => (hfs a).toSchwartzMap (hfd a), fun a => hB _, fun ζ => ?_⟩
  change ∑ a, F ζ * (conj (K a ζ) * (Q ζ)⁻¹) * K a ζ = F ζ
  by_cases hζ : F ζ = 0
  · simp [hζ]
  have h1 : ∀ a, F ζ * (conj (K a ζ) * (Q ζ)⁻¹) * K a ζ = F ζ * (Q ζ)⁻¹ * (conj (K a ζ) * K a ζ) := fun a => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum, mul_assoc]
  change F ζ * ((Q ζ)⁻¹ * Q ζ) = F ζ
  rw [inv_mul_cancel₀ (hQ ζ (subset_tsupport _ hζ)), mul_one]

/-- The real part of a Schwartz function. -/
def rePart (f : 𝓢(Space m, ℂ)) : 𝓢(Space m, ℝ) := f.postcompCLM Complex.reCLM

@[simp] lemma rePart_apply (f : 𝓢(Space m, ℂ)) (x : Space m) : rePart f x = (f x).re := rfl

/-- The mixture as a sum of convolutions. -/
lemma mix_eq (hr : 0 < r) (hr1 : r < 1) (hk : Continuous k) (hc : HasCompactSupport k) {n : ℕ} {β : Fin n → ℝ → ℝ}
    (hβ : ∀ a, Continuous (β a)) (χ : Fin n → 𝓢(Space m, ℝ)) (x : Space m) :
    mix r k β χ x = ∑ a, ∫ y, kap r k (β a) y * χ a (x - y) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := integral_kap (g := fun y => (χ a (x - y) : ℂ)) hr hr1.le hk hc (hβ a)
    (Complex.continuous_ofReal.comp ((χ a).continuous.comp (by fun_prop)))
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, intervalIntegral.integral_ofReal, Complex.ofReal_inj] at h
  rw [h]
  simp only [mul_comm]

/-- **M3, strong form**: `k` need not be even, `m = 0` is allowed, and `φ` is a Schwartz function. -/
theorem exists_mix (hr : 0 < r) (hr1 : r < 1) (hk : Continuous k) (hc : HasCompactSupport k) (h0 : ∫ x, k x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (β : Fin n → ℝ → ℝ) (χ : Fin n → 𝓢(Space m, ℝ)) (φ : 𝓢(Space m, ℝ)), (∀ a, Continuous (β a)) ∧
      mix r k β χ = φ ∧ ∫ x, φ x = 1 ∧ ∫ x, |φ x| * min 1 (‖x‖ ^ (1 / 2 : ℝ)) ≤ ε := by
  obtain ⟨F, hF, hF0, hFε⟩ := exists_bump (m := m) hε
  obtain ⟨n, β, ψ, hβ, hψ⟩ := exists_division hr hr1 hk hc h0 F hF
  refine ⟨n, β, fun a => rePart (𝓕⁻ (ψ a)), rePart (𝓕⁻ F), hβ, ?_, ?_, ?_⟩
  · funext x
    have hκc := fun a => continuous_kap hr hk (hβ a)
    have hκs := fun a => compact_kap (β := β a) hr hc
    have hκ : ∀ a, Integrable fun y => (kap r k (β a) y : ℂ) := fun a =>
      ((hκc a).integrable_of_hasCompactSupport (hκs a)).ofReal
    have hI : ∀ a, Integrable fun y => (kap r k (β a) y : ℂ) * (𝓕⁻ (ψ a)) (x - y) := fun a =>
      Continuous.integrable_of_hasCompactSupport
        ((Complex.continuous_ofReal.comp (hκc a)).mul ((𝓕⁻ (ψ a)).continuous.comp (by fun_prop)))
        ((hκs a).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).mul_right
    have hJ : ∀ a, Integrable fun ζ =>
        Complex.exp (((2 * Real.pi * ⟪ζ, x⟫ : ℝ) : ℂ) * Complex.I) • (ψ a ζ * 𝓕 (fun y => (kap r k (β a) y : ℂ)) ζ) := fun a => by
      have hb : ∀ ζ, ‖𝓕 (fun y => (kap r k (β a) y : ℂ)) ζ‖ ≤ ∫ y, ‖(kap r k (β a) y : ℂ)‖ := fun ζ =>
        VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      have hcF := (contDiff_fourier_kap hr hk hc (hβ a)).continuous
      refine ((ψ a).integrable.norm.mul_const (∫ y, ‖(kap r k (β a) y : ℂ)‖)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ζ => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hb ζ) (norm_nonneg _)
    rw [mix_eq hr hr1 hk hc hβ]
    calc ∑ a, ∫ y, kap r k (β a) y * (rePart (𝓕⁻ (ψ a))) (x - y)
        = ∑ a, (∫ y, (kap r k (β a) y : ℂ) * (𝓕⁻ (ψ a)) (x - y)).re := Finset.sum_congr rfl fun a _ => by
          have h := integral_re (hI a)
          simp only [RCLike.re_to_complex] at h
          rw [← h]
          simp
      _ = (∑ a, 𝓕⁻ (fun ζ => ψ a ζ * 𝓕 (fun y => (kap r k (β a) y : ℂ)) ζ) x).re := by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [conv_fourierInv _ (hκ a)]
      _ = rePart (𝓕⁻ F) x := by
          rw [rePart_apply, SchwartzMap.fourierInv_coe]
          simp only [Real.fourierInv_eq']
          rw [← integral_finsetSum _ fun a _ => hJ a]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [← Finset.smul_sum, hψ]
  · have h := integral_re (SchwartzMap.integrable (μ := volume) (𝓕⁻ F))
    simp only [RCLike.re_to_complex] at h
    simp only [rePart_apply]
    rw [h, integral_fourierInv, hF0, Complex.one_re]
  · have hw : Continuous fun x : Space m => min 1 (‖x‖ ^ (1 / 2 : ℝ)) :=
      continuous_const.min (continuous_norm.rpow_const fun _ => Or.inr (by norm_num))
    have hw0 : ∀ x : Space m, 0 ≤ min 1 (‖x‖ ^ (1 / 2 : ℝ)) := fun x => le_min zero_le_one (by positivity)
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (hw0 x)) ?_
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (hw0 x))) hFε
    refine (𝓕⁻ F).integrable.norm.mono' ((𝓕⁻ F).continuous.norm.mul hw).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw0 x))]
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)

lemma mix_eq_Ioo (hr1 : r < 1) {n : ℕ} (β : Fin n → ℝ → ℝ) (χ : Fin n → 𝓢(Space m, ℝ)) (x : Space m) :
    mix r k β χ x = ∑ a, ∫ s in Ioo r 1, β a s * ∫ y, χ a (x - y) * k (s⁻¹ • y) :=
  Finset.sum_congr rfl fun a _ => by rw [intervalIntegral.integral_of_le hr1.le, integral_Ioc_eq_integral_Ioo]

/-- M3 without evenness of `k`, for every `m`, with a Schwartz function `φ`. -/
theorem strong_M3 (hr : 0 < r) (hr1 : r < 1) (hk : Continuous k) (hc : HasCompactSupport k) (h0 : ∫ x, k x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : ℕ) (β : Fin J → ℝ → ℝ) (χ : Fin J → 𝓢(Space m, ℝ)), (∀ a, Continuous (β a)) ∧ ∃ φ : 𝓢(Space m, ℝ),
      (∀ x, φ x = ∑ a, ∫ s in Ioo r 1, β a s * ∫ y, χ a (x - y) * k (s⁻¹ • y)) ∧ ∫ x, φ x = 1 ∧ ∫ x, |φ x| * min 1 (√‖x‖) ≤ ε := by
  obtain ⟨n, β, χ, φ, hβ, hφ, h1, h2⟩ := exists_mix hr hr1 hk hc h0 hε
  refine ⟨n, β, χ, hβ, φ, fun x => ?_, h1, ?_⟩
  · rw [← mix_eq_Ioo hr1, hφ]
  · simpa only [Real.sqrt_eq_rpow] using h2

/-- **M3**. -/
theorem main_M3 : StM3 := by
  intro m r k _ hr hr1 hk hc _ h0 ε hε
  obtain ⟨J, β, χ, hβ, φ, hφ, h1, h2⟩ := strong_M3 hr hr1 hk hc h0 hε
  exact ⟨J, β, χ, hβ, φ, hφ, φ.integrable, h1, h2⟩

end ThickPoints.Qc
