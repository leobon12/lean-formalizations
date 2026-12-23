import NonposCharge.Proofs.S13ResOrth

/-!
# `h_s - Ψ_s * h` is almost orthogonal to the late residual fields (for Lemma 13.1(c))

`abs_inner_le`: `|⟨e_{s,x}, v⟩| ≤ δ_s(T) |v|` for `v` in the span of the `e_{t,y}`, `t ≥ T ≥ s`, with `δ_s(T) → 0` as `T → ∞` (`tendsto_del`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace ComplexConjugate NNReal

namespace NonposCharge.Proofs.S13Res

theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ a, f a * g a ∂μ) ^ 2 ≤ (∫ a, f a ^ 2 ∂μ) * ∫ a, g a ^ 2 ∂μ := by
  have hi : Integrable (fun a => f a * g a) μ := hf.integrable_mul hg
  have h : ∀ c : ℝ, 0 ≤ (∫ a, g a ^ 2 ∂μ) * (c * c) + (2 * ∫ a, f a * g a ∂μ) * c + ∫ a, f a ^ 2 ∂μ := by
    intro c
    have h1 : ∫ a, (f a + c * g a) ^ 2 ∂μ = (∫ a, g a ^ 2 ∂μ) * (c * c) + (2 * ∫ a, f a * g a ∂μ) * c + ∫ a, f a ^ 2 ∂μ := by
      have h2 : ∀ a, (f a + c * g a) ^ 2 = (g a ^ 2 * (c * c) + (2 * (f a * g a)) * c) + f a ^ 2 := fun a => by ring
      simp only [h2]
      have i1 : Integrable (fun a => g a ^ 2 * (c * c)) μ := hg.integrable_sq.mul_const _
      have i2 : Integrable (fun a => 2 * (f a * g a) * c) μ := (hi.const_mul 2).mul_const c
      have i3 : Integrable (fun a => g a ^ 2 * (c * c) + 2 * (f a * g a) * c) μ := i1.add i2
      rw [integral_add i3 hf.integrable_sq, integral_add i1 i2, integral_mul_const, integral_mul_const, integral_const_mul]
    rw [← h1]
    exact integral_nonneg fun a => sq_nonneg _
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- The vectors whose transform is `D k` with `D(u,ξ) = B(ξ)` for `u > 2^{-T}` and `∫ D k² du = 0`. -/
def IsLate (K : NoiseKernel d) (T : ℝ) (v : WhiteNoiseIndex d) : Prop :=
  ∃ (D : ℝ × Space d → ℂ) (B : Space d → ℂ), IsSpec v (fun p => D p * (kh K p : ℂ)) ∧ (∀ u ξ, (2 : ℝ) ^ (-T) < u → D (u, ξ) = B ξ) ∧
    ∀ ξ, ξ ≠ 0 → Integrable (fun u => D (u, ξ) * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ)) ∧ ∫ u, D (u, ξ) * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ) = 0

omit [NeZero d] in
theorem IsLate.add {T : ℝ} {v w : WhiteNoiseIndex d} (h : IsLate K T v) (h' : IsLate K T w) : IsLate K T (v + w) := by
  obtain ⟨D, B, h1, h2, h3⟩ := h
  obtain ⟨D', B', h1', h2', h3'⟩ := h'
  refine ⟨fun p => D p + D' p, fun ξ => B ξ + B' ξ, ?_, fun u ξ hu => ?_, fun ξ hξ => ?_⟩
  · have h := h1.add h1'
    simp only [← add_mul] at h
    exact h
  · beta_reduce; rw [h2 u ξ hu, h2' u ξ hu]
  · simp only [add_mul]
    exact ⟨(h3 ξ hξ).1.add (h3' ξ hξ).1, by rw [integral_add (h3 ξ hξ).1 (h3' ξ hξ).1, (h3 ξ hξ).2, (h3' ξ hξ).2, add_zero]⟩

omit [NeZero d] in
theorem IsLate.smul {T : ℝ} {v : WhiteNoiseIndex d} (h : IsLate K T v) (c : ℝ) : IsLate K T (c • v) := by
  obtain ⟨D, B, h1, h2, h3⟩ := h
  refine ⟨fun p => c * D p, fun ξ => c * B ξ, ?_, fun u ξ hu => ?_, fun ξ hξ => ?_⟩
  · have h := h1.smul c
    simp only [← mul_assoc] at h
    exact h
  · beta_reduce; rw [h2 u ξ hu]
  · simp only [mul_assoc]
    exact ⟨(h3 ξ hξ).1.const_mul _, by rw [integral_const_mul, (h3 ξ hξ).2, mul_zero]⟩

theorem isLate_evec (Ψ : ResidKernel K) {T : ℝ} {t : ℝ≥0} (ht : T ≤ t) (x : Space d) : IsLate K T (evec Ψ t x) := by
  refine ⟨fun p => (dt K t p : ℂ) * ex x p.2, fun ξ => ((1 - mt K t ξ : ℝ) : ℂ) * ex x ξ, isSpec_evec Ψ t x, fun u ξ hu => ?_, fun ξ hξ => ?_⟩
  · have h : (2 : ℝ) ^ (-(t : ℝ)) < u := lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hu
    beta_reduce
    rw [dt, ite_eq_left h]
  · have h : (fun u : ℝ => (dt K t (u, ξ) : ℂ) * ex x ξ * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ)) = fun u => ex x ξ * ((dt K t (u, ξ) * kh K (u, ξ) ^ 2 : ℝ) : ℂ) := by
      funext u; push_cast; ring
    beta_reduce
    rw [h]
    refine ⟨(integrable_dt K hξ t).ofReal.const_mul _, ?_⟩
    rw [integral_const_mul, integral_complex_ofReal, integral_dt K hξ, Complex.ofReal_zero, mul_zero]

theorem isLate_span (Ψ : ResidKernel K) (T : ℝ) {A : Set (WhiteNoiseIndex d)} (hA : ∀ v ∈ A, ∃ (t : ℝ≥0) (x : Space d), T ≤ t ∧ v = evec Ψ t x)
    {v : WhiteNoiseIndex d} (hv : v ∈ Submodule.span ℝ A) (hv0 : A.Nonempty) : IsLate K T v := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨t, x, ht, rfl⟩ := hA v hv; exact isLate_evec Ψ ht x
  | zero =>
    obtain ⟨v, hv⟩ := hv0
    obtain ⟨t, x, ht, rfl⟩ := hA v hv
    have := (isLate_evec Ψ ht x).smul 0
    rwa [zero_smul] at this
  | add v w _ _ h h' => exact h.add h'
  | smul c v _ h => exact h.smul c

/-- One frequency: `m_T |B|² Z ≤ (1 - m_T) ∫ |D|² k² du`. -/
theorem late_fibre {T : ℝ} {D : ℝ → ℂ} {B : ℂ} {ξ : Space d} (hξ : ξ ≠ 0) (hB : ∀ u, (2 : ℝ) ^ (-T) < u → D u = B)
    (hi : Integrable fun u => D u * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ)) (h0 : ∫ u, D u * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ) = 0)
    (hs : Integrable fun u => ‖D u‖ ^ 2 * kh K (u, ξ) ^ 2) :
    zx K ξ * mt K T ξ * ‖B‖ ^ 2 ≤ (1 - mt K T ξ) * ∫ u, ‖D u‖ ^ 2 * kh K (u, ξ) ^ 2 := by
  set a : ℝ := (2 : ℝ) ^ (-T)
  have hk := integrable_kh_sq K hξ
  have e1 : ∫ u in Ioi a, D u * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ) = B * ((zx K ξ * mt K T ξ : ℝ) : ℂ) := by
    rw [← setIntegral_kh_sq K hξ, ← integral_complex_ofReal, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hB u hu]
  have e2 : ∫ u in Ioi a, ‖D u‖ ^ 2 * kh K (u, ξ) ^ 2 = ‖B‖ ^ 2 * (zx K ξ * mt K T ξ) := by
    rw [← setIntegral_kh_sq K hξ, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hB u hu]
  have e3 : ∫ u in Iic a, kh K (u, ξ) ^ 2 = zx K ξ * (1 - mt K T ξ) := by
    have := intervalIntegral.integral_Iic_add_Ioi (b := a) hk.integrableOn hk.integrableOn
    rw [setIntegral_kh_sq K hξ, integral_kh_sq K hξ] at this
    linarith
  have e4 := intervalIntegral.integral_Iic_add_Ioi (b := a) hi.integrableOn hi.integrableOn
  rw [e1, h0] at e4
  have e5 := intervalIntegral.integral_Iic_add_Ioi (b := a) hs.integrableOn hs.integrableOn
  rw [e2] at e5
  have hZ := zx_nonneg K ξ
  have hm := mt_nonneg K T ξ
  have hm1 := mt_le_one K T ξ
  have hkm : AEStronglyMeasurable (fun u => |kh K (u, ξ)|) (volume.restrict (Iic a)) :=
    ((measurable_kh K).comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
  have hk2 : MemLp (fun u => |kh K (u, ξ)|) 2 (volume.restrict (Iic a)) :=
    (memLp_two_iff_integrable_sq hkm).2 (by simp only [sq_abs]; exact hk.integrableOn)
  have hD2 : MemLp (fun u => ‖D u‖ * |kh K (u, ξ)|) 2 (volume.restrict (Iic a)) := by
    refine (memLp_two_iff_integrable_sq ?_).2 (by simp only [mul_pow, sq_abs]; exact hs.integrableOn)
    have h1 := hs.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.restrict (s := Iic a)
    refine h1.congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [← mul_pow, Real.sqrt_sq_eq_abs, abs_mul, abs_norm]
  have cs := sq_integral_mul_le hD2 hk2
  have e6 : ‖B‖ * (zx K ξ * mt K T ξ) ≤ ∫ u in Iic a, ‖D u‖ * |kh K (u, ξ)| * |kh K (u, ξ)| := by
    have h1 : ‖B * ((zx K ξ * mt K T ξ : ℝ) : ℂ)‖ = ‖B‖ * (zx K ξ * mt K T ξ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hZ hm)]
    rw [← h1, ← norm_neg, ← eq_neg_of_add_eq_zero_left e4]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun u => ?_)))
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]; ring
  simp only [mul_pow, sq_abs] at cs
  rw [e3] at cs
  have e7 := (pow_le_pow_left₀ (by positivity) e6 2).trans cs
  set Q := ∫ u, ‖D u‖ ^ 2 * kh K (u, ξ) ^ 2
  set Q' := ∫ u in Iic a, ‖D u‖ ^ 2 * kh K (u, ξ) ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun u => by positivity
  rcases hZ.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]; exact mul_nonneg (by linarith) hQ
  have e8 : zx K ξ * (zx K ξ * mt K T ξ * ‖B‖ ^ 2) ≤ zx K ξ * ((1 - mt K T ξ) * Q) := by
    rw [← e5]
    nlinarith
  exact le_of_mul_le_mul_left e8 h

end NonposCharge.Proofs.S13Res
