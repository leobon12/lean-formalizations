import NonposCharge.Proofs.S13ResTail

/-!
# The decay of the correlations (for Lemma 13.1(c))

`abs_inner_le`: `|⟨e_{s,x}, v⟩| ≤ δ_s(T)^{1/2} |v|` for `v` in the span of the `e_{t,y}`, `t ≥ T ≥ s`, with `δ_s(T) → 0` as `T → ∞` (`tendsto_del`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace ComplexConjugate NNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- `δ_s(T)`. -/
def del (K : NoiseKernel d) (s T : ℝ) : ℝ := ∫ ξ : Space d, zx K ξ * mt K s ξ * (1 - mt K T ξ)

omit [NeZero d] in
theorem measurable_zx : Measurable (zx K) :=
  measurable_const.mul ((continuous_const_smul (2 * Real.pi)).norm.pow d).measurable.inv

theorem measurable_mt (t : ℝ) : Measurable (mt K t) :=
  ((continuous_residHat K).comp (continuous_const.mul (continuous_const_smul _).norm)).measurable

theorem del_integrand_nonneg (s T : ℝ) (ξ : Space d) : 0 ≤ zx K ξ * mt K s ξ * (1 - mt K T ξ) :=
  mul_nonneg (mul_nonneg (zx_nonneg K ξ) (mt_nonneg K s ξ)) (by linarith [mt_le_one K T ξ])

theorem del_integrand_le {s T : ℝ} (h : s ≤ T) (ξ : Space d) : ‖zx K ξ * mt K s ξ * (1 - mt K T ξ)‖ ≤ zx K ξ * mt K s ξ * (1 - mt K s ξ) := by
  rw [Real.norm_of_nonneg (del_integrand_nonneg s T ξ)]
  exact mul_le_mul_of_nonneg_left (by linarith [mt_mono K h ξ]) (mul_nonneg (zx_nonneg K ξ) (mt_nonneg K s ξ))

theorem measurable_del (s T : ℝ) : Measurable fun ξ : Space d => zx K ξ * mt K s ξ * (1 - mt K T ξ) :=
  (measurable_zx.mul (measurable_mt s)).mul (measurable_const.sub (measurable_mt T))

theorem integrable_del (Ψ : ResidKernel K) {s : ℝ≥0} {T : ℝ} (h : (s : ℝ) ≤ T) : Integrable fun ξ : Space d => zx K ξ * mt K s ξ * (1 - mt K T ξ) :=
  (integrable_zx_mt Ψ s).mono' (measurable_del _ _).aestronglyMeasurable (Eventually.of_forall (del_integrand_le h))

theorem tendsto_del (Ψ : ResidKernel K) (s : ℝ≥0) : Tendsto (del K s) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Space d))) (l := (atTop : Filter ℝ))
    (F := fun T ξ => zx K ξ * mt K s ξ * (1 - mt K T ξ)) (f := fun _ => 0) (fun ξ => zx K ξ * mt K s ξ * (1 - mt K s ξ))
    (Eventually.of_forall fun T => (measurable_del _ _).aestronglyMeasurable)
    ((eventually_ge_atTop (s : ℝ)).mono fun T hT => Eventually.of_forall (del_integrand_le hT)) (integrable_zx_mt Ψ s)
    (Eventually.of_forall fun ξ => by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mt (K := K) ξ)).const_mul (zx K ξ * mt K s ξ)
      rwa [sub_self, mul_zero] at this)
  rw [integral_zero] at h
  exact h

theorem abs_inner_le (Ψ : ResidKernel K) {s : ℝ≥0} {T : ℝ} (hs : (s : ℝ) ≤ T) (x : Space d) {v : WhiteNoiseIndex d} (hv : IsLate K T v) :
    |⟪evec Ψ s x, v⟫| ≤ √(del K s T) * ‖v‖ := by
  obtain ⟨D, B, h1, h2, h3⟩ := hv
  have h0 := isSpec_evec Ψ s x
  set Q : Space d → ℝ := fun ξ => ∫ u, ‖D (u, ξ)‖ ^ 2 * kh K (u, ξ) ^ 2 with hQ
  have e0 : ∀ p, (D p * (kh K p : ℂ) * conj (D p * (kh K p : ℂ))).re = ‖D p‖ ^ 2 * kh K p ^ 2 := fun p => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Complex.ofReal_re, mul_pow, Real.norm_eq_abs, sq_abs]
  have i0 : Integrable (fun p : ℝ × Space d => ‖D p‖ ^ 2 * kh K p ^ 2) (volume.prod volume) := by
    have : Integrable (fun p : ℝ × Space d => (D p * (kh K p : ℂ) * conj (D p * (kh K p : ℂ))).re) (volume.prod volume) := (h1.integrable h1).re
    simpa only [e0] using this
  have iQ : Integrable Q := i0.integral_prod_right
  have eQ : ∫ ξ, Q ξ = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, h1.inner_eq h1]
    have : (∫ p : ℝ × Space d, D p * (kh K p : ℂ) * conj (D p * (kh K p : ℂ)) ∂(volume.prod volume)).re =
        ∫ p : ℝ × Space d, (D p * (kh K p : ℂ) * conj (D p * (kh K p : ℂ))).re ∂(volume.prod volume) := (integral_re (h1.integrable h1)).symm
    rw [this]
    simp only [e0]
    rw [integral_prod_symm _ i0]
  have hQ0 : ∀ ξ, 0 ≤ Q ξ := fun ξ => integral_nonneg fun u => by positivity
  have key : ∀ᵐ ξ : Space d, ‖∫ u, (((if (2 : ℝ) ^ (-(s : ℝ)) < u then 1 else 0) - mt K s ξ : ℝ) : ℂ) * ex x ξ * (kh K (u, ξ) : ℂ) * conj (D (u, ξ) * (kh K (u, ξ) : ℂ))‖ ≤
      √(zx K ξ * mt K s ξ * (1 - mt K T ξ)) * √(Q ξ) := by
    filter_upwards [ae_ne_zero (d := d), i0.prod_left_ae] with ξ hξ hi
    obtain ⟨h4, h5⟩ := h3 ξ hξ
    have h6 := late_fibre hξ (fun u hu => h2 u ξ hu) h4 h5 hi
    have hle : ∀ u ∈ Ioi ((2 : ℝ) ^ (-(s : ℝ))), D (u, ξ) = B ξ := fun u hu =>
      h2 u ξ (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hu)
    have h7 : ∀ u, (((if (2 : ℝ) ^ (-(s : ℝ)) < u then 1 else 0) - mt K s ξ : ℝ) : ℂ) * ex x ξ * (kh K (u, ξ) : ℂ) * conj (D (u, ξ) * (kh K (u, ξ) : ℂ)) =
        (ex x ξ * conj (B ξ)) * (((Ioi ((2 : ℝ) ^ (-(s : ℝ)))).indicator (fun u => kh K (u, ξ) ^ 2) u : ℝ) : ℂ) -
          (ex x ξ * (mt K s ξ : ℂ)) * conj (D (u, ξ) * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ)) := by
      intro u
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      by_cases hu : (2 : ℝ) ^ (-(s : ℝ)) < u
      · rw [ite_eq_left hu, indicator_of_mem (mem_Ioi.2 hu), hle u hu]; push_cast; ring
      · rw [ite_eq_right hu, indicator_of_notMem (by simpa using hu)]; push_cast; ring
    have i1 : Integrable fun u => (((Ioi ((2 : ℝ) ^ (-(s : ℝ)))).indicator (fun u => kh K (u, ξ) ^ 2) u : ℝ) : ℂ) := ((integrable_kh_sq K hξ).indicator measurableSet_Ioi).ofReal
    have i2 : Integrable fun u => conj (D (u, ξ) * ((kh K (u, ξ) ^ 2 : ℝ) : ℂ)) := (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 h4
    simp only [h7]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_conj, h5, map_zero, mul_zero, sub_zero,
      integral_complex_ofReal, integral_indicator measurableSet_Ioi, setIntegral_kh_sq K hξ, norm_mul, norm_mul, norm_ex, one_mul, RCLike.norm_conj, Complex.norm_real,
      ← Real.sqrt_mul (del_integrand_nonneg _ _ ξ)]
    refine Real.le_sqrt_of_sq_le ?_
    have hZ := zx_nonneg K ξ
    have hm := mt_nonneg K s ξ
    have hm' := mt_mono K hs ξ
    rw [Real.norm_of_nonneg (mul_nonneg hZ hm)]
    calc (‖B ξ‖ * (zx K ξ * mt K s ξ)) ^ 2 = (zx K ξ * mt K s ξ) * (zx K ξ * mt K s ξ * ‖B ξ‖ ^ 2) := by ring
      _ ≤ (zx K ξ * mt K s ξ) * (zx K ξ * mt K T ξ * ‖B ξ‖ ^ 2) := by gcongr
      _ ≤ (zx K ξ * mt K s ξ) * ((1 - mt K T ξ) * Q ξ) := by gcongr
      _ = _ := by ring
  have m1 : MemLp (fun ξ : Space d => √(zx K ξ * mt K s ξ * (1 - mt K T ξ))) 2 := by
    refine (memLp_two_iff_integrable_sq (measurable_del _ _).sqrt.aestronglyMeasurable).2 ?_
    simp only [Real.sq_sqrt (del_integrand_nonneg _ _ _)]
    exact integrable_del Ψ hs
  have m2 : MemLp (fun ξ : Space d => √(Q ξ)) 2 := by
    refine (memLp_two_iff_integrable_sq iQ.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2 ?_
    simp only [Real.sq_sqrt (hQ0 _)]
    exact iQ
  have cs := sq_integral_mul_le m1 m2
  simp only [Real.sq_sqrt (hQ0 _), Real.sq_sqrt (del_integrand_nonneg _ _ _)] at cs
  rw [eQ] at cs
  rw [h0.inner_eq h1, integral_prod_symm _ (h0.integrable h1)]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_of_norm_le (m1.integrable_mul m2) key).trans ?_)
  have hd0 : 0 ≤ del K s T := integral_nonneg fun ξ => del_integrand_nonneg _ _ ξ
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hd0]
  exact Real.le_sqrt_of_sq_le cs

end NonposCharge.Proofs.S13Res
