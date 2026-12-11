import Mathlib

/-!
# The Markov operator of a kernel on `L²` of an invariant law (block I, abstract layer)

For a Markov kernel `K` on `E` and a `K`-invariant probability law `μ` (`Kernel.Invariant K μ`, i.e. `μ.bind K = μ`), the operator
`Kf(x) = ∫ f dK_x` is a contraction of `L²(μ)` (Jensen and invariance). This file builds it as a continuous linear map
`markovL2 K μ hK : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` and proves the facts used for T6's Lemma 7.1 in the form of Remark 7.4.a:

* `markovL2_norm_le`: `‖K‖ ≤ 1`, so von Neumann's mean ergodic theorem (blueprint T5 Theorem 6.K; Mathlib's
  `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`) applies to it;
* `ae_eq_const_of_markovL2_eq`: if every bounded measurable `K`-harmonic function is `μ`-a.e. constant (T5 Proposition 6.6(a)), then
  so is every `L²` fixed point (the variance of `f(η₁)` given `η₀` vanishes, and `arctan ∘ f` is bounded harmonic);
* `tendsto_birkhoffAverage_markovL2`: the Birkhoff averages of a mean-zero `f` tend to `0` in `L²`.

Ruling G11: only von Neumann's mean theorem is used; there is no pointwise ergodic theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Environment

variable {E : Type*} [MeasurableSpace E]

/-- The Markov operator `Kf(x) = ∫ f dK_x` (Bochner integral; `0` where `f` is not `K_x`-integrable). -/
noncomputable def markovOp (K : Kernel E E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f y ∂(K x)

lemma stronglyMeasurable_markovOp (K : Kernel E E) {f : E → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (markovOp K f) :=
  hf.integral_kernel

lemma measurable_markovOp (K : Kernel E E) {f : E → ℝ} (hf : Measurable f) : Measurable (markovOp K f) :=
  (stronglyMeasurable_markovOp K hf.stronglyMeasurable).measurable

/-- Invariance in integrated form: `∫∫ F dK_x dμ = ∫ F dμ`. -/
lemma lintegral_lintegral_kernel {K : Kernel E E} {μ : Measure E} (hK : K.Invariant μ) {F : E → ℝ≥0∞}
    (hF : AEMeasurable F μ) : ∫⁻ x, ∫⁻ y, F y ∂(K x) ∂μ = ∫⁻ y, F y ∂μ := by
  have h := hK.def
  have hF' : AEMeasurable F (μ.bind K) := by rw [h]; exact hF
  rw [← Measure.lintegral_bind K.measurable.aemeasurable hF', h]

/-- A `μ`-a.e. property holds `K_x`-a.e. for `μ`-a.e. `x`. -/
lemma ae_ae_of_invariant {K : Kernel E E} {μ : Measure E} (hK : K.Invariant μ) {p : E → Prop}
    (hp : ∀ᵐ y ∂μ, p y) : ∀ᵐ x ∂μ, ∀ᵐ y ∂(K x), p y := by
  have h := hK.def
  rw [← h] at hp
  exact Measure.ae_ae_of_ae_bind K.measurable.aemeasurable hp

/-- `Kf` depends only on the `μ`-class of `f`. -/
lemma markovOp_congr_ae {K : Kernel E E} {μ : Measure E} (hK : K.Invariant μ) {f g : E → ℝ} (hfg : f =ᵐ[μ] g) :
    markovOp K f =ᵐ[μ] markovOp K g := by
  filter_upwards [ae_ae_of_invariant hK hfg] with x hx
  exact integral_congr_ae hx

/-- Jensen, pointwise: `‖Kf(x)‖² ≤ K(‖f‖²)(x)`. -/
lemma enorm_markovOp_sq_le (K : Kernel E E) [IsMarkovKernel K] (f : E → ℝ) (x : E)
    (hf : AEStronglyMeasurable f (K x)) : ‖markovOp K f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) := by
  have h1 : ‖markovOp K f x‖ₑ ≤ eLpNorm f 2 (K x) := by
    calc ‖markovOp K f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂(K x) := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm f 1 (K x) := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm f 2 (K x) * (K x) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf
      _ = eLpNorm f 2 (K x) := by simp
  have h2 : eLpNorm f 2 (K x) = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x)) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    norm_num
  calc ‖markovOp K f x‖ₑ ^ (2 : ℝ) ≤ (eLpNorm f 2 (K x)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) := by
      rw [h2, ← ENNReal.rpow_mul]
      norm_num


section L2

variable {K : Kernel E E} [IsMarkovKernel K] {μ : Measure E}

lemma lintegral_enorm_markovOp_sq_le (hK : K.Invariant μ) {f : E → ℝ} (hf : StronglyMeasurable f) :
    ∫⁻ x, ‖markovOp K f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ :=
  calc ∫⁻ x, ‖markovOp K f x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) ∂μ :=
        lintegral_mono fun x => enorm_markovOp_sq_le K f x hf.aestronglyMeasurable
    _ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_lintegral_kernel hK (hf.measurable.enorm.pow_const _).aemeasurable

lemma eLpNorm_two_eq (f : E → ℝ) (ν : Measure E) :
    eLpNorm f 2 ν = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num

lemma eLpNorm_markovOp_le (hK : K.Invariant μ) {f : E → ℝ} (hf : StronglyMeasurable f) :
    eLpNorm (markovOp K f) 2 μ ≤ eLpNorm f 2 μ := by
  rw [eLpNorm_two_eq, eLpNorm_two_eq]
  exact ENNReal.rpow_le_rpow (lintegral_enorm_markovOp_sq_le hK hf) (by norm_num)

lemma memLp_markovOp (hK : K.Invariant μ) {f : E → ℝ} (hf : StronglyMeasurable f) (hf2 : MemLp f 2 μ) :
    MemLp (markovOp K f) 2 μ :=
  ⟨(stronglyMeasurable_markovOp K hf).aestronglyMeasurable, (eLpNorm_markovOp_le hK hf).trans_lt hf2.2⟩

omit [IsMarkovKernel K] in
/-- An `L²(μ)` function is in `L²(K_x)` for `μ`-a.e. `x`. -/
lemma ae_memLp_kernel (hK : K.Invariant μ) {f : E → ℝ} (hf : StronglyMeasurable f) (hf2 : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, MemLp f 2 (K x) := by
  have hmeas : Measurable fun x => ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) :=
    (hf.measurable.enorm.pow_const _).lintegral_kernel
  have hfin : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) ∂μ < ∞ := by
    rw [lintegral_lintegral_kernel hK (hf.measurable.enorm.pow_const _).aemeasurable]
    have h2 := hf2.2
    rw [eLpNorm_two_eq] at h2
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc] at h2
    norm_num at h2
  filter_upwards [ae_lt_top hmeas hfin.ne] with x hx
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_two_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne

lemma ae_integrable_kernel (hK : K.Invariant μ) {f : E → ℝ} (hf : StronglyMeasurable f) (hf2 : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Integrable f (K x) := by
  filter_upwards [ae_memLp_kernel hK hf hf2] with x hx
  exact hx.integrable (by norm_num)

lemma markovOp_add_ae (hK : K.Invariant μ) {f g : E → ℝ} (hf : StronglyMeasurable f) (hf2 : MemLp f 2 μ)
    (hg : StronglyMeasurable g) (hg2 : MemLp g 2 μ) :
    markovOp K (f + g) =ᵐ[μ] markovOp K f + markovOp K g := by
  filter_upwards [ae_integrable_kernel hK hf hf2, ae_integrable_kernel hK hg hg2] with x hfx hgx
  simp only [markovOp, Pi.add_apply]
  exact integral_add hfx hgx

omit [IsMarkovKernel K] in
lemma markovOp_smul (c : ℝ) (f : E → ℝ) : markovOp K (c • f) = c • markovOp K f := by
  ext x
  simp only [markovOp, Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

variable (hK : K.Invariant μ)

/-- The Markov operator as a contraction of `L²(μ)`. -/
noncomputable def markovL2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_markovOp hK (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := MemLp.coeFn_toLp (memLp_markovOp hK (Lp.stronglyMeasurable (f + g)) (Lp.memLp (f + g)))
        have h2 := MemLp.coeFn_toLp (memLp_markovOp hK (Lp.stronglyMeasurable f) (Lp.memLp f))
        have h3 := MemLp.coeFn_toLp (memLp_markovOp hK (Lp.stronglyMeasurable g) (Lp.memLp g))
        have h4 := Lp.coeFn_add ((memLp_markovOp hK (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _)
          ((memLp_markovOp hK (Lp.stronglyMeasurable g) (Lp.memLp g)).toLp _)
        have h5 := markovOp_congr_ae hK (Lp.coeFn_add f g) (K := K)
        have h6 := markovOp_add_ae hK (Lp.stronglyMeasurable f) (Lp.memLp f) (Lp.stronglyMeasurable g) (Lp.memLp g)
        filter_upwards [h1, h2, h3, h4, h5, h6] with x e1 e2 e3 e4 e5 e6
        rw [e1, e4, Pi.add_apply, e2, e3, e5, e6]
        rfl
      map_smul' := fun c f => by
        apply Lp.ext
        have h1 := MemLp.coeFn_toLp (memLp_markovOp hK (Lp.stronglyMeasurable (c • f)) (Lp.memLp (c • f)))
        have h2 := MemLp.coeFn_toLp (memLp_markovOp hK (Lp.stronglyMeasurable f) (Lp.memLp f))
        have h4 := Lp.coeFn_smul c ((memLp_markovOp hK (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _)
        have h5 := markovOp_congr_ae hK (Lp.coeFn_smul c f) (K := K)
        filter_upwards [h1, h2, h4, h5] with x e1 e2 e4 e5
        rw [e1, RingHom.id_apply, e4, Pi.smul_apply, e2, e5, markovOp_smul]
        rfl }
    1 (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_markovOp_le hK (Lp.stronglyMeasurable f)))

lemma markovL2_ae_eq (f : Lp ℝ 2 μ) : markovL2 hK f =ᵐ[μ] markovOp K f :=
  MemLp.coeFn_toLp (memLp_markovOp hK (Lp.stronglyMeasurable f) (Lp.memLp f))

lemma markovL2_norm_le : ‖markovL2 hK‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma markovL2_iterate_ae_eq (f : Lp ℝ 2 μ) (n : ℕ) :
    (markovL2 hK)^[n] f =ᵐ[μ] (markovOp K)^[n] f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (markovL2_ae_eq hK _).trans (markovOp_congr_ae hK ih)

end L2


section Harmonic

variable {K : Kernel E E} [IsMarkovKernel K] {μ : Measure E}

/-- T5 Proposition 6.6(a) as a property of `(K, μ)`: every bounded measurable `K`-harmonic function is `μ`-a.e. constant. -/
def HarmonicConst (K : Kernel E E) (μ : Measure E) : Prop :=
  ∀ f : E → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∀ᵐ x ∂μ, markovOp K f x = f x) →
    ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c

/-- The variance of `f(η₁)` given `η₀` vanishes for an `L²` fixed point: `f(y) = f(x)` for `K_x`-a.e. `y`, for `μ`-a.e. `x`
(the first step of T5 Proposition 6.6(a)). -/
lemma ae_ae_eq_of_fixed (hK : K.Invariant μ) [IsProbabilityMeasure μ] {f : E → ℝ} (hf : StronglyMeasurable f)
    (hf2 : MemLp f 2 μ) (hfix : markovOp K f =ᵐ[μ] f) : ∀ᵐ x ∂μ, ∀ᵐ y ∂(K x), f y = f x := by
  set V : E → ℝ := fun x => ∫ y, (f y - f x) ^ 2 ∂(K x) with hVdef
  have hV : ∀ᵐ x ∂μ, V x = markovOp K (fun y => f y ^ 2) x - f x ^ 2 := by
    filter_upwards [ae_memLp_kernel hK hf hf2, hfix] with x hx hfx
    have hi : Integrable f (K x) := hx.integrable (by norm_num)
    have hi2 : Integrable (fun y => f y ^ 2) (K x) := hx.integrable_sq
    simp only [V, markovOp] at hfx ⊢
    have e : (fun y => (f y - f x) ^ 2) = fun y => f y ^ 2 - 2 * f x * f y + f x ^ 2 := by ext y; ring
    have h1 : Integrable (fun y => f y ^ 2 - 2 * f x * f y) (K x) := hi2.sub (hi.const_mul _)
    have h2 : Integrable (fun y => 2 * f x * f y) (K x) := hi.const_mul _
    rw [e, integral_add h1 (integrable_const _), integral_sub hi2 h2, integral_const_mul, hfx, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  -- `∫ K(f²) dμ = ∫ f² dμ`, through lower integrals.
  set G : E → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂(K x) with hGdef
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp (hf.measurable.pow_const 2)).lintegral_kernel
  have hGint : ∫⁻ x, G x ∂μ = ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ :=
    lintegral_lintegral_kernel hK (ENNReal.measurable_ofReal.comp (hf.measurable.pow_const 2)).aemeasurable
  have hf2int : Integrable (fun y => f y ^ 2) μ := hf2.integrable_sq
  have hfin : ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2int (Filter.Eventually.of_forall fun y => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hKG : ∀ x, markovOp K (fun y => f y ^ 2) x = (G x).toReal := fun x =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (hf.measurable.pow_const 2).aestronglyMeasurable
  have hKint : Integrable (markovOp K (fun y => f y ^ 2)) μ := by
    have : markovOp K (fun y => f y ^ 2) = fun x => (G x).toReal := funext hKG
    rw [this]
    exact integrable_toReal_of_lintegral_ne_top hGm.aemeasurable (by rw [hGint]; exact hfin)
  have hKeq : ∫ x, markovOp K (fun y => f y ^ 2) x ∂μ = ∫ y, f y ^ 2 ∂μ := by
    have : markovOp K (fun y => f y ^ 2) = fun x => (G x).toReal := funext hKG
    rw [this, integral_toReal hGm.aemeasurable (ae_lt_top hGm (by rw [hGint]; exact hfin)), hGint,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (hf.measurable.pow_const 2).aestronglyMeasurable]
  have hVint : Integrable V μ := (hKint.sub hf2int).congr (hV.mono fun x hx => hx.symm)
  have hV0 : ∫ x, V x ∂μ = 0 := by
    rw [integral_congr_ae hV, integral_sub hKint hf2int, hKeq, sub_self]
  have hVnn : 0 ≤ V := fun x => integral_nonneg fun y => sq_nonneg _
  have hVae : V =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hVnn hVint).1 hV0
  filter_upwards [hVae, ae_memLp_kernel hK hf hf2] with x hx hmem
  have hint : Integrable (fun y => (f y - f x) ^ 2) (K x) := (hmem.sub (memLp_const (f x))).integrable_sq
  have h0 := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y - f x)) hint).1 hx
  filter_upwards [h0] with y hy
  have : (f y - f x) ^ 2 = 0 := hy
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- An `L²` fixed point of the Markov operator is `μ`-a.e. constant, when bounded harmonic functions are (T5 Proposition 6.6(a)):
`arctan ∘ f` is bounded and harmonic. -/
theorem exists_ae_eq_const_of_fixed (hK : K.Invariant μ) [IsProbabilityMeasure μ] (hH : HarmonicConst K μ) {f : E → ℝ}
    (hf : StronglyMeasurable f) (hf2 : MemLp f 2 μ) (hfix : markovOp K f =ᵐ[μ] f) : ∃ c : ℝ, ∀ᵐ x ∂μ, f x = c := by
  have h := ae_ae_eq_of_fixed hK hf hf2 hfix
  obtain ⟨c, hc⟩ := hH (fun x => Real.arctan (f x)) (Real.continuous_arctan.measurable.comp hf.measurable)
    ⟨Real.pi / 2, fun x => abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩⟩ (by
      filter_upwards [h] with x hx
      have e : ∫ y, Real.arctan (f y) ∂(K x) = ∫ _y, Real.arctan (f x) ∂(K x) :=
        integral_congr_ae (hx.mono fun y hy => by simp only [hy])
      simp only [markovOp]
      rw [e]
      simp)
  exact ⟨Real.tan c, hc.mono fun x hx => by rw [← hx, Real.tan_arctan]⟩

variable (hK : K.Invariant μ)

theorem exists_ae_eq_const_of_markovL2_eq [IsProbabilityMeasure μ] (hH : HarmonicConst K μ) (f : Lp ℝ 2 μ)
    (hf : markovL2 hK f = f) : ∃ c : ℝ, ∀ᵐ x ∂μ, (f : E → ℝ) x = c := by
  refine exists_ae_eq_const_of_fixed hK hH (Lp.stronglyMeasurable f) (Lp.memLp f) ?_
  have := markovL2_ae_eq hK f
  rw [hf] at this
  exact this.symm

/-- Von Neumann's mean ergodic theorem for the Markov operator: the Birkhoff averages of a mean-zero `L²` function tend to `0`,
when bounded harmonic functions are constant. -/
theorem tendsto_birkhoffAverage_markovL2 [IsProbabilityMeasure μ] (hH : HarmonicConst K μ) (f : Lp ℝ 2 μ)
    (hf0 : ∫ x, (f : E → ℝ) x ∂μ = 0) :
    Tendsto (fun n => birkhoffAverage ℝ (markovL2 hK) _root_.id n f) atTop (𝓝 0) := by
  have h := (markovL2 hK).tendsto_birkhoffAverage_orthogonalProjection (markovL2_norm_le hK) f
  have hP : ((markovL2 hK).eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto f = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    have hu' : markovL2 hK u = u := hu
    obtain ⟨c, hc⟩ := exists_ae_eq_const_of_markovL2_eq hK hH u hu'
    rw [MeasureTheory.L2.inner_def]
    have : (fun a => inner ℝ ((u : E → ℝ) a) ((f : E → ℝ) a)) =ᵐ[μ] fun a => c * (f : E → ℝ) a := by
      filter_upwards [hc] with a ha
      rw [ha, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae this, integral_const_mul, hf0, mul_zero]
  rw [hP] at h
  simpa using h

end Harmonic

end GMCTilings.Environment
