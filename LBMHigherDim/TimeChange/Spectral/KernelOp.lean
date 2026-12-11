import Mathlib

/-!
# Integral operators of kernels on complex `L²` (Schur test; blueprint L2A, Lemma L2A.7(a), (b))

For a finite measure `ν` and a finite kernel `K` with row bound `K(x, ·)(α) ≤ M` and column bound
`∫ K(x, A) ν(dx) ≤ M ν(A)` (`IsSchurKernel K ν M`), `f ↦ (x ↦ ∫ f dK(x))` is a bounded operator on `L²(ν; ℂ)` of norm
`≤ M` (`kernelL2`). The construction follows GMCTilings' `markovL2` (`Environment/MarkovOperator.lean`), with Cauchy–Schwarz
for the finite measures `K(x, ·)` in place of Jensen and the column bound in place of invariance.

Also: `Lp.eq_of_forall_setIntegral_eq` (an `L²` class is determined by its integrals over measurable sets) and
`clm_ext_indicator` (two operators agreeing on indicators agree).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

variable {α : Type*} [MeasurableSpace α]

/-- Schur bounds of a kernel with respect to `ν`. -/
structure IsSchurKernel (K : Kernel α α) (ν : Measure α) (M : ℝ≥0) : Prop where
  row : ∀ x, K x univ ≤ M
  col : ∀ A, MeasurableSet A → ∫⁻ x, K x A ∂ν ≤ M * ν A

/-- `Kf(x) = ∫ f dK(x)` (Bochner integral; `0` where `f` is not `K x`-integrable). -/
noncomputable def kOp (K : Kernel α α) (f : α → ℂ) (x : α) : ℂ := ∫ y, f y ∂(K x)

section

variable {K : Kernel α α} {ν : Measure α} {M : ℝ≥0}

theorem IsSchurKernel.bind_le (hK : IsSchurKernel K ν M) : ν.bind K ≤ (M : ℝ≥0∞) • ν := by
  refine Measure.le_intro fun A hA _ => ?_
  rw [Measure.bind_apply hA K.aemeasurable, Measure.smul_apply, smul_eq_mul]
  exact hK.col A hA

/-- Column bound for functions: `∫ ∫ g dK(x) ν(dx) ≤ M ∫ g dν`. -/
theorem IsSchurKernel.lintegral_lintegral_le (hK : IsSchurKernel K ν M) {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, g y ∂(K x) ∂ν ≤ M * ∫⁻ y, g y ∂ν := by
  rw [← Measure.lintegral_bind K.aemeasurable hg.aemeasurable]
  calc ∫⁻ y, g y ∂(ν.bind K) ≤ ∫⁻ y, g y ∂((M : ℝ≥0∞) • ν) := lintegral_mono' hK.bind_le le_rfl
    _ = M * ∫⁻ y, g y ∂ν := lintegral_smul_measure _ _

/-- A `ν`-a.e. property holds `K x`-a.e. for `ν`-a.e. `x`. -/
theorem IsSchurKernel.ae_ae (hK : IsSchurKernel K ν M) {p : α → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂(K x), p y := by
  have hac : ν.bind K ≪ ν := Measure.absolutelyContinuous_of_le_smul hK.bind_le
  have h : ∀ᵐ y ∂(ν.bind K), p y := hac.ae_le hp
  exact Measure.ae_ae_of_ae_bind K.aemeasurable h

theorem eLpNorm_two_eq' {β : Type*} [MeasurableSpace β] (f : β → ℂ) (μ : Measure β) :
    eLpNorm f 2 μ = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num

/-- Cauchy–Schwarz for the finite measure `K x`: `|Kf(x)|² ≤ M ∫ |f|² dK(x)`. -/
theorem IsSchurKernel.enorm_kOp_sq_le (hK : IsSchurKernel K ν M) (f : α → ℂ) (x : α)
    (hf : AEStronglyMeasurable f (K x)) :
    ‖kOp K f x‖ₑ ^ (2 : ℝ) ≤ M * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) := by
  have h1 : ‖kOp K f x‖ₑ ≤ eLpNorm f 2 (K x) * (K x) univ ^ (1 / (2 : ℝ)) := by
    calc ‖kOp K f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ ∂(K x) := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm f 1 (K x) := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ eLpNorm f 2 (K x) * (K x) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf
      _ = eLpNorm f 2 (K x) * (K x) univ ^ (1 / (2 : ℝ)) := by norm_num
  calc ‖kOp K f x‖ₑ ^ (2 : ℝ) ≤ (eLpNorm f 2 (K x) * (K x) univ ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x)) * (K x) univ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_two_eq', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ M * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) := by rw [mul_comm]; gcongr; exact hK.row x

theorem IsSchurKernel.lintegral_enorm_kOp_sq_le (hK : IsSchurKernel K ν M) {f : α → ℂ} (hf : StronglyMeasurable f) :
    ∫⁻ x, ‖kOp K f x‖ₑ ^ (2 : ℝ) ∂ν ≤ (M : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν := by
  calc ∫⁻ x, ‖kOp K f x‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ x, M * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) ∂ν :=
        lintegral_mono fun x => hK.enorm_kOp_sq_le f x hf.aestronglyMeasurable
    _ = M * ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) ∂ν :=
        lintegral_const_mul _ (hf.measurable.enorm.pow_const _).lintegral_kernel
    _ ≤ M * (M * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) := by
        gcongr; exact hK.lintegral_lintegral_le (hf.measurable.enorm.pow_const _)
    _ = (M : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν := by
        rw [← mul_assoc, ← sq, ENNReal.rpow_two]

theorem IsSchurKernel.eLpNorm_kOp_le (hK : IsSchurKernel K ν M) {f : α → ℂ} (hf : StronglyMeasurable f) :
    eLpNorm (kOp K f) 2 ν ≤ M * eLpNorm f 2 ν := by
  rw [eLpNorm_two_eq', eLpNorm_two_eq']
  calc (∫⁻ x, ‖kOp K f x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) ≤
        ((M : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow (hK.lintegral_enorm_kOp_sq_le hf) (by norm_num)
    _ = M * (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

theorem stronglyMeasurable_kOp [IsSFiniteKernel K] {f : α → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (kOp K f) :=
  hf.integral_kernel

theorem IsSchurKernel.memLp_kOp [IsSFiniteKernel K] (hK : IsSchurKernel K ν M) {f : α → ℂ}
    (hf : StronglyMeasurable f) (hf2 : MemLp f 2 ν) : MemLp (kOp K f) 2 ν :=
  ⟨(stronglyMeasurable_kOp hf).aestronglyMeasurable,
    (hK.eLpNorm_kOp_le hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf2.2)⟩

theorem IsSchurKernel.ae_memLp_kernel (hK : IsSchurKernel K ν M) {f : α → ℂ} (hf : StronglyMeasurable f)
    (hf2 : MemLp f 2 ν) : ∀ᵐ x ∂ν, MemLp f 2 (K x) := by
  have hmeas : Measurable fun x => ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) :=
    (hf.measurable.enorm.pow_const _).lintegral_kernel
  have hfin : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(K x) ∂ν < ∞ := by
    refine (hK.lintegral_lintegral_le (hf.measurable.enorm.pow_const _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
    have h2 := hf2.2
    rw [eLpNorm_two_eq'] at h2
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc] at h2
    norm_num at h2
  filter_upwards [ae_lt_top hmeas hfin.ne] with x hx
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_two_eq']
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne

theorem IsSchurKernel.ae_integrable_kernel [IsFiniteKernel K] (hK : IsSchurKernel K ν M) {f : α → ℂ}
    (hf : StronglyMeasurable f) (hf2 : MemLp f 2 ν) : ∀ᵐ x ∂ν, Integrable f (K x) := by
  filter_upwards [hK.ae_memLp_kernel hf hf2] with x hx
  exact hx.integrable (by norm_num)

theorem IsSchurKernel.kOp_congr_ae (hK : IsSchurKernel K ν M) {f g : α → ℂ} (hfg : f =ᵐ[ν] g) :
    kOp K f =ᵐ[ν] kOp K g := by
  filter_upwards [hK.ae_ae hfg] with x hx
  exact integral_congr_ae hx

theorem IsSchurKernel.kOp_add_ae [IsFiniteKernel K] (hK : IsSchurKernel K ν M) {f g : α → ℂ}
    (hf : StronglyMeasurable f) (hf2 : MemLp f 2 ν) (hg : StronglyMeasurable g) (hg2 : MemLp g 2 ν) :
    kOp K (f + g) =ᵐ[ν] kOp K f + kOp K g := by
  filter_upwards [hK.ae_integrable_kernel hf hf2, hK.ae_integrable_kernel hg hg2] with x hfx hgx
  simp only [kOp, Pi.add_apply]
  exact integral_add hfx hgx

theorem kOp_smul (c : ℂ) (f : α → ℂ) : kOp K (c • f) = c • kOp K f := by
  ext x
  simp only [kOp, Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

end

section L2

variable {K : Kernel α α} [IsFiniteKernel K] {ν : Measure α} {M : ℝ≥0} (hK : IsSchurKernel K ν M)

/-- **The integral operator of `K` on `L²(ν; ℂ)`** (Schur test), of norm `≤ M`. -/
noncomputable def kernelL2 : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (hK.memLp_kOp (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := MemLp.coeFn_toLp (hK.memLp_kOp (Lp.stronglyMeasurable (f + g)) (Lp.memLp (f + g)))
        have h2 := MemLp.coeFn_toLp (hK.memLp_kOp (Lp.stronglyMeasurable f) (Lp.memLp f))
        have h3 := MemLp.coeFn_toLp (hK.memLp_kOp (Lp.stronglyMeasurable g) (Lp.memLp g))
        have h4 := Lp.coeFn_add ((hK.memLp_kOp (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _)
          ((hK.memLp_kOp (Lp.stronglyMeasurable g) (Lp.memLp g)).toLp _)
        have h5 := hK.kOp_congr_ae (Lp.coeFn_add f g)
        have h6 := hK.kOp_add_ae (Lp.stronglyMeasurable f) (Lp.memLp f) (Lp.stronglyMeasurable g) (Lp.memLp g)
        filter_upwards [h1, h2, h3, h4, h5, h6] with x e1 e2 e3 e4 e5 e6
        rw [e1, e4, Pi.add_apply, e2, e3, e5, e6]
        rfl
      map_smul' := fun c f => by
        apply Lp.ext
        have h1 := MemLp.coeFn_toLp (hK.memLp_kOp (Lp.stronglyMeasurable (c • f)) (Lp.memLp (c • f)))
        have h2 := MemLp.coeFn_toLp (hK.memLp_kOp (Lp.stronglyMeasurable f) (Lp.memLp f))
        have h4 := Lp.coeFn_smul c ((hK.memLp_kOp (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _)
        have h5 := hK.kOp_congr_ae (Lp.coeFn_smul c f)
        filter_upwards [h1, h2, h4, h5] with x e1 e2 e4 e5
        rw [e1, RingHom.id_apply, e4, Pi.smul_apply, e2, e5, kOp_smul]
        rfl }
    M (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      calc (eLpNorm (kOp K f) 2 ν).toReal ≤ ((M : ℝ≥0∞) * eLpNorm f 2 ν).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp f).2.ne)
              (hK.eLpNorm_kOp_le (Lp.stronglyMeasurable f))
        _ = M * (eLpNorm f 2 ν).toReal := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

theorem kernelL2_ae_eq (f : Lp ℂ 2 ν) : kernelL2 hK f =ᵐ[ν] kOp K f :=
  MemLp.coeFn_toLp (hK.memLp_kOp (Lp.stronglyMeasurable f) (Lp.memLp f))

theorem kernelL2_norm_le : ‖kernelL2 hK‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ M.coe_nonneg _

/-- On a concrete representative: `K[g] = [x ↦ ∫ g dK(x)]` a.e. -/
theorem kernelL2_toLp_ae_eq {g : α → ℂ} (hg : MemLp g 2 ν) : kernelL2 hK (hg.toLp g) =ᵐ[ν] kOp K g :=
  (kernelL2_ae_eq hK _).trans (hK.kOp_congr_ae (MemLp.coeFn_toLp hg))

end L2

/-! ### `L²` classes are determined by set integrals; operators by their values on indicators -/

section Ext

variable {ν : Measure α} [IsFiniteMeasure ν]

theorem Lp.eq_of_forall_setIntegral_eq {u v : Lp ℂ 2 ν}
    (h : ∀ B, MeasurableSet B → ∫ x in B, u x ∂ν = ∫ x in B, v x ∂ν) : u = v := by
  have hu : Integrable u ν := (Lp.memLp u).integrable (by norm_num)
  have hv : Integrable v ν := (Lp.memLp v).integrable (by norm_num)
  exact Lp.ext (ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun B _ _ => hu.integrableOn)
    (fun B _ _ => hv.integrableOn) fun B hB _ => h B hB)

omit [IsFiniteMeasure ν] in
theorem indicatorConstLp_eq_smul {A : Set α} (hA : MeasurableSet A) (hνA : ν A ≠ ∞) (c : ℂ) :
    indicatorConstLp 2 hA hνA c = c • indicatorConstLp 2 hA hνA (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hνA) (c := c),
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hνA) (c := (1 : ℂ)),
    Lp.coeFn_smul c (indicatorConstLp 2 hA hνA (1 : ℂ))] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Two bounded operators on `L²(ν; ℂ)` that agree on the indicators of measurable sets are equal. -/
theorem clm_ext_indicator {T S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}
    (h : ∀ A (hA : MeasurableSet A), T (indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ)) =
      S (indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ))) : T = S := by
  ext1 f
  refine Lp.induction (p := 2) (by norm_num) (fun f => T f = S f) ?_ ?_ ?_ f
  · intro c A hA _
    rw [Lp.simpleFunc.coe_indicatorConst, indicatorConstLp_eq_smul, map_smul, map_smul, h A hA]
  · intro f g _ _ _ hf hg
    rw [map_add, map_add, hf, hg]
  · exact isClosed_eq T.continuous S.continuous

end Ext

end LBMHigherDim.Spectral
