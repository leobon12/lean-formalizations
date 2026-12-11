import LBMHigherDim.TimeChange.Spectral.Resolvent
import LBMHigherDim.TimeChange.Spectral.Iterated
import LBMHigherDim.TimeChange.Spectral.KernelOp
import LBMHigherDim.TimeChange.Spectral.Calculus

/-!
# The Green operator of the killed process on `L²(B(0,R), µ; ℂ)` (blueprint L2A, Lemma L2A.7)

`HasGreenIdentity κ µ` is Lemma L2A.4 for a Markov family of paths: `E_x ∫_0^{e_D(X)} h(X_t) dt = ∫ G_R(x,y) h(y) µ(dy)`.
Under it (and `µ ∈ 𝒦_pb`), with `ν = µ|_{B(0,R)}`:

* the Green kernel `greenKernel µ R` and the resolvent kernels `tintKernel κ R e_λ` satisfy the Schur bounds with the constant
  `M_R` (`exists_isSchur_greenKernel`, `isSchur_resKernel`);
* `greenL2`, `resL2`: the operators `G`, `G_λ` on `L²(ν; ℂ)` (Lemma L2A.7(a), (b));
* `greenL2_eq_add`, `greenL2_eq_add'`: `G = G_λ + λ G G_λ = G_λ + λ G_λ G` (Lemma L2A.7(b));
* `isSelfAdjoint_greenL2` (symmetry of `G_R`), `inv_one_add_greenL2` (Lemma L2A.7(c)),
  `spectrum_greenL2_nonneg` (Lemma L2A.7(d)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal InnerProductSpace

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Lemma L2A.4** as a property of a Markov family of paths: the killed Green kernel is `G_R(x,y) µ(dy)`. -/
def HasGreenIdentity (κ : Kernel (Euc d) (PathSpace d)) [IsMarkovKernel κ] (μ : Measure (Euc d)) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ (x : Euc d) (h : Euc d → ℝ≥0∞), Measurable h →
    tint κ R 1 h x = ∫⁻ y, greenBall d R x y * h y ∂μ

theorem lintegral_greenBall_restrict (μ : Measure (Euc d)) (R : ℝ) (x : Euc d) (h : Euc d → ℝ≥0∞) :
    ∫⁻ y, greenBall d R x y * h y ∂μ = ∫⁻ y, greenBall d R x y * h y ∂(μ.restrict (ball 0 R)) := by
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ ball (0 : Euc d) R
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, greenBall_eq_zero_of_not_mem_right' hy, zero_mul]
where
  greenBall_eq_zero_of_not_mem_right' {y : Euc d} (hy : y ∉ ball (0 : Euc d) R) : greenBall d R x y = 0 :=
    PCAF.greenBall_eq_zero_of_not_mem_right x hy

theorem IsSchurKernel.isFiniteKernel {α : Type*} [MeasurableSpace α] {K : Kernel α α} {ν : Measure α} {M : ℝ≥0}
    (hK : IsSchurKernel K ν M) : IsFiniteKernel K :=
  ⟨⟨M, ENNReal.coe_lt_top, hK.row⟩⟩

section Kato

variable {μ : Measure (Euc d)} [SFinite μ]

/-- The Green kernel satisfies the Schur bounds with `M_R` (symmetry of `G_R` for the columns). -/
theorem exists_isSchur_greenKernel (hd : 2 ≤ d) (hμ : IsKatoPB μ) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ≥0, IsSchurKernel (greenKernel μ R) (μ.restrict (ball 0 R)) M := by
  obtain ⟨M, hM, hMb⟩ := exists_lintegral_greenBall_le hd hμ hR
  refine ⟨M.toNNReal, ⟨fun x => ?_, fun A hA => ?_⟩⟩
  · rw [ENNReal.coe_toNNReal hM, ← lintegral_indicator_one MeasurableSet.univ,
      lintegral_greenKernel μ R (measurable_one.indicator MeasurableSet.univ)]
    simpa using hMb x
  · rw [ENNReal.coe_toNNReal hM]
    have e : ∀ x, greenKernel μ R x A = ∫⁻ y, A.indicator (fun y => greenBall d R x y) y ∂(μ.restrict (ball 0 R)) := by
      intro x
      rw [← lintegral_indicator_one hA, lintegral_greenKernel μ R (measurable_one.indicator hA)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ A <;> simp [hy]
    simp_rw [e]
    have hm : Measurable (Function.uncurry fun x y : Euc d => A.indicator (fun y => greenBall d R x y) y) := by
      have h1 : Measurable fun q : Euc d × Euc d => greenBall d R q.1 q.2 := PCAF.measurable_greenBall R
      have : (Function.uncurry fun x y : Euc d => A.indicator (fun y => greenBall d R x y) y) =
          (univ ×ˢ A).indicator fun q : Euc d × Euc d => greenBall d R q.1 q.2 := by
        funext q
        obtain ⟨x, y⟩ := q
        by_cases hy : y ∈ A <;> simp [hy, Set.indicator]
      rw [this]
      exact h1.indicator (MeasurableSet.univ.prod hA)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ y, ∫⁻ x, A.indicator (fun y => greenBall d R x y) y ∂(μ.restrict (ball 0 R)) ∂(μ.restrict (ball 0 R))
        = ∫⁻ y, A.indicator (fun y => ∫⁻ x, greenBall d R y x ∂(μ.restrict (ball 0 R))) y
            ∂(μ.restrict (ball 0 R)) := by
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ A
          · simp only [indicator_of_mem hy]
            exact lintegral_congr fun x => greenBall_symm R x y
          · simp [indicator_of_notMem hy]
      _ ≤ ∫⁻ y, A.indicator (fun _ => M) y ∂(μ.restrict (ball 0 R)) :=
          lintegral_mono fun y => indicator_le_indicator (hMb y)
      _ = M * (μ.restrict (ball 0 R)) A := lintegral_indicator_const hA M

end Kato

theorem kOp_indicator_one {α : Type*} [MeasurableSpace α] (K : Kernel α α) [IsFiniteKernel K] {A : Set α}
    (hA : MeasurableSet A) (x : α) : kOp K (A.indicator fun _ => (1 : ℂ)) x = (((K x) A).toReal : ℂ) := by
  rw [kOp, integral_indicator_const _ hA, Measure.real, Complex.real_smul, mul_one]

theorem kOp_ofReal_toReal {α : Type*} [MeasurableSpace α] (K : Kernel α α) [IsFiniteKernel K]
    {h : α → ℝ≥0∞} (hh : Measurable h) (hfin : ∀ y, h y ≠ ⊤) (x : α) :
    kOp K (fun y => ((h y).toReal : ℂ)) x = (((∫⁻ y, h y ∂K x)).toReal : ℂ) := by
  rw [kOp, integral_complex_ofReal, integral_toReal hh.aemeasurable (Eventually.of_forall fun y => (hfin y).lt_top)]

section Family

variable {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ] {μ : Measure (Euc d)} [SFinite μ]

theorem tint_one_eq_lintegral_greenKernel (hG : HasGreenIdentity κ μ) {R : ℝ} (hR : 0 < R) {h : Euc d → ℝ≥0∞}
    (hh : Measurable h) (x : Euc d) : tint κ R 1 h x = ∫⁻ y, h y ∂greenKernel μ R x := by
  rw [hG R hR x h hh, lintegral_greenBall_restrict, lintegral_greenKernel μ R hh]

theorem resKernel_le (hG : HasGreenIdentity κ μ) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 ≤ lam) (x : Euc d)
    {A : Set (Euc d)} (hA : MeasurableSet A) : tintKernel κ R (expW lam) x A ≤ greenKernel μ R x A := by
  rw [tintKernel_apply R (measurable_expW lam) hA, ← lintegral_indicator_one hA,
    ← tint_one_eq_lintegral_greenKernel hG hR (measurable_one.indicator hA)]
  exact tint_mono R (fun t ht => expW_le_one hlam ht.le) _ x

theorem isSchur_resKernel (hG : HasGreenIdentity κ μ) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : 0 ≤ lam) {M : ℝ≥0}
    (hU : IsSchurKernel (greenKernel μ R) (μ.restrict (ball 0 R)) M) :
    IsSchurKernel (tintKernel κ R (expW lam)) (μ.restrict (ball 0 R)) M :=
  ⟨fun x => (resKernel_le hG hR hlam x MeasurableSet.univ).trans (hU.row x),
    fun A hA => (lintegral_mono fun x => resKernel_le hG hR hlam x hA).trans (hU.col A hA)⟩

variable (hd : 2 ≤ d) (hμ : IsKatoPB μ) {R : ℝ} (hR : 0 < R)

/-- The Schur constant `M_R` (chosen). -/
noncomputable def schurM : ℝ≥0 := (exists_isSchur_greenKernel hd hμ hR).choose

theorem isSchur_greenKernel : IsSchurKernel (greenKernel μ R) (μ.restrict (ball 0 R)) (schurM hd hμ hR) :=
  (exists_isSchur_greenKernel hd hμ hR).choose_spec

/-- **The Green operator `G`** on `L²(B(0,R), µ; ℂ)` (Lemma L2A.7(a)). -/
noncomputable def greenL2 : Lp ℂ 2 (μ.restrict (ball 0 R)) →L[ℂ] Lp ℂ 2 (μ.restrict (ball 0 R)) :=
  @kernelL2 (Euc d) _ (greenKernel μ R) (isSchur_greenKernel hd hμ hR).isFiniteKernel _ _
    (isSchur_greenKernel hd hμ hR)

/-- **The resolvent operator `G_λ`** (Lemma L2A.7(b)). -/
noncomputable def resL2 (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Lp ℂ 2 (μ.restrict (ball 0 R)) →L[ℂ] Lp ℂ 2 (μ.restrict (ball 0 R)) :=
  @kernelL2 (Euc d) _ (tintKernel κ R (expW lam))
    (isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR)).isFiniteKernel _ _
    (isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR))

theorem greenL2_ae_eq (f : Lp ℂ 2 (μ.restrict (ball 0 R))) :
    greenL2 hd hμ hR f =ᵐ[μ.restrict (ball 0 R)] kOp (greenKernel μ R) f :=
  @kernelL2_ae_eq (Euc d) _ (greenKernel μ R) (isSchur_greenKernel hd hμ hR).isFiniteKernel _ _
    (isSchur_greenKernel hd hμ hR) f

theorem resL2_ae_eq (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) (f : Lp ℂ 2 (μ.restrict (ball 0 R))) :
    resL2 hd hμ hR hG hlam f =ᵐ[μ.restrict (ball 0 R)] kOp (tintKernel κ R (expW lam)) f :=
  @kernelL2_ae_eq (Euc d) _ (tintKernel κ R (expW lam))
    (isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR)).isFiniteKernel _ _
    (isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR)) f

/-! ### Action on indicators and on real functions -/

theorem greenL2_of_ae {u : Lp ℂ 2 (μ.restrict (ball 0 R))} {h : Euc d → ℝ≥0∞} (hh : Measurable h)
    (hfin : ∀ y, h y ≠ ⊤) (hu : u =ᵐ[μ.restrict (ball 0 R)] fun y => ((h y).toReal : ℂ)) :
    greenL2 hd hμ hR u =ᵐ[μ.restrict (ball 0 R)] fun x => (((∫⁻ y, h y ∂greenKernel μ R x)).toReal : ℂ) := by
  haveI := (isSchur_greenKernel hd hμ hR).isFiniteKernel
  filter_upwards [greenL2_ae_eq hd hμ hR u, (isSchur_greenKernel hd hμ hR).kOp_congr_ae hu] with x h1 h2
  rw [h1, h2, kOp_ofReal_toReal _ hh hfin]

theorem resL2_of_ae (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) {u : Lp ℂ 2 (μ.restrict (ball 0 R))}
    {h : Euc d → ℝ≥0∞} (hh : Measurable h) (hfin : ∀ y, h y ≠ ⊤)
    (hu : u =ᵐ[μ.restrict (ball 0 R)] fun y => ((h y).toReal : ℂ)) :
    resL2 hd hμ hR hG hlam u =ᵐ[μ.restrict (ball 0 R)]
      fun x => (((∫⁻ y, h y ∂tintKernel κ R (expW lam) x)).toReal : ℂ) := by
  have hS := isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR)
  haveI := hS.isFiniteKernel
  filter_upwards [resL2_ae_eq hd hμ hR hG hlam u, hS.kOp_congr_ae hu] with x h1 h2
  rw [h1, h2, kOp_ofReal_toReal _ hh hfin]

theorem indicatorConstLp_ae_eq_toReal {A : Set (Euc d)} (hA : MeasurableSet A)
    (hνA : (μ.restrict (ball 0 R)) A ≠ ⊤) :
    (indicatorConstLp 2 hA hνA (1 : ℂ) : Euc d → ℂ) =ᵐ[μ.restrict (ball 0 R)]
      fun y => ((A.indicator (1 : Euc d → ℝ≥0∞) y).toReal : ℂ) := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hνA) (c := (1 : ℂ))] with y hy
  rw [hy]
  by_cases h : y ∈ A <;> simp [h]

theorem greenKernel_le (x : Euc d) (A : Set (Euc d)) : greenKernel μ R x A ≤ schurM hd hμ hR :=
  (measure_mono (subset_univ A)).trans ((isSchur_greenKernel hd hμ hR).row x)

include hd hμ hR in
theorem greenKernel_ne_top (x : Euc d) (A : Set (Euc d)) : greenKernel μ R x A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (greenKernel_le hd hμ hR x A)

include hd hμ hR in
theorem resKernel_ne_top (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) (x : Euc d) (A : Set (Euc d)) :
    tintKernel κ R (expW lam) x A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top ((measure_mono (subset_univ A)).trans
    ((isSchur_resKernel hG hR hlam (isSchur_greenKernel hd hμ hR)).row x))

/-! ### The resolvent identities on `L²` -/

/-- **Lemma L2A.7(b)**: `G = G_λ + λ G G_λ`. -/
theorem greenL2_eq_add (hκ : IsMarkovPathFamily κ) (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) :
    greenL2 hd hμ hR = resL2 hd hμ hR hG hlam + (lam : ℂ) • (greenL2 hd hμ hR * resL2 hd hμ hR hG hlam) := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  refine clm_ext_indicator fun A hA => ?_
  set e := indicatorConstLp 2 hA (measure_ne_top (μ.restrict (ball 0 R)) A) (1 : ℂ)
  have he := indicatorConstLp_ae_eq_toReal (μ := μ) hA (measure_ne_top (μ.restrict (ball 0 R)) A)
  have hmA : Measurable (A.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hA
  have hfA : ∀ y, A.indicator (1 : Euc d → ℝ≥0∞) y ≠ ⊤ := fun y => by
    by_cases h : y ∈ A <;> simp [h]
  -- the three a.e. descriptions
  have h1 := greenL2_of_ae hd hμ hR hmA hfA he
  have h2 := resL2_of_ae hd hμ hR hG hlam hmA hfA he
  have hV : Measurable fun y => tintKernel κ R (expW lam) y A := Kernel.measurable_coe _ hA
  have h3 := greenL2_of_ae hd hμ hR hV (resKernel_ne_top hd hμ hR hG hlam · A)
    (h2.trans (Eventually.of_forall fun y => by simp only [lintegral_indicator_one hA]))
  apply Lp.ext
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]
  filter_upwards [h1, h2, h3, Lp.coeFn_add (resL2 hd hμ hR hG hlam e)
    ((lam : ℂ) • greenL2 hd hμ hR (resL2 hd hμ hR hG hlam e)),
    Lp.coeFn_smul (lam : ℂ) (greenL2 hd hμ hR (resL2 hd hμ hR hG hlam e))] with x e1 e2 e3 e4 e5
  rw [e1, e4, Pi.add_apply, e5, Pi.smul_apply, e2, e3, lintegral_indicator_one hA, lintegral_indicator_one hA]
  -- the pointwise identity
  have key := green_eq_res_add' hκ R hlam hmA x
  rw [tint_one_eq_lintegral_greenKernel hG hR hmA, lintegral_indicator_one hA,
    ← tintKernel_apply R (measurable_expW lam) hA] at key
  have e6 : tint κ R 1 (tint κ R (expW lam) (A.indicator 1)) x =
      ∫⁻ y, tintKernel κ R (expW lam) y A ∂greenKernel μ R x := by
    rw [tint_one_eq_lintegral_greenKernel hG hR (measurable_tint R (measurable_expW lam) hmA)]
    exact lintegral_congr fun y => (tintKernel_apply R (measurable_expW lam) hA y).symm
  rw [e6] at key
  have hU := greenKernel_ne_top hd hμ hR x A
  rw [key] at hU
  obtain ⟨hVf, hcf⟩ := ENNReal.add_ne_top.1 hU
  rw [key, ENNReal.toReal_add hVf hcf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam]
  push_cast
  ring

/-- **Lemma L2A.7(b)**, other order: `G = G_λ + λ G_λ G`. -/
theorem greenL2_eq_add' (hκ : IsMarkovPathFamily κ) (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) :
    greenL2 hd hμ hR = resL2 hd hμ hR hG hlam + (lam : ℂ) • (resL2 hd hμ hR hG hlam * greenL2 hd hμ hR) := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  refine clm_ext_indicator fun A hA => ?_
  set e := indicatorConstLp 2 hA (measure_ne_top (μ.restrict (ball 0 R)) A) (1 : ℂ)
  have he := indicatorConstLp_ae_eq_toReal (μ := μ) hA (measure_ne_top (μ.restrict (ball 0 R)) A)
  have hmA : Measurable (A.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hA
  have hfA : ∀ y, A.indicator (1 : Euc d → ℝ≥0∞) y ≠ ⊤ := fun y => by
    by_cases h : y ∈ A <;> simp [h]
  have h1 := greenL2_of_ae hd hμ hR hmA hfA he
  have h2 := resL2_of_ae hd hμ hR hG hlam hmA hfA he
  have hU : Measurable fun y => greenKernel μ R y A := Kernel.measurable_coe _ hA
  have h3 := resL2_of_ae hd hμ hR hG hlam hU (greenKernel_ne_top hd hμ hR · A)
    (h1.trans (Eventually.of_forall fun y => by simp only [lintegral_indicator_one hA]))
  apply Lp.ext
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]
  filter_upwards [h1, h2, h3, Lp.coeFn_add (resL2 hd hμ hR hG hlam e)
    ((lam : ℂ) • resL2 hd hμ hR hG hlam (greenL2 hd hμ hR e)),
    Lp.coeFn_smul (lam : ℂ) (resL2 hd hμ hR hG hlam (greenL2 hd hμ hR e))] with x e1 e2 e3 e4 e5
  rw [e1, e4, Pi.add_apply, e5, Pi.smul_apply, e2, e3, lintegral_indicator_one hA, lintegral_indicator_one hA]
  have key := green_eq_res_add hκ R hlam hmA x
  rw [tint_one_eq_lintegral_greenKernel hG hR hmA, lintegral_indicator_one hA,
    ← tintKernel_apply R (measurable_expW lam) hA] at key
  have e6 : tint κ R (expW lam) (tint κ R 1 (A.indicator 1)) x =
      ∫⁻ y, greenKernel μ R y A ∂tintKernel κ R (expW lam) x := by
    rw [← lintegral_tintKernel R (measurable_expW lam) (measurable_tint R measurable_one hmA)]
    refine lintegral_congr fun y => ?_
    rw [tint_one_eq_lintegral_greenKernel hG hR hmA, lintegral_indicator_one hA]
  rw [e6] at key
  have hUf := greenKernel_ne_top hd hμ hR x A
  rw [key] at hUf
  obtain ⟨hVf, hcf⟩ := ENNReal.add_ne_top.1 hUf
  rw [key, ENNReal.toReal_add hVf hcf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam]
  push_cast
  ring

/-- **Lemma L2A.7(c)**: `(1 + λG)(1 − λG_λ) = 1 = (1 − λG_λ)(1 + λG)`. -/
theorem inv_one_add_greenL2 (hκ : IsMarkovPathFamily κ) (hG : HasGreenIdentity κ μ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 - (lam : ℂ) • resL2 hd hμ hR hG hlam) * (1 + (lam : ℂ) • greenL2 hd hμ hR) = 1 ∧
      (1 + (lam : ℂ) • greenL2 hd hμ hR) * (1 - (lam : ℂ) • resL2 hd hμ hR hG hlam) = 1 := by
  have h1 := greenL2_eq_add hd hμ hR hκ hG hlam
  have h2 := greenL2_eq_add' hd hμ hR hκ hG hlam
  set G := greenL2 hd hμ hR
  set V := resL2 hd hμ hR hG hlam
  constructor
  · have : (1 - (lam : ℂ) • V) * (1 + (lam : ℂ) • G) = 1 + (lam : ℂ) • (G - V - (lam : ℂ) • (V * G)) := by
      simp only [sub_mul, mul_add, mul_one, one_mul, smul_mul_smul_comm, smul_sub]
      module
    have hz : G - V - (lam : ℂ) • (V * G) = 0 := by rw [sub_sub, sub_eq_zero]; exact h2
    rw [this, hz]; ext1 u; simp
  · have : (1 + (lam : ℂ) • G) * (1 - (lam : ℂ) • V) = 1 + (lam : ℂ) • (G - V - (lam : ℂ) • (G * V)) := by
      simp only [mul_sub, add_mul, mul_one, one_mul, smul_mul_smul_comm, smul_sub]
      module
    have hz : G - V - (lam : ℂ) • (G * V) = 0 := by rw [sub_sub, sub_eq_zero]; exact h1
    rw [this, hz]; ext1 u; simp

omit [IsMarkovKernel κ] in
/-- Symmetry of the Green kernel in integrated form: `∫_A G(x, B) ν(dx) = ∫_B G(x, A) ν(dx)`. -/
theorem setLIntegral_greenKernel_symm {A B : Set (Euc d)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, greenKernel μ R x B ∂(μ.restrict (ball 0 R)) = ∫⁻ x in B, greenKernel μ R x A ∂(μ.restrict (ball 0 R)) := by
  have e : ∀ (C : Set (Euc d)), MeasurableSet C → ∀ x, greenKernel μ R x C =
      ∫⁻ y, C.indicator (fun y => greenBall d R x y) y ∂(μ.restrict (ball 0 R)) := by
    intro C hC x
    rw [← lintegral_indicator_one hC, lintegral_greenKernel μ R (measurable_one.indicator hC)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C <;> simp [hy]
  simp_rw [e B hB, e A hA]
  rw [← lintegral_indicator hA, ← lintegral_indicator hB]
  have hm : Measurable (Function.uncurry fun x y : Euc d =>
      A.indicator (fun x => B.indicator (fun y => greenBall d R x y) y) x) := by
    have : (Function.uncurry fun x y : Euc d => A.indicator (fun x => B.indicator (fun y => greenBall d R x y) y) x) =
        (A ×ˢ B).indicator fun q : Euc d × Euc d => greenBall d R q.1 q.2 := by
      funext q
      obtain ⟨x, y⟩ := q
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, Set.indicator]
    rw [this]
    exact (PCAF.measurable_greenBall R).indicator (hA.prod hB)
  have h1 : ∀ x, A.indicator (fun x => ∫⁻ y, B.indicator (fun y => greenBall d R x y) y ∂(μ.restrict (ball 0 R))) x =
      ∫⁻ y, A.indicator (fun x => B.indicator (fun y => greenBall d R x y) y) x ∂(μ.restrict (ball 0 R)) := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ B
  · simp only [indicator_of_mem hy]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx, hy, greenBall_symm R x y]
    · simp [hx]
  · simp [hy]

theorem setIntegral_greenL2_indicator {A B : Set (Euc d)} (hA : MeasurableSet A) (hνA : (μ.restrict (ball 0 R)) A ≠ ⊤)
    (hB : MeasurableSet B) :
    ∫ x in B, greenL2 hd hμ hR (indicatorConstLp 2 hA hνA (1 : ℂ)) x
      ∂(μ.restrict (ball 0 R)) =
      (((∫⁻ x in B, greenKernel μ R x A ∂(μ.restrict (ball 0 R)))).toReal : ℂ) := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  have hmA : Measurable (A.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hA
  have hfA : ∀ y, A.indicator (1 : Euc d → ℝ≥0∞) y ≠ ⊤ := fun y => by
    by_cases h : y ∈ A <;> simp [h]
  have h1 := greenL2_of_ae hd hμ hR hmA hfA (indicatorConstLp_ae_eq_toReal (μ := μ) hA hνA)
  rw [integral_congr_ae (ae_restrict_of_ae h1)]
  simp only [lintegral_indicator_one hA]
  rw [integral_complex_ofReal, integral_toReal (Kernel.measurable_coe _ hA).aemeasurable
    (Eventually.of_forall fun x => (greenKernel_ne_top hd hμ hR x A).lt_top)]

/-- **Lemma L2A.7(a)**: `G` is self-adjoint (`G_R` is symmetric). -/
theorem isSelfAdjoint_greenL2 : IsSelfAdjoint (greenL2 (μ := μ) hd hμ hR) := by
  have := hμ.1
  have := isFiniteMeasure_restrict_ball (μ := μ) R
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine clm_ext_indicator fun A hA => Lp.eq_of_forall_setIntegral_eq fun B hB => ?_
  rw [← L2.inner_indicatorConstLp_one hB (measure_ne_top _ B), ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, L2.inner_indicatorConstLp_one hA (measure_ne_top _ A),
    setIntegral_greenL2_indicator hd hμ hR hB _ hA, setIntegral_greenL2_indicator hd hμ hR hA _ hB,
    setLIntegral_greenKernel_symm hA hB, Complex.conj_ofReal]

end Family

end LBMHigherDim.Spectral
