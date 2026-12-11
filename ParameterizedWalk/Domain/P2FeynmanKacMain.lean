import ParameterizedWalk.Domain.P2FeynmanKacSource
import ParameterizedWalk.Brownian.WeakMaximumPrinciple

/-!
# The continuous Feynman–Kac formula on (EB) domains, part 3: the solution (packet PW2-P2)

Paper Lemma 9.10 for a bounded open set `U` with the uniform exterior ball condition (EB):

`u(x) = E_x[∫_0^T e^{-A^µ_t} dA^ν_t] + E_x[g(B_T) e^{-A^µ_T}]` (`feynmanKacSourceValue`)

* `feynmanKacSourceValue_add_eq`: (9.26–27) `u + G_U[uµ] = h_g + G_U[ν]` on `U`;
* `integral_feynmanKacSourceValue_mul_neg_laplacian`: (9.25) `-Δu + uµ = ν` in `𝒟'(U)`;
* `continuousOn_closure_feynmanKacSourceValue`, `feynmanKacSourceValue_of_mem_frontier`: `u ∈ C(Ū)`, `u = g` on `∂U`;
* `isC1HolderOn_of_weak` (Cor 9.7.A): `C^{1,1-δ}_loc(U)`; `eqOn_of_weak` (Cor 9.11): uniqueness in `C(Ū)`;
* `feynmanKacSourceValue_eq_of_isRevuzPCAF`: the value does not depend on the PCAFs (`IsRevuzPCAF`), nor on `g`
  off `∂U`.
-/

open MeasureTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- **The Feynman–Kac value (9.24)**: `u(x) = E_x[∫_0^T e^{-Aµ_t} dAν_t] + E_x[g(B_T) e^{-Aµ_T}]`, `T = τ_U`. -/
noncomputable def feynmanKacSourceValue (Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0) (g : Euc d → ℝ) (U : Set (Euc d))
    (x : Euc d) : ℝ :=
  stieltjesFKValue Aμ Aν U x + feynmanKacValue Aμ 1 g U x

/-! ### Green potentials of bounded densities against `µ` -/

section Density

variable {U : Set (Euc d)} {μ : Measure (Euc d)} {δ A : ℝ}

/-- **The weak equation for `G_U[fµ]`**: for `f` bounded measurable and `µ` with (9.1),
`∫ G_U[fµ] (-Δφ) = ∫ fφ dµ` for `φ ∈ C²_c(U)`. -/
theorem integral_greenDensity_mul_neg_laplacian (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hμ : HasDecayBound μ δ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) {f : Euc d → ℝ} (hf : Measurable f)
    {M : ℝ} (hfM : ∀ y, |f y| ≤ M) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    ∫ x, (∫ y in U, domainGreen U x y * f y ∂μ) * -Δ φ x = ∫ x, f x * φ x ∂μ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hMA : 0 ≤ M * A := mul_nonneg hM0 hA
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => hμ.measure_lt_top_of_isBounded hK.isBounded⟩
  set σ₁ : Measure (Euc d) := μ.withDensity fun y => ((f y).toNNReal : ℝ≥0∞) with hσ₁
  set σ₂ : Measure (Euc d) := μ.withDensity fun y => ((-f y).toNNReal : ℝ≥0∞) with hσ₂
  have hd₁ : HasDecayBound (σ₁.restrict U) δ (M * A) := (hμ.withDensity hM0 fun y => by
    rw [← ENNReal.ofReal]; exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfM y))).restrict U
  have hd₂ : HasDecayBound (σ₂.restrict U) δ (M * A) := (hμ.withDensity hM0 fun y => by
    rw [← ENNReal.ofReal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by rw [abs_neg]; exact hfM y))).restrict U
  have hG : ∀ x ∈ U, ∫ y in U, domainGreen U x y * f y ∂μ =
      domainGreenPotential U σ₁ x - domainGreenPotential U σ₂ x := by
    intro x hx
    have hGi := integrableOn_domainGreen hd hU hb (hμ.restrict U) hδ1 hA hx
    have hi₁ : IntegrableOn (fun y => domainGreen U x y * max (f y) 0) U μ :=
      hGi.mul_bdd (c := M) (hf.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hfM y)) hM0)
    have hi₂ : IntegrableOn (fun y => domainGreen U x y * max (-f y) 0) U μ :=
      hGi.mul_bdd (c := M) (hf.neg.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (by rw [abs_neg]; exact hfM y)) hM0)
    rw [domainGreenPotential, domainGreenPotential, hσ₁, hσ₂,
      setIntegral_withDensity_eq_setIntegral_smul hf.real_toNNReal _ hU.measurableSet,
      setIntegral_withDensity_eq_setIntegral_smul (f := fun y => (-f y).toNNReal) hf.neg.real_toNNReal _
        hU.measurableSet,
      ← integral_sub (hi₁.congr_fun (fun y _ => by
        simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']; ring) hU.measurableSet)
        (hi₂.congr_fun (fun y _ => by
          simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']; ring) hU.measurableSet)]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  have hc₁ := (isC1HolderOn_domainGreenPotential hd hU hb hd₁ hδ0 hδ1 hMA).1.continuousOn
  have hc₂ := (isC1HolderOn_domainGreenPotential hd hU hb hd₂ hδ0 hδ1 hMA).1.continuousOn
  have hΔc := continuous_laplacian hφ
  have hΔs := hasCompactSupport_laplacian hφc
  have hΔU : tsupport (fun x => -Δ φ x) ⊆ U := by
    refine (closure_mono ?_).trans ((tsupport_laplacian_subset φ).trans hφU)
    intro y hy hzero
    exact hy (by simp [show Δ φ y = 0 from hzero])
  have hint : ∀ F : Euc d → ℝ, ContinuousOn F U → Integrable fun x => F x * -Δ φ x := fun F hF => by
    have hcont : Continuous fun x => F x * -Δ φ x :=
      ContinuousOn.continuous_of_tsupport_subset (hF.mul hΔc.neg.continuousOn) hU
        ((tsupport_mul_subset_right (f := F)).trans hΔU)
    exact hcont.integrable_of_hasCompactSupport hΔs.neg.mul_left
  have hpt : ∀ x, (∫ y in U, domainGreen U x y * f y ∂μ) * -Δ φ x =
      domainGreenPotential U σ₁ x * -Δ φ x - domainGreenPotential U σ₂ x * -Δ φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [hG x (hφU hx)]; ring
    · rw [laplacian_eq_zero_of_notMem_tsupport hx]; ring
  simp_rw [hpt]
  rw [integral_sub (hint _ hc₁) (hint _ hc₂),
    integral_domainGreenPotential_mul_neg_laplacian hd hU hb hd₁ hδ0 hδ1 hMA hφ hφc hφU,
    integral_domainGreenPotential_mul_neg_laplacian hd hU hb hd₂ hδ0 hδ1 hMA hφ hφc hφU, hσ₁, hσ₂,
    setIntegral_withDensity_eq_setIntegral_smul hf.real_toNNReal _ hU.measurableSet,
    setIntegral_withDensity_eq_setIntegral_smul (f := fun y => (-f y).toNNReal) hf.neg.real_toNNReal _
      hU.measurableSet]
  have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hj₁ : IntegrableOn (fun x => ((f x).toNNReal : ℝ≥0) • φ x) U μ := by
    refine (hφi.integrableOn.bdd_mul (c := M) hf.real_toNNReal.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)).congr (Eventually.of_forall fun y => by simp [NNReal.smul_def])
    rw [Real.norm_eq_abs, Real.coe_toNNReal', abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hfM y)) hM0
  have hj₂ : IntegrableOn (fun x => ((-f x).toNNReal : ℝ≥0) • φ x) U μ := by
    refine (hφi.integrableOn.bdd_mul (c := M)
      (f := fun x => ((-f x).toNNReal : ℝ)) hf.neg.real_toNNReal.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)).congr (Eventually.of_forall fun y => by simp [NNReal.smul_def])
    rw [Real.norm_eq_abs, Real.coe_toNNReal', abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (by rw [abs_neg]; exact hfM y)) hM0
  rw [← integral_sub hj₁ hj₂]
  have h1 : ∫ x in U, (((f x).toNNReal : ℝ≥0) • φ x - ((-f x).toNNReal : ℝ≥0) • φ x) ∂μ =
      ∫ x in U, f x * φ x ∂μ := by
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), mul_zero]]

end Density

/-! ### The solution for the mollifier-limit PCAFs -/

section Main

variable {U D : Set (Euc d)} {μ ν : Measure (Euc d)} {δ A B : ℝ} {g : Euc d → ℝ}

/-- Off `U`, `u = g`. -/
theorem feynmanKacSourceValue_measurePCAF_of_notMem {x : Euc d} (hx : x ∉ U) :
    feynmanKacSourceValue (measurePCAF μ D) (measurePCAF ν D) g U x = g x := by
  rw [feynmanKacSourceValue, stieltjesFKValue_of_notMem hx, feynmanKacValue_measurePCAF_of_notMem hx, zero_add]

variable (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r)
  (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) (hμ : HasDecayBound μ δ A)
  (hν : HasDecayBound ν δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hB : 0 < B)
  (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M)
include hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB hg hgM

/-- `u` is continuous on `ℝ^d` and bounded. -/
theorem continuous_feynmanKacSourceValue :
    Continuous (feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U) ∧
      ∃ C : ℝ, ∀ y, |feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U y|
        ≤ C := by
  obtain ⟨hvc, Mv, hMv⟩ := continuous_stieltjesFKValue hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB
  have hgc := continuous_feynmanKacValue_of_hasExteriorBalls hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hg hgM
  refine ⟨hvc.add hgc, Mv + M, fun y => ?_⟩
  rw [feynmanKacSourceValue]
  exact (abs_add_le _ _).trans (add_le_add (hMv y) (abs_feynmanKacValue_le' zero_le_one hgM y))

/-- **(9.26–27)**: `u + G_U[uµ] = h_g + G_U[ν]` on `U`. -/
theorem feynmanKacSourceValue_add_eq {x : Euc d} (hx : x ∈ U) :
    feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U x +
        ∫ y in U, domainGreen U x y *
          feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U y ∂μ =
      exitExpectation U g x + ∫ y in U, domainGreen U x y ∂ν := by
  obtain ⟨hvc, Mv, hMv⟩ := continuous_stieltjesFKValue hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB
  have hgc := continuous_feynmanKacValue_of_hasExteriorBalls hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hg hgM
  have h1 := stieltjesFKValue_add_eq hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB hx
  have h2 := feynmanKacValue_add_eq_exitExpectation hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hg hgM hx
  have hGi := integrableOn_domainGreen hd hU hb (hμ.restrict U) hδ1 hA.le hx
  have hi₁ : IntegrableOn (fun y => domainGreen U x y *
      stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U y) U μ :=
    hGi.mul_bdd (c := Mv) hvc.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hMv y)
  have hi₂ : IntegrableOn (fun y => domainGreen U x y *
      feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U y) U μ :=
    hGi.mul_bdd (c := M) hgc.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact abs_feynmanKacValue_le' zero_le_one hgM y)
  have hsplit : ∫ y in U, domainGreen U x y *
      feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U y ∂μ =
      (∫ y in U, domainGreen U x y *
        stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U y ∂μ) +
      ∫ y in U, domainGreen U x y * feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U y ∂μ := by
    rw [← integral_add hi₁ hi₂]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [feynmanKacSourceValue]
    ring
  rw [hsplit, feynmanKacSourceValue]
  linarith

/-- **(9.25)**: `-Δu + uµ = ν` in `𝒟'(U)`. -/
theorem integral_feynmanKacSourceValue_mul_neg_laplacian {φ : Euc d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ x, feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U x * -Δ φ x) +
        ∫ x, feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U x * φ x ∂μ =
      ∫ x, φ x ∂ν := by
  have hd1 : 1 ≤ d := by omega
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  obtain ⟨huc, Mu, hMu⟩ := continuous_feynmanKacSourceValue hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB hg hgM
  set u := feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g U with hu
  set h := exitExpectation U g with hh
  set Gν := domainGreenPotential U ν with hGν
  set Gu : Euc d → ℝ := fun x => ∫ y in U, domainGreen U x y * u y ∂μ with hGu
  have hhc : ContinuousOn h U :=
    (continuousOn_closure_exitExpectation hd hU hb hEB hg.measurable hgM hg.continuousOn).mono subset_closure
  have hGνc : ContinuousOn Gν U :=
    (isC1HolderOn_domainGreenPotential hd hU hb (hν.restrict U) hδ0 hδ1 hB.le).1.continuousOn
  have hrel : ∀ x ∈ U, Gu x = h x + Gν x - u x := fun x hx => by
    have := feynmanKacSourceValue_add_eq hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB hg hgM hx
    simp only [hGu, hh, hGν, domainGreenPotential]
    linarith
  have hGuc : ContinuousOn Gu U :=
    ((hhc.add hGνc).sub huc.continuousOn).congr fun x hx => hrel x hx
  have hΔc := continuous_laplacian hφ2
  have hΔs := hasCompactSupport_laplacian hφc
  have hΔU : tsupport (fun x => -Δ φ x) ⊆ U := by
    refine (closure_mono ?_).trans ((tsupport_laplacian_subset φ).trans hφU)
    intro y hy hzero
    exact hy (by simp [show Δ φ y = 0 from hzero])
  have hint : ∀ F : Euc d → ℝ, ContinuousOn F U → Integrable fun x => F x * -Δ φ x := fun F hF => by
    have hcont : Continuous fun x => F x * -Δ φ x :=
      ContinuousOn.continuous_of_tsupport_subset (hF.mul hΔc.neg.continuousOn) hU
        ((tsupport_mul_subset_right (f := F)).trans hΔU)
    exact hcont.integrable_of_hasCompactSupport hΔs.neg.mul_left
  have hpt : ∀ x, u x * -Δ φ x = h x * -Δ φ x + Gν x * -Δ φ x - Gu x * -Δ φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [hrel x (hφU hx)]; ring
    · rw [laplacian_eq_zero_of_notMem_tsupport hx]; ring
  have hI : ∫ x, u x * -Δ φ x = (∫ x, h x * -Δ φ x) + (∫ x, Gν x * -Δ φ x) - ∫ x, Gu x * -Δ φ x := by
    have i1 : Integrable (fun x => h x * -Δ φ x + Gν x * -Δ φ x) := (hint _ hhc).add (hint _ hGνc)
    refine (integral_congr_ae (Eventually.of_forall hpt)).trans ?_
    refine (integral_sub i1 (hint _ hGuc)).trans ?_
    exact congrArg (· - _) (integral_add (hint _ hhc) (hint _ hGνc))
  have hh0 : ∫ x, h x * -Δ φ x = 0 := by
    have h0 := integral_exitExpectation_mul_laplacian_of_bounded hd hU hb hg.measurable hgM hφ2 hφc hφU
    rw [← hh] at h0
    simp_rw [mul_neg, integral_neg, h0, neg_zero]
  have hGν' : ∫ x, Gν x * -Δ φ x = ∫ x, φ x ∂ν := by
    rw [hGν, integral_domainGreenPotential_mul_neg_laplacian hd hU hb (hν.restrict U) hδ0 hδ1 hB.le hφ2 hφc hφU,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h' => hx (hφU h')]
  have hGu' : ∫ x, Gu x * -Δ φ x = ∫ x, u x * φ x ∂μ :=
    integral_greenDensity_mul_neg_laplacian hd hU hb hμ hδ0 hδ1 hA.le huc.measurable hMu hφ2 hφc hφU
  rw [hI, hh0, hGν', hGu']
  ring

end Main

/-! ### Regularity and uniqueness for every continuous solution -/

section General

variable {U : Set (Euc d)} {μ ν : Measure (Euc d)} {δ A B : ℝ}

/-- **Regularity** (Cor 9.7.A): a continuous solution of `-Δw + wµ = ν` in `𝒟'(U)` is in `C^{1,1-δ}_loc(U)`. -/
theorem isC1HolderOn_of_weak (hd : 2 ≤ d) (hU : IsOpen U) (hμ : HasDecayBound μ δ A) (hν : HasDecayBound ν δ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {w : Euc d → ℝ} (hw : ContinuousOn w U)
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, w x * -Δ φ x) + ∫ x, w x * φ x ∂μ = ∫ x, φ x ∂ν) :
    IsC1HolderOn w U (1 - δ).toNNReal := by
  refine isC1HolderOn_of_integral_eq_potential hd hU hw (ν₁ := ν) (ν₂ := 0) hδ0 hδ1
    (fun K _ _ => ⟨A, hμ.restrict K⟩) (fun K _ _ => ⟨B, hν.restrict K⟩)
    (fun K _ _ => ⟨0, fun z r _ => by simp⟩) fun φ hφ hφc hφU => ?_
  rw [heq φ hφ hφc hφU, integral_zero_measure, sub_zero]

/-- **Uniqueness** (Cor 9.11): two solutions of `-Δw + wµ = ν` in `𝒟'(U)`, continuous on `Ū` and equal on `∂U`, are
equal on `Ū`. -/
theorem eqOn_closure_of_weak (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hμ : HasDecayBound μ δ A) {w₁ w₂ : Euc d → ℝ} (h₁ : ContinuousOn w₁ (closure U))
    (h₂ : ContinuousOn w₂ (closure U))
    (heq₁ : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, w₁ x * -Δ φ x) + ∫ x, w₁ x * φ x ∂μ = ∫ x, φ x ∂ν)
    (heq₂ : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, w₂ x * -Δ φ x) + ∫ x, w₂ x * φ x ∂μ = ∫ x, φ x ∂ν)
    (hbd : ∀ x ∈ frontier U, w₁ x = w₂ x) : ∀ x ∈ closure U, w₁ x = w₂ x := by
  have hd1 : 1 ≤ d := by omega
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => hμ.measure_lt_top_of_isBounded hK.isBounded⟩
  have hzc : ContinuousOn (fun x => w₁ x - w₂ x) (closure U) := h₁.sub h₂
  have heqz : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, (w₁ x - w₂ x) * Δ φ x = ∫ x, (w₁ x - w₂ x) * φ x ∂μ := by
    intro φ hφ hφc hφU
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hΔc := continuous_laplacian hφ2
    have hΔs := hasCompactSupport_laplacian hφc
    have hΔU : tsupport (Δ φ) ⊆ U := (tsupport_laplacian_subset φ).trans hφU
    have hintL : ∀ F : Euc d → ℝ, ContinuousOn F U → Integrable fun x => F x * Δ φ x := fun F hF => by
      have hcont : Continuous fun x => F x * Δ φ x :=
        ContinuousOn.continuous_of_tsupport_subset (hF.mul hΔc.continuousOn) hU
          ((tsupport_mul_subset_right (f := F)).trans hΔU)
      exact hcont.integrable_of_hasCompactSupport hΔs.mul_left
    have hintM : ∀ F : Euc d → ℝ, ContinuousOn F U → Integrable (fun x => F x * φ x) μ := fun F hF => by
      have hcont : Continuous fun x => F x * φ x :=
        ContinuousOn.continuous_of_tsupport_subset (hF.mul hφ.continuous.continuousOn) hU
          ((tsupport_mul_subset_right (f := F)).trans hφU)
      exact hcont.integrable_of_hasCompactSupport hφc.mul_left
    have e₁ := heq₁ φ hφ hφc hφU
    have e₂ := heq₂ φ hφ hφc hφU
    simp only [mul_neg, integral_neg] at e₁ e₂
    have hl : ∫ x, (w₁ x - w₂ x) * Δ φ x = (∫ x, w₁ x * Δ φ x) - ∫ x, w₂ x * Δ φ x :=
      (integral_congr_ae (Eventually.of_forall fun x => by ring)).trans
        (integral_sub (hintL w₁ (h₁.mono subset_closure)) (hintL w₂ (h₂.mono subset_closure)))
    have hr : ∫ x, (w₁ x - w₂ x) * φ x ∂μ = (∫ x, w₁ x * φ x ∂μ) - ∫ x, w₂ x * φ x ∂μ :=
      (integral_congr_ae (Eventually.of_forall fun x => by ring)).trans
        (integral_sub (hintM w₁ (h₁.mono subset_closure)) (hintM w₂ (h₂.mono subset_closure)))
    rw [hl, hr]
    linarith
  have hle := abs_le_of_integral_mul_laplacian_eq hd1 hU hb hzc heqz (M := 0) fun x hx => by
    simp [hbd x hx]
  intro x hx
  have h0 : w₁ x - w₂ x = 0 := abs_nonpos_iff.1 (hle x hx)
  linarith

end General

/-! ### Independence of the PCAFs and of the data off `∂U` -/

section Transfer

variable {U D : Set (Euc d)} {μ ν : Measure (Euc d)} {δ A B : ℝ}

/-- The formula (9.24) written out. -/
theorem feynmanKacSourceValue_def (Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0) (g : Euc d → ℝ) (U : Set (Euc d))
    (x : Euc d) :
    feynmanKacSourceValue Aμ Aν g U x =
      (∫ w, stieltjesExpIntegral (Aμ (startAt x w)) (Aν (startAt x w)) (pathExitTime U (startAt x w)).toNNReal
        ∂euclideanWienerLaw d) +
      ∫ w, g (startAt x w (pathExitTime U (startAt x w)).toNNReal) *
        Real.exp (-(Aμ (startAt x w) (pathExitTime U (startAt x w)).toNNReal : ℝ)) ∂euclideanWienerLaw d := by
  simp [feynmanKacSourceValue, stieltjesFKValue, feynmanKacValue]

/-- For `x ∈ Ū`, the exit position lies on `∂U` almost surely. -/
theorem ae_exit_mem_frontier_of_mem_closure (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : Euc d} (hx : x ∈ closure U) :
    ∀ᵐ w ∂euclideanWienerLaw d, startAt x w (pathExitTime U (startAt x w)).toNNReal ∈ frontier U := by
  by_cases hxU : x ∈ U
  · exact ae_startAt_exit_mem_frontier hd hU hb hxU
  · have hxfr : x ∈ frontier U := ⟨hx, by rwa [hU.interior_eq]⟩
    filter_upwards [ae_startAt_zero x] with w h0
    have hτ : pathExitTime U (startAt x w) = 0 := pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hxU)
    rw [hτ, ENNReal.toNNReal_zero, h0]
    exact hxfr

/-- **The value (9.24) depends neither on the choice of the PCAFs nor on `g` off `∂U`**: for `x ∈ Ū ∩ D` and
any `A^µ`, `A^ν` with `IsRevuzPCAF D`, it is the value for the mollifier limits `measurePCAF (µ|_D) D`. -/
theorem feynmanKacSourceValue_eq_of_isRevuzPCAF (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : HasDecayBound μ δ A) (hν : HasDecayBound ν δ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hB : 0 < B) {Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAμ : IsRevuzPCAF D μ Aμ) (hAν : IsRevuzPCAF D ν Aν) {g g' : Euc d → ℝ}
    (hgg : ∀ y ∈ frontier U, g y = g' y) {x : Euc d} (hx : x ∈ closure U) (hxD : x ∈ D) :
    feynmanKacSourceValue Aμ Aν g U x =
      feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g' U x := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, hμc, -⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨hνD, hνc, -⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  have eμ := (isRevuzPCAF_restrict_iff.mpr hAμ).ae_eq_measurePCAF hd hD hDb hμD hμc hxD
  have eν := (isRevuzPCAF_restrict_iff.mpr hAν).ae_eq_measurePCAF hd hD hDb hνD hνc hxD
  have hexit := ae_exit_mem_frontier_of_mem_closure hd1 hU hb hx
  rw [feynmanKacSourceValue_def, feynmanKacSourceValue_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [eμ, eν] with w h1 h2
    rw [funext h1, funext h2]
  · refine integral_congr_ae ?_
    filter_upwards [eμ, hexit] with w h1 h3
    rw [funext h1, hgg _ h3]

/-- Continuous data on a compact set have a continuous bounded extension (Tietze, then clamping). -/
theorem exists_continuous_bounded_extension {K : Set (Euc d)} (hK : IsCompact K) {g : Euc d → ℝ}
    (hg : ContinuousOn g K) :
    ∃ g' : Euc d → ℝ, Continuous g' ∧ (∃ M : ℝ, ∀ y, |g' y| ≤ M) ∧ ∀ y ∈ K, g' y = g y := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(K, ℝ))
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg
  set M := max M₀ 0 with hM
  refine ⟨fun y => max (-M) (min (G y) M), (continuous_const.max (G.continuous.min continuous_const)),
    ⟨M, fun y => ?_⟩, fun y hy => ?_⟩
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [le_max_right M₀ 0]) (min_le_right _ _)⟩
  · have hGy : G y = g y := by
      have := congrArg (fun F : C(K, ℝ) => F ⟨y, hy⟩) hG
      exact this
    have hb := hM₀ y hy
    rw [Real.norm_eq_abs, abs_le] at hb
    simp only
    rw [hGy, min_eq_left (hb.2.trans (le_max_left _ _)), max_eq_right (by linarith [le_max_left M₀ 0])]

end Transfer

/-! ### Lemma 9.10 on (EB) domains -/

section Spec

variable {U D : Set (Euc d)} {μ ν : Measure (Euc d)} {δ A B : ℝ}

/-- **Lemma 9.10 on (EB) domains**, for any PCAFs `A^µ`, `A^ν` (`IsRevuzPCAF D`, `D ⊇ Ū` bounded open) and data
`g` continuous on `∂U`: the value (9.24) solves `-Δu + uµ = ν` in `𝒟'(U)`, equals `g` on `∂U`, is in
`C(Ū) ∩ C^{1,1-δ}_loc(U)`, and is the only solution of this problem in `C(Ū)`. -/
theorem feynmanKacSourceValue_spec (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ}
    (hEB : HasExteriorBalls U r) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D)
    (hμ : HasDecayBound μ δ A) (hν : HasDecayBound ν δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (hB : 0 < B) {Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0} (hAμ : IsRevuzPCAF D μ Aμ) (hAν : IsRevuzPCAF D ν Aν)
    {g : Euc d → ℝ} (hgc : ContinuousOn g (frontier U)) :
    (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x, feynmanKacSourceValue Aμ Aν g U x * -Δ φ x) +
          ∫ x, feynmanKacSourceValue Aμ Aν g U x * φ x ∂μ = ∫ x, φ x ∂ν) ∧
      (∀ x ∈ frontier U, feynmanKacSourceValue Aμ Aν g U x = g x) ∧
      ContinuousOn (feynmanKacSourceValue Aμ Aν g U) (closure U) ∧
      IsC1HolderOn (feynmanKacSourceValue Aμ Aν g U) U (1 - δ).toNNReal ∧
      ∀ w : Euc d → ℝ, ContinuousOn w (closure U) →
        (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x, w x * -Δ φ x) + ∫ x, w x * φ x ∂μ = ∫ x, φ x ∂ν) →
        (∀ x ∈ frontier U, w x = g x) → ∀ x ∈ closure U, w x = feynmanKacSourceValue Aμ Aν g U x := by
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨g', hg'c, ⟨M, hM⟩, hg'eq⟩ := exists_continuous_bounded_extension hK hgc
  set u := feynmanKacSourceValue Aμ Aν g U with hu
  set u₀ := feynmanKacSourceValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) g' U with hu₀
  have heq : ∀ x ∈ closure U, u x = u₀ x := fun x hx =>
    feynmanKacSourceValue_eq_of_isRevuzPCAF hd hU hb hD hDb hμ hν hδ0 hδ1 hA hB hAμ hAν
      (fun y hy => (hg'eq y hy).symm) hx (hUD hx)
  have hweak₀ := fun φ hφ hφc hφU =>
    integral_feynmanKacSourceValue_mul_neg_laplacian hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB hg'c hM
      (φ := φ) hφ hφc hφU
  have hweak : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = ∫ x, φ x ∂ν := by
    intro φ hφ hφc hφU
    have h1 : ∀ x, u x * -Δ φ x = u₀ x * -Δ φ x := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [heq x (subset_closure (hφU hx))]
      · rw [laplacian_eq_zero_of_notMem_tsupport hx]; ring
    have h2 : ∀ x, u x * φ x = u₀ x * φ x := fun x => by
      by_cases hx : x ∈ tsupport φ
      · rw [heq x (subset_closure (hφU hx))]
      · rw [image_eq_zero_of_notMem_tsupport hx]; ring
    simp_rw [h1, h2]
    exact hweak₀ φ hφ hφc hφU
  have hcont : ContinuousOn u (closure U) :=
    (continuous_feynmanKacSourceValue hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB hg'c hM).1.continuousOn.congr
      heq
  have hbd : ∀ x ∈ frontier U, u x = g x := fun x hx => by
    rw [heq x (frontier_subset_closure hx), hu₀,
      feynmanKacSourceValue_measurePCAF_of_notMem (notMem_of_mem_frontier hU hx), hg'eq x hx]
  refine ⟨hweak, hbd, hcont, isC1HolderOn_of_weak hd hU hμ hν hδ0 hδ1 (hcont.mono subset_closure) hweak,
    fun w hw hweq hwbd x hx => ?_⟩
  exact eqOn_closure_of_weak hd hU hb hμ hw hcont hweq hweak
    (fun y hy => by rw [hwbd y hy, hbd y hy]) x hx

end Spec

end ParameterizedWalk
