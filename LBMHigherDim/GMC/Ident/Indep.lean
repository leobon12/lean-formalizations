import LBMHigherDim.GMC.Ident.Kernel2

/-!
# Conditioning a Wick exponential on the Gram–Schmidt σ-algebra (blueprint L1, proof of Prop L1.10, (ii))

For a test function `a`, `h(a) = h(Π_n a) + h(a − Π_n a)` where `Π_n a = Σ_{i<n} B(a,ψ_i) ψ_i` is `ℱ_n`-measurable and
`h(a − Π_n a)` is independent of `ℱ_n` (it is uncorrelated with `(h,ψ_i)`, `i < n`, in a Gaussian family). Hence, for
`A ∈ ℱ_n`, `E[1_A e^{γ h(a) − γ² B(a,a)/2}] = E[1_A e^{γ h(Π_n a) − γ² B(Π_n a,Π_n a)/2}]`
(`IsCovField.setLIntegral_wick_gsProj`), and the same for Wick masses of test-function families
(`IsCovField.setLIntegral_famMass_gsProj`): `E[W_a(f) | ℱ_n] = W_{Π_n a}(f)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

section Det

variable (hd : 2 ≤ d)
include hd

/-- `B(φ − Π_n φ, ψ_i) = 0` for `i < n`. -/
theorem covBil_sub_gsProj_gsTest (n : ℕ) (φ : TestRd d) {i : ℕ} (hi : i < n) :
    Copy.covBil (φ - gsProj d n φ) (gsTest d i) = 0 := by
  rw [covBil_sub_left hd, gsProj, covBil_sum_smul_left hd,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hji => by rw [covBil_gsTest_of_ne hd hji, mul_zero],
    covBil_mul_self_gsTest hd]
  ring

/-- `B(φ, φ) = B(Π_n φ, Π_n φ) + B(φ − Π_n φ, φ − Π_n φ)`. -/
theorem covBil_self_eq_gsProj_add (n : ℕ) (φ : TestRd d) :
    Copy.covBil φ φ = Copy.covBil (gsProj d n φ) (gsProj d n φ) +
      Copy.covBil (φ - gsProj d n φ) (φ - gsProj d n φ) := by
  have e := covBil_gsProj_right hd n φ φ
  have e2 := covBil_comm hd (gsProj d n φ) φ
  have h1 : Copy.covBil (φ - gsProj d n φ) (φ - gsProj d n φ) = Copy.covBil φ φ - Copy.covBil (gsProj d n φ) φ -
      (Copy.covBil φ (gsProj d n φ) - Copy.covBil (gsProj d n φ) (gsProj d n φ)) := by
    rw [covBil_sub_left hd, covBil_comm hd φ (φ - gsProj d n φ), covBil_sub_left hd,
      covBil_comm hd (gsProj d n φ) (φ - gsProj d n φ), covBil_sub_left hd]
  rw [h1]
  linarith

end Det

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `h(R)` is independent of `ℱ_n` whenever `B(R, ψ_i) = 0` for all `i < n`. -/
theorem _root_.GMCTilings.IsCovField.indep_gsSigma_of_covBil [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hh : GMCTilings.IsCovField h P) (n : ℕ) {R : TestRd d} (hR : ∀ i < n, Copy.covBil R (gsTest d i) = 0) :
    Indep (gsSigma d h n) (MeasurableSpace.comap (fun ω => h ω R) inferInstance) P := by
  let X : Unit → Ω → ℝ := fun _ ω => h ω R
  let Y : Fin n → Ω → ℝ := fun i ω => h ω (gsTest d i)
  have hG : IsGaussianProcess (Sum.elim X Y) P := by
    have e : Sum.elim X Y = (fun (φ : TestRd d) (ω : Ω) => h ω φ) ∘
        (Sum.elim (fun _ : Unit => R) fun i : Fin n => gsTest d i) := by
      funext s
      cases s <;> rfl
    rw [e]
    exact hh.gaussian.comp_right _
  have hind := hG.indepFun_of_covariance_eq_zero (fun _ => (hh.measurable_eval _).aemeasurable)
    (fun i => (hh.measurable_eval _).aemeasurable) fun _ i => by
      rw [hh.cov, ← Copy.covBil_eq]
      exact hR i i.2
  rw [IndepFun_iff_Indep] at hind
  set F : Ω → Unit → ℝ := fun ω _ => h ω R
  set G : Ω → Fin n → ℝ := fun ω i => h ω (gsTest d i)
  have hle₂ : gsSigma d h n ≤ MeasurableSpace.comap G MeasurableSpace.pi := by
    refine iSup₂_le fun i hi => Measurable.comap_le ?_
    exact (measurable_pi_apply (⟨i, Finset.mem_range.1 hi⟩ : Fin n)).comp (comap_measurable G)
  have hle₁ : MeasurableSpace.comap (fun ω => h ω R) inferInstance ≤ MeasurableSpace.comap F MeasurableSpace.pi :=
    Measurable.comap_le ((measurable_pi_apply ()).comp (comap_measurable F))
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hle₂) hle₁

/-- `E e^{γ h(R) − γ² B(R,R)/2} = 1`. -/
theorem _root_.GMCTilings.IsCovField.lintegral_wick_eq_one [IsProbabilityMeasure P] (hh : GMCTilings.IsCovField h P)
    (γ : ℝ) (R : TestRd d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * h ω R - γ ^ 2 / 2 * Copy.covBil R R)) ∂P = 1 := by
  have e : (fun ω => Real.exp (γ * h ω R - γ ^ 2 / 2 * Copy.covBil R R)) =
      fun ω => Real.exp (-(γ ^ 2 / 2 * Copy.covBil R R)) * Real.exp (γ * h ω R) := by
    funext ω
    rw [← Real.exp_add]
    ring_nf
  have hi : Integrable (fun ω => Real.exp (γ * h ω R - γ ^ 2 / 2 * Copy.covBil R R)) P := by
    rw [e]
    exact (hh.integrable_exp_apply _ _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), e, integral_const_mul,
    hh.integral_exp_apply, ← Real.exp_add, ← Copy.covBil_eq,
    show -(γ ^ 2 / 2 * Copy.covBil R R) + γ ^ 2 * Copy.covBil R R / 2 = 0 by ring, Real.exp_zero,
    ENNReal.ofReal_one]

theorem measurable_eval_gsProj_gsSigma (hd : 2 ≤ d) (n : ℕ) (a : TestRd d) :
    Measurable[gsSigma d h n] fun ω => h ω (gsProj d n a) := by
  have e : (fun ω => h ω (gsProj d n a)) = fun ω =>
      ∑ i ∈ Finset.range n, Copy.covBil a (gsTest d i) * h ω (gsTest d i) := by
    funext ω
    simp only [gsProj, map_sum, map_smul, smul_eq_mul]
  rw [e]
  letI : MeasurableSpace Ω := gsSigma d h n
  exact Finset.measurable_sum _ fun i hi => (measurable_eval_gsSigma h n i (Finset.mem_range.1 hi)).const_mul _

/-- **Conditioning a Wick exponential on `ℱ_n`** (blueprint L1, proof of Prop L1.10): for `A ∈ ℱ_n`,
`E[1_A e^{γ h(a) − γ² B(a,a)/2}] = E[1_A e^{γ h(Π_n a) − γ² B(Π_n a, Π_n a)/2}]`. -/
theorem _root_.GMCTilings.IsCovField.setLIntegral_wick_gsProj [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hh : GMCTilings.IsCovField h P) (γ : ℝ) (n : ℕ) (a : TestRd d) {s : Set Ω}
    (hs : MeasurableSet[gsSigma d h n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Real.exp (γ * h ω a - γ ^ 2 / 2 * Copy.covBil a a)) ∂P =
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (γ * h ω (gsProj d n a) -
        γ ^ 2 / 2 * Copy.covBil (gsProj d n a) (gsProj d n a))) ∂P := by
  have hsm : MeasurableSet s := hh.gsSigma_le n s hs
  set R : TestRd d := a - gsProj d n a with hRdef
  set U : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (γ * h ω (gsProj d n a) -
    γ ^ 2 / 2 * Copy.covBil (gsProj d n a) (gsProj d n a))) with hU
  set V : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (γ * h ω R - γ ^ 2 / 2 * Copy.covBil R R)) with hV
  have hsplit : ∀ ω, ENNReal.ofReal (Real.exp (γ * h ω a - γ ^ 2 / 2 * Copy.covBil a a)) = U ω * V ω := by
    intro ω
    have e1 : h ω a = h ω (gsProj d n a) + h ω R := by
      rw [hRdef, map_sub]
      ring
    rw [hU, hV, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, e1,
      covBil_self_eq_gsProj_add hd n a]
    congr 2
    ring
  simp_rw [hsplit]
  rw [← lintegral_indicator hsm, ← lintegral_indicator hsm]
  have e2 : (s.indicator fun ω => U ω * V ω) = fun ω => s.indicator U ω * V ω := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [e2]
  have hUm : Measurable[gsSigma d h n] fun ω => s.indicator U ω := by
    letI : MeasurableSpace Ω := gsSigma d h n
    exact (((measurable_eval_gsProj_gsSigma hd n a).const_mul γ).sub_const _).exp.ennreal_ofReal.indicator hs
  have hVm : Measurable[MeasurableSpace.comap (fun ω => h ω R) inferInstance] V := by
    have h1 : Measurable[MeasurableSpace.comap (fun ω => h ω R) inferInstance] fun ω => h ω R := comap_measurable _
    exact ((h1.const_mul γ).sub_const _).exp.ennreal_ofReal
  have hRi : ∀ i < n, Copy.covBil R (gsTest d i) = 0 := fun i hi => covBil_sub_gsProj_gsTest hd n a hi
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (hh.gsSigma_le n)
    (hh.measurable_eval _).comap_le (hh.indep_gsSigma_of_covBil hd n hRi) hUm hVm, hV,
    hh.lintegral_wick_eq_one γ R, mul_one]

/-- **`E[W_a(f) | ℱ_n] = W_{Π_n a}(f)`** for Wick masses of test-function families, in integrated form. -/
theorem _root_.GMCTilings.IsCovField.setLIntegral_famMass_gsProj [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hh : GMCTilings.IsCovField h P) (γ : ℝ) (n : ℕ) {a : Rd d → TestRd d}
    (ha : Measurable fun p : Ω × Rd d => h p.1 (a p.2))
    (hpa : Measurable fun p : Ω × Rd d => h p.1 (gsProj d n (a p.2)))
    (haa : Measurable fun x => Copy.covBil (a x) (a x))
    (hpaa : Measurable fun x => Copy.covBil (gsProj d n (a x)) (gsProj d n (a x)))
    {f : Rd d → ℝ} (hf : Measurable f) {s : Set Ω} (hs : MeasurableSet[gsSigma d h n] s) :
    ∫⁻ ω in s, famMass γ a f (h ω) ∂P = ∫⁻ ω in s, famMass γ (fun x => gsProj d n (a x)) f (h ω) ∂P := by
  unfold famMass
  have hF1 : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (γ * h p.1 (a p.2) - γ ^ 2 / 2 * Copy.covBil (a p.2) (a p.2))) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((ha.const_mul γ).sub ((haa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  have hF2 : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (γ * h p.1 (gsProj d n (a p.2)) -
        γ ^ 2 / 2 * Copy.covBil (gsProj d n (a p.2)) (gsProj d n (a p.2)))) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((hpa.const_mul γ).sub ((hpaa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  rw [lintegral_lintegral_swap hF1.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap hF2.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (γ * h ω (a x) - γ ^ 2 / 2 * Copy.covBil (a x) (a x))) :=
    (((hh.measurable_eval _).const_mul γ).sub_const _).exp.ennreal_ofReal
  have hm2 : Measurable fun ω => ENNReal.ofReal (Real.exp (γ * h ω (gsProj d n (a x)) -
      γ ^ 2 / 2 * Copy.covBil (gsProj d n (a x)) (gsProj d n (a x)))) :=
    (((hh.measurable_eval _).const_mul γ).sub_const _).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2, hh.setLIntegral_wick_gsProj hd γ n (a x) hs]

end Field

end LBMHigherDim
