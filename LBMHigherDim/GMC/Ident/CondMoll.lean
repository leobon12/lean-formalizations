import LBMHigherDim.GMC.Ident.ProjMass

/-!
# `E[µ^δ(f) | ℱ_n] = W_{Π_n ρ_δ}(f n_δ)` (blueprint L1, proof of Proposition L1.10, (ii))

For `f ≥ 0` in `C_c`, GST's mollified mass `µ^δ(f)` has conditional expectation given the Gram–Schmidt σ-algebra `ℱ_n`
equal to the Wick mass of the projected family `x ↦ Π_n ρ_{δ,x}` (`IsCovField.condExp_gmcInt`). This is the
Gaussian-conditioning step of the blueprint (`E[e^{γX − γ² Var X/2} | ℱ_n] = e^{γ X^{(n)} − γ² Var X^{(n)}/2}` with conditional
Fubini), proved through `IsCovField.setLIntegral_famMass_gsProj`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem measurable_covBil_gsProj_mollTest_diag (hd : 2 ≤ d) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun x : Rd d => Copy.covBil (gsProj d n (mollTest δ x)) (gsProj d n (mollTest δ x)) := by
  simp_rw [covBil_gsProj hd]
  exact Finset.measurable_sum _ fun i _ => (continuous_covBil_mollTest_left hd _ hδ).measurable.mul
    (continuous_covBil_mollTest_left hd _ hδ).measurable

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `E W_a(f) = ∫ f` for a test-function family `a` (`f ≥ 0`). -/
theorem _root_.GMCTilings.IsCovField.lintegral_famMass [IsProbabilityMeasure P] (hh : GMCTilings.IsCovField h P)
    (γ : ℝ) {a : Rd d → TestRd d} (ha : Measurable fun p : Ω × Rd d => h p.1 (a p.2))
    (haa : Measurable fun x => Copy.covBil (a x) (a x)) {f : Rd d → ℝ} (hf : Measurable f) :
    ∫⁻ ω, famMass γ a f (h ω) ∂P = ∫⁻ x, ENNReal.ofReal (f x) := by
  unfold famMass
  have hF : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (γ * h p.1 (a p.2) - γ ^ 2 / 2 * Copy.covBil (a p.2) (a p.2))) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((ha.const_mul γ).sub ((haa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_const_mul _ (((hh.measurable_eval _).const_mul γ).sub_const _).exp.ennreal_ofReal,
    hh.lintegral_wick_eq_one γ (a x), mul_one]

theorem _root_.GMCTilings.IsCovField.measurable_famMass_mollTest (hh : GMCTilings.IsCovField h P) (hd : 2 ≤ d)
    (β : ℝ) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun ω => famMass β (fun x => mollTest δ x) f (h ω) := by
  unfold famMass
  have ha := hh.measurable_eval_mollTest hδ
  have haa := (continuous_covBil_mollTest_diag hd hδ).measurable
  have hF : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2) *
      ENNReal.ofReal (Real.exp (β * h p.1 (mollTest δ p.2) -
        β ^ 2 / 2 * Copy.covBil (mollTest δ p.2) (mollTest δ p.2))) :=
    (hf.comp measurable_snd).ennreal_ofReal.mul
      (((ha.const_mul β).sub ((haa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  exact hF.lintegral_prod_right'

/-- `ω ↦ W_{Π_n ρ_δ}(f n_δ)[h ω]` is `ℱ_n`-measurable. -/
theorem measurable_projMass_gsSigma (hd : 2 ≤ d) (β : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ}
    (hf : Continuous f) : Measurable[gsSigma d h n] fun ω => projMass β n δ f (h ω) := by
  letI : MeasurableSpace Ω := gsSigma d h n
  unfold projMass famMass
  have hG : Measurable fun p : Ω × Rd d => h p.1 (gsProj d n (mollTest δ p.2)) := by
    simp_rw [eval_gsProj]
    exact Finset.measurable_sum _ fun i hi =>
      ((continuous_covBil_mollTest_left hd _ hδ).measurable.comp measurable_snd).mul
        ((measurable_eval_gsSigma h n i (Finset.mem_range.1 hi)).comp measurable_fst)
  have hpaa := measurable_covBil_gsProj_mollTest_diag hd n hδ
  have hF : Measurable fun p : Ω × Rd d => ENNReal.ofReal (f p.2 * nnK β δ p.2) *
      ENNReal.ofReal (Real.exp (β * h p.1 (gsProj d n (mollTest δ p.2)) -
        β ^ 2 / 2 * Copy.covBil (gsProj d n (mollTest δ p.2)) (gsProj d n (mollTest δ p.2)))) :=
    (((hf.mul (continuous_nnK hd β hδ)).measurable).comp measurable_snd).ennreal_ofReal.mul
      (((hG.const_mul β).sub ((hpaa.comp measurable_snd).const_mul _)).exp.ennreal_ofReal)
  exact hF.lintegral_prod_right'

/-- **`E[µ^δ(f) | ℱ_n] = W_{Π_n ρ_δ}(f n_δ)`** (blueprint L1, proof of Prop L1.10), `f ≥ 0` in `C_c`, `δ ∈ (0,1]`. -/
theorem _root_.GMCTilings.IsCovField.condExp_gmcInt [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hh : GMCTilings.IsCovField h P) (β : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Rd d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    P[fun ω => gmcInt β (h ω) δ f | gsSigma d h n] =ᵐ[P] fun ω => (projMass β n δ f (h ω)).toReal := by
  set f' : Rd d → ℝ := fun x => f x * nnK β δ x with hf'def
  have hf'c : Continuous f' := hf.mul (continuous_nnK hd β hδ)
  have ha := hh.measurable_eval_mollTest hδ
  have hpa := hh.measurable_eval_gsProj_mollTest hd n hδ
  have haa := (continuous_covBil_mollTest_diag hd hδ).measurable
  have hpaa := measurable_covBil_gsProj_mollTest_diag hd n hδ
  have hset : ∀ s, MeasurableSet[gsSigma d h n] s →
      ∫⁻ ω in s, famMass β (fun x => mollTest δ x) f' (h ω) ∂P = ∫⁻ ω in s, projMass β n δ f (h ω) ∂P :=
    fun s hs => hh.setLIntegral_famMass_gsProj hd β n ha hpa haa hpaa hf'c.measurable hs
  have hFm := hh.measurable_famMass_mollTest hd β hδ hf'c.measurable
  have hGm' := measurable_projMass_gsSigma (h := h) hd β n hδ hf
  have hGm : Measurable fun ω => projMass β n δ f (h ω) := hGm'.mono (hh.gsSigma_le n) le_rfl
  have hfin : ∫⁻ ω, famMass β (fun x => mollTest δ x) f' (h ω) ∂P ≠ ⊤ := by
    rw [hh.lintegral_famMass β ha haa hf'c.measurable]
    exact (hf'c.integrable_of_hasCompactSupport hfc.mul_right).lintegral_lt_top.ne
  have hfin2 : ∫⁻ ω, projMass β n δ f (h ω) ∂P ≠ ⊤ := by
    have := hset univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rwa [← this]
  have hX : (fun ω => gmcInt β (h ω) δ f) = fun ω => (famMass β (fun x => mollTest δ x) f' (h ω)).toReal :=
    funext fun ω => gmcInt_eq_famMass hd β (h ω) hδ hf hf0
  have hXint : Integrable (fun ω => gmcInt β (h ω) δ f) P :=
    (hh.memLp_gmcInt hd β hδ hδ1 hf hfc).integrable one_le_two
  have hGint : Integrable (fun ω => (projMass β n δ f (h ω)).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hfin2
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hh.gsSigma_le n) hXint (fun s _ _ => hGint.integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · rw [hX, integral_toReal hGm.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hGm hfin2)),
      integral_toReal hFm.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hFm hfin)), hset s hs]
  · letI : MeasurableSpace Ω := gsSigma d h n
    exact hGm'.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable

end Field

end LBMHigherDim
