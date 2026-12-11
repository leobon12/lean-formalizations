import Mathlib

/-!
# The freezing lemma (blueprint L4, proof of Corollary L4.17(c); L5 notes, external result (ii))

If `U` is `𝓗`-measurable, `V` is independent of `𝓗` and `f` is bounded Borel, then
`E[f(U, V) | 𝓗] = φ(U)` a.s., `φ(u) = E f(u, V) = ∫ f(u, y) Law(V)(dy)` (`condExp_freeze`).
Proof: for `A ∈ 𝓗` the pair `((U, 1_A), V)` has the product law, and Fubini.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LBMHigherDim

/-- **The freezing lemma.** -/
theorem condExp_freeze {Ω E F : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [MeasurableSpace F] (hm : m ≤ mΩ) {U : Ω → E} {V : Ω → F}
    (hU : Measurable[m] U) (hV : Measurable V) (hind : Indep m (MeasurableSpace.comap V inferInstance) P)
    {f : E × F → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    P[fun ω => f (U ω, V ω) | m] =ᵐ[P] fun ω => ∫ y, f (U ω, y) ∂(P.map V) := by
  have hprobV : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hU' : Measurable U := hU.mono hm le_rfl
  set φ : E → ℝ := fun u => ∫ y, f (u, y) ∂(P.map V) with hφdef
  have hφ : Measurable φ := (hf.stronglyMeasurable.integral_prod_right' (ν := P.map V)).measurable
  have hφC : ∀ u, |φ u| ≤ C := fun u => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun y => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hC _
  have hfUV : Integrable (fun ω => f (U ω, V ω)) P :=
    Integrable.mono' (integrable_const C) (hf.comp (hU'.prodMk hV)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hφU : Integrable (fun ω => φ (U ω)) P :=
    Integrable.mono' (integrable_const C) (hφ.comp hU').aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφC _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfUV (fun A _ _ => hφU.integrableOn) (fun A hA _ => ?_)
    ((hφ.comp hU).stronglyMeasurable.aestronglyMeasurable)
  -- the pair `((U, 1_A), V)` has the product law
  set clamp : ℝ → ℝ := fun a => max 0 (min a 1) with hclamp
  have hclampm : Measurable clamp := by fun_prop
  have hcl01 : ∀ a, |clamp a| ≤ 1 := fun a => by
    rw [abs_le]; constructor <;> simp only [hclamp] <;> [exact (neg_nonpos.2 zero_le_one).trans (le_max_left _ _);
      exact max_le zero_le_one (min_le_right _ _)]
  set Ũ : Ω → E × ℝ := fun ω => (U ω, A.indicator (fun _ => (1 : ℝ)) ω) with hŨdef
  have hŨ : Measurable[m] Ũ := hU.prodMk (measurable_const.indicator hA)
  have hŨ' : Measurable Ũ := hŨ.mono hm le_rfl
  have hindF : IndepFun Ũ V P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hŨ.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hŨ'.aemeasurable hV.aemeasurable).1 hindF
  set G : (E × ℝ) × F → ℝ := fun p => clamp p.1.2 * f (p.1.1, p.2) with hGdef
  have hGm : Measurable G := (hclampm.comp (measurable_snd.comp measurable_fst)).mul
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hprobŨ : IsProbabilityMeasure (P.map Ũ) := (Measure.isProbabilityMeasure_map_iff hŨ'.aemeasurable).2 inferInstance
  have hGi : Integrable G ((P.map Ũ).prod (P.map V)) :=
    Integrable.mono' (integrable_const C) hGm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |clamp p.1.2| * |f (p.1.1, p.2)| ≤ 1 * C := by
            gcongr
            · exact hcl01 _
            · exact hC _
        _ = C := one_mul C)
  have hind1 : ∀ ω, clamp (A.indicator (fun _ => (1 : ℝ)) ω) = A.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases h : ω ∈ A <;> simp [hclamp, h]
  have e1 : ∫ ω in A, f (U ω, V ω) ∂P = ∫ ω, G (Ũ ω, V ω) ∂P := by
    rw [← integral_indicator (hm A hA)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hGdef, hŨdef, hind1]
    by_cases h : ω ∈ A <;> simp [h]
  have e2 : ∫ ω in A, φ (U ω) ∂P = ∫ ω, clamp (Ũ ω).2 * φ (Ũ ω).1 ∂P := by
    rw [← integral_indicator (hm A hA)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hŨdef, hind1]
    by_cases h : ω ∈ A <;> simp [h]
  rw [e1, e2]
  have hpair : Measurable fun ω => (Ũ ω, V ω) := hŨ'.prodMk hV
  have e3 : ∫ ω, clamp (Ũ ω).2 * φ (Ũ ω).1 ∂P = ∫ x, clamp x.2 * φ x.1 ∂(P.map Ũ) :=
    (integral_map (f := fun x : E × ℝ => clamp x.2 * φ x.1) hŨ'.aemeasurable
      ((hclampm.comp measurable_snd).mul (hφ.comp measurable_fst)).aestronglyMeasurable).symm
  rw [← integral_map hpair.aemeasurable hGm.aestronglyMeasurable, hmap, integral_prod G hGi, e3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hGdef, hφdef]
  rw [integral_const_mul]

end LBMHigherDim
