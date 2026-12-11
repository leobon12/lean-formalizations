import ParameterizedWalk.Walk.GreenBound
import ParameterizedWalk.Walk.Assembly

/-!
# Laplace transforms of sums of independent exponential holding times

The computation behind Paper (2.43): if `S ~ Exp(α)` then `E[e^{-λ S}] = α/(α+λ)`, for countable independent sums.

* `integral_exp_neg_mul_expMeasure_one`: `E[e^{-t e}] = (1+t)⁻¹` for `e ~ Exp(1)`;
* `integral_exp_neg_sum_expFamily`: the same for finite independent sums;
* `tendsto_prod_integral_exp_neg_tsum`: the same for a countable sum which is a.s. finite.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

namespace ParameterizedWalk

open ReflectedWalk

/-- The Laplace transform of `Exp(1)`. -/
lemma integral_exp_neg_mul_expMeasure_one {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x) ∂expMeasure 1 = (1 + t)⁻¹ := by
  have hpdf : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [show expMeasure 1 = volume.withDensity (gammaPDF 1 1) from rfl,
    integral_withDensity_eq_integral_toReal_smul hpdf (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ => (gammaPDF 1 1 x).toReal • Real.exp (-t * x)) =
      (Ici (0 : ℝ)).indicator fun x => Real.exp (-(1 + t) * x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx), gammaPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have h1 : (1 : ℝ) ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) = 1 := by simp [Real.Gamma_one]
      rw [h1, one_mul, ← Real.exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem (by simpa using hx), gammaPDF_of_neg (not_le.mp hx)]
      simp
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by linarith) 0]
  have : (1 + t) ≠ 0 := by positivity
  field_simp
  simp

/-- The Laplace transform of a finite independent sum of exponentials. -/
theorem integral_exp_neg_sum_expFamily (F : Finset (ℕ →₀ ℕ)) {t : (ℕ →₀ ℕ) → ℝ} (ht : ∀ a, 0 ≤ t a) :
    ∫ e, Real.exp (-∑ a ∈ F, t a * e a) ∂expFamily = ∏ a ∈ F, (1 + t a)⁻¹ := by
  have hind : iIndepFun (fun (a : ℕ →₀ ℕ) (e : (ℕ →₀ ℕ) → ℝ) => e a) expFamily :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hsub : iIndepFun (fun (a : F) (e : (ℕ →₀ ℕ) → ℝ) => e a) expFamily :=
    hind.precomp Subtype.val_injective
  have hprod := hsub.integral_fun_prod_comp (f := fun (a : F) (x : ℝ) => Real.exp (-t a * x))
    (fun a => (measurable_pi_apply (a : ℕ →₀ ℕ)).aemeasurable)
    (fun a => (by fun_prop : Measurable fun x : ℝ => Real.exp (-t a * x)).aestronglyMeasurable)
  have hsplit : ∀ e : (ℕ →₀ ℕ) → ℝ, Real.exp (-∑ a ∈ F, t a * e a) =
      ∏ a : F, Real.exp (-t a * e a) := by
    intro e
    rw [← Real.exp_sum, Finset.sum_coe_sort F (fun a => -t a * e a), ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  simp_rw [hsplit]
  rw [hprod, ← Finset.prod_coe_sort F (fun a => (1 + t a)⁻¹)]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hmeas : Measurable fun x : ℝ => Real.exp (-t a * x) := by fun_prop
  have hmap := Existence.expFamily_map_eval (a : ℕ →₀ ℕ)
  rw [← integral_exp_neg_mul_expMeasure_one (ht a), ← hmap,
    integral_map (measurable_pi_apply _).aemeasurable hmeas.aestronglyMeasurable]

/-- **The Laplace transform of a countable independent sum of exponentials**, along an exhaustion of the index set by finite
sets, if the sum is a.s. finite. -/
theorem tendsto_prod_integral_exp_neg_tsum {S : Set (ℕ →₀ ℕ)} {F : ℕ → Finset (ℕ →₀ ℕ)} (hF : Monotone F)
    (hsub : ∀ n, (↑(F n) : Set (ℕ →₀ ℕ)) ⊆ S) (hcov : ∀ a ∈ S, ∃ n, a ∈ F n) {lam : ℝ} (hlam : 0 ≤ lam)
    {r : (ℕ →₀ ℕ) → ℝ} (hr : ∀ a, 0 ≤ r a)
    (hfin : ∀ᵐ e ∂expFamily, ∑' a : S, ENNReal.ofReal (e a * r a) ≠ ⊤) :
    Tendsto (fun n => ∏ a ∈ F n, (1 + lam * r a)⁻¹) atTop
      (𝓝 (∫ e, Real.exp (-lam * (∑' a : S, ENNReal.ofReal (e a * r a)).toReal) ∂expFamily)) := by
  have hrep : ∀ n, ∏ a ∈ F n, (1 + lam * r a)⁻¹ =
      ∫ e, Real.exp (-∑ a ∈ F n, (lam * r a) * e a) ∂expFamily := fun n =>
    (integral_exp_neg_sum_expFamily (F n) fun a => mul_nonneg hlam (hr a)).symm
  simp_rw [hrep]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
    (fun n => ?_) ?_
  · have : Measurable fun e : (ℕ →₀ ℕ) → ℝ => Real.exp (-∑ a ∈ F n, (lam * r a) * e a) := by
      refine Real.measurable_exp.comp (Measurable.neg ?_)
      exact Finset.measurable_sum _ fun a _ => (measurable_pi_apply a).const_mul _
    exact this.aestronglyMeasurable
  · filter_upwards [Existence.expFamily_ae_pos] with e he
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg hlam (hr a)) (he a).le
  · filter_upwards [Existence.expFamily_ae_pos, hfin] with e he hne
    have hsum : ∑' a : S, ENNReal.ofReal (e a * r a) =
        ⨆ n, ∑ a ∈ F n, ENNReal.ofReal (e a * r a) :=
      tsum_subtype_eq_iSup_sum (fun a => ENNReal.ofReal (e a * r a)) hF hsub hcov
    have hmono : Monotone fun n => ∑ a ∈ F n, ENNReal.ofReal (e a * r a) := fun m n hmn =>
      Finset.sum_le_sum_of_subset (hF hmn)
    have hlim : Tendsto (fun n => ∑ a ∈ F n, ENNReal.ofReal (e a * r a)) atTop
        (𝓝 (∑' a : S, ENNReal.ofReal (e a * r a))) := by
      rw [hsum]
      exact tendsto_atTop_iSup hmono
    have hreal := (ENNReal.tendsto_toReal hne).comp hlim
    have hval : ∀ n, ((fun x : ℝ≥0∞ => x.toReal) ∘ fun n => ∑ a ∈ F n, ENNReal.ofReal (e a * r a)) n =
        ∑ a ∈ F n, e a * r a := by
      intro n
      simp only [Function.comp]
      rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
      exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_ofReal (mul_nonneg (he a).le (hr a))
    have hreal' : Tendsto (fun n => ∑ a ∈ F n, e a * r a) atTop
        (𝓝 (∑' a : S, ENNReal.ofReal (e a * r a)).toReal) := hreal.congr hval
    have hexp := (Real.continuous_exp.tendsto _).comp (hreal'.const_mul (-lam))
    refine hexp.congr fun n => ?_
    simp only [Function.comp]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun a _ => by ring)

end ParameterizedWalk
