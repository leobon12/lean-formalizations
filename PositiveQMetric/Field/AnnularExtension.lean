import PositiveQMetric.Field.AnnularBounded
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Extension of Gaussian block inequalities to nonnegative random variables

The expectations below are extended nonnegative integrals, so infinite moments
retain their mathematical meaning. Bounded rescaling and monotone truncation
remove the library's `[0,1]` restriction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace PositiveQMetric

/-- Homogeneity extends a unit-bounded functional inequality to bounded functions. -/
theorem blockBound_rescale {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (m : Fin n → MeasurableSpace Ω) {p : ℝ} (hp : 0 < p)
    (hunit : ∀ F : Fin n → Ω → ℝ,
      (∀ i, Measurable[m i] (F i)) →
      (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
      ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹)
    (F : Fin n → Ω → ℝ) (hFm : ∀ i, Measurable[m i] (F i))
    (hF0 : ∀ i ω, 0 ≤ F i ω) {C : ℝ} (hC : 0 < C)
    (hFC : ∀ i ω, F i ω ≤ C) :
    ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ := by
  let A : ℝ := C⁻¹
  have hA : 0 < A := inv_pos.2 hC
  let G : Fin n → Ω → ℝ := fun i ω => A * F i ω
  have hGm : ∀ i, Measurable[m i] (G i) := fun i => (hFm i).const_mul A
  have hG01 : ∀ i ω, 0 ≤ G i ω ∧ G i ω ≤ 1 := by
    intro i ω
    refine ⟨mul_nonneg hA.le (hF0 i ω), ?_⟩
    change C⁻¹ * F i ω ≤ 1
    calc
      C⁻¹ * F i ω ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (hFC i ω) hA.le
      _ = 1 := inv_mul_cancel₀ hC.ne'
  have hb := hunit G hGm hG01
  have hl : (∫ ω, ∏ i, G i ω ∂P) = A ^ n * ∫ ω, ∏ i, F i ω ∂P := by
    simp only [G, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact integral_const_mul _ _
  have hr (i : Fin n) : (∫ ω, G i ω ^ p ∂P) ^ p⁻¹ =
      A * (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ := by
    have heq : (fun ω => G i ω ^ p) = fun ω => A ^ p * F i ω ^ p := by
      funext ω
      exact Real.mul_rpow hA.le (hF0 i ω)
    rw [heq, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hA.le _) (integral_nonneg
      (fun ω => Real.rpow_nonneg (hF0 i ω) _)), ← Real.rpow_mul hA.le,
      mul_inv_cancel₀ hp.ne', Real.rpow_one]
  rw [hl] at hb
  simp_rw [hr] at hb
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  exact le_of_mul_le_mul_left hb (pow_pos hA n)

/-- Monotone truncation extends a bounded block inequality to all nonnegative
real random variables. This is valid with arbitrary infinite expectations. -/
theorem blockBound_nonnegative {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (m : Fin n → MeasurableSpace Ω) (hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω))
    {p : ℝ} (hp : 0 < p)
    (hunit : ∀ F : Fin n → Ω → ℝ,
      (∀ i, Measurable[m i] (F i)) →
      (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
      ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹)
    (F : Fin n → Ω → ℝ) (hFm : ∀ i, Measurable[m i] (F i))
    (hF0 : ∀ i ω, 0 ≤ F i ω) :
    ∫⁻ ω, ENNReal.ofReal (∏ i, F i ω) ∂P ≤
      ∏ i, (∫⁻ ω, ENNReal.ofReal (F i ω) ^ p ∂P) ^ p⁻¹ := by
  classical
  let T : ℕ → Fin n → Ω → ℝ := fun k i ω => min (F i ω) (k + 1 : ℝ)
  have hTm : ∀ k i, Measurable[m i] (T k i) := fun k i => (hFm i).min measurable_const
  have hT0 : ∀ k i ω, 0 ≤ T k i ω := fun k i ω => le_min (hF0 i ω) (by positivity)
  have hTC : ∀ k i ω, T k i ω ≤ (k + 1 : ℝ) := fun k i ω => min_le_right _ _
  have hTm' : ∀ k i, Measurable (T k i) := fun k i => (hTm k i).mono (hm i) le_rfl
  have hTPi : ∀ k i, Integrable (fun ω => T k i ω ^ p) P := by
    intro k i
    apply Integrable.of_bound ((hTm' k i).pow_const p).aestronglyMeasurable ((k + 1 : ℝ) ^ p)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hT0 k i ω) _)]
      exact Real.rpow_le_rpow (hT0 k i ω) (hTC k i ω) hp.le
  have hprodI (k : ℕ) : Integrable (fun ω => ∏ i, T k i ω) P := by
    apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ => hTm' k i)).aestronglyMeasurable
      ((k + 1 : ℝ) ^ n)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => hT0 k i ω))]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hT0 k i ω) (fun i _ => hTC k i ω)
  have hb (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (∏ i, T k i ω) ∂P) ≤
      ∏ i, (∫⁻ ω, ENNReal.ofReal (F i ω) ^ p ∂P) ^ p⁻¹ := by
    have hh := blockBound_rescale P m hp hunit (T k) (hTm k) (hT0 k)
      (by positivity : 0 < (k + 1 : ℝ)) (hTC k)
    have hleft := ofReal_integral_eq_lintegral_ofReal (hprodI k)
      (ae_of_all _ fun ω => Finset.prod_nonneg (fun i _ => hT0 k i ω))
    rw [← hleft]
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_le_prod
      intro i hi
      rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg
        (fun ω => Real.rpow_nonneg (hT0 k i ω) _)) (inv_nonneg.2 hp.le),
        ofReal_integral_eq_lintegral_ofReal (hTPi k i)
          (ae_of_all _ fun ω => Real.rpow_nonneg (hT0 k i ω) _)]
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.2 hp.le)
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (T k i ω ^ p) ≤ ENNReal.ofReal (F i ω) ^ p
      rw [← ENNReal.ofReal_rpow_of_nonneg (hT0 k i ω) hp.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hp.le
    · intro i hi
      exact Real.rpow_nonneg (integral_nonneg (fun ω => Real.rpow_nonneg (hT0 k i ω) _)) _
  have hGm : ∀ k, Measurable (fun ω => ENNReal.ofReal (∏ i, T k i ω)) := fun k =>
    (Finset.measurable_prod _ (fun i _ => hTm' k i)).ennreal_ofReal
  have hmono : Monotone (fun k ω => ENNReal.ofReal (∏ i, T k i ω)) := by
    intro k l hkl ω
    apply ENNReal.ofReal_le_ofReal
    apply Finset.prod_le_prod₀ (fun i _ => hT0 k i ω)
    intro i hi
    dsimp [T]
    gcongr
  have heq (ω : Ω) : (⨆ k, ENNReal.ofReal (∏ i, T k i ω)) = ENNReal.ofReal (∏ i, F i ω) := by
    apply le_antisymm
    · apply iSup_le
      intro k
      apply ENNReal.ofReal_le_ofReal
      exact Finset.prod_le_prod₀ (fun i _ => hT0 k i ω) (fun i _ => min_le_left _ _)
    · obtain ⟨k, hk⟩ := exists_nat_gt (∑ i, F i ω)
      apply le_iSup_of_le k
      have hcap (i : Fin n) : F i ω ≤ (k + 1 : ℝ) := by
        have hi := Finset.single_le_sum (s := Finset.univ) (f := fun i => F i ω)
          (fun i _ => hF0 i ω) (Finset.mem_univ i)
        linarith
      simp only [T, min_eq_left (hcap _), le_refl]
  calc
    (∫⁻ ω, ENNReal.ofReal (∏ i, F i ω) ∂P) =
        ∫⁻ ω, ⨆ k, ENNReal.ofReal (∏ i, T k i ω) ∂P := lintegral_congr (fun ω => (heq ω).symm)
    _ = ⨆ k, ∫⁻ ω, ENNReal.ofReal (∏ i, T k i ω) ∂P := lintegral_iSup hGm hmono
    _ ≤ _ := iSup_le hb

end PositiveQMetric
