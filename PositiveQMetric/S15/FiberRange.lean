import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Conditional scalar ranges (SV-15.1)

The scalar conditional-fiber argument in Proposition 13.10, paper text lines 3261–3265.
An independent-copy comparison bounds the actual essential extrema. The resulting
full-measure interval transfers the same comparison to every coupling of the law.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- SV-15.1: the essential extrema of a positive finite scalar law satisfy the
same multiplicative comparison as two independent copies. -/
theorem essential_extrema_ratio_of_independent_copy
    (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (M : ℝ≥0) (hM : 1 ≤ M)
    (hposfin : ∀ᵐ z ∂μ, 0 < z ∧ z < ∞)
    (hcopy : ∀ᵐ z ∂μ.prod μ, z.2 ≤ (M : ℝ≥0∞) * z.1) :
    0 < essInf id μ ∧ essInf id μ ≤ essSup id μ ∧
      essSup id μ < ∞ ∧ essSup id μ ≤ (M : ℝ≥0∞) * essInf id μ := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hMt : (M : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hu : ∀ᵐ z ∂μ, z ≤ essSup id μ := ENNReal.ae_le_essSup id
  have hl : ∀ᵐ z ∂μ, essInf id μ ≤ z := ae_essInf_le
  have hc : ∀ᵐ z ∂μ, essSup id μ ≤ (M : ℝ≥0∞) * z :=
    (Measure.ae_ae_of_ae_prod hcopy).mono fun z hz => essSup_le_of_ae_le _ hz
  obtain ⟨z, hz, hcz⟩ := (hposfin.and hc).exists
  have hsupfin : essSup id μ < ∞ :=
    lt_of_le_of_lt hcz (ENNReal.mul_lt_top ENNReal.coe_lt_top hz.2)
  obtain ⟨y, hy, huy⟩ := (hposfin.and hu).exists
  have hsuppos : 0 < essSup id μ := lt_of_lt_of_le hy.1 huy
  have hdiv : essSup id μ / (M : ℝ≥0∞) ≤ essInf id μ :=
    le_essInf_of_ae_le _ (hc.mono fun z hz =>
      (ENNReal.div_le_iff hM0 hMt).2 (by simpa only [mul_comm, id_eq] using hz))
  have hinfpos : 0 < essInf id μ :=
    lt_of_lt_of_le (ENNReal.div_pos hsuppos.ne' hMt) hdiv
  obtain ⟨z, hlz, huz⟩ := (hl.and hu).exists
  exact ⟨hinfpos, hlz.trans huz, hsupfin,
    by simpa only [mul_comm] using (ENNReal.div_le_iff hM0 hMt).1 hdiv⟩

/-- SV-15.1, the blueprint's scalar helper. Both endpoints are finite, and may
be chosen to be the actual essential infimum and supremum of the scalar law. -/
theorem essential_range_ratio_of_independent_copy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ≥0∞) (hZ : Measurable Z) (M : ℝ≥0) (hM : 1 ≤ M)
    (hposfin : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞)
    (hcopy : ∀ᵐ z ∂(P.map Z).prod (P.map Z), z.2 ≤ (M : ℝ≥0∞) * z.1) :
    ∃ a b : ℝ≥0, 0 < a ∧ a ≤ b ∧ b ≤ M * a ∧
      ∀ᵐ ω ∂P, (a : ℝ≥0∞) ≤ Z ω ∧ Z ω ≤ b := by
  let μ := P.map Z
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map_iff hZ.aemeasurable |>.2 inferInstance
  have hp : ∀ᵐ z ∂μ, 0 < z ∧ z < ∞ :=
    (ae_map_iff hZ.aemeasurable
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const))).2 hposfin
  obtain ⟨hapos, hab, hbfin, hba⟩ :=
    essential_extrema_ratio_of_independent_copy μ M hM hp hcopy
  have hbtop : essSup id μ ≠ ∞ := hbfin.ne
  have hatop : essInf id μ ≠ ∞ := (lt_of_le_of_lt hab hbfin).ne
  let a := (essInf id μ).toNNReal
  let b := (essSup id μ).toNNReal
  have ha : (a : ℝ≥0∞) = essInf id μ := ENNReal.coe_toNNReal hatop
  have hb : (b : ℝ≥0∞) = essSup id μ := ENNReal.coe_toNNReal hbtop
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (ha ▸ hapos)
  · exact_mod_cast (show (a : ℝ≥0∞) ≤ b by simpa only [ha, hb] using hab)
  · exact_mod_cast (show (b : ℝ≥0∞) ≤ (M : ℝ≥0∞) * a by
      simpa only [ha, hb] using hba)
  · have hbounds : ∀ᵐ z ∂μ, (a : ℝ≥0∞) ≤ z ∧ z ≤ b := by
      simpa only [ha, hb, id_eq] using
        (ae_essInf_le (μ := μ) (f := id)).and (ENNReal.ae_le_essSup (μ := μ) id)
    exact (ae_map_iff hZ.aemeasurable
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))).1 hbounds

/-- Scalar comparison under every coupling with the same two marginals,
SV-15.1, paper text lines 3261–3265. -/
theorem comparison_of_same_law_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ≥0∞) (hZ : Measurable Z) (M : ℝ≥0) (hM : 1 ≤ M)
    (hposfin : ∀ᵐ ω ∂μ, 0 < Z ω ∧ Z ω < ∞)
    (hcopy : ∀ᵐ z ∂μ.prod μ, Z z.2 ≤ (M : ℝ≥0∞) * Z z.1)
    (ρ : Measure (Ω × Ω)) (hfst : ρ.fst = μ) (hsnd : ρ.snd = μ) :
    ∀ᵐ z ∂ρ, Z z.2 ≤ (M : ℝ≥0∞) * Z z.1 := by
  have hscalar : ∀ᵐ z ∂(μ.map Z).prod (μ.map Z),
      z.2 ≤ (M : ℝ≥0∞) * z.1 := by
    rw [Measure.map_prod_map μ μ hZ hZ]
    exact (ae_map_iff (hZ.prodMap hZ).aemeasurable
      (measurableSet_le measurable_snd (measurable_fst.const_mul _))).2 hcopy
  obtain ⟨a, b, _, _, hba, hbnds⟩ :=
    essential_range_ratio_of_independent_copy μ Z hZ M hM hposfin hscalar
  have hborel : MeasurableSet {z | (a : ℝ≥0∞) ≤ Z z ∧ Z z ≤ b} :=
    (measurableSet_le measurable_const hZ).inter
      (measurableSet_le hZ measurable_const)
  have hf : ∀ᵐ z ∂ρ, (a : ℝ≥0∞) ≤ Z z.1 ∧ Z z.1 ≤ b :=
    (ae_map_iff measurable_fst.aemeasurable hborel).1 (by
      change ∀ᵐ z ∂ρ.fst, (a : ℝ≥0∞) ≤ Z z ∧ Z z ≤ b
      rwa [hfst])
  have hs : ∀ᵐ z ∂ρ, (a : ℝ≥0∞) ≤ Z z.2 ∧ Z z.2 ≤ b :=
    (ae_map_iff measurable_snd.aemeasurable hborel).1 (by
      change ∀ᵐ z ∂ρ.snd, (a : ℝ≥0∞) ≤ Z z ∧ Z z ≤ b
      rwa [hsnd])
  filter_upwards [hf, hs] with z hzf hzs
  exact hzs.2.trans ((by exact_mod_cast hba :
    (b : ℝ≥0∞) ≤ (M : ℝ≥0∞) * a).trans (mul_le_mul_right hzf.1 _))

/-- Countably many rational coordinates compare on one event for every coupling
of two copies of their law (SV-15.1). -/
theorem countable_comparison_of_same_law_coupling
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ≥0∞) (hZ : ∀ i, Measurable (Z i)) (M : ℝ≥0) (hM : 1 ≤ M)
    (hposfin : ∀ i, ∀ᵐ ω ∂μ, 0 < Z i ω ∧ Z i ω < ∞)
    (hcopy : ∀ᵐ z ∂μ.prod μ, ∀ i, Z i z.2 ≤ (M : ℝ≥0∞) * Z i z.1)
    (ρ : Measure (Ω × Ω)) (hfst : ρ.fst = μ) (hsnd : ρ.snd = μ) :
    ∀ᵐ z ∂ρ, ∀ i, Z i z.2 ≤ (M : ℝ≥0∞) * Z i z.1 := by
  rw [ae_all_iff]
  intro i
  exact comparison_of_same_law_coupling μ (Z i) (hZ i) M hM (hposfin i)
    (hcopy.mono fun z hz => hz i) ρ hfst hsnd

/-- SV-15.1: the countable rational coordinate array has a measurable core of
full measure, and every pair of points in that core satisfies comparison. -/
theorem exists_measurable_comparison_core
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → Ω → ℝ≥0∞) (hZ : ∀ i, Measurable (Z i)) (M : ℝ≥0) (hM : 1 ≤ M)
    (hposfin : ∀ i, ∀ᵐ ω ∂μ, 0 < Z i ω ∧ Z i ω < ∞)
    (hcopy : ∀ᵐ z ∂μ.prod μ, ∀ i, Z i z.2 ≤ (M : ℝ≥0∞) * Z i z.1) :
    ∃ C : Set Ω, MeasurableSet C ∧ μ C = 1 ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, Z i y ≤ (M : ℝ≥0∞) * Z i x := by
  classical
  have hrange : ∀ i, ∃ a b : ℝ≥0, 0 < a ∧ a ≤ b ∧ b ≤ M * a ∧
      ∀ᵐ ω ∂μ, (a : ℝ≥0∞) ≤ Z i ω ∧ Z i ω ≤ b := by
    intro i
    apply essential_range_ratio_of_independent_copy μ (Z i) (hZ i) M hM (hposfin i)
    rw [Measure.map_prod_map μ μ (hZ i) (hZ i)]
    exact (ae_map_iff ((hZ i).prodMap (hZ i)).aemeasurable
      (measurableSet_le measurable_snd (measurable_fst.const_mul _))).2
      (hcopy.mono fun z hz => hz i)
  choose a b _ _ hba hbounds using hrange
  let C : Set Ω := {x | ∀ i, (a i : ℝ≥0∞) ≤ Z i x ∧ Z i x ≤ b i}
  have hC : MeasurableSet C := by
    simp only [C, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const (hZ i)).inter
        (measurableSet_le (hZ i) measurable_const)
  have hfull : ∀ᵐ x ∂μ, x ∈ C := ae_all_iff.mpr hbounds
  refine ⟨C, hC, (mem_ae_iff_prob_eq_one hC).1 hfull, ?_⟩
  intro x hx y hy i
  exact (hy i).2.trans ((by exact_mod_cast hba i :
    (b i : ℝ≥0∞) ≤ (M : ℝ≥0∞) * a i).trans
      (mul_le_mul_right (hx i).1 _))

end PositiveQMetric.S15
