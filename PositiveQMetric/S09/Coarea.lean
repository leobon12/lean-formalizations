import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Deterministic subset coarea (SV-09.2)

This module proves the deterministic estimate (9.1) used in Lemma 9.1 of the
positive-Q metric paper, text lines 1757–1787. The finite-measure and positivity
conditions made explicit in blueprint SV-09.2 are retained. Layer cake first
proves integrability; truncation at the logarithmic threshold then gives the
sharp subset estimate. A separate conclusion includes null subsets.
-/

open MeasureTheory Set Filter

namespace PositiveQMetric

/-- The elementary exponential-tail consequence of layer cake used in SV-09.2.
The measure is finite, but need not be a probability measure. -/
theorem integral_le_of_exponential_tail
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} {D c : ℝ} (hf : Measurable f) (hnonneg : 0 ≤ᵐ[μ] f)
    (hD : 0 ≤ D) (hc : 0 < c)
    (htail : ∀ v ≥ 0, μ.real {x | v < f x} ≤ D * Real.exp (-c * v)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ D / c := by
  have hexp : IntegrableOn (fun v : ℝ => D * Real.exp (-c * v)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul D
  have hexpint : (∫ v : ℝ in Ioi 0, D * Real.exp (-c * v)) = D / c := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc) 0]
    simp [div_eq_mul_inv]
  have hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (D / c) := by
    rw [lintegral_eq_lintegral_meas_lt μ hnonneg hf.aemeasurable]
    calc
      (∫⁻ v : ℝ in Ioi 0, μ {x | v < f x}) ≤
          ∫⁻ v : ℝ in Ioi 0, ENNReal.ofReal (D * Real.exp (-c * v)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro v hv
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (htail v hv.le)
      _ = ENNReal.ofReal (D / c) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hexp]
        · rw [hexpint]
        · exact Eventually.of_forall (fun v => mul_nonneg hD (Real.exp_pos _).le)
  have hint : Integrable f μ :=
    ⟨hf.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).2
        (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg hD hc.le)).1
  rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact hbound

/-- SV-09.2, positive-measure case: (9.1) of Lemma 9.1, with integrability
proved from the tail bound. No regularity of `E` beyond measurability is used. -/
theorem subset_coarea_bound
    {J E : Set ℝ} {Z : ℝ → ℝ} {A c : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A)
    (_hJ : MeasurableSet J) (hJfin : volume J < ⊤)
    (hJpos : 0 < volume.real J) (hE : MeasurableSet E) (hEJ : E ⊆ J)
    (hZ : Measurable Z) (hZnonneg : ∀ t ∈ J, 0 ≤ Z t)
    (htail : ∀ v ≥ 0, volume.real {t | t ∈ J ∧ v < Z t} ≤
      volume.real J * min 1 (A * Real.exp (-c * v)))
    (hEpos : 0 < volume.real E) :
    IntegrableOn Z E ∧
      (∫ t in E, Z t) ≤ volume.real E / c *
        (1 + Real.log A + Real.log (volume.real J / volume.real E)) := by
  let j := volume.real J
  let e := volume.real E
  let μ := volume.restrict E
  have hEfin : volume E ≠ ⊤ := ne_of_lt ((measure_mono hEJ).trans_lt hJfin)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hEfin
  have he : 0 < e := hEpos
  have hj : 0 < j := hJpos
  have he_le_j : e ≤ j := measureReal_mono hEJ hJfin.ne
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hja : 0 < j * A := mul_pos hj hApos
  have hjae : e ≤ j * A := by nlinarith
  have hnn : 0 ≤ᵐ[μ] Z :=
    (ae_restrict_iff' hE).2 (Eventually.of_forall (fun t ht => hZnonneg t (hEJ ht)))
  have hetail : ∀ v ≥ 0, μ.real {t | v < Z t} ≤ j * A * Real.exp (-c * v) := by
    intro v hv
    have hsetfin : volume {t | t ∈ J ∧ v < Z t} ≠ ⊤ :=
      ne_of_lt ((measure_mono (by intro t ht; exact ht.1)).trans_lt hJfin)
    calc
      μ.real {t | v < Z t} = volume.real ({t | v < Z t} ∩ E) := by
        simp only [μ, Measure.real, Measure.restrict_apply (measurableSet_lt measurable_const hZ)]
      _ ≤ volume.real {t | t ∈ J ∧ v < Z t} :=
        measureReal_mono (by intro t ht; exact ⟨hEJ ht.2, ht.1⟩) hsetfin
      _ ≤ j * min 1 (A * Real.exp (-c * v)) := htail v hv
      _ ≤ j * (A * Real.exp (-c * v)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hj.le
      _ = j * A * Real.exp (-c * v) := by ring
  have hint : Integrable Z μ :=
    (integral_le_of_exponential_tail μ hZ hnn hja.le hc hetail).1
  let T := Real.log (j * A / e) / c
  have hTnonneg : 0 ≤ T :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ he).2 (by simpa using hjae))) hc.le
  have hexpT : Real.exp (-c * T) = e / (j * A) := by
    have heq : -c * T = -Real.log (j * A / e) := by dsimp [T]; field_simp
    rw [heq, Real.exp_neg, Real.exp_log (div_pos hja he)]
    exact inv_div _ _
  let g : ℝ → ℝ := fun t => max (Z t - T) 0
  have hgmeas : Measurable g := (hZ.sub_const T).max measurable_const
  have hgtail : ∀ v ≥ 0, μ.real {t | v < g t} ≤ e * Real.exp (-c * v) := by
    intro v hv
    have hsets : {t | v < g t} = {t | v + T < Z t} := by
      ext t
      dsimp [g]
      rw [lt_max_iff]
      constructor
      · intro h
        rcases h with h | h <;> linarith
      · intro h
        left
        linarith
    rw [hsets]
    calc
      μ.real {t | v + T < Z t} ≤ j * A * Real.exp (-c * (v + T)) :=
        hetail (v + T) (add_nonneg hv hTnonneg)
      _ = e * Real.exp (-c * v) := by
        rw [mul_add, Real.exp_add, hexpT]
        field_simp
  have hg := integral_le_of_exponential_tail μ hgmeas
    (Eventually.of_forall (fun t => le_max_right _ _)) he.le hc hgtail
  have hmajor : (∫ t, Z t ∂μ) ≤ e * T + e / c := by
    calc
      (∫ t, Z t ∂μ) ≤ ∫ t, T + g t ∂μ := by
        apply integral_mono_ae hint ((integrable_const T).add hg.1)
        exact Eventually.of_forall (fun t => by dsimp [g]; linarith [le_max_left (Z t - T) 0])
      _ = e * T + ∫ t, g t ∂μ := by
        rw [integral_add (integrable_const T) hg.1, integral_const]
        simp [Measure.real, μ, e, smul_eq_mul]
      _ ≤ e * T + e / c := add_le_add le_rfl hg.2
  refine ⟨hint, hmajor.trans_eq ?_⟩
  have hlog : Real.log (j * A / e) = Real.log A + Real.log (j / e) := by
    rw [Real.log_div hja.ne' he.ne', Real.log_mul hj.ne' hApos.ne',
      Real.log_div hj.ne' he.ne']
    ring
  change e * T + e / c = e / c * (1 + Real.log A + Real.log (j / e))
  dsimp [T]
  rw [hlog]
  ring

/-- The null-subset conclusion of SV-09.2, with no measurability or sign
assumptions on the integrand needed. The finite-measure premise is essential
when nullness is expressed using `volume.real`. -/
theorem subset_coarea_null
    {E : Set ℝ} {Z : ℝ → ℝ} (hEfin : volume E ≠ ⊤)
    (hEnull : volume.real E = 0) :
    IntegrableOn Z E ∧ (∫ t in E, Z t) = 0 := by
  have hzero : volume E = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hEnull).resolve_right hEfin
  have hrestrict : volume.restrict E = 0 := Measure.restrict_eq_zero.mpr hzero
  simp [IntegrableOn, hrestrict]

/-- All conclusions of SV-09.2, including integrability on every measurable
subset and both the positive-measure and null-measure alternatives of (9.1). -/
theorem subset_coarea
    {J E : Set ℝ} {Z : ℝ → ℝ} {A c : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A)
    (hJ : MeasurableSet J) (hJfin : volume J < ⊤)
    (hJpos : 0 < volume.real J) (hE : MeasurableSet E) (hEJ : E ⊆ J)
    (hZ : Measurable Z) (hZnonneg : ∀ t ∈ J, 0 ≤ Z t)
    (htail : ∀ v ≥ 0, volume.real {t | t ∈ J ∧ v < Z t} ≤
      volume.real J * min 1 (A * Real.exp (-c * v))) :
    IntegrableOn Z E ∧
      (0 < volume.real E →
        (∫ t in E, Z t) ≤ volume.real E / c *
          (1 + Real.log A + Real.log (volume.real J / volume.real E))) ∧
      (volume.real E = 0 → (∫ t in E, Z t) = 0) := by
  have hEfin : volume E ≠ ⊤ := ne_of_lt ((measure_mono hEJ).trans_lt hJfin)
  by_cases he : 0 < volume.real E
  · have h := subset_coarea_bound hc hA hJ hJfin hJpos hE hEJ hZ hZnonneg htail he
    exact ⟨h.1, fun _ => h.2, fun hzero => (subset_coarea_null hEfin hzero).2⟩
  · have hzero : volume.real E = 0 := le_antisymm (le_of_not_gt he) ENNReal.toReal_nonneg
    have h := subset_coarea_null (Z := Z) hEfin hzero
    exact ⟨h.1, fun hpos => (he hpos).elim, fun _ => h.2⟩

#print axioms integral_le_of_exponential_tail
#print axioms subset_coarea_bound
#print axioms subset_coarea_null
#print axioms subset_coarea

end PositiveQMetric
