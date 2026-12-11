import PositiveQMetric.Metric.Length
import LQGMetric.Papers.LM.T1_7V1

/-!
# Internal metrics and local length measures (SV-15.4)

Proposition 13.10, paper text lines 3289–3307. The generic variation and
Stieltjes length-measure results are applied on the project's extended metric
spaces. Continuity of a curve is in the relevant metric, and ambient continuity
is used only to localize to ambient open cells.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- A point-distance comparison preserves metric continuity and rectifiability,
and dominates the actual length (SV-15.4). -/
theorem curve_of_comparison {α : Type*} {D E : ExtMetric α} (c : ℝ≥0)
    (hle : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    {P : ℝ → α} {a b : ℝ}
    (h : LQGMetric.LM.T17Curve (D.pt ∘ P) a b) :
    LQGMetric.LM.T17Curve (E.pt ∘ P) a b ∧ E.len P a b ≤ (c : ℝ≥0∞) * D.len P a b := by
  let f : D.Space → E.Space := fun x => E.pt (D.val x)
  have hLip : LipschitzWith c f := by
    intro x y
    exact hle (D.val x) (D.val y)
  have hv : eVariationOn (E.pt ∘ P) (Icc a b) ≤
      (c : ℝ≥0∞) * eVariationOn (D.pt ∘ P) (Icc a b) :=
    LQGMetric.LM.t17_eVariationOn_le_mul fun x _ y _ => hle (P x) (P y)
  have hcont : ContinuousOn (E.pt ∘ P) (Icc a b) :=
    hLip.continuous.comp_continuousOn h.2.1
  exact ⟨⟨h.1, hcont,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h.2.2) hv⟩, hv⟩

/-- The point-distance comparison dominates length measures, without requiring
ambient-to-metric continuity (SV-15.4). -/
theorem lengthMeasure_le_of_comparison {α : Type*} {D E : ExtMetric α} (c : ℝ≥0)
    (hle : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    {P : ℝ → α} {a b : ℝ}
    (h : LQGMetric.LM.T17Curve (D.pt ∘ P) a b) :
    LQGMetric.LM.t17LenMeas (E.pt ∘ P) a b ≤
      c • LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b := by
  obtain ⟨hE, _⟩ := curve_of_comparison c hle h
  exact LQGMetric.LM.t17LenMeas_le_smul h hE c
    fun x _ y _ => hle (P x) (P y)

/-- A curve's length inside a region is determined by the actual internal
metric there (SV-15.4). Both metric continuities are explicit. -/
theorem length_eq_of_internal_eq {α : Type*} {D E : ExtMetric α} {S : Set α}
    (hS : ∀ x y : S, D.internal S (x, y) = E.internal S (x, y))
    {P : ℝ → α} {a b : ℝ}
    (hD : ContinuousOn (D.pt ∘ P) (Icc a b))
    (hE : ContinuousOn (E.pt ∘ P) (Icc a b))
    (hPS : MapsTo P (Icc a b) S) : D.len P a b = E.len P a b := by
  have h1 := curveLength_eq_iSup_internalEDist (X := D.Space) (Y := D.pt '' S)
    hD (fun t ht => ⟨P t, hPS ht, rfl⟩)
  have h2 := curveLength_eq_iSup_internalEDist (X := E.Space) (Y := E.pt '' S)
    hE (fun t ht => ⟨P t, hPS ht, rfl⟩)
  unfold ExtMetric.len
  rw [h1, h2]
  exact iSup_congr fun p => Finset.sum_congr rfl fun i _ =>
    hS ⟨P _, hPS (p.2.2.2 _)⟩ ⟨P _, hPS (p.2.2.2 _)⟩

/-- Actual internal metrics agreeing on an ambient open cell give equal
occupation length measures there (SV-15.4). -/
theorem lengthMeasure_cell_eq_of_internal_eq
    {α : Type*} [TopologicalSpace α] {D E : ExtMetric α}
    {S : Set α} (hSo : IsOpen S)
    (hS : ∀ x y : S, D.internal S (x, y) = E.internal S (x, y))
    {P : ℝ → α} {a b : ℝ} (hP : ContinuousOn P (Icc a b))
    (hD : LQGMetric.LM.T17Curve (D.pt ∘ P) a b)
    (hE : LQGMetric.LM.T17Curve (E.pt ∘ P) a b) :
    LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' S) =
      LQGMetric.LM.t17LenMeas (E.pt ∘ P) a b (Icc a b ∩ P ⁻¹' S) := by
  let O := Ioo a b ∩ P ⁻¹' S
  have hO : IsOpen O :=
    (hP.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hSo
  have heq := LQGMetric.LM.t17LenMeas_eq_on_open hD hE hO inter_subset_left
    (fun x y _ hsub => length_eq_of_internal_eq hS
      (hD.2.1.mono (hsub.trans (inter_subset_left.trans Ioo_subset_Icc_self)))
      (hE.2.1.mono (hsub.trans (inter_subset_left.trans Ioo_subset_Icc_self)))
      (fun t ht => (hsub ht).2))
  have key : ∀ μ : Measure ℝ, μ {a} = 0 → μ {b} = 0 →
      μ (Icc a b ∩ P ⁻¹' S) = μ O := by
    intro μ ha hb
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
    have hsub : Icc a b ∩ P ⁻¹' S ⊆ O ∪ ({a} ∪ {b}) := by
      rintro t ⟨⟨h1, h2⟩, h3⟩
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1.symm)
    calc μ (Icc a b ∩ P ⁻¹' S) ≤ μ (O ∪ ({a} ∪ {b})) := measure_mono hsub
      _ ≤ μ O + μ ({a} ∪ {b}) := measure_union_le _ _
      _ ≤ μ O + (μ {a} + μ {b}) := add_le_add le_rfl (measure_union_le _ _)
      _ = μ O := by rw [ha, hb, add_zero, add_zero]
  rw [key _ (LQGMetric.LM.t17v_lenMeas_singleton _ _ _ _)
      (LQGMetric.LM.t17v_lenMeas_singleton _ _ _ _),
    key _ (LQGMetric.LM.t17v_lenMeas_singleton _ _ _ _)
      (LQGMetric.LM.t17v_lenMeas_singleton _ _ _ _), heq]

/-- Constant-speed distances give the exact length of each parameter
subinterval. This is the occupation/length-measure identification in SV-15.4. -/
theorem variation_subinterval_of_constant_speed
    {M : Type*} [PseudoEMetricSpace M] {P : ℝ → M} {a b s t : ℝ} (L : ℝ≥0)
    (hspeed : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      edist (P x) (P y) = (L : ℝ≥0∞) * ENNReal.ofReal |x - y|)
    (has : a ≤ s) (_hst : s ≤ t) (htb : t ≤ b) :
    eVariationOn P (Icc s t) = (L : ℝ≥0∞) * ENNReal.ofReal (t - s) := by
  calc
    eVariationOn P (Icc s t) = (L : ℝ≥0∞) * eVariationOn id (Icc s t) := by
      unfold eVariationOn
      rw [ENNReal.mul_iSup]
      apply iSup_congr
      intro p
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [edist_dist, Real.dist_eq, id_eq] using
        hspeed _ (Icc_subset_Icc has htb (p.2.2.2 (i + 1)))
          _ (Icc_subset_Icc has htb (p.2.2.2 i))
    _ = (L : ℝ≥0∞) * ENNReal.ofReal (t - s) := by rw [eVariationOn_id_Icc]

/-- The restricted length measure of a constant-speed curve is exactly speed
times Lebesgue measure, as required for the occupation measure in SV-15.4. -/
theorem lengthMeasure_restrict_of_constant_speed
    {M : Type*} [PseudoEMetricSpace M] {P : ℝ → M} {a b : ℝ} (L : ℝ≥0)
    (h : LQGMetric.LM.T17Curve P a b)
    (hspeed : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      edist (P x) (P y) = (L : ℝ≥0∞) * ENNReal.ofReal |x - y|) :
    (LQGMetric.LM.t17LenMeas P a b).restrict (Icc a b) =
      (L : ℝ≥0∞) • volume.restrict (Icc a b) := by
  let μ := LQGMetric.LM.t17LenMeas P a b
  have hfin : μ (Icc a b) ≠ ∞ := by
    rw [LQGMetric.LM.t17LenMeas_Icc h]
    exact h.2.2
  apply Measure.ext_of_Icc'
  · intro s t hst
    apply ne_top_of_le_ne_top hfin
    rw [Measure.restrict_apply measurableSet_Icc]
    exact measure_mono inter_subset_right
  · intro s t hst
    rw [Measure.restrict_apply measurableSet_Icc, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
    by_cases hst' : max s a ≤ min t b
    · rw [LQGMetric.LM.t17LenMeas_Icc_sub h (le_max_right _ _) hst' (min_le_right _ _),
        Real.volume_Icc]
      exact variation_subinterval_of_constant_speed L hspeed (le_max_right _ _) hst'
        (min_le_right _ _)
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hst'), measure_empty, measure_empty, smul_zero]

/-- The actual cell length of a constant-speed curve equals its spatial
occupation mass, with no change of the metric topology (SV-15.4). -/
theorem lengthMeasure_cell_of_constant_speed
    {α : Type*} [MeasurableSpace α] {D : ExtMetric α}
    {P : ℝ → α} {a b : ℝ} (L : ℝ≥0) (hP : Measurable P)
    (h : LQGMetric.LM.T17Curve (D.pt ∘ P) a b)
    (hspeed : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      D (P x, P y) = (L : ℝ≥0∞) * ENNReal.ofReal |x - y|)
    {S : Set α} (hS : MeasurableSet S) :
    LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' S) =
      ((L : ℝ≥0∞) • Measure.map P (volume.restrict (Icc a b))) S := by
  have heq := congrArg (fun μ : Measure ℝ => μ (P ⁻¹' S))
    (lengthMeasure_restrict_of_constant_speed L h hspeed)
  rw [Measure.restrict_apply (hP hS), Measure.smul_apply,
    Measure.restrict_apply (hP hS)] at heq
  rw [Measure.smul_apply, Measure.map_apply hP hS, Measure.restrict_apply (hP hS)]
  simpa only [inter_comm] using heq

end PositiveQMetric.S15
