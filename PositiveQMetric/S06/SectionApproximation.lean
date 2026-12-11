import PositiveQMetric.S06.LevelRecovery
import PositiveQMetric.S06.SectionMinimum
import PositiveQMetric.S06.SectionPenalty
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.ENNReal

/-!
# Upper semicontinuity under edge approximation

Blueprint SV-06.4, the exact-level approximation argument for the section
penalties (6.1) in Lemma 6.1, §6, paper text lines 1352–1497.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-06.4: finitely many corresponding continuous edges have a common countable
exceptional level set. Every old point outside it is recovered on its original
edge, at exactly the same coordinate level, under uniform approximation. -/
theorem finite_edge_exact_level_recovery
    {E : Type*} [MetricSpace E] {ι : Type*} [Finite ι]
    (edge : ι → Set.Icc (0 : ℝ) 1 → E)
    (edgek : ℕ → ι → Set.Icc (0 : ℝ) 1 → E)
    (hedge : ∀ i, Continuous (edge i))
    (hedgek : ∀ k i, Continuous (edgek k i))
    (hlim : ∀ i, TendstoUniformly (fun k => edgek k i) (edge i) atTop)
    (coord : E → ℝ) (hcoord : UniformContinuous coord) :
    ∃ V : Set ℝ, V.Countable ∧ ∀ t ∉ V,
      ∀ i s, coord (edge i s) = t →
        ∃ sk : ℕ → Set.Icc (0 : ℝ) 1,
          Tendsto sk atTop (𝓝 s) ∧
          Tendsto (fun k => edgek k i (sk k)) atTop (𝓝 (edge i s)) ∧
          ∀ᶠ k in atTop, coord (edgek k i (sk k)) = t := by
  classical
  have hlevels := fun i => countable_levels_and_recovery
    (fun s => coord (edge i s)) (hcoord.continuous.comp (hedge i))
  choose V hV h0 h1 hext hrec using hlevels
  refine ⟨⋃ i, V i, Set.countable_iUnion hV, ?_⟩
  intro t ht i s hs
  have hti : t ∉ V i := fun h => ht (Set.mem_iUnion.mpr ⟨i, h⟩)
  obtain ⟨sk, hsk, hlevel⟩ := (hrec i t hti s hs).2
    (fun k s => coord (edgek k i s))
    (fun k => hcoord.continuous.comp (hedgek k i))
    (hcoord.comp_tendstoUniformly (hlim i))
  refine ⟨sk, hsk, ?_, hlevel⟩
  exact (hlim i).tendsto_comp (hedge i).continuousAt hsk

/-- SV-06.4: outside countably many levels, the upper limit of the new section
minimum is bounded by the old section minimum. Finite continuous presentations
are supplied for the traces; no equality between presentation cost and mass is used. -/
theorem limsup_sectionMinimum_le
    {E : Type*} [MetricSpace E] {ι : Type*} [Finite ι]
    {A : Set E} {Ak : ℕ → Set E}
    (edge : ι → Set.Icc (0 : ℝ) 1 → E)
    (edgek : ℕ → ι → Set.Icc (0 : ℝ) 1 → E)
    (hA : A = ⋃ i, Set.range (edge i))
    (hAk : ∀ k, Ak k = ⋃ i, Set.range (edgek k i))
    (hedge : ∀ i, Continuous (edge i))
    (hedgek : ∀ k i, Continuous (edgek k i))
    (hlim : ∀ i, TendstoUniformly (fun k => edgek k i) (edge i) atTop)
    (coord : E → ℝ) (hcoord : UniformContinuous coord)
    (Z : E → ℝ) (hZ : Continuous Z) :
    ∃ V : Set ℝ, V.Countable ∧ ∀ t ∉ V,
      ∀ ht : t ∈ coord '' A, ∀ htk : ∀ k, t ∈ coord '' Ak k,
        limsup (fun k => ENNReal.ofReal
          (sectionMinimum (Ak k) coord Z ⟨t, htk k⟩)) atTop ≤
          ENNReal.ofReal (sectionMinimum A coord Z ⟨t, ht⟩) := by
  have hAc : IsCompact A := by
    rw [hA]
    exact isCompact_iUnion fun i => isCompact_range (hedge i)
  have hAkc (k) : IsCompact (Ak k) := by
    rw [hAk k]
    exact isCompact_iUnion fun i => isCompact_range (hedgek k i)
  obtain ⟨V, hV, hrec⟩ := finite_edge_exact_level_recovery
    edge edgek hedge hedgek hlim coord hcoord
  refine ⟨V, hV, ?_⟩
  intro t ht hcover hcoverk
  obtain ⟨x, hx, hxt, hxZ⟩ :=
    exists_sectionMinimum hAc hcoord.continuous hZ.continuousOn ⟨t, hcover⟩
  rw [hA] at hx
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨sk, _, hspace, hlevel⟩ := hrec t ht i s hxt
  have hbound : ∀ᶠ k in atTop,
      ENNReal.ofReal (sectionMinimum (Ak k) coord Z ⟨t, hcoverk k⟩) ≤
        ENNReal.ofReal (Z (edgek k i (sk k))) := by
    filter_upwards [hlevel] with k hk
    apply ENNReal.ofReal_le_ofReal
    apply sectionMinimum_le (hAkc k) hcoord.continuous hZ.continuousOn
      ⟨t, hcoverk k⟩ ?_ hk
    rw [hAk k]
    exact Set.mem_iUnion.mpr ⟨i, sk k, rfl⟩
  calc
    _ ≤ limsup (fun k => ENNReal.ofReal (Z (edgek k i (sk k)))) atTop :=
      limsup_le_limsup hbound
    _ = ENNReal.ofReal (Z (edge i s)) :=
      ((ENNReal.continuous_ofReal.comp hZ).tendsto _ |>.comp hspace).limsup_eq
    _ = _ := congrArg ENNReal.ofReal hxZ

/-- SV-06.4: reverse Fatou for the literal fiber minima on the common compact
working carrier. The interval carries the canonical comap of Lebesgue measure. -/
theorem limsup_lintegral_sectionMinimum_le
    {E : Type*} [MetricSpace E] [CompactSpace E]
    {ι : Type*} [Finite ι]
    {A : Set E} {Ak : ℕ → Set E}
    (edge : ι → Set.Icc (0 : ℝ) 1 → E)
    (edgek : ℕ → ι → Set.Icc (0 : ℝ) 1 → E)
    (hA : A = ⋃ i, Set.range (edge i))
    (hAk : ∀ k, Ak k = ⋃ i, Set.range (edgek k i))
    (hedge : ∀ i, Continuous (edge i))
    (hedgek : ∀ k i, Continuous (edgek k i))
    (hlim : ∀ i, TendstoUniformly (fun k => edgek k i) (edge i) atTop)
    (coord Z : E → ℝ) (hcoord : Continuous coord) (hZ : Continuous Z)
    (a b : ℝ) (hcover : Icc a b ⊆ coord '' A)
    (hcoverk : ∀ k, Icc a b ⊆ coord '' Ak k) :
    limsup (fun k => ∫⁻ t : Icc a b,
      ENNReal.ofReal (sectionMinimum (Ak k) coord Z ⟨t.val, hcoverk k t.property⟩)
        ∂(volume.comap Subtype.val)) atTop ≤
      ∫⁻ t : Icc a b,
        ENNReal.ofReal (sectionMinimum A coord Z ⟨t.val, hcover t.property⟩)
          ∂(volume.comap Subtype.val) := by
  have hAc : IsCompact A := by
    rw [hA]
    exact isCompact_iUnion fun i => isCompact_range (hedge i)
  have hAkc (k) : IsCompact (Ak k) := by
    rw [hAk k]
    exact isCompact_iUnion fun i => isCompact_range (hedgek k i)
  let μ : Measure (Icc a b) := volume.comap Subtype.val
  let f (k : ℕ) (t : Icc a b) : ℝ≥0∞ :=
    ENNReal.ofReal (sectionMinimum (Ak k) coord Z ⟨t.val, hcoverk k t.property⟩)
  let f0 (t : Icc a b) : ℝ≥0∞ :=
    ENNReal.ofReal (sectionMinimum A coord Z ⟨t.val, hcover t.property⟩)
  have hmeas (k) : Measurable (f k) := by
    have hc : Continuous (fun t : Icc a b =>
        ((⟨Z, hZ⟩ : C(E, ℝ)), (⟨t.val, hcoverk k t.property⟩ : coord '' Ak k))) :=
      continuous_const.prodMk
        (continuous_subtype_val.subtype_mk fun t => hcoverk k t.property)
    exact ENNReal.measurable_ofReal.comp
      (((lowerSemicontinuous_sectionMinimum (hAkc k) hcoord).comp hc).measurable)
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hZ.continuousOn
  have hbound (k) : f k ≤ᵐ[μ] fun _ => ENNReal.ofReal M := by
    apply Filter.Eventually.of_forall
    intro t
    apply ENNReal.ofReal_le_ofReal
    exact sectionMinimum_le_bound (hAkc k) hcoord hZ.continuousOn
      (fun x _ => hM (Set.mem_image_of_mem Z (Set.mem_univ x))) _
  have hfin : (∫⁻ _t : Icc a b, ENNReal.ofReal M ∂μ) ≠ ⊤ := by
    rw [lintegral_const,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_Icc_lt_top).ne
  obtain ⟨V, hV, hpoint⟩ := limsup_sectionMinimum_le edge edgek hA hAk
    hedge hedgek hlim coord (CompactSpace.uniformContinuous_of_continuous hcoord) Z hZ
  have hae : ∀ᵐ t : Icc a b ∂μ, (t : ℝ) ∉ V := by
    rw [ae_iff]
    simp only [not_not]
    change volume.comap Subtype.val (Subtype.val ⁻¹' V) = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_preimage]
    exact measure_mono_null inter_subset_left (hV.measure_zero volume)
  change limsup (fun k => ∫⁻ t, f k t ∂μ) atTop ≤ ∫⁻ t, f0 t ∂μ
  calc
    _ ≤ ∫⁻ t, limsup (fun k => f k t) atTop ∂μ :=
      limsup_lintegral_le (fun _ => ENNReal.ofReal M) hmeas hbound hfin
    _ ≤ ∫⁻ t, f0 t ∂μ := lintegral_mono_ae (hae.mono fun t ht =>
      hpoint t.val ht (hcover t.property) (fun k => hcoverk k t.property))

private theorem common_sectionIntegral_bound
    {E : Type*} [MetricSpace E] [CompactSpace E]
    (coord Z : E → ℝ) (hcoord : Continuous coord) (hZ : Continuous Z)
    (a b : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ A : Set E, IsCompact A →
      ∀ hcover : Icc a b ⊆ coord '' A,
        (∫⁻ t : Icc a b,
          ENNReal.ofReal (sectionMinimum A coord Z ⟨t.val, hcover t.property⟩)
            ∂(volume.comap Subtype.val)) ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hZ.continuousOn
  refine ⟨∫⁻ _t : Icc a b, ENNReal.ofReal M ∂(volume.comap Subtype.val), ?_, ?_⟩
  · rw [lintegral_const,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_Icc_lt_top).ne
  · intro A hA hcover
    apply lintegral_mono
    intro t
    apply ENNReal.ofReal_le_ofReal
    exact sectionMinimum_le_bound hA hcoord hZ.continuousOn
      (fun x _ => hM (Set.mem_image_of_mem Z (Set.mem_univ x))) _

/-- SV-06.4, the full averaged-penalty assertion. A common compact region is
encoded by the compact metric carrier `E`; all old and new edges land in it.
The theorem applies to every uniformly converging corresponding presentation,
including one obtained by a further vanishing vertex perturbation. -/
theorem limsup_sectionPenalty_le
    {E : Type*} [MetricSpace E] [CompactSpace E]
    {ι : Type*} [Finite ι]
    {A : Set E} {Ak : ℕ → Set E}
    (edge : ι → Set.Icc (0 : ℝ) 1 → E)
    (edgek : ℕ → ι → Set.Icc (0 : ℝ) 1 → E)
    (hA : A = ⋃ i, Set.range (edge i))
    (hAk : ∀ k, Ak k = ⋃ i, Set.range (edgek k i))
    (hedge : ∀ i, Continuous (edge i))
    (hedgek : ∀ k i, Continuous (edgek k i))
    (hlim : ∀ i, TendstoUniformly (fun k => edgek k i) (edge i) atTop)
    (coord Z : E → ℝ) (hcoord : Continuous coord) (hZ : Continuous Z)
    (hZ0 : ∀ x, 0 ≤ Z x)
    (a b : ℝ) (hab : a < b) (hcover : Icc a b ⊆ coord '' A)
    (hcoverk : ∀ k, Icc a b ⊆ coord '' Ak k) :
    limsup (fun k => sectionPenalty (Ak k) coord Z a b (hcoverk k)) atTop ≤
      sectionPenalty A coord Z a b hcover := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hAc : IsCompact A := by
    rw [hA]
    exact isCompact_iUnion fun i => isCompact_range (hedge i)
  have hAkc (k) : IsCompact (Ak k) := by
    rw [hAk k]
    exact isCompact_iUnion fun i => isCompact_range (hedgek k i)
  let c : ℝ≥0∞ := ENNReal.ofReal ((b - a)⁻¹)
  let μ := sectionLevelMeasure a b
  let I (k : ℕ) : ℝ≥0∞ := ∫⁻ t : Icc a b,
    ENNReal.ofReal (sectionMinimum (Ak k) coord Z ⟨t.val, hcoverk k t.property⟩) ∂μ
  let I0 : ℝ≥0∞ := ∫⁻ t : Icc a b,
    ENNReal.ofReal (sectionMinimum A coord Z ⟨t.val, hcover t.property⟩) ∂μ
  have hc : c.toReal = (b - a)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hab).le)
  have hEq (T : Set E) (hT : IsCompact T) (hcov : Icc a b ⊆ coord '' T) :
      sectionPenalty T coord Z a b hcov =
        (c * ∫⁻ t : Icc a b, ENNReal.ofReal
          (sectionMinimum T coord Z ⟨t.val, hcov t.property⟩) ∂μ).toReal := by
    rw [sectionPenalty_eq_toReal_lintegral hT hcoord hZ (fun x _ => hZ0 x) hcov,
      ENNReal.toReal_mul, hc]
  have hfatou : limsup I atTop ≤ I0 :=
    limsup_lintegral_sectionMinimum_le edge edgek hA hAk hedge hedgek hlim
      coord Z hcoord hZ a b hcover hcoverk
  have hupper : limsup (fun k => c * I k) atTop ≤ c * I0 := by
    rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hfatou c
  obtain ⟨B, hB, hBtrace⟩ := common_sectionIntegral_bound coord Z hcoord hZ a b
  have hbound : ∀ᶠ k in atTop, c * I k ≤ c * B :=
    Filter.Eventually.of_forall fun k =>
      mul_le_mul_right (hBtrace (Ak k) (hAkc k) (hcoverk k)) c
  have hBfinite : c * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hI0finite : c * I0 ≠ ⊤ := ne_top_of_le_ne_top hBfinite
    (mul_le_mul_right (hBtrace A hAc hcover) c)
  calc
    _ = limsup (fun k => (c * I k).toReal) atTop := by
      congr 1
      funext k
      exact hEq (Ak k) (hAkc k) (hcoverk k)
    _ = (limsup (fun k => c * I k) atTop).toReal :=
      ENNReal.limsup_toReal_eq hBfinite hbound
    _ ≤ (c * I0).toReal := ENNReal.toReal_mono hI0finite hupper
    _ = _ := (hEq A hAc hcover).symm

end PositiveQMetric
