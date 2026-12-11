import PositiveQMetric.S15.LocalLengths

/-!
# Extended-metric cell reconstruction and resampling (SV-15.4)

Proposition 13.10, paper text lines 3289–3307. Countably many open cells
partition each finite path off a null grid. The actual internal metrics determine
its length in each cell. Changing one cell costs at most its original occupation
length times the excess comparison factor.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-- Countable cell decomposition of any measure along a measurable path,
assuming that the uncovered grid times are null (SV-15.4). -/
theorem measure_eq_tsum_cell_pieces
    {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure ℝ) {T : Set ℝ} (hT : MeasurableSet T)
    {P : ℝ → α} (hP : Measurable P) (S : ι → Set α)
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (Function.onFun Disjoint S))
    {G : Set α} (hcover : ∀ t ∈ T, P t ∉ G → ∃ i, P t ∈ S i)
    (hnull : μ (T ∩ P ⁻¹' G) = 0) :
    μ T = ∑' i, μ (T ∩ P ⁻¹' S i) := by
  have hsum : ∑' i, μ (T ∩ P ⁻¹' S i) = μ (⋃ i, T ∩ P ⁻¹' S i) := by
    symm
    apply measure_iUnion
    · intro i j hij
      exact Disjoint.mono inter_subset_right inter_subset_right ((hdisj hij).preimage P)
    · intro i
      exact hT.inter (hP (hS i))
  rw [hsum]
  refine le_antisymm ?_ (measure_mono (iUnion_subset fun _ => inter_subset_left))
  calc
    μ T ≤ μ ((T ∩ P ⁻¹' G) ∪ ⋃ i, T ∩ P ⁻¹' S i) := by
      apply measure_mono
      intro t ht
      by_cases hg : P t ∈ G
      · exact Or.inl ⟨ht, hg⟩
      · obtain ⟨i, hi⟩ := hcover t ht hg
        exact Or.inr (mem_iUnion.mpr ⟨i, ht, hi⟩)
    _ ≤ μ (T ∩ P ⁻¹' G) + μ (⋃ i, T ∩ P ⁻¹' S i) := measure_union_le _ _
    _ = μ (⋃ i, T ∩ P ⁻¹' S i) := by rw [hnull, zero_add]

/-- The real excess in a finite total sum when one coordinate changes and its
new mass is at most `c` times its old mass (SV-15.4). -/
theorem one_cell_sum_bound {ι : Type*} (f g : ι → ℝ≥0∞) (i₀ : ι) (c : ℝ≥0)
    (hf : ∑' i, f i ≠ ∞) (hoff : ∀ i, i ≠ i₀ → g i = f i)
    (hcell : g i₀ ≤ (c : ℝ≥0∞) * f i₀) :
    (∑' i, g i) ≠ ∞ ∧
      (∑' i, g i).toReal ≤ (∑' i, f i).toReal + ((c : ℝ) - 1) * (f i₀).toReal := by
  classical
  let R := ∑' i, if i = i₀ then 0 else f i
  have hsplit : ∑' i, f i = f i₀ + R := ENNReal.tsum_eq_add_tsum_ite i₀
  have hsplit' : ∑' i, g i = g i₀ + R := by
    rw [ENNReal.tsum_eq_add_tsum_ite i₀]
    congr 1
    apply tsum_congr
    intro i
    split_ifs with hi
    · rfl
    · exact hoff i hi
  have hf₀ : f i₀ ≠ ∞ := ne_top_of_le_ne_top hf (ENNReal.le_tsum i₀)
  have hR : R ≠ ∞ := (ENNReal.add_ne_top.mp (hsplit ▸ hf)).2
  have hg₀ : g i₀ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf₀) hcell
  have hg : (∑' i, g i) ≠ ∞ := by
    rw [hsplit']
    exact ENNReal.add_ne_top.mpr ⟨hg₀, hR⟩
  have hcellreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hf₀) hcell
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hcellreal
  refine ⟨hg, ?_⟩
  rw [hsplit, hsplit', ENNReal.toReal_add hf₀ hR, ENNReal.toReal_add hg₀ hR]
  nlinarith

/-- The actual length resampling estimate. Continuity is metric continuity for
rectifiability and ambient continuity for the open-cell localization. -/
theorem resampled_length_le
    {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [Countable ι]
    {D E : ExtMetric α} (c : ℝ≥0)
    (hle : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    {P : ℝ → α} {a b : ℝ} (hP : Continuous P)
    (hD : LQGMetric.LM.T17Curve (D.pt ∘ P) a b)
    (S : ι → Set α) (hSo : ∀ i, IsOpen (S i))
    (hdisj : Pairwise (Function.onFun Disjoint S))
    {G : Set α} (hcover : ∀ t ∈ Icc a b, P t ∉ G → ∃ i, P t ∈ S i)
    (hnull : LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' G) = 0)
    (i₀ : ι)
    (hS : ∀ i, i ≠ i₀ → ∀ x y : S i,
      D.internal (S i) (x, y) = E.internal (S i) (x, y)) :
    E.len P a b ≠ ∞ ∧
      (E.len P a b).toReal ≤ (D.len P a b).toReal + ((c : ℝ) - 1) *
        (LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' S i₀)).toReal := by
  let μ := LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b
  let ν := LQGMetric.LM.t17LenMeas (E.pt ∘ P) a b
  obtain ⟨hE, _⟩ := curve_of_comparison c hle hD
  have hsm : ν ≤ c • μ := lengthMeasure_le_of_comparison c hle hD
  have hnullE : ν (Icc a b ∩ P ⁻¹' G) = 0 := by
    apply le_antisymm ((hsm _).trans _) zero_le
    rw [Measure.smul_apply, hnull, smul_zero]
  have hsumD : D.len P a b = ∑' i, μ (Icc a b ∩ P ⁻¹' S i) := by
    change eVariationOn (D.pt ∘ P) (Icc a b) = _
    rw [← LQGMetric.LM.t17LenMeas_Icc hD]
    exact measure_eq_tsum_cell_pieces μ measurableSet_Icc hP.measurable S
      (fun i => (hSo i).measurableSet) hdisj hcover hnull
  have hsumE : E.len P a b = ∑' i, ν (Icc a b ∩ P ⁻¹' S i) := by
    change eVariationOn (E.pt ∘ P) (Icc a b) = _
    rw [← LQGMetric.LM.t17LenMeas_Icc hE]
    exact measure_eq_tsum_cell_pieces ν measurableSet_Icc hP.measurable S
      (fun i => (hSo i).measurableSet) hdisj hcover hnullE
  have hoff : ∀ i, i ≠ i₀ → ν (Icc a b ∩ P ⁻¹' S i) = μ (Icc a b ∩ P ⁻¹' S i) := by
    intro i hi
    exact (lengthMeasure_cell_eq_of_internal_eq (hSo i) (hS i hi) hP.continuousOn hD hE).symm
  have hcell : ν (Icc a b ∩ P ⁻¹' S i₀) ≤ (c : ℝ≥0∞) * μ (Icc a b ∩ P ⁻¹' S i₀) := by
    simpa only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] using
      hsm (Icc a b ∩ P ⁻¹' S i₀)
  have hfin : (∑' i, μ (Icc a b ∩ P ⁻¹' S i)) ≠ ∞ := by
    rw [← hsumD]
    exact hD.2.2
  simpa only [← hsumD, ← hsumE] using one_cell_sum_bound
    (fun i => μ (Icc a b ∩ P ⁻¹' S i)) (fun i => ν (Icc a b ∩ P ⁻¹' S i)) i₀ c hfin hoff hcell

/-- The exact positive endpoint-distance increment along an original geodesic,
with occupation measured by its actual length measure (SV-15.4). -/
theorem resampled_distance_increment_le
    {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [Countable ι]
    {D E : ExtMetric α} (c : ℝ≥0) (hc : 1 ≤ c)
    (hle : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    {P : ℝ → α} {a b : ℝ} (hP : Continuous P)
    (hD : LQGMetric.LM.T17Curve (D.pt ∘ P) a b)
    (hgeod : D.len P a b = D (P a, P b))
    (S : ι → Set α) (hSo : ∀ i, IsOpen (S i))
    (hdisj : Pairwise (Function.onFun Disjoint S))
    {G : Set α} (hcover : ∀ t ∈ Icc a b, P t ∉ G → ∃ i, P t ∈ S i)
    (hnull : LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' G) = 0)
    (i₀ : ι)
    (hS : ∀ i, i ≠ i₀ → ∀ x y : S i,
      D.internal (S i) (x, y) = E.internal (S i) (x, y)) :
    max ((E (P a, P b)).toReal - (D (P a, P b)).toReal) 0 ≤
      ((c : ℝ) - 1) *
        (LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' S i₀)).toReal := by
  obtain ⟨hfin, hlen⟩ := resampled_length_le c hle hP hD S hSo hdisj hcover hnull i₀ hS
  have hdist := ENNReal.toReal_mono hfin (E.le_len P hD.1)
  rw [hgeod] at hlen
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  apply max_le
  · linarith
  · exact mul_nonneg (sub_nonneg.mpr hc') ENNReal.toReal_nonneg

/-- Equal actual internal metrics in every open cell determine the total
length of a finite path off a null grid (SV-15.4). -/
theorem length_eq_of_cell_internal_eq
    {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [Countable ι]
    {D E : ExtMetric α} (c : ℝ≥0)
    (hle : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    {P : ℝ → α} {a b : ℝ} (hP : Continuous P)
    (hD : LQGMetric.LM.T17Curve (D.pt ∘ P) a b)
    (S : ι → Set α) (hSo : ∀ i, IsOpen (S i))
    (hdisj : Pairwise (Function.onFun Disjoint S))
    {G : Set α} (hcover : ∀ t ∈ Icc a b, P t ∉ G → ∃ i, P t ∈ S i)
    (hnull : LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' G) = 0)
    (hS : ∀ i, ∀ x y : S i, D.internal (S i) (x, y) = E.internal (S i) (x, y)) :
    D.len P a b = E.len P a b := by
  let μ := LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b
  let ν := LQGMetric.LM.t17LenMeas (E.pt ∘ P) a b
  obtain ⟨hE, _⟩ := curve_of_comparison c hle hD
  have hsm : ν ≤ c • μ := lengthMeasure_le_of_comparison c hle hD
  have hnullE : ν (Icc a b ∩ P ⁻¹' G) = 0 := by
    apply le_antisymm ((hsm _).trans _) zero_le
    rw [Measure.smul_apply, hnull, smul_zero]
  have hsumD : D.len P a b = ∑' i, μ (Icc a b ∩ P ⁻¹' S i) := by
    change eVariationOn (D.pt ∘ P) (Icc a b) = _
    rw [← LQGMetric.LM.t17LenMeas_Icc hD]
    exact measure_eq_tsum_cell_pieces μ measurableSet_Icc hP.measurable S
      (fun i => (hSo i).measurableSet) hdisj hcover hnull
  have hsumE : E.len P a b = ∑' i, ν (Icc a b ∩ P ⁻¹' S i) := by
    change eVariationOn (E.pt ∘ P) (Icc a b) = _
    rw [← LQGMetric.LM.t17LenMeas_Icc hE]
    exact measure_eq_tsum_cell_pieces ν measurableSet_Icc hP.measurable S
      (fun i => (hSo i).measurableSet) hdisj hcover hnullE
  rw [hsumD, hsumE]
  apply tsum_congr
  intro i
  exact lengthMeasure_cell_eq_of_internal_eq (hSo i) (hS i) hP.continuousOn hD hE

/-- Two selected finite geodesics and equality of all cell internal metrics
recover the endpoint distance, without dense-set continuity (SV-15.4). -/
theorem distance_eq_of_cell_internal_eq
    {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [Countable ι]
    {D E : ExtMetric α} (c : ℝ≥0)
    (hED : ∀ x y, E (x, y) ≤ (c : ℝ≥0∞) * D (x, y))
    (hDE : ∀ x y, D (x, y) ≤ (c : ℝ≥0∞) * E (x, y))
    {p q : α} {P Q : ℝ → α} {a b u v : ℝ}
    (hP : Continuous P) (hQ : Continuous Q)
    (hD : LQGMetric.LM.T17Curve (D.pt ∘ P) a b)
    (hE : LQGMetric.LM.T17Curve (E.pt ∘ Q) u v)
    (hPa : P a = p) (hPb : P b = q) (hQu : Q u = p) (hQv : Q v = q)
    (hgeodD : D.len P a b = D (p, q)) (hgeodE : E.len Q u v = E (p, q))
    (S : ι → Set α) (hSo : ∀ i, IsOpen (S i))
    (hdisj : Pairwise (Function.onFun Disjoint S))
    {G : Set α}
    (hcoverP : ∀ t ∈ Icc a b, P t ∉ G → ∃ i, P t ∈ S i)
    (hcoverQ : ∀ t ∈ Icc u v, Q t ∉ G → ∃ i, Q t ∈ S i)
    (hnullP : LQGMetric.LM.t17LenMeas (D.pt ∘ P) a b (Icc a b ∩ P ⁻¹' G) = 0)
    (hnullQ : LQGMetric.LM.t17LenMeas (E.pt ∘ Q) u v (Icc u v ∩ Q ⁻¹' G) = 0)
    (hS : ∀ i, ∀ x y : S i, D.internal (S i) (x, y) = E.internal (S i) (x, y)) :
    D (p, q) = E (p, q) := by
  have hlenP := length_eq_of_cell_internal_eq c hED hP hD S hSo hdisj hcoverP hnullP hS
  have hlenQ := length_eq_of_cell_internal_eq c hDE hQ hE S hSo hdisj hcoverQ hnullQ
    (fun i x y => (hS i x y).symm)
  apply le_antisymm
  · have hh := D.le_len Q hE.1
    rw [hQu, hQv, ← hlenQ, hgeodE] at hh
    exact hh
  · have hh := E.le_len P hD.1
    rw [hPa, hPb, ← hlenP, hgeodD] at hh
    exact hh

end PositiveQMetric.S15
