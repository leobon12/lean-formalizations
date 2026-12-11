import PositiveQMetric.S12.RationalPolycube
import PositiveQMetric.Metric.Internal
import HigherDimLQGMetric.Determ.Grid
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Buffered coordinates of translated cells

SV-15.3, Proposition 13.10, paper pp. 61–62, text lines 3276–3288.
The cells are `HigherDimLQGMetric.determCube`, the buffers are the project's
countable rational polycubes, and intrinsic distances are actual path infima.
-/

noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S15

/-- Compact containment in a translated cell is an open condition on the shift.
This also handles empty buffers and dimension zero. -/
theorem isOpen_compact_subset_cell {d : ℕ} (δ : ℝ) (i : Fin d → ℤ)
    {K : Set (Space d)} (hK : IsCompact K) :
    IsOpen {θ : Fin d → ℝ | K ⊆ HigherDimLQGMetric.determCube δ θ i} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have ho : IsOpen {p : (Fin d → ℝ) × K |
      (p.2 : Space d) ∈ HigherDimLQGMetric.determCube δ p.1 i} := by
    change IsOpen {p : (Fin d → ℝ) × K | ∀ j,
      δ * ((i j : ℝ) + p.1 j) < (p.2 : Space d) j ∧
        (p.2 : Space d) j < δ * ((i j : ℝ) + 1 + p.1 j)}
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    have hl : Continuous (fun p : (Fin d → ℝ) × K => δ * ((i j : ℝ) + p.1 j)) := by fun_prop
    have hr : Continuous (fun p : (Fin d → ℝ) × K => δ * ((i j : ℝ) + 1 + p.1 j)) := by fun_prop
    have hv : Continuous (fun p : (Fin d → ℝ) × K => (p.2 : Space d) j) := by fun_prop
    exact (isOpen_lt hl hv).inter (isOpen_lt hv hr)
  have hc := isClosedMap_fst_of_compactSpace
    {p : (Fin d → ℝ) × K | (p.2 : Space d) ∉ HigherDimLQGMetric.determCube δ p.1 i}
    ho.isClosed_compl
  have he : {θ : Fin d → ℝ | K ⊆ HigherDimLQGMetric.determCube δ θ i} =
      (Prod.fst '' {p : (Fin d → ℝ) × K |
        (p.2 : Space d) ∉ HigherDimLQGMetric.determCube δ p.1 i})ᶜ := by
    ext θ
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, Subtype.exists,
      not_exists, not_and]
    constructor
    · intro h θ' x hx hnot heq
      subst θ'
      exact hnot (h hx)
    · intro h x hx
      by_contra hnot
      exact h θ x hx hnot rfl
  rw [he]
  exact hc.isOpen_compl

/-- The literal countable infimum used in SV-15.3, with an infinity branch
when the rational buffer does not contain both endpoints inside the cell. -/
def cellCoordinate {d : ℕ} (D : ExtMetric (Space d)) (δ : ℝ)
    (i : Fin d → ℤ) (θ : Fin d → ℝ) (p q : Space d) : ℝ≥0∞ := by
  classical
  exact
  ⨅ V : RationalPolycube d,
    if p ∈ V.openSet ∧ q ∈ V.openSet ∧
        closure V.openSet ⊆ HigherDimLQGMetric.determCube δ θ i
    then internalEDist (D.pt '' V.openSet) (D.pt p) (D.pt q)
    else ∞

/-- Joint measurability follows from the actual buffered intrinsic evaluations;
the buffer family is countable and the shift condition is open. -/
theorem measurable_cellCoordinate {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (D : Z → ExtMetric (Space d)) (δ : ℝ) (i : Fin d → ℤ) (p q : Space d)
    (hD : ∀ V : RationalPolycube d,
      Measurable (fun z => internalEDist ((D z).pt '' V.openSet) ((D z).pt p) ((D z).pt q))) :
    Measurable (fun zθ : Z × (Fin d → ℝ) => cellCoordinate (D zθ.1) δ i zθ.2 p q) := by
  unfold cellCoordinate
  apply Measurable.iInf
  intro V
  apply Measurable.ite
  · have hm := (isOpen_compact_subset_cell δ i V.isCompact_closure).measurableSet
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurable_snd hm))
  · exact (hD V).comp measurable_fst
  · exact measurable_const

/-- Endpoints outside the open cell contribute an empty infimum. -/
theorem cellCoordinate_eq_top_of_notMem {d : ℕ} (D : ExtMetric (Space d))
    (δ : ℝ) (i : Fin d → ℤ) (θ : Fin d → ℝ) (p q : Space d)
    (h : p ∉ HigherDimLQGMetric.determCube δ θ i ∨
      q ∉ HigherDimLQGMetric.determCube δ θ i) : cellCoordinate D δ i θ p q = ∞ := by
  classical
  unfold cellCoordinate
  apply iInf_eq_top.mpr
  intro V
  split_ifs with hv
  · rcases h with hp | hq
    · exact (hp (hv.2.2 (subset_closure hv.1))).elim
    · exact (hq (hv.2.2 (subset_closure hv.2.1))).elim
  · rfl

/-- Buffer exhaustion reconstructs the actual intrinsic distance of the cell.
Metric-continuous curves are assumed to be ambient continuous, exactly as
provided by Proposition 12.7 and compact separation. -/
theorem cellCoordinate_eq_internal {d : ℕ} (D : ExtMetric (Space d))
    (hval : Continuous D.val) (δ : ℝ) (i : Fin d → ℤ) (θ : Fin d → ℝ)
    (p q : Space d) :
    cellCoordinate D δ i θ p q =
      internalEDist (D.pt '' HigherDimLQGMetric.determCube δ θ i) (D.pt p) (D.pt q) := by
  classical
  let U := HigherDimLQGMetric.determCube δ θ i
  have hU : IsOpen U := by
    simp only [U, HigherDimLQGMetric.determCube, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    have hv : Continuous (fun x : Space d => x j) := by fun_prop
    exact (isOpen_lt continuous_const hv).inter (isOpen_lt hv continuous_const)
  apply le_antisymm
  · change cellCoordinate D δ i θ p q ≤
      ⨅ γ : {γ : Path (D.pt p) (D.pt q) // ∀ t, γ t ∈ D.pt '' U}, pathLength γ.1
    apply le_iInf
    intro γ
    have hγ : Continuous (fun t => D.val (γ.1 t)) := hval.comp γ.1.continuous
    have hγU : range (fun t => D.val (γ.1 t)) ⊆ U := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx, he⟩ := γ.2 t
      change D.val (γ.1 t) ∈ U
      rw [← congrArg D.val he]
      exact hx
    obtain ⟨V, _, hγV, hVU⟩ := exists_rationalPolycube_of_path hU hγ hγU
    have hV : ∀ t, γ.1 t ∈ D.pt '' V.openSet := by
      intro t
      exact ⟨D.val (γ.1 t), hγV ⟨t, rfl⟩, rfl⟩
    have hpV : p ∈ V.openSet := by
      have hh := hγV ⟨0, rfl⟩
      simpa only [Path.source, D.val_pt] using hh
    have hqV : q ∈ V.openSet := by
      have hh := hγV ⟨1, rfl⟩
      simpa only [Path.target, D.val_pt] using hh
    exact (iInf_le_of_le V (by
      rw [if_pos ⟨hpV, hqV, hVU⟩]
      exact internalEDist_le_pathLength γ.1 hV))
  · unfold cellCoordinate
    apply le_iInf
    intro V
    split_ifs with hV
    · exact internalEDist_anti (image_mono (Subset.trans subset_closure hV.2.2)) _ _
    · exact le_top

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.isOpen_compact_subset_cell
#print axioms PositiveQMetric.S15.measurable_cellCoordinate
#print axioms PositiveQMetric.S15.cellCoordinate_eq_top_of_notMem
#print axioms PositiveQMetric.S15.cellCoordinate_eq_internal
