import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.S13.CompactSeparation
import PositiveQMetric.S13.BoundedBalls
import PositiveQMetric.Appendix.A34
import PositiveQMetric.Appendix.A12Compact
import HigherDimLQGMetric.DGZ.NiceBoxShell
import HigherDimLQGMetric.DGZ.Crossing
import HigherDimLQGMetric.DGZ.FunctionalsLaw

/-!
# Ambient cubical crossings and trimming

Blueprint SV-13.6, SV-13.8 and SV-13.11, paper Lemma 13.1, text lines
2793–2796 and 2813–2816. The ambient infimum is defined without a path
continuity assertion. The closed-shell and buffered internal infima are
identified only after ambient continuity of finite metric curves is proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph linfDist)

namespace PositiveQMetric.S13
variable {d : ℕ}

/-- Ambient shell crossing: the literal compact-boundary set-distance. -/
def cross (D : ExtMetric (Space d)) (z : Space d) (a b : ℝ) : ℝ≥0∞ :=
  ⨅ (x ∈ lsph z a) (y ∈ lsph z b), D (x, y)

/-- The same endpoint infimum in the actual V-0 internal metric of a constraint. -/
def internalCross (D : ExtMetric (Space d)) (U : Set (Space d))
    (z : Space d) (a b : ℝ) : ℝ≥0∞ :=
  D.internalSetDist U {x | (x : Space d) ∈ lsph z a} {y | (y : Space d) ∈ lsph z b}

/-- SV-13.6: every nondegenerate compact cubical shell has positive ambient crossing. -/
theorem cross_pos (D : LSCMetric (Space d)) (z : Space d) {a b : ℝ} (hab : a < b) :
    0 < cross D.toExtMetric z a b := by
  apply compactSetDist_pos D
    ((HigherDimLQGMetric.DGZ.isCompact_cbox z a).of_isClosed_subset
      (HigherDimLQGMetric.DGZ.isClosed_lsph z a) sdiff_subset)
    ((HigherDimLQGMetric.DGZ.isCompact_cbox z b).of_isClosed_subset
      (HigherDimLQGMetric.DGZ.isClosed_lsph z b) sdiff_subset)
  exact disjoint_left.mpr fun x hx hy => hy.2 (HigherDimLQGMetric.DGZ.cbox_subset_obox hab hx.1)

/-- Cubical boundaries are exactly positive levels of the maximum radius. -/
theorem level_linfDist_eq_lsph (z : Space d) {r : ℝ} (hr : 0 < r) :
    {x | linfDist z x = r} = lsph z r := by
  ext x
  rw [HigherDimLQGMetric.DGZ.mem_lsph,
    ← HigherDimLQGMetric.DGZ.linfDist_le_iff hr.le,
    ← HigherDimLQGMetric.DGZ.linfDist_lt_iff hr]
  exact ⟨fun h => ⟨h.le, not_lt.mpr h.ge⟩,
    fun h => le_antisymm h.1 (le_of_not_gt h.2)⟩

/-- The cubical radius is a compact exhaustion of the Euclidean carrier. -/
theorem cross_eq_level_iInf (D : ExtMetric (Space d)) (z : Space d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cross D z a b = ⨅ (x : {x // linfDist z x = a}) (y : {y // linfDist z y = b}), D (x, y) := by
  unfold cross
  rw [← level_linfDist_eq_lsph z ha, ← level_linfDist_eq_lsph z hb]
  simp only [iInf_subtype, mem_ofPred_eq]

/-- The cubical radius is a compact exhaustion of the Euclidean carrier. -/
theorem isCompact_linfDist_sublevel (z : Space d) (r : ℝ) :
    IsCompact {x | linfDist z x ≤ r} := by
  by_cases hr : 0 ≤ r
  · have heq : {x | linfDist z x ≤ r} = cbox z r :=
      Set.ext fun x => HigherDimLQGMetric.DGZ.linfDist_le_iff hr
    rw [heq]
    exact HigherDimLQGMetric.DGZ.isCompact_cbox z r
  · have heq : {x | linfDist z x ≤ r} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le.mpr ((lt_of_not_ge hr).trans_le (HigherDimLQGMetric.DGZ.linfDist_nonneg z x))
    rw [heq]
    exact isCompact_empty

/-- The compact endpoint formula in the epigraph topology is Borel. -/
theorem lowerSemicontinuous_compact_boundary_inf {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {K₁ K₂ : Set X} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    LowerSemicontinuous (fun F : Appendix.EpigraphFun (X × X) =>
      ⨅ (x ∈ K₁) (y ∈ K₂), F (x, y)) := by
  have h₁' : CompactSpace K₁ := isCompact_iff_compactSpace.mp h₁
  have h₂' : CompactSpace K₂ := isCompact_iff_compactSpace.mp h₂
  let := h₁'
  let := h₂'
  have hlsc : LowerSemicontinuous
      (fun p : Appendix.EpigraphFun (X × X) × (K₁ × K₂) =>
        p.1 ((p.2.1 : X), (p.2.2 : X))) :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      (show Continuous (fun p : Appendix.EpigraphFun (X × X) × (K₁ × K₂) =>
        (p.1, ((p.2.1 : X), (p.2.2 : X)))) by fun_prop)
  have h := Appendix.lowerSemicontinuous_iInf_compact_parameter hlsc
  convert h using 1
  ext F
  simp only [iInf_prod, iInf_subtype]

/-- Ambient distance never exceeds constrained crossing distance. -/
theorem cross_le_internalCross (D : ExtMetric (Space d)) (U : Set (Space d))
    (z : Space d) (a b : ℝ) : cross D z a b ≤ internalCross D U z a b := by
  unfold internalCross ExtMetric.internalSetDist
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  exact (iInf_le_of_le (x : Space d) (iInf_le_of_le hx
    (iInf_le_of_le (y : Space d) (iInf_le _ hy)))).trans (D.le_internal U (x, y))

/-- SV-13.11: shell trimming identifies the ambient and actual constrained
crossings for every constraint containing the closed shell. -/
theorem cross_eq_internalCross (D : LSCMetric (Space d))
    (hL : D.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → Space d}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    (z : Space d) {a b : ℝ} (hab : a < b) (U : Set (Space d))
    (hU : cbox z b \ obox z a ⊆ U) :
    cross D.toExtMetric z a b = internalCross D.toExtMetric U z a b := by
  apply le_antisymm (cross_le_internalCross D.toExtMetric U z a b)
  by_contra hn
  have hlt : cross D.toExtMetric z a b < internalCross D.toExtMetric U z a b := lt_of_not_ge hn
  obtain ⟨x, h⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hx, h⟩ := iInf_lt_iff.mp h
  obtain ⟨y, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hy, hxy⟩ := iInf_lt_iff.mp h
  obtain ⟨P, hP, h0, h1, hlen⟩ := exists_curve_len_lt D.toExtMetric hL hxy
  obtain ⟨s, t, hs, hst, ht, hPs, hPt, hpath, _⟩ :=
    (HigherDimLQGMetric.DGZ.isShellPair_box z hab).exists_crossing_of_le hP.1
      (hcont hP (hlen.trans_le le_top)) (by rw [h0]; exact hx.1)
      (by rw [h1]; exact hy.2)
  have hcurve : D.toExtMetric.IsCurve P s t :=
    ⟨hst.le, hP.2.mono (Icc_subset_Icc hs ht)⟩
  have hPU : MapsTo P (Icc s t) U := fun v hv => hU (hpath v hv)
  have hle : internalCross D.toExtMetric U z a b ≤ D.toExtMetric.len P s t := by
    apply le_trans (D.toExtMetric.internalSetDist_le U
      (x := ⟨P s, hPU (left_mem_Icc.mpr hst.le)⟩)
      (y := ⟨P t, hPU (right_mem_Icc.mpr hst.le)⟩) hPs hPt)
    exact D.toExtMetric.internal_le_len U hcurve hPU
  have hmono : D.toExtMetric.len P s t ≤ D.toExtMetric.len P 0 1 :=
    eVariationOn.mono _ (Icc_subset_Icc hs ht)
  exact not_lt_of_ge (hle.trans hmono) hlen

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.cross_pos
#print axioms PositiveQMetric.S13.lowerSemicontinuous_compact_boundary_inf
#print axioms PositiveQMetric.S13.cross_eq_internalCross
