import PositiveQMetric.Interfaces.I03Inputs
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import HigherDimLFPP.Exist.Quantile

/-!
# Finite-cutoff part of I03

The actual pinned crossing is bounded below by the existing real annular
crossing and above by a fixed boundary-to-boundary point distance. The
standard real lower-quantile characterization then proves positivity and
finiteness of its literal extended lower quantile. No measurability of an
uncountable endpoint infimum is assumed in this argument.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLFPP HigherDimLQGMetric.DGZ

theorem i03_frontier_subset_lsph {d : ℕ} (r : ℝ) (c : Space d) :
    frontier (box r c) ⊆ lsph c r := by
  intro x hx
  change x ∈ frontier (HigherDimLFPP.DGZ.obox c r) at hx
  rw [(HigherDimLFPP.DGZ.isOpen_obox c r).frontier_eq] at hx
  exact ⟨(closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox c r)
    (HigherDimLFPP.DGZ.isClosed_cbox c r)) hx.1, hx.2⟩

theorem i03_frontier_nonempty {d : ℕ} (hd : 0 < d)
    (r : Scale) (c : Space d) : (frontier (box r.1 c)).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨⟨c, HigherDimLFPP.DGZ.mem_obox_self c r.2⟩, ?_⟩
  intro heq
  change HigherDimLFPP.DGZ.obox c r.1 = univ at heq
  obtain ⟨x, hx⟩ := lsph_nonempty hd c r.2.le
  exact hx.2 (by rw [heq]; trivial)

theorem i03_across_le_crossing (p : Parameters) (ε : Scale)
    (A : Annulus p.d) (h : Distribution p.d) :
    ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ ε h)
      A.center A.outer.1 A.inner.1) ≤ crossing p ε A h := by
  unfold crossing
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  change _ ≤ weightedDistanceIn p.ξ.1 (mollify p.ρ ε h) univ x y
  rw [weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ ε h)
    (pcwJoined_univ x y)]
  exact ENNReal.ofReal_le_ofReal (acrossDist_le_lfppMetric
    (i03_frontier_subset_lsph _ _ hx) (i03_frontier_subset_lsph _ _ hy))

private theorem i03_quantile_pos_finite_of_sandwich
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ≥0∞) (S T : Ω → ℝ) (hS : Measurable S) (hT : Measurable T)
    (hSpos : ∀ ω, 0 < S ω)
    (hlower : ∀ ω, ENNReal.ofReal (S ω) ≤ X ω)
    (hupper : ∀ ω, X ω ≤ ENNReal.ofReal (T ω))
    {q : ℝ≥0∞} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < sInf {m : ℝ≥0∞ | q ≤ P {ω | X ω ≤ m}} ∧
      sInf {m : ℝ≥0∞ | q ≤ P {ω | X ω ≤ m}} < ∞ := by
  have : IsProbabilityMeasure (P.map S) := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hSq : 0 < LQGMetric.lowerQuantile (P.map S) q :=
    Conc.lowerQuantile_map_pos hS.aemeasurable (ae_of_all _ hSpos) hq0 hq1
  constructor
  · refine (ENNReal.ofReal_pos.mpr hSq).trans_le (le_sInf fun m hm => ?_)
    by_cases hmtop : m = ∞
    · simp [hmtop]
    apply (ENNReal.ofReal_le_iff_le_toReal hmtop).mpr
    apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le hq0 hq1).mp
    rw [Measure.map_apply hS measurableSet_Iic]
    exact hm.trans (measure_mono fun ω hω =>
      (ENNReal.ofReal_le_iff_le_toReal hmtop).mp ((hlower ω).trans hω))
  · apply lt_of_le_of_lt (sInf_le (a := ENNReal.ofReal
      (LQGMetric.lowerQuantile (P.map T) q)) ?_) ENNReal.ofReal_lt_top
    have hqT : q ≤ P {ω | T ω ≤ LQGMetric.lowerQuantile (P.map T) q} := by
      have hh := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le
        (μ := P.map T) hq0 hq1).mpr le_rfl
      rw [Measure.map_apply hT measurableSet_Iic] at hh
      exact hh
    exact hqT.trans (measure_mono fun ω hω =>
      (hupper ω).trans (ENNReal.ofReal_le_ofReal hω))

/-- SV-04.1/.3's pinned annular finite-cutoff quantile specialization,
proved from the existing real crossing and point-distance results. -/
theorem i03_finiteCutoff_holds (p : Parameters) : S04AnnularFiniteCutoffInput p := by
  have hd : 0 < p.d := by have := p.dimension; omega
  have : IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw p.d) :=
    (wholeSpaceLaw_characterization ⟨p.d, p.dimension⟩).1
  intro A q hq0 hq1 ε
  obtain ⟨x, hx⟩ := i03_frontier_nonempty hd A.inner A.center
  obtain ⟨y, hy⟩ := i03_frontier_nonempty hd A.outer A.center
  let S : Distribution p.d → ℝ := fun h =>
    acrossDist p.ξ.1 (mollify p.ρ ε h) A.center A.outer.1 A.inner.1
  let T : Distribution p.d → ℝ := fun h =>
    lfppDistOn p.ξ.1 (mollify p.ρ ε h) univ x y
  have hm : ∀ z, Measurable fun h : Distribution p.d => mollify p.ρ ε h z :=
    fun z => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest p.ρ ε z)
  have hS : Measurable S := measurable_acrossDist
    (continuous_mollify p.ρ ε) hm p.ξ.1 A.center A.outer.1 A.inner.1
  have hT : Measurable T := HigherDimLFPP.measurable_lfppDistOn
    (continuous_mollify p.ρ ε) hm isOpen_univ p.ξ.1 x y
  apply i03_quantile_pos_finite_of_sandwich (HigherDimLQGMetric.normLGFLaw p.d)
    (crossing p ε A) S T hS hT
    (fun h => acrossDist_pos hd (continuous_mollify p.ρ ε h) A.inner.2.le A.lt)
    (i03_across_le_crossing p ε A) ?_ hq0 hq1
  intro h
  unfold crossing
  refine (iInf_le_of_le x (iInf_le_of_le hx (iInf_le_of_le y (iInf_le_of_le hy le_rfl)))).trans ?_
  exact (weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ ε h)
    (pcwJoined_univ x y)).le

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_finiteCutoff_holds
