import PositiveQMetric.Metric.Internal
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Appendix.A12Compact
import PositiveQMetric.S01.Epigraph

/-!
# SV-17.7: persistence of compact lower tests

Lemma 13.22(1), paper pp. 71, text lines 3778–3794. The compact constraint is
the actual internal length metric, including the empty-path value infinity.
The epigraph carrier and its joint lower evaluation come from Appendix A.4;
the compact speed formula and compact-parameter infimum come from A.2.
-/

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

namespace S17

open Appendix

variable {X : Type*} [TopologicalSpace X]

/-- Forget metric axioms without changing the lower-semicontinuous function. -/
abbrev metricEpigraph (D : LSCMetric X) : EpigraphFun (X × X) :=
  D.toEpigraph

omit [TopologicalSpace X] in
/-- The compact-speed formula is the shared vocabulary's actual constrained
distance. The endpoints belong to the constraint. -/
theorem constrainedSpeedInf_eq_internal (D : ExtMetric X) (K : Set X) (x y : K) :
    constrainedSpeedInf (fun x y => D (x, y)) K x y = D.internal K (x, y) := by
  have h := @constrainedSpeedInf_eq_internalEDist D.Space
    (ExtMetric.instEMetricSpaceSpace D) (D.pt '' K) (D.pt x) (D.pt y)
  have hK : D.pt '' K = (show Set D.Space from K) := by
    ext z
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩
  rw [hK] at h
  rw [ExtMetric.internal, hK]
  exact h

section CompactLower

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- Compact endpoint infima of the actual speed formula are lower
semicontinuous on the proved epigraph carrier, not on an assumed Borel space
of arbitrary distance functions. -/
theorem lowerSemicontinuous_compactTest {K A B : Set X}
    (hK : IsCompact K) (hA : IsCompact A) (hB : IsCompact B) :
    LowerSemicontinuous (fun D : EpigraphFun (X × X) =>
      ⨅ (x : A) (y : B), constrainedSpeedInf (fun x y => D (x, y)) K x y) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hEval : LowerSemicontinuous (fun p : EpigraphFun (X × X) × (X × X) =>
      p.1 (p.2.1, p.2.2)) := EpigraphFun.lowerSemicontinuous_eval
  have hDist := lowerSemicontinuous_constrainedSpeedInf
    (fun (D : EpigraphFun (X × X)) x y => D (x, y)) hEval hK
  have hPull : LowerSemicontinuous
      (fun p : EpigraphFun (X × X) × (A × B) =>
        constrainedSpeedInf (fun x y => p.1 (x, y)) K p.2.1 p.2.2) :=
    hDist.comp (g := fun p : EpigraphFun (X × X) × (A × B) =>
      (p.1, ((p.2.1 : X), (p.2.2 : X)))) (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  simpa only [iInf_prod] using lowerSemicontinuous_iInf_compact_parameter hPull

/-- Lemma 13.22(1): a strict compact lower test persists at every fixed
smaller threshold under epigraph convergence. Empty endpoint sets are allowed.
The formula is the literal actual internal set distance from the shared API. -/
theorem eventually_compactLower {Dn : ℕ → LSCMetric X} {D : LSCMetric X}
    (hDn : Tendsto (fun n => metricEpigraph (Dn n)) atTop (𝓝 (metricEpigraph D)))
    {K A B : Set X} (hK : IsCompact K) (hA : IsCompact A) (hB : IsCompact B)
    (hAK : A ⊆ K) (hBK : B ⊆ K) {a a' : ℝ≥0∞}
    (ha : a < ⨅ (x : A) (y : B),
      D.toExtMetric.internal K (⟨x, hAK x.2⟩, ⟨y, hBK y.2⟩))
    (haa : a' ≤ a) :
    ∀ᶠ n in atTop, a' < ⨅ (x : A) (y : B),
      (Dn n).toExtMetric.internal K (⟨x, hAK x.2⟩, ⟨y, hBK y.2⟩) := by
  have hi (E : LSCMetric X) :
      (⨅ (x : A) (y : B), constrainedSpeedInf
        (fun x y => metricEpigraph E (x, y)) K x y) =
      ⨅ (x : A) (y : B),
        E.toExtMetric.internal K (⟨x, hAK x.2⟩, ⟨y, hBK y.2⟩) := by
    apply iInf_congr
    intro x
    apply iInf_congr
    intro y
    exact constrainedSpeedInf_eq_internal E.toExtMetric K
      ⟨x, hAK x.2⟩ ⟨y, hBK y.2⟩
  have ha' : a < ⨅ (x : A) (y : B), constrainedSpeedInf
      (fun x y => metricEpigraph D (x, y)) K x y := by rw [hi D]; exact ha
  have h := hDn ((lowerSemicontinuous_compactTest hK hA hB).isOpen_preimage a
    |>.mem_nhds ha')
  filter_upwards [h] with n hn
  exact haa.trans_lt (by simpa only [mem_preimage, mem_Ioi, hi (Dn n)] using hn)

/-- Finitely many strict compact tests have a common tail. This is the
finite-intersection step in Lemma 13.22, with no restriction on empty tests. -/
theorem eventually_all_finite_tests {ι : Type*} [Finite ι]
    {test : ι → ℕ → Prop} (h : ∀ i, ∀ᶠ n in atTop, test i n) :
    ∀ᶠ n in atTop, ∀ i, test i n :=
  (Filter.eventually_all).mpr h

end CompactLower
end S17
end PositiveQMetric

#print axioms PositiveQMetric.S17.constrainedSpeedInf_eq_internal
#print axioms PositiveQMetric.S17.lowerSemicontinuous_compactTest
#print axioms PositiveQMetric.S17.eventually_compactLower
#print axioms PositiveQMetric.S17.eventually_all_finite_tests
