import PositiveQMetric.S11.LFPPScaling
import PositiveQMetric.S11.Bridges
import PositiveQMetric.S11.Extraction
import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.Assembly.Vocab
import PositiveQMetric.Prelim.E24Lemma
import LQGMetric.Meas.CR
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# The actual normalized LFPP model of §12 and its measurable coordinates

SV-11.2, paper §12.2, text lines 2217–2231: "relabel the resulting smooth metrics as
`D_n = a_(ε_n)^(-1) D_(h^n)^(ε_n)`". The source objects are those of the assembly vocabulary
(`Assembly.Parameters`, the pinned median `Assembly.a`, `Assembly.normalizedLFPP`) and of F-0
(`lfppMetric`, `wholeSpaceLaw`). This file defines

* `prelimitMetric p ε h = a_ε⁻¹ · lfppMetric`, a continuous length metric (`ContMetric`) whose
  distance is exactly `normalizedLFPP p ε h` (`ofReal_prelimitMetric`);
* the scalar coordinates retained by SV-11.2 as Borel functions of the field: boundary set
  distances of rational cube pairs, rational point distances, rational-point internal distances
  in finite rational polycubes, and the A.4 epigraph coordinate of `D_n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly HigherDimLQGMetric

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

variable (p : Parameters)

/-- The pinned field law `μ_h` of §2 (F-0's `wholeSpaceLaw`). -/
def fieldLaw : Measure (Distribution p.d) := wholeSpaceLaw ⟨p.d, p.dimension⟩

instance fieldLaw_probability : IsProbabilityMeasure (fieldLaw p) :=
  wholeSpaceLaw_probability ⟨p.d, p.dimension⟩

/-- The pinned normalizer is positive (F-0). -/
theorem a_pos (ε : Scale) : 0 < a p ε := internalPointMedian_pos ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ ε

/-- The prelimit metric `D_n = a_ε⁻¹ D_h^ε` as a continuous length metric. -/
def prelimitMetric (ε : Scale) (h : Distribution p.d) : ContMetric p.d :=
  (lfppMetric p.ξ.1 p.ρ ε h).smul (a p ε)⁻¹ (inv_pos.mpr (a_pos p ε))

theorem prelimitMetric_isLength (ε : Scale) (h : Distribution p.d) :
    (prelimitMetric p ε h).IsLength :=
  ContMetric.isLength_smul _ (lfppMetric_isLength p.ξ.1 p.ρ ε h)

/-- `D_n` has exactly the normalized LFPP distances of (1.7). -/
theorem ofReal_prelimitMetric (ε : Scale) (h : Distribution p.d) (z : Space p.d × Space p.d) :
    ENNReal.ofReal ((prelimitMetric p ε h).1 z) = normalizedLFPP p ε h z := by
  rw [prelimitMetric, ContMetric.smul_apply, ENNReal.ofReal_mul (inv_nonneg.mpr (a_pos p ε).le)]
  unfold normalizedLFPP
  congr 1
  rw [← lfppMetric_edist p.ξ.1 p.ρ ε h z.1 z.2, ContMetric.edist_pt]

theorem continuous_normalizedLFPP' (ε : Scale) (h : Distribution p.d) :
    Continuous (normalizedLFPP p ε h) := by
  have : normalizedLFPP p ε h = fun z => ENNReal.ofReal ((prelimitMetric p ε h).1 z) :=
    funext fun z => (ofReal_prelimitMetric p ε h z).symm
  rw [this]
  exact ENNReal.continuous_ofReal.comp (prelimitMetric p ε h).continuous_apply

theorem measurable_normalizedLFPP_field (ε : Scale) (z : Space p.d × Space p.d) :
    Measurable fun h : Distribution p.d => normalizedLFPP p ε h z :=
  measurable_const.mul (measurable_lfppDistanceIn p.ξ.1 p.ρ ε isOpen_univ z.1 z.2)

/-- SV-11.2 boundary coordinate `D_n(∂V, ∂W)`. -/
def boundaryVal (ε : Scale) (V W : RationalCube p.d) (h : Distribution p.d) : ℝ≥0∞ :=
  ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet, ENNReal.ofReal ((prelimitMetric p ε h).1 (u, v))

theorem boundaryVal_eq (ε : Scale) (V W : RationalCube p.d) (h : Distribution p.d) :
    boundaryVal p ε V W h =
      ⨅ z ∈ frontier V.openSet ×ˢ frontier W.openSet, normalizedLFPP p ε h z := by
  apply le_antisymm
  · refine le_iInf fun z => le_iInf fun hz => ?_
    rw [← ofReal_prelimitMetric]
    exact iInf_le_of_le z.1 (iInf_le_of_le hz.1 (iInf_le_of_le z.2 (iInf_le_of_le hz.2 le_rfl)))
  · refine le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv => ?_
    rw [ofReal_prelimitMetric]
    exact iInf_le_of_le (u, v) (iInf_le_of_le ⟨hu, hv⟩ le_rfl)

theorem measurable_boundaryVal (ε : Scale) (V W : RationalCube p.d) :
    Measurable (boundaryVal p ε V W) := by
  have heq : boundaryVal p ε V W = fun h =>
      ⨅ z ∈ frontier V.openSet ×ˢ frontier W.openSet, normalizedLFPP p ε h z :=
    funext (boundaryVal_eq p ε V W)
  rw [heq]
  exact LQGMetric.measurable_biInf_of_continuous (continuous_normalizedLFPP' p ε)
    (measurable_normalizedLFPP_field p ε) _

/-- SV-11.2 rational point coordinate `D_n(p,q)`. -/
def pointVal (ε : Scale) (x y : Fin p.d → ℚ) (h : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal ((prelimitMetric p ε h).1 (HigherDimLFPP.ratPt x, HigherDimLFPP.ratPt y))

theorem measurable_pointVal (ε : Scale) (x y : Fin p.d → ℚ) : Measurable (pointVal p ε x y) := by
  have heq : pointVal p ε x y = fun h =>
      normalizedLFPP p ε h (HigherDimLFPP.ratPt x, HigherDimLFPP.ratPt y) :=
    funext fun h => ofReal_prelimitMetric p ε h _
  rw [heq]
  exact measurable_normalizedLFPP_field p ε _

/-- SV-11.2 rational-point internal coordinate in a finite rational polycube buffer. -/
def internalVal (ε : Scale) (F : Finset (RationalCube p.d)) (x y : Fin p.d → ℚ)
    (h : Distribution p.d) : ℝ≥0∞ :=
  ENNReal.ofReal (a p ε)⁻¹ *
    lfppDistanceIn p.ξ.1 p.ρ ε h (⋃ c ∈ F, c.openSet) (HigherDimLFPP.ratPt x)
      (HigherDimLFPP.ratPt y)

theorem measurable_internalVal (ε : Scale) (F : Finset (RationalCube p.d))
    (x y : Fin p.d → ℚ) : Measurable (internalVal p ε F x y) :=
  measurable_const.mul (measurable_lfppDistanceIn p.ξ.1 p.ρ ε
    (isOpen_biUnion fun c _ => c.isOpen) _ _)

/-- SV-11.2 epigraph coordinate of `D_n` (A.4). -/
def epiVal (ε : Scale) (h : Distribution p.d) : Appendix.EpigraphFun (Space p.d × Space p.d) :=
  smoothDistanceEpigraph (prelimitMetric p ε h)

theorem measurable_epiVal (ε : Scale) : Measurable (epiVal p ε) := by
  apply S12.measurable_epigraphFun_of_compactMinima
  intro K _
  have heq : (fun h => ⨅ z ∈ K, epiVal p ε h z) = fun h => ⨅ z ∈ K, normalizedLFPP p ε h z := by
    funext h
    exact iInf_congr fun z => iInf_congr fun _ => ofReal_prelimitMetric p ε h z
  rw [heq]
  exact LQGMetric.measurable_biInf_of_continuous (continuous_normalizedLFPP' p ε)
    (measurable_normalizedLFPP_field p ε) K

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.ofReal_prelimitMetric
#print axioms PositiveQMetric.S11.measurable_boundaryVal
#print axioms PositiveQMetric.S11.measurable_epiVal
