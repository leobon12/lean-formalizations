import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.BumpTest
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGContinuity.Frozen.SupDistLU
import HigherDimLQGContinuity.Frozen.IsMedianOne
import HigherDimLQGContinuity.Frozen.EuclidDistC
import HigherDimLFPP.Frozen.E1
import HigherDimLFPP.Upper.PolygonMeasure
import LQGMetric.Statement.LFPP
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import LQGMetric.Statement.Dimension
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import HigherDimLQGMetric.Limits.Median
import HigherDimLQGContinuity.Frozen.Prop18
import SmallParameterAllDim.Bridge.DistExpTwo
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# Provider of `SmallParameterAllDim.isMedianOne_of_isLowerMedianOne` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Sanity.IsMedianOneOfIsLowerMedianOne` (`SmallParameterAllDim/Frozen/F/Sanity/IsMedianOneOfIsLowerMedianOne.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.isMedianOne_of_isLowerMedianOne`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.isMedianOne_of_isLowerMedianOne` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit hypothesis binder(s) `hd`, `hX`, `hE` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-Defs-sanity.lean.txt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- The point-median normalization of F is the median-one normalization of `HigherDimLQGContinuity`
(`IsMedianOne`, the hypothesis of `theorem11_metric`): a lower median equal to `1` is a median.
(The converse holds for strong assignments by `HigherDimLQGMetric.lemma103_lowerMedian_eq`.) -/
theorem _root_.SmallParameterAllDim.Provider.F.isMedianOne_of_isLowerMedianOne {d : ℕ} (hd : 2 ≤ d := by assumption) {E : DistRd d → ContMetric d}
    (hX : Measurable fun g => (E g).1 (0, e₁ d) := by assumption) (hE : IsLowerMedianOne d E := by assumption) :
    HigherDimLQGContinuity.IsMedianOne d E := by
  have := (normLGFLaw_spec d hd).1
  set μ := normLGFLaw d
  set X : DistRd d → ℝ := fun g => (E g).1 (0, e₁ d)
  have hiff : ∀ t : ℝ, (2 : ENNReal)⁻¹ ≤ μ {g | X g ≤ t} ↔ LQGMetric.lowerMedian μ X ≤ t :=
    fun t => (HigherDimLQGMetric.l6c_half_le_measure_iff_lowerMedian_le hX.aemeasurable :
      (2 : ENNReal)⁻¹ ≤ μ {g | X g ≤ t} ↔ HigherDimLQGMetric.lowerMedian μ X ≤ t)
  refine ⟨(hiff 1).2 hE.le, ?_⟩
  -- `μ {X < 1} ≤ 1/2`: each `{X ≤ 1 - 1/(n+1)}` has mass `< 1/2`
  have hsmall : ∀ n : ℕ, μ {g | X g ≤ 1 - 1 / ((n : ℝ) + 1)} ≤ (2 : ENNReal)⁻¹ := by
    intro n
    by_contra hlt
    push Not at hlt
    have := (hiff _).1 hlt.le
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change LQGMetric.lowerMedian μ X ≤ _ at this
    rw [show LQGMetric.lowerMedian μ X = 1 from hE] at this
    linarith
  have hU : {g | X g < 1} = ⋃ n : ℕ, {g | X g ≤ 1 - 1 / ((n : ℝ) + 1)} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hg
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hg)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => {g | X g ≤ 1 - 1 / ((n : ℝ) + 1)} := by
    intro m n hmn g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have : 1 / ((m : ℝ) + 1) ≥ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmn 1
    linarith
  have hlt : μ {g | X g < 1} ≤ (2 : ENNReal)⁻¹ := by
    rw [hU, hmono.measure_iUnion]
    exact iSup_le hsmall
  have hcompl : {g | 1 ≤ X g} = {g | X g < 1}ᶜ := by ext g; simp
  change (2 : ENNReal)⁻¹ ≤ μ {g | 1 ≤ X g}
  rw [hcompl, measure_compl (measurableSet_lt hX measurable_const) (measure_ne_top _ _), measure_univ]
  calc (2 : ENNReal)⁻¹ = 1 - (2 : ENNReal)⁻¹ := by rw [ENNReal.one_sub_inv_two]
    _ ≤ 1 - μ {g | X g < 1} := tsub_le_tsub_left hlt _

end SmallParameterAllDim
