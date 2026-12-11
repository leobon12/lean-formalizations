import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S12.B_Inputs
import PositiveQMetric.S12.WeightedReconstruction
import HigherDimLQGMetric.Thm13.Decomp

/-!
# Deterministic and probability adapters for I10

The hypotheses are the explicitly outstanding projected section conclusions
listed in `I10Inputs`. The assignment, local formulas, weighted calculus and
transfer to dependent continuous perturbations are proved below.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

private theorem arrayLowerEnvelope_openEmbedding
    {I X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (q : I → X) (a : I → ℝ≥0∞) (e : X → Y)
    (he : IsOpenEmbedding e) (z : X) :
    S12.arrayLowerEnvelope (e ∘ q) a (e z) = S12.arrayLowerEnvelope q a z := by
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => ?_
    obtain ⟨s, hs, hsr⟩ := Metric.mem_nhds_iff.mp
      (he.continuous.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds (e z) hr))
    refine le_iSup_of_le s (le_iSup_of_le hs (le_iInf fun i => le_iInf fun hi => ?_))
    exact iInf_le_of_le i (iInf_le_of_le
      (by simpa only [mem_preimage, Metric.mem_ball, dist_comm, Function.comp_apply]
        using hsr (by simpa only [Metric.mem_ball, dist_comm] using hi)) le_rfl)
  · refine iSup_le fun r => iSup_le fun hr => ?_
    have hopen := he.isOpenMap (Metric.ball z r) Metric.isOpen_ball
    obtain ⟨s, hs, hsr⟩ := Metric.mem_nhds_iff.mp
      (hopen.mem_nhds (mem_image_of_mem e (Metric.mem_ball_self hr)))
    refine le_iSup_of_le s (le_iSup_of_le hs (le_iInf fun i => le_iInf fun hi => ?_))
    have hqi : e (q i) ∈ Metric.ball (e z) s := by
      change dist (e (q i)) (e z) < s
      simpa only [Function.comp_apply, dist_comm] using hi
    obtain ⟨x, hx, hxe⟩ := hsr hqi
    have hxq : x = q i := he.injective hxe
    exact iInf_le_of_le i (iInf_le_of_le
      (by simpa only [Metric.mem_ball, hxq, dist_comm] using hx) le_rfl)

private theorem localEnvelope_eq_rationalEnvelope {d : ℕ}
    (U : Set (Space d)) (hU : IsOpen U) (D : ExtMetric (Space d)) (z : U × U) :
    S12.Backward.localRationalEnvelope U (S12.Backward.intrinsicRationalArray D U)
        (z.1, z.2) = rationalEnvelope U (D.internal U) z := by
  let q : RationalIn U × RationalIn U → U × U := fun p =>
    (⟨HigherDimLFPP.ratPt p.1, p.1.2⟩, ⟨HigherDimLFPP.ratPt p.2, p.2.2⟩)
  let e : U × U → S12.EuclideanPair d := fun p => WithLp.toLp 2 (p.1, p.2)
  have he : IsOpenEmbedding e :=
    (WithLp.homeomorphProd 2 (Space d) (Space d)).symm.isOpenEmbedding.comp
      (hU.isOpenEmbedding_subtypeVal.prodMap hU.isOpenEmbedding_subtypeVal)
  rw [rationalEnvelope_eq_arrayLowerEnvelope]
  have h := arrayLowerEnvelope_openEmbedding q (fun p => D.internal U (q p)) e he z
  refine Eq.trans ?_ h
  let j : S12.Backward.RationalPairsIn U ≃ RationalIn U × RationalIn U :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold S12.Backward.localRationalEnvelope S12.arrayLowerEnvelope
  apply iSup_congr
  intro r
  apply iSup_congr
  intro hr
  rw [← Equiv.iInf_comp j]
  apply iInf_congr
  intro i
  change (⨅ (_ : dist (e z) ((e ∘ q) (j i)) < r),
    S12.Backward.intrinsicRationalArray D U i.1) = _
  apply iInf_congr
  intro _
  exact S12.Backward.intrinsicRationalArray_apply D U i.1 i.2.1 i.2.2

theorem i10_weightedEnvelope_of_geometry {d : ℕ}
    (D : LSCMetric (Space d)) (hlen : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric)
    (hdens : LocalIntrinsicRationalDensityInput D.toExtMetric)
    (hgerm : BoundedPathGermAccessInput D.toExtMetric)
    (hc : Continuous D.toExtMetric.val) :
    S12.Backward.WeightedIntrinsicEnvelopeInput D hc := by
  intro w U hU z
  rw [localEnvelope_eq_rationalEnvelope U hU]
  exact weighted_intrinsic_eq_rationalEnvelope D hlen hb hgerm hdens
    w w.continuous w.pos hU z

theorem i10_weighted_internal_finite {α : Type*} [TopologicalSpace α]
    (D : ExtMetric α) (hc : Continuous D.val) (w : PositiveWeight α)
    (U : Set α) (z : U × U) (hfin : D.internal U z < ∞) :
    (D.weightedMetric hc w).internal U z < ∞ := by
  rcases z with ⟨x, y⟩
  obtain ⟨P, a, b, hP, hPU, hPa, hPb, hlen⟩ :=
    D.exists_curve_of_internal_lt x y hfin
  rw [ExtMetric.weightedMetric, D.internal_weighted]
  apply lt_top_iff_ne_top.mpr
  have h := HigherDimLQGMetric.weylDistOn_ne_top
    (X := D.Space) (w := w ∘ D.val) (S := D.pt '' U) (P := D.pt ∘ P) hP.1 hP.2
    (fun t ht => ⟨P t, hPU ht, rfl⟩)
    ((w.continuous.comp hc).comp_continuousOn hP.2) hlen.ne
  simpa only [ExtMetric.weightedDistOn, Function.comp_apply, hPa, hPb] using h

theorem i10_weylScale_zero {d : ℕ} (D : ExtMetric (Space d))
    (hc : Continuous D.val) (hlen : D.IsLength) (ξ : ℝ) (z : Space d × Space d) :
    D.weylScale ξ 0 z = D z := by
  rcases z with ⟨x, y⟩
  rw [ExtMetric.weylScale, D.weightedArclength_eq hc]
  change D.weightedDistOn (fun _ => Real.exp (ξ * 0)) univ (x, y) = _
  simp only [mul_zero, Real.exp_zero]
  rw [D.weightedDistOn_const univ zero_lt_one ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩]
  simp only [ENNReal.ofReal_one, one_mul, D.internal_univ hlen]

theorem i10_ae_of_normalized_field {p : Parameters}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    {S : Distribution p.d → Prop}
    (hS : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, S g) : ∀ᵐ ω ∂P, S (h ω) := by
  apply ae_of_ae_map hh.1.measurable.aemeasurable
  rw [wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh]
  exact hS

end PositiveQMetric.Interfaces
