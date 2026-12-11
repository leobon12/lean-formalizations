import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.S13.FineScaling
import PositiveQMetric.S13.Inputs
import HigherDimLQGMetric.Sec10.Cor102Field

/-!
# Fine-metric own-scale law

Blueprint SV-13.12, paper Lemma 13.2, text lines 2820–2827. The source's
unpinned distribution-valued fine version is used on its original noise
space. Its only additional input is the separately named field decomposition
from §2, with the entire smooth correction retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric

namespace PositiveQMetric.S13

local instance (p : Assembly.Parameters) : NeZero p.d := ⟨by have := p.dimension; omega⟩

/-- Removing the whole possibly dependent continuous correction gives an
admissible shifted field for Definition 1.1. -/
theorem fine_isLGFPlusCont_of_decomposition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → Distribution d) (hh : IsWholeSpaceLGF h P)
    (F : Scale → Ω → Distribution d) (hFm : ∀ r, Measurable (F r))
    (G : Scale → Ω → C(Space d, ℝ)) (hdec : FineDecompositionInput P h F G) (r : Scale) :
    IsLGFPlusCont (F r) P := by
  let H : Ω → Distribution d := fun ω => F r ω - ofCont (-(G r ω))
  have hHm : Measurable H := (hFm r).sub (Measurable.ofCont (hdec r).1.neg)
  have heq : H =ᵐ[P] h := by
    filter_upwards [(hdec r).2] with ω hω
    simpa only [H, ofCont_neg, sub_neg_eq_add, addFun] using hω.symm
  have hp (φ : TestRd0 d) : (fun ω => H ω φ.1) =ᵐ[P] (fun ω => h ω φ.1) :=
    heq.mono fun ω hω => congrArg (fun f : Distribution d => f φ.1) hω
  refine ⟨hFm r, fun ω => -(G r ω), (hdec r).1.neg, hHm, ?_, ?_, ?_⟩
  · exact hh.gaussian.congr (fun φ => (hp φ).symm)
  · intro φ
    exact (integral_congr_ae (hp φ)).trans (hh.centered φ)
  · intro φ ψ
    exact (HigherDimLFPP.covariance_congr_ae (hp φ) (hp ψ)).trans (hh.covariance_eq φ ψ)

/-- SV-13.12: actual fine-metric crossings, normalized at their own scale,
have one law, with no spherical pinning factor. -/
theorem normalized_fine_cross_identDistrib (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) (Q : ℝ) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d)
    (h : Ω → Distribution p.d) (hh : IsNormalizedLGF h P)
    (F : Scale → Ω → Distribution p.d)
    (hF : ∀ r, IsFineVersion P W K r (F r))
    (G : Scale → Ω → C(Space p.d, ℝ)) (hdec : FineDecompositionInput P h F G)
    (r : Scale) (z : Space p.d) (a b : ℝ) :
    IdentDistrib
      (fun ω => cross (D (F r ω)).toExtMetric z (a * r.1) (b * r.1) /
        ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q)))
      (fun ω => cross (D (F ⟨1, one_pos⟩ ω)).toExtMetric 0 a b) P P := by
  have hplus := fine_isLGFPlusCont_of_decomposition P h hh.1 F (fun r => (hF r).measurable) G hdec
  have haf : IsLGFPlusCont (fun ω => affineComp r.1 z (F r ω)) P :=
    s8c_lgfPlusCont_affine (hplus r) r.2 z
  have hlaw := fine_affine_identDistrib hW hW K r ⟨1, one_pos⟩ z
    (F := F r) (G := F ⟨1, one_pos⟩) (by simpa only [mul_one] using hF r) (hF ⟨1, one_pos⟩)
  have hxlaw := hlaw.comp (measurable_cross_rule p D hD.borel 0 a b)
  have heq : (fun ω => cross (D (affineComp r.1 z (F r ω))).toExtMetric 0 a b) =ᵐ[P]
      (fun ω => cross (D (F r ω)).toExtMetric z (a * r.1) (b * r.1) /
        ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q))) := by
    filter_upwards [hc P (F r) (hplus r) r z,
      ae_constantWeyl p D hD P (fun ω => affineComp r.1 z (F r ω)) haf] with ω hcov hw
    have hfactor : Real.exp (p.ξ.1 * (Q * Real.log r.1)) = r.1 ^ (p.ξ.1 * Q) := by
      rw [Real.rpow_def_of_pos r.2]
      congr 1
      ring
    have hsim : ∀ x y : Space p.d,
        D (F r ω) (z + r.1 • x, z + r.1 • y) = ENNReal.ofReal (r.1 ^ (p.ξ.1 * Q)) *
          D (affineComp r.1 z (F r ω)) (x, y) := by
      intro x y
      rw [add_comm z, add_comm z, hcov, hw, hfactor]
    have hc0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos r.2 (p.ξ.1 * Q))).ne'
    rw [mul_comm a r.1, mul_comm b r.1, cross_smul_add (D (F r ω)).toExtMetric
      (D (affineComp r.1 z (F r ω))).toExtMetric z r.2 a b hc0 ENNReal.ofReal_ne_top hsim]
    rw [mul_comm, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, mul_one]
  exact (IdentDistrib.of_ae_eq hxlaw.aemeasurable_fst heq).symm.trans hxlaw

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.fine_isLGFPlusCont_of_decomposition
#print axioms PositiveQMetric.S13.normalized_fine_cross_identDistrib
