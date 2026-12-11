import HigherDimLFPP.Field.LawTransfer
import QuantumZipper.Proofs.LQG.WedgeRestriction

/-!
# Law transfer for Gram-equal white-noise families (packet F2, reading item MA6)

For white noises `W, W'` (on possibly different probability spaces) and families `F, F'` of vectors
in `L²(ℝ × ℝ^d)` with the same Gram matrix, the processes `(W(F t))_t` and `(W'(F' t))_t` have the
same law (on the product σ-algebra). This generalizes HigherDimLFPP's `IsWhiteNoise.map_eq`
(`F = F'`) and is the law-transfer step of MA6's D-KI (`map_eq_of_inner_eq`, proved there in
scratch, `planning/audits/MA6-ref1-section-4-DKI.md` Details (c)); the same proof is recorded here
as library code: finite-dimensional laws are centered Gaussian vectors with equal covariances
(`QuantumZipper.WedgeRes.map_eq_of_gaussian_vec`), and the laws agree by uniqueness of projective
limits (`LQGMetric.WhiteNoise.map_eq_of_forall_finset'`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace HigherDimLQGMetric

open HigherDimLFPP (WN IsWhiteNoise)

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} {W : WN d → Ω → ℝ} {W' : WN d → Ω' → ℝ}

/-- Finite-dimensional marginals of Gram-equal white-noise families agree. -/
theorem wnMap_restrict_eq_of_inner_eq (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W')
    {T : Type*} (F F' : T → WN d) (hF : ∀ s t, ⟪F s, F t⟫ = ⟪F' s, F' t⟫) (I : Finset T) :
    P.map (fun ω => I.restrict fun t => W (F t) ω) =
      P'.map (fun ω => I.restrict fun t => W' (F' t) ω) := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec (ι := I) (U := fun i => W (F i))
    (V := fun i => W' (F' i)) (hW.hasGaussianLaw_fintype fun i : I => F i)
    (hW'.hasGaussianLaw_fintype fun i : I => F' i) (fun i => hW.measurable _)
    (fun i => hW'.measurable _) (fun i => hW.memLp _ 2 ENNReal.ofNat_ne_top)
    (fun i => hW'.memLp _ 2 ENNReal.ofNat_ne_top) (fun i => hW.integral_eq_zero _)
    (fun i => hW'.integral_eq_zero _) fun i j => by rw [hW.cov_eq, hW'.cov_eq, hF]

/-- **Law transfer for Gram-equal families**: `(W(F t))_t` and `(W'(F' t))_t` have the same law. -/
theorem wnMap_eq_of_inner_eq (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') {T : Type*}
    (F F' : T → WN d) (hF : ∀ s t, ⟪F s, F t⟫ = ⟪F' s, F' t⟫) :
    P.map (fun ω t => W (F t) ω) = P'.map (fun ω t => W' (F' t) ω) := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  exact LQGMetric.WhiteNoise.map_eq_of_forall_finset'
    (measurable_pi_iff.2 fun t => hW.measurable (F t)).aemeasurable
    (measurable_pi_iff.2 fun t => hW'.measurable (F' t)).aemeasurable
    (wnMap_restrict_eq_of_inner_eq hW hW' F F' hF)

end HigherDimLQGMetric
