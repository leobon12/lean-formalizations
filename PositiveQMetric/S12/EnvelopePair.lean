import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Paths.Measurable
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The rational pair array and its symmetric, diagonal-zero envelope

SV-12.19, Proposition 12.18, paper text lines 2696–2708. The ambient product
uses `WithLp 2`, so the cone norm is the Euclidean norm on R^(2d). The point
space and the rational embedding are exactly F-0's existing vocabulary.
-/

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric
namespace S12

abbrev RationalPairArray (d : ℕ) := ((Fin d → ℚ) × (Fin d → ℚ)) → ℝ≥0∞
abbrev EuclideanPair (d : ℕ) := WithLp 2 (Space d × Space d)

/-- Coordinatewise rational embedding in the ambient Euclidean pair space. -/
def rationalPairPoint {d : ℕ} (p : (Fin d → ℚ) × (Fin d → ℚ)) : EuclideanPair d :=
  WithLp.toLp 2 (HigherDimLFPP.ratPt p.1, HigherDimLFPP.ratPt p.2)

/-- The paper's symmetrization and diagonal-zero convention, before enveloping. -/
def symmetrizePairArray {d : ℕ} (a : RationalPairArray d) : RationalPairArray d :=
  fun p => if p.1 = p.2 then 0 else min (a p) (a p.swap)

@[simp] theorem symmetrizePairArray_self {d : ℕ} (a : RationalPairArray d)
    (p : Fin d → ℚ) : symmetrizePairArray a (p, p) = 0 := by
  simp [symmetrizePairArray]

@[simp] theorem symmetrizePairArray_swap {d : ℕ} (a : RationalPairArray d)
    (p : (Fin d → ℚ) × (Fin d → ℚ)) :
    symmetrizePairArray a p.swap = symmetrizePairArray a p := by
  rcases p with ⟨p, q⟩
  by_cases h : p = q
  · subst q; simp
  · simp [symmetrizePairArray, h, Ne.symm h, min_comm]

/-- Already symmetric diagonal-zero arrays are preserved exactly. -/
theorem symmetrizePairArray_eq {d : ℕ} (a : RationalPairArray d)
    (hsym : ∀ p, a p.swap = a p) (hdiag : ∀ p, a (p, p) = 0) :
    symmetrizePairArray a = a := by
  funext p
  rcases p with ⟨p, q⟩
  by_cases h : p = q
  · subst q; simp [hdiag]
  · have hs := hsym (p, q)
    simp only [Prod.swap_prod_mk] at hs
    simp [symmetrizePairArray, h, hs]

theorem measurable_symmetrizePairArray {d : ℕ} :
    Measurable (symmetrizePairArray (d := d)) := by
  apply Measurable.of_eval
  intro p
  by_cases h : p.1 = p.2
  · simp only [symmetrizePairArray, ite_eq_left h]
    exact measurable_const
  · simp only [symmetrizePairArray, ite_eq_right h]
    exact (measurable_pi_apply p).min (measurable_pi_apply p.swap)

/-- Swapping pair coordinates preserves the Euclidean pair norm. -/
def euclideanPairSwap (d : ℕ) : EuclideanPair d ≃ᵢ EuclideanPair d where
  toEquiv := (WithLp.equiv 2 (Space d × Space d)).trans
    ((Equiv.prodComm (Space d) (Space d)).trans (WithLp.equiv 2 (Space d × Space d)).symm)
  isometry_toFun := by
    intro x y
    simp only [WithLp.prod_edist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change (edist x.snd y.snd ^ (2 : ℝ≥0∞).toReal +
      edist x.fst y.fst ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) = _
    rw [add_comm]

/-- The literal finite continuous regularizers on endpoint pairs. -/
def pairLipschitzEnvelope {d : ℕ} (a : RationalPairArray d) (k : ℕ)
    (p : Space d × Space d) : ℝ≥0∞ :=
  lipschitzEnvelope rationalPairPoint (symmetrizePairArray a) k (WithLp.toLp 2 p)

/-- The symmetrized, diagonal-zero rational lower envelope used in 12.18. -/
def rationalEnvelope {d : ℕ} (a : RationalPairArray d) (p : Space d × Space d) : ℝ≥0∞ :=
  arrayLowerEnvelope rationalPairPoint (symmetrizePairArray a) (WithLp.toLp 2 p)

theorem rationalEnvelope_eq_iSup {d : ℕ} (a : RationalPairArray d) (p : Space d × Space d) :
    rationalEnvelope a p = ⨆ k, pairLipschitzEnvelope a k p :=
  arrayLowerEnvelope_eq_iSup_lipschitzEnvelope _ _ _

theorem continuous_pairLipschitzEnvelope {d : ℕ} (a : RationalPairArray d) (k : ℕ) :
    Continuous (pairLipschitzEnvelope a k) :=
  (continuous_lipschitzEnvelope _ _ k).comp (WithLp.prod_continuous_toLp 2 _ _)

theorem monotone_pairLipschitzEnvelope {d : ℕ} (a : RationalPairArray d)
    (p : Space d × Space d) : Monotone (fun k => pairLipschitzEnvelope a k p) :=
  monotone_lipschitzEnvelope _ _ _

theorem measurable_pairLipschitzEnvelope {d : ℕ} (k : ℕ) (p : Space d × Space d) :
    Measurable (fun a : RationalPairArray d => pairLipschitzEnvelope a k p) :=
  (measurable_lipschitzEnvelope rationalPairPoint k (WithLp.toLp 2 p)).comp measurable_symmetrizePairArray

theorem lowerSemicontinuous_rationalEnvelope {d : ℕ} (a : RationalPairArray d) :
    LowerSemicontinuous (rationalEnvelope a) :=
  (lowerSemicontinuous_arrayLowerEnvelope _ _).comp (WithLp.prod_continuous_toLp 2 _ _)

@[simp] theorem rationalEnvelope_swap {d : ℕ} (a : RationalPairArray d)
    (p : Space d × Space d) : rationalEnvelope a p.swap = rationalEnvelope a p := by
  exact arrayLowerEnvelope_isometry rationalPairPoint (symmetrizePairArray a)
    (euclideanPairSwap d) (Equiv.prodComm _ _) (fun _ => rfl)
    (symmetrizePairArray_swap a) (WithLp.toLp 2 p)

@[simp] theorem rationalEnvelope_self {d : ℕ} (a : RationalPairArray d) (x : Space d) :
    rationalEnvelope a (x, x) = 0 := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (HigherDimLFPP.denseRange_ratPt x)
  choose q hq using hu
  apply arrayLowerEnvelope_eq_zero_of_tendsto_zero_indices rationalPairPoint
    (symmetrizePairArray a) (fun n => (q n, q n))
  · have hq' : Tendsto (fun n => HigherDimLFPP.ratPt (q n)) atTop (𝓝 x) := by
      simpa only [hq] using hlim
    exact (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp
      (hq'.prodMk_nhds hq')
  · intro n; simp

/-- Compact minima are Borel functions of the original, unnormalized array. -/
theorem measurable_rationalEnvelope_compactMinimum {d : ℕ}
    {K : Set (Space d × Space d)} (hK : IsCompact K) :
    Measurable (fun a : RationalPairArray d => ⨅ p ∈ K, rationalEnvelope a p) := by
  simp_rw [rationalEnvelope_eq_iSup]
  exact measurable_compact_iInf_iSup hK pairLipschitzEnvelope
    continuous_pairLipschitzEnvelope measurable_pairLipschitzEnvelope
    monotone_pairLipschitzEnvelope

/-- The source rational envelope, in the actual epigraph carrier. -/
def rationalEnvelopeAsEpigraph {d : ℕ} (a : RationalPairArray d) :
    Appendix.EpigraphFun (Space d × Space d) :=
  ⟨rationalEnvelope a, lowerSemicontinuous_rationalEnvelope a⟩

theorem measurable_rationalEnvelope {d : ℕ} :
    @Measurable (RationalPairArray d) (Appendix.EpigraphFun (Space d × Space d))
      _ (borel _) rationalEnvelopeAsEpigraph := by
  apply measurable_epigraphFun_of_compactMinima
  intro K hK
  exact measurable_rationalEnvelope_compactMinimum hK

end S12
end PositiveQMetric

#print axioms PositiveQMetric.S12.rationalEnvelope_self
#print axioms PositiveQMetric.S12.measurable_rationalEnvelope
