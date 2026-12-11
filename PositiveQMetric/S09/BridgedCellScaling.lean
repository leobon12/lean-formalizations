import PositiveQMetric.S09.BridgedActive

/-!
# The fine field around a cell, rescaled: a sharp field of a rescaled white noise (bridged)

The adapter needed to apply §5 (Lemma 5.2) and §8 (Proposition 8.2) at the scale of a cell. On the
split coordinates `(stdP ⊗ stdP, splitNoise w)`, the realized fine increment
`H_n − H_K` is a band version on `(2^{-n}, 2^{-K})` (`splitFineField_isBandVersion`, band additivity).
Rescaled around any point `x₀` by `2^{-K}` it is a band version on `(2^{-(n-K)}, 1)`, i.e. a sharp
field at depth `n − K`, of the white noise `splitNoise w ∘ V_{x₀, 2^{-K}}`
(`cellFineField_isSharpVersion`; HigherDimLFPP's `IsBandVersion.comp_sim`). The white noise depends on
the cell, the law of the rescaled field does not: §5's and §8's statements, which hold for every white
noise, apply to each cell.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The fine increment `H_n − H_K` of the realized fields on the split coordinates. -/
def splitFineField (w : ℕ → WhiteNoiseIndex d) (Kn : NoiseKernel d) (n K : ℕ) (z : Space d)
    (p : Coord × Coord) : ℝ :=
  coordField w (sharpKernelMap Kn n) (splitEquiv.symm p) z -
    coordField w (sharpKernelMap Kn K) (splitEquiv.symm p) z

/-- **The fine increment is a band version on `(2^{-n}, 2^{-K})`.** -/
theorem splitFineField_isBandVersion {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) {n K : ℕ} (hKn : K ≤ n) :
    HigherDimLFPP.IsBandVersion (stdP.prod stdP) (splitNoise w) Kn.1 ((2 : ℝ) ^ (-(n : ℝ)))
      ((2 : ℝ) ^ (-(K : ℝ))) (splitFineField w Kn n K) := by
  have hn := splitField_isBandVersion hw hws Kn n
  have hK := splitField_isBandVersion hw hws Kn K
  have hW := isWhiteNoise_splitNoise hw hws
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hle : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hKn))
  have hle1 : (2 : ℝ) ^ (-(K : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg K))
  refine ⟨fun p => ((coordField w (sharpKernelMap Kn n) (splitEquiv.symm p)).continuous.sub
    (coordField w (sharpKernelMap Kn K) (splitEquiv.symm p)).continuous),
    fun z => (hn.measurable z).sub (hK.measurable z), fun z => ?_⟩
  have hadd := HigherDimLFPP.bandVec_add Kn.2 hpos hle hle1 z
  have hsub := hW.sub_ae (HigherDimLFPP.bandVec Kn.1 ((2 : ℝ) ^ (-(n : ℝ))) 1 z)
    (HigherDimLFPP.bandVec Kn.1 ((2 : ℝ) ^ (-(K : ℝ))) 1 z)
  filter_upwards [hn.ae_eq z, hK.ae_eq z, hsub] with p h1 h2 h3
  change coordField w (sharpKernelMap Kn n) (splitEquiv.symm p) z -
    coordField w (sharpKernelMap Kn K) (splitEquiv.symm p) z = _
  rw [show coordField w (sharpKernelMap Kn n) (splitEquiv.symm p) z = _ from h1,
    show coordField w (sharpKernelMap Kn K) (splitEquiv.symm p) z = _ from h2, ← h3, ← hadd,
    add_sub_cancel_right]

theorem two_rpow_div_two_rpow {n K : ℕ} (hKn : K ≤ n) :
    (2 : ℝ) ^ (-(n : ℝ)) / (2 : ℝ) ^ (-(K : ℝ)) = (2 : ℝ) ^ (-((n - K : ℕ) : ℝ)) := by
  rw [← Real.rpow_sub two_pos, Nat.cast_sub hKn]
  ring_nf

/-- **The rescaled fine field around a point is a sharp field at depth `n − K`** of the rescaled
white noise. -/
theorem cellFineField_isSharpVersion {w : ℕ → WhiteNoiseIndex d} (hw : Orthonormal ℝ w)
    (hws : HasCoordExpansion w) (Kn : NoiseKernel d) {n K : ℕ} (hKn : K ≤ n) (x₀ : Space d) :
    IsSharpVersion (stdP.prod stdP)
      (fun f => splitNoise w (HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Space d)) x₀
        (Real.rpow_pos_of_pos two_pos (-(K : ℝ))) f))
      Kn ((n - K : ℕ) : ℝ≥0)
      (fun z => splitFineField w Kn n K (x₀ + (2 : ℝ) ^ (-(K : ℝ)) • z)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h := (splitFineField_isBandVersion hw hws Kn hKn).comp_sim Kn.2
    (LinearIsometryEquiv.refl ℝ (Space d)) x₀ (Real.rpow_pos_of_pos two_pos (-(K : ℝ))) hpos
  have ha : (2 : ℝ) ^ (-(n : ℝ)) / (2 : ℝ) ^ (-(K : ℝ)) =
      ((dyadicScale ((n - K : ℕ) : ℝ≥0)).1 : ℝ) := by
    have hd : ∀ k : ℕ, ((dyadicScale (k : ℝ≥0)).1 : ℝ) = (2 : ℝ) ^ (-(k : ℝ)) := fun k => by
      simp [dyadicScale]
    rw [two_rpow_div_two_rpow hKn, hd]
  have hb : (2 : ℝ) ^ (-(K : ℝ)) / (2 : ℝ) ^ (-(K : ℝ)) = 1 :=
    div_self (Real.rpow_pos_of_pos two_pos _).ne'
  rw [ha, hb] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.splitFineField_isBandVersion
#print axioms PositiveQMetric.cellFineField_isSharpVersion
