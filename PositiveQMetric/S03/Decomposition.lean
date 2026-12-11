import PositiveQMetric.S03.Inputs

/-!
# Integer-cutoff decomposition and one common regular event

SV-03.1, paper (3.1), text lines 662–669, specializing §2 (2.10).
The fine process is a parameter on its exact source domain. The named input is
the full real-cutoff §2 result; no white noise or new field is introduced here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {ρ : Mollifier d} {H X : ℝ≥0 → Ω → C(Space d, ℝ)}
variable {F : CutoffPair → Ω → C(Space d, ℝ)}

/-- The exact independent split, at integer cutoffs, simultaneously at all spatial points. -/
theorem fine_convolution_split (h210 : ConvolutionDecompositionInput P ρ H X F)
    {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂P, ∀ x, X n ω x =
      coarseConvolution ρ (fun t => H t ω) m n x + F (natCutoffs m n hmn) ω x := by
  filter_upwards [(h210 (natCutoffs m n hmn)).1] with ω hω
  intro x
  exact congrArg (fun f : C(Space d, ℝ) => f x) hω

/-- Entire process laws, rather than just one-point marginals, obey fine scaling. -/
theorem fine_convolution_scaling (h210 : ConvolutionDecompositionInput P ρ H X F)
    {m n : ℕ} (hmn : m ≤ n) (z : Space d) :
    IdentDistrib (fun ω => fieldPullback (rscale m) z (F (natCutoffs m n hmn) ω))
      (X ((n - m : ℕ) : ℝ≥0)) P P := by
  have h := (h210 (natCutoffs m n hmn)).2.2 z
  have hsub : (n : ℝ≥0) - (m : ℝ≥0) = ((n - m : ℕ) : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by exact_mod_cast hmn), NNReal.coe_natCast,
      NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hmn]
  simpa only [natCutoffs, dyadicScale_nat, hsub] using h

/-- Coarse and fine processes are independent; terminal fine fields are retained. -/
theorem fine_convolution_independent (h210 : ConvolutionDecompositionInput P ρ H X F)
    {m n : ℕ} (hmn : m ≤ n) :
    IndepFun (fun ω => coarseConvolution ρ (fun t => H t ω) m n)
      (F (natCutoffs m n hmn)) P :=
  (h210 (natCutoffs m n hmn)).2.1

/-- A single probability-one event supports every integer split and every spatial point. -/
theorem fine_convolution_regular (h210 : ConvolutionDecompositionInput P ρ H X F) :
    ∀ᵐ ω ∂P, ∀ (m n : ℕ) (hmn : m ≤ n), ∀ x,
      X n ω x = coarseConvolution ρ (fun t => H t ω) m n x +
        F (natCutoffs m n hmn) ω x := by
  simp only [ae_all_iff]
  intro m n hmn
  exact fine_convolution_split h210 hmn

/-- Stationarity and orthogonal symmetry of the stationary convolution process.
Signed coordinate permutations are particular orthogonal maps. -/
theorem convolution_stationary_isometry (hsym : ConvolutionSymmetryInput P X)
    (n : ℕ) (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IdentDistrib (fun ω => (X n ω).comp
      ⟨fun x => z + O x, continuous_const.add O.continuous⟩) (X n) P P := hsym n z O

end PositiveQMetric

#print axioms PositiveQMetric.fine_convolution_split
#print axioms PositiveQMetric.fine_convolution_scaling
#print axioms PositiveQMetric.fine_convolution_independent
#print axioms PositiveQMetric.fine_convolution_regular
#print axioms PositiveQMetric.convolution_stationary_isometry
