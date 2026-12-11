import BouRabeeGwynne.MainProofLimits
import BouRabeeGwynne.FiniteCoupling
import BouRabeeGwynne.HypIICutoff
import BouRabeeGwynne.MainTheoremGlue
import BouRabeeGwynne.CurveEndpoint

/-!
# Conditional convergence scaffolds

These declarations assume the geometric or probabilistic estimates needed for
convergence. They are reusable implication and limit helpers, not formalizations
of the paper's Theorems A and B. The `Scaffold` namespace keeps their names apart
from the eventual theorems about actual tilings, walks, Brownian laws and
Dirichlet solutions. See `STATEMENT_SPEC.md` and `THEOREM_INVENTORY.md`.
-/

namespace BouRabeeGwynne.Scaffold

/-- Quantitative errors corresponding to the conclusions of Theorems A and B. -/
structure MainConvergenceErrors where
  /-- Uniform error in the Dirichlet approximation for Theorem B(a). -/
  dirichletA : ℕ → ℝ
  /-- Uniform Prokhorov error of the stopped path laws for Theorem A. -/
  randomWalk : ℕ → ℝ
  /-- Uniform Dirichlet error obtained from stopped paths in Theorem B(b). -/
  dirichletB : ℕ → ℝ

/--
All local quantitative inputs needed by the corrected proof of Theorem 4.1.
This packages Proposition 4.2/strong-Markov one-step comparison, the uniform
skeleton-tail estimate, terminal spatial boundary control, and mesh control --
not the conclusion of Theorem 4.1 itself.
-/
structure ChainingData (finalErr : ℕ → ℝ) where
  stepErr : ℝ → ℕ → ℝ
  tailErr : ℝ → ℕ → ℝ
  boundaryErr : ℝ → ℝ
  meshErr : ℕ → ℝ
  final_nonneg : ∀ n, 0 ≤ finalErr n
  step_nonneg : ∀ δ n, 0 ≤ stepErr δ n
  tail_nonneg : ∀ δ K, 0 ≤ tailErr δ K
  boundary_nonneg : ∀ δ, 0 ≤ boundaryErr δ
  mesh_nonneg : ∀ n, 0 ≤ meshErr n
  step_vanishes : ∀ δ : ℝ, 0 < δ → SeqTendsZero (stepErr δ)
  tail_vanishes : ∀ δ : ℝ, 0 < δ → SeqTendsZero (tailErr δ)
  boundary_vanishes : PosTendsZeroAtZero boundaryErr
  mesh_vanishes : SeqTendsZero meshErr
  global_bound : ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      finalErr n ≤ (K : ℝ) * stepErr δ n + tailErr δ K + boundaryErr δ + meshErr n

/-- The corrected Theorem 4.1 epsilon argument applied to bundled local inputs. -/
theorem ChainingData.converges {finalErr : ℕ → ℝ} (D : ChainingData finalErr) :
    SeqTendsZero finalErr := by
  exact corrected_chaining_limit finalErr D.stepErr D.tailErr D.boundaryErr D.meshErr
    D.final_nonneg D.step_nonneg D.tail_nonneg D.boundary_nonneg D.mesh_nonneg
    D.step_vanishes D.tail_vanishes D.boundary_vanishes D.mesh_vanishes D.global_bound

/-- Error data needed for the final expectation argument in Theorem B(b). -/
structure EndpointErrorData (dirichletErr : ℕ → ℝ) where
  modulusErr : ℕ → ℝ
  failureErr : ℕ → ℝ
  meshErr : ℕ → ℝ
  boundM : ℝ
  error_nonneg : ∀ n, 0 ≤ dirichletErr n
  error_bound : ∀ n, dirichletErr n ≤
    modulusErr n + (2 * boundM) * failureErr n + meshErr n
  modulus_vanishes : SeqTendsZero modulusErr
  failure_vanishes : SeqTendsZero failureErr
  mesh_vanishes : SeqTendsZero meshErr

/-- The final Theorem B(b) expectation squeeze for bundled endpoint data. -/
theorem EndpointErrorData.converges {dirichletErr : ℕ → ℝ}
    (D : EndpointErrorData dirichletErr) : SeqTendsZero dirichletErr := by
  exact endpoint_expectation_endgame dirichletErr D.modulusErr D.failureErr D.meshErr D.boundM
    D.error_nonneg D.error_bound D.modulus_vanishes D.failure_vanishes D.mesh_vanishes

/-- Theorem B(a), after the Section 3 estimates have been established. -/
theorem theoremB_part_a
    (E : MainConvergenceErrors)
    (case : RegularityCase)
    (hI : case = .planar → SeqTendsZero E.dirichletA)
    (hII : case = .smallTile → SeqTendsZero E.dirichletA)
    (hIII : case = .dualVolume → SeqTendsZero E.dirichletA) :
    SeqTendsZero E.dirichletA := by
  exact theoremB_part_a_glue case hI hII hIII

/--
Conditional assembly for Theorem A: Theorem B(a) supplies local Dirichlet
convergence; Proposition 4.2 plus the Markov/boundary estimates turn this into
`ChainingData`; the corrected chaining theorem then gives path convergence.
-/
theorem theoremA_via_B_and_local_estimates
    (E : MainConvergenceErrors)
    (hB : SeqTendsZero E.dirichletA)
    (hLocalEstimates : SeqTendsZero E.dirichletA → ChainingData E.randomWalk) :
    SeqTendsZero E.randomWalk := by
  exact (hLocalEstimates hB).converges

/--
Conditional assembly for Theorem B(b): Theorem A supplies stopped-path
convergence; endpoint preservation plus the random-walk representation and
uniform continuity supply `EndpointErrorData`; the expectation squeeze closes
the proof.
-/
theorem theoremB_part_b_via_A_and_endpoints
    (E : MainConvergenceErrors)
    (hA : SeqTendsZero E.randomWalk)
    (hEndpointData : SeqTendsZero E.randomWalk → EndpointErrorData E.dirichletB) :
    SeqTendsZero E.dirichletB := by
  exact (hEndpointData hA).converges

/--
Theorem A from Theorem B(a) and the corrected black-box invariance principle.

`LocalAssumptionD` is the localized Assumption D on an intermediate domain
compactly contained in the ambient tiling domain.
-/
theorem theoremA
    (E : MainConvergenceErrors)
    (LocalAssumptionD : Prop)
    (hB : SeqTendsZero E.dirichletA)
    (hLocalize : SeqTendsZero E.dirichletA → LocalAssumptionD)
    (h41 : LocalAssumptionD → SeqTendsZero E.randomWalk) :
    SeqTendsZero E.randomWalk := by
  exact h41 (hLocalize hB)

/--
Theorem A with the corrected Theorem 4.1 chaining estimate exposed directly.
This avoids treating the black-box invariance principle as an opaque implication:
once the local one-step, skeleton-tail, boundary-oscillation, and mesh estimates
are supplied, `corrected_chaining_limit` proves the required uniform convergence.
-/
theorem theoremA_from_corrected_chaining
    (E : MainConvergenceErrors)
    (stepErr : ℝ → ℕ → ℝ)
    (tailErr : ℝ → ℕ → ℝ)
    (boundaryErr : ℝ → ℝ)
    (meshErr : ℕ → ℝ)
    (hfinal0 : ∀ n, 0 ≤ E.randomWalk n)
    (hstep0 : ∀ δ n, 0 ≤ stepErr δ n)
    (htail0 : ∀ δ K, 0 ≤ tailErr δ K)
    (hboundary0 : ∀ δ, 0 ≤ boundaryErr δ)
    (hmesh0 : ∀ n, 0 ≤ meshErr n)
    (hstep : ∀ δ : ℝ, 0 < δ → SeqTendsZero (stepErr δ))
    (htail : ∀ δ : ℝ, 0 < δ → SeqTendsZero (tailErr δ))
    (hboundary : PosTendsZeroAtZero boundaryErr)
    (hmesh : SeqTendsZero meshErr)
    (hglobal : ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        E.randomWalk n ≤
          (K : ℝ) * stepErr δ n + tailErr δ K + boundaryErr δ + meshErr n) :
    SeqTendsZero E.randomWalk := by
  exact corrected_chaining_limit E.randomWalk stepErr tailErr boundaryErr meshErr
    hfinal0 hstep0 htail0 hboundary0 hmesh0 hstep htail hboundary hmesh hglobal

/-- Theorem B(b) from Theorem A plus the endpoint/random-walk representation argument. -/
theorem theoremB_part_b
    (E : MainConvergenceErrors)
    (hA : SeqTendsZero E.randomWalk)
    (hEndpointRepresentation :
      SeqTendsZero E.randomWalk → SeqTendsZero E.dirichletB) :
    SeqTendsZero E.dirichletB := by
  exact hEndpointRepresentation hA

/--
Quantitative endgame for Theorem B(b).  The endpoint domination lemma in
`CurveEndpoint.lean` supplies the deterministic endpoint control; the random
walk representation/coupling produces `hbound`.
-/
theorem theoremB_part_b_from_error_bound
    (E : MainConvergenceErrors)
    (modulusErr failureErr meshErr : ℕ → ℝ)
    (M : ℝ)
    (herr0 : ∀ n, 0 ≤ E.dirichletB n)
    (hbound : ∀ n, E.dirichletB n ≤
      modulusErr n + (2 * M) * failureErr n + meshErr n)
    (hmodulus : SeqTendsZero modulusErr)
    (hfailure : SeqTendsZero failureErr)
    (hmesh : SeqTendsZero meshErr) :
    SeqTendsZero E.dirichletB := by
  exact endpoint_expectation_endgame E.dirichletB modulusErr failureErr meshErr M
    herr0 hbound hmodulus hfailure hmesh

/--
Conditional assembly from the specified local-estimate assumptions.  Theorem
B(a) is obtained from the appropriate Section 3 case; its local consequences
are converted to `ChainingData`, which proves Theorem A; Theorem A is then
converted to `EndpointErrorData`, which proves Theorem B(b).
-/
theorem theoremA_and_B_from_local_estimates
    (E : MainConvergenceErrors)
    (case : RegularityCase)
    (hI : case = .planar → SeqTendsZero E.dirichletA)
    (hII : case = .smallTile → SeqTendsZero E.dirichletA)
    (hIII : case = .dualVolume → SeqTendsZero E.dirichletA)
    (hLocalEstimates : SeqTendsZero E.dirichletA → ChainingData E.randomWalk)
    (hEndpointData : SeqTendsZero E.randomWalk → EndpointErrorData E.dirichletB) :
    SeqTendsZero E.randomWalk ∧ SeqTendsZero E.dirichletB := by
  have hB_a : SeqTendsZero E.dirichletA := theoremB_part_a E case hI hII hIII
  have hA : SeqTendsZero E.randomWalk :=
    theoremA_via_B_and_local_estimates E hB_a hLocalEstimates
  have hB_b : SeqTendsZero E.dirichletB :=
    theoremB_part_b_via_A_and_endpoints E hA hEndpointData
  exact ⟨hA, hB_b⟩

/-- Conditional final assembly of the three error-sequence conclusions. -/
theorem theoremA_and_B
    (E : MainConvergenceErrors)
    (case : RegularityCase)
    (LocalAssumptionD : Prop)
    (hI : case = .planar → SeqTendsZero E.dirichletA)
    (hII : case = .smallTile → SeqTendsZero E.dirichletA)
    (hIII : case = .dualVolume → SeqTendsZero E.dirichletA)
    (hLocalize : SeqTendsZero E.dirichletA → LocalAssumptionD)
    (h41 : LocalAssumptionD → SeqTendsZero E.randomWalk)
    (hEndpointRepresentation :
      SeqTendsZero E.randomWalk → SeqTendsZero E.dirichletB) :
    SeqTendsZero E.randomWalk ∧ SeqTendsZero E.dirichletB := by
  have hB_a : SeqTendsZero E.dirichletA := theoremB_part_a E case hI hII hIII
  have hA : SeqTendsZero E.randomWalk := theoremA E LocalAssumptionD hB_a hLocalize h41
  exact ⟨hA, theoremB_part_b E hA hEndpointRepresentation⟩

end BouRabeeGwynne.Scaffold
