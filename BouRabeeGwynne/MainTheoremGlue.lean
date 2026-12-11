import BouRabeeGwynne.MainProofLimits
import BouRabeeGwynne.HypIICutoff

/-!
# Logical assembly of Theorems A and B

The difficult estimates are proved in Sections 2--4 of the paper.  Once those
are available, the final theorem proofs are short implication/case arguments.
This file records those arguments explicitly, including the localization needed
when applying the black-box invariance principle near the boundary of the
ambient tiling domain.
-/

namespace BouRabeeGwynne

/-- The three alternatives used in Theorems A and B. -/
inductive RegularityCase where
  | planar
  | smallTile
  | dualVolume
  deriving DecidableEq

/--
Formal case split in the proof of Theorem B(a).

The three hypotheses correspond respectively to Theorem 3.3, Theorem 3.6 plus
the corrected logarithmic cutoff in `HypIICutoff.lean`, and Theorem 3.7.
-/
theorem theoremB_part_a_glue
    {DirichletConvergence : Prop}
    (case : RegularityCase)
    (hPlanar : case = .planar → DirichletConvergence)
    (hSmallTile : case = .smallTile → DirichletConvergence)
    (hDualVolume : case = .dualVolume → DirichletConvergence) :
    DirichletConvergence := by
  cases case with
  | planar => exact hPlanar rfl
  | smallTile => exact hSmallTile rfl
  | dualVolume => exact hDualVolume rfl

/--
Correct top-level implication for Theorem A.

`LocalAssumptionD` is Assumption D on an intermediate domain `D₀` satisfying
`closure U ⊂ D₀` and `closure D₀ ⊂ D`.  This localization avoids applying
Theorem B at points whose comparison balls can leave the original tiling domain.
-/
theorem theoremA_glue
    {DirichletConvergenceOnNeighborhood LocalAssumptionD
      RandomWalkConvergence : Prop}
    (hB_to_D : DirichletConvergenceOnNeighborhood → LocalAssumptionD)
    (hBlackBox : LocalAssumptionD → RandomWalkConvergence)
    (hB : DirichletConvergenceOnNeighborhood) :
    RandomWalkConvergence := by
  exact hBlackBox (hB_to_D hB)

/--
Correct top-level implication for Theorem B(b).

The nontrivial content hidden in `hRW_to_Dirichlet` is the endpoint argument:
curve-modulo-time convergence controls the stopped endpoint because every
allowed reparametrization fixes the terminal time; uniform continuity of the
continuum boundary data then converts endpoint closeness to expectation
closeness, and the tile mesh controls the choice of the boundary representative.
-/
theorem theoremB_part_b_glue
    {RandomWalkConvergence DirichletConvergence : Prop}
    (hRW_to_Dirichlet : RandomWalkConvergence → DirichletConvergence)
    (hRW : RandomWalkConvergence) :
    DirichletConvergence := by
  exact hRW_to_Dirichlet hRW

/-- Combined logical dependency used by the two main theorems. -/
theorem main_theorems_glue
    {DirichletA LocalAssumptionD RandomWalk DirichletB : Prop}
    (case : RegularityCase)
    (hI : case = .planar → DirichletA)
    (hII : case = .smallTile → DirichletA)
    (hIII : case = .dualVolume → DirichletA)
    (hLocalize : DirichletA → LocalAssumptionD)
    (h41 : LocalAssumptionD → RandomWalk)
    (hEndpoint : RandomWalk → DirichletB) :
    RandomWalk ∧ DirichletB := by
  have hA : DirichletA := theoremB_part_a_glue case hI hII hIII
  have hRW : RandomWalk := theoremA_glue hLocalize h41 hA
  exact ⟨hRW, theoremB_part_b_glue hEndpoint hRW⟩

end BouRabeeGwynne
