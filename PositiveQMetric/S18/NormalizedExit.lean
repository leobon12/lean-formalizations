import PositiveQMetric.S18.Constrained
import PositiveQMetric.S18.FirstExit

/-!
# SV-18.7: the literal normalized exit geometry

Lemma 13.30, display (13.23), paper text lines 4275–4302. The closed
constraint is `{1/4 ≤ ρ ≤ 4}`, the middle shell is `{3/4 ≤ ρ ≤ 9/4}`,
and the open exit target is `{1/3 < ρ < 1/2} ∪ {3 < ρ < 7/2}`.
An auxiliary buffer has its frontier strictly inside that target. The norm
of `Space d` stays Euclidean; `cubicalRadius` is the distinct cubical radius.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
namespace PositiveQMetric

/-- The middle shell M in the proof of Lemma 13.30. -/
def reverseMiddleShell (d : ℕ) : Set (Space d) :=
  {x | (3 : ℝ) / 4 ≤ cubicalRadius x ∧ cubicalRadius x ≤ 9 / 4}

/-- The source's exit target S, called T in the corrected blueprint. -/
def reverseExitSet (d : ℕ) : Set (Space d) :=
  {x | (1 : ℝ) / 3 < cubicalRadius x ∧ cubicalRadius x < 1 / 2} ∪
    {x | (3 : ℝ) < cubicalRadius x ∧ cubicalRadius x < 7 / 2}

/-- An open intermediate buffer whose frontier lies inside the open exit set. -/
def reverseExitBuffer (d : ℕ) : Set (Space d) :=
  {x | (5 : ℝ) / 12 < cubicalRadius x ∧ cubicalRadius x < 13 / 4}

theorem continuous_cubicalRadius {d : ℕ} : Continuous (@cubicalRadius d) :=
  continuous_norm.comp (PiLp.continuous_ofLp 2 _)

theorem isOpen_reverseExitBuffer (d : ℕ) : IsOpen (reverseExitBuffer d) :=
  (isOpen_lt continuous_const continuous_cubicalRadius).inter
    (isOpen_lt continuous_cubicalRadius continuous_const)

private theorem closure_reverseExitBuffer_bounds {d : ℕ} {x : Space d}
    (hx : x ∈ closure (reverseExitBuffer d)) :
    (5 : ℝ) / 12 ≤ cubicalRadius x ∧ cubicalRadius x ≤ 13 / 4 := by
  have hsub : closure (reverseExitBuffer d) ⊆
      {y : Space d | (5 : ℝ) / 12 ≤ cubicalRadius y ∧ cubicalRadius y ≤ 13 / 4} :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_cubicalRadius).inter
        (isClosed_le continuous_cubicalRadius continuous_const))
  exact hsub hx

theorem reverseMiddleShell_subset_buffer (d : ℕ) :
    reverseMiddleShell d ⊆ reverseExitBuffer d := by
  intro x hx
  change (5 : ℝ) / 12 < cubicalRadius x ∧ cubicalRadius x < 13 / 4
  constructor <;> linarith [hx.1, hx.2]

theorem closure_reverseExitBuffer_subset_constraint (d : ℕ) :
    closure (reverseExitBuffer d) ⊆ cappedConstraint 0 1 := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := closure_reverseExitBuffer_bounds hx
  simp only [cappedConstraint, mem_ofPred_eq, sub_zero, one_div, mul_one]
  constructor <;> linarith

theorem frontier_reverseExitBuffer_subset_exit (d : ℕ) :
    frontier (reverseExitBuffer d) ⊆ reverseExitSet d := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := closure_reverseExitBuffer_bounds hx.1
  have hnot : x ∉ reverseExitBuffer d := by
    simpa only [(isOpen_reverseExitBuffer d).interior_eq] using hx.2
  change ¬ ((5 : ℝ) / 12 < cubicalRadius x ∧ cubicalRadius x < 13 / 4) at hnot
  rcases le_or_gt (cubicalRadius x) ((5 : ℝ) / 12) with hleft | hright
  · left
    constructor <;> linarith
  · right
    have hout : (13 : ℝ) / 4 ≤ cubicalRadius x :=
      le_of_not_gt fun h => hnot ⟨hright, h⟩
    constructor <;> linarith

theorem reverseExitSet_subset_constraint (d : ℕ) :
    reverseExitSet d ⊆ cappedConstraint 0 1 := by
  intro x hx
  simp only [cappedConstraint, mem_ofPred_eq, sub_zero, one_div, mul_one]
  rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]

/-- The source's exact open-exit-infimum identity, in the normalized chart.
Only the predecessor length identity and the metric-to-ambient continuity
bridge are needed; no fixed-target constrained/global equality is asserted. -/
theorem normalized_exit_inf_eq {d : ℕ} (D : ExtMetric (Space d))
    (hlength : S18LengthMetricInput D) (hambient : Continuous D.val)
    (x : cappedConstraint (0 : Space d) 1) (hx : (x : Space d) ∈ reverseMiddleShell d) :
    (⨅ y ∈ reverseExitSet d, D (x, y)) =
      ⨅ (y : cappedConstraint (0 : Space d) 1) (_ : (y : Space d) ∈ reverseExitSet d),
        D.internal (cappedConstraint (0 : Space d) 1) (x, y) :=
  exit_inf_eq_constrained_exit_inf D hlength hambient _ _ _
    (isOpen_reverseExitBuffer d) (closure_reverseExitBuffer_subset_constraint d)
    (frontier_reverseExitBuffer_subset_exit d) (reverseExitSet_subset_constraint d)
    x (reverseMiddleShell_subset_buffer d hx)

/-- Short endpoint problems in the source's middle shell are exactly local to
K, once the displayed lower exit barrier (13.23) is known. -/
theorem normalized_constrained_eq_global_below_barrier {d : ℕ}
    (D : ExtMetric (Space d)) (hlength : S18LengthMetricInput D)
    (hambient : Continuous D.val) (x y : cappedConstraint (0 : Space d) 1)
    (hx : (x : Space d) ∈ reverseMiddleShell d) {B : ℝ≥0∞}
    (hbar : ∀ z ∈ reverseExitSet d, B ≤ D (x, z)) (hshort : D (x, y) < B) :
    D.internal (cappedConstraint (0 : Space d) 1) (x, y) = D (x, y) :=
  constrained_eq_global_of_below_exit_barrier D hlength hambient _ _ _
    (isOpen_reverseExitBuffer d) (closure_reverseExitBuffer_subset_constraint d)
    (frontier_reverseExitBuffer_subset_exit d) x y
    (reverseMiddleShell_subset_buffer d hx) hbar hshort

end PositiveQMetric

#print axioms PositiveQMetric.normalized_exit_inf_eq
#print axioms PositiveQMetric.normalized_constrained_eq_global_below_barrier
