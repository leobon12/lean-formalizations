import PositiveQMetric.S17.Comparison
import PositiveQMetric.S15.GeometryInputs
import Mathlib.Topology.Instances.Discrete
import Mathlib.Order.LiminfLimsup

/-!
# SV-17.9: retained binary successes, units, and finite upper budgets

Lemma 13.22(3), paper p. 71, text lines 3778–3809. Successes are retained
discrete coordinates. No universal connector is inferred by recovery of a
selected limiting arm. The conclusions below retain the actual core path
lengths; upper recovery is supplied by SV-17.8.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Every retained success in a finite menu is eventually literally true. -/
theorem eventually_all_retained_bits {ι : Type*} [Finite ι]
    {σ : ℕ → ι → Bool} (hσ : ∀ i, Tendsto (fun n => σ n i) atTop (𝓝 true)) :
    ∀ᶠ n in atTop, ∀ i, σ n i = true := by
  exact Filter.eventually_all.mpr (fun i =>
    (hσ i).eventually ((isOpen_discrete ({true} : Set Bool)).mem_nhds
      (Set.mem_singleton true)))

/-- Strict lower and upper bounds on finitely many positive local units
persist on one common tail. -/
theorem eventually_all_unit_bounds {ι : Type*} [Finite ι]
    {unitn : ℕ → ι → ℝ} {unit lower upper : ι → ℝ}
    (hunit : ∀ i, Tendsto (fun n => unitn n i) atTop (𝓝 (unit i)))
    (hlower : ∀ i, lower i < unit i) (hupper : ∀ i, unit i < upper i) :
    ∀ᶠ n in atTop, ∀ i, lower i < unitn n i ∧ unitn n i < upper i := by
  exact Filter.eventually_all.mpr (fun i =>
    (hunit i).eventually (Ioo_mem_nhds (hlower i) (hupper i)))

/-- Finitely many recovered unweighted core paths obey every fixed strict
upper budget. The actual paths are used in the length tests. -/
theorem eventually_all_core_budgets {X ι : Type*} [Finite ι]
    {En : ℕ → ExtMetric X} {E : ExtMetric X}
    {Pn : ℕ → ι → ℝ → X} {P : ι → ℝ → X} {budget : ι → ℝ≥0∞}
    (hrecovery : ∀ i, limsup (fun n => (En n).len (Pn n i) 0 1) atTop ≤ E.len (P i) 0 1)
    (hbudget : ∀ i, E.len (P i) 0 1 < budget i) :
    ∀ᶠ n in atTop, ∀ i, (En n).len (Pn n i) 0 1 < budget i := by
  exact Filter.eventually_all.mpr (fun i =>
    eventually_lt_of_limsup_lt ((hrecovery i).trans_lt (hbudget i)))

/-- The same assertion simultaneously for any finite list of weights on
each recovered core. The weight sign and source metric are unchanged. -/
theorem eventually_all_weighted_core_budgets {X ι κ : Type*} [Finite ι] [Finite κ]
    {En : ℕ → ExtMetric X} {E : ExtMetric X} {w : κ → X → ℝ}
    {Pn : ℕ → ι → ℝ → X} {P : ι → ℝ → X} {budget : ι → κ → ℝ≥0∞}
    (hrecovery : ∀ i k, limsup (fun n => (En n).weightedLen (w k) (Pn n i) 0 1) atTop ≤
      E.weightedLen (w k) (P i) 0 1)
    (hbudget : ∀ i k, E.weightedLen (w k) (P i) 0 1 < budget i k) :
    ∀ᶠ n in atTop, ∀ i k, (En n).weightedLen (w k) (Pn n i) 0 1 < budget i k := by
  exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun k =>
    eventually_lt_of_limsup_lt ((hrecovery i k).trans_lt (hbudget i k))))

/-- The conjunction in Lemma 13.22(3): every success bit, every strict unit
bound, and every finite relaxed core budget holds on a single tail. -/
theorem eventually_retained_finite_data {X ι κ : Type*} [Finite ι] [Finite κ]
    {σ : ℕ → ι → Bool} {unitn : ℕ → ι → ℝ} {unit lower upper : ι → ℝ}
    {En : ℕ → ExtMetric X} {E : ExtMetric X}
    {Pn : ℕ → κ → ℝ → X} {P : κ → ℝ → X} {budget : κ → ℝ≥0∞}
    (hσ : ∀ i, Tendsto (fun n => σ n i) atTop (𝓝 true))
    (hunit : ∀ i, Tendsto (fun n => unitn n i) atTop (𝓝 (unit i)))
    (hlower : ∀ i, lower i < unit i) (hupper : ∀ i, unit i < upper i)
    (hrecovery : ∀ i, limsup (fun n => (En n).len (Pn n i) 0 1) atTop ≤ E.len (P i) 0 1)
    (hbudget : ∀ i, E.len (P i) 0 1 < budget i) :
    ∀ᶠ n in atTop,
      (∀ i, σ n i = true ∧ lower i < unitn n i ∧ unitn n i < upper i) ∧
      (∀ i, (En n).len (Pn n i) 0 1 < budget i) := by
  filter_upwards [eventually_all_retained_bits hσ,
    eventually_all_unit_bounds hunit hlower hupper,
    eventually_all_core_budgets hrecovery hbudget] with n hbits hunits hcores
  exact ⟨fun i => ⟨hbits i, hunits i⟩, hcores⟩

/-- Literal retained clipped-annulus coordinates. The meaning of a true bit
is the universal crossing-arm connector statement itself, for the closed
exterior `constraint`; it is never inferred from a recovered selected arm. -/
structure RetainedAnnularCoordinates {X ι : Type*} [TopologicalSpace X]
    (En : ℕ → ExtMetric X) where
  hole : ι → Set X
  outer : ι → Set X
  buffer : ι → Set X
  constraint : Set X
  connectorConstant : ℝ
  connectorConstant_nonneg : 0 ≤ connectorConstant
  bit : ℕ → ι → Bool
  true_iff_allArms : ∀ n i, bit n i = true ↔
    S15.AllArmAnnulus (En n) (hole i) (outer i) (buffer i) constraint connectorConstant

/-- SV-17.9 in its actual universal form: all retained successes on a finite
menu apply simultaneously to every admissible approximating crossing arm.
This theorem retains the source event, including its connector constant and
closed exterior, rather than an unspecified proposition called success. -/
theorem eventually_retained_allArm_successes {X ι : Type*} [TopologicalSpace X]
    [Finite ι] {En : ℕ → ExtMetric X} (data : RetainedAnnularCoordinates (ι := ι) En)
    (hbit : ∀ i, Tendsto (fun n => data.bit n i) atTop (𝓝 true)) :
    ∀ᶠ n in atTop, ∀ i,
      S15.AllArmAnnulus (En n) (data.hole i) (data.outer i) (data.buffer i)
        data.constraint data.connectorConstant := by
  filter_upwards [eventually_all_retained_bits hbit] with n hn
  exact fun i => (data.true_iff_allArms n i).mp (hn i)

/-- The literal all-arm successes, local scalar bounds and recovered finite
core costs hold on one common tail; fixed anchors are supplied by the
incidence-preserving recovery theorem SV-17.8. -/
theorem eventually_retained_annular_data {X ι κ : Type*} [TopologicalSpace X]
    [Finite ι] [Finite κ] {En : ℕ → ExtMetric X} {E : ExtMetric X}
    (data : RetainedAnnularCoordinates (ι := ι) En)
    {unitn : ℕ → ι → ℝ} {unit lower upper : ι → ℝ}
    {Pn : ℕ → κ → ℝ → X} {P : κ → ℝ → X} {budget : κ → ℝ≥0∞}
    (hbit : ∀ i, Tendsto (fun n => data.bit n i) atTop (𝓝 true))
    (hunit : ∀ i, Tendsto (fun n => unitn n i) atTop (𝓝 (unit i)))
    (hlower : ∀ i, lower i < unit i) (hupper : ∀ i, unit i < upper i)
    (hrecovery : ∀ i, limsup (fun n => (En n).len (Pn n i) 0 1) atTop ≤ E.len (P i) 0 1)
    (hbudget : ∀ i, E.len (P i) 0 1 < budget i) :
    ∀ᶠ n in atTop,
      (∀ i, S15.AllArmAnnulus (En n) (data.hole i) (data.outer i) (data.buffer i)
        data.constraint data.connectorConstant ∧ lower i < unitn n i ∧ unitn n i < upper i) ∧
      (∀ i, (En n).len (Pn n i) 0 1 < budget i) := by
  filter_upwards [eventually_retained_allArm_successes data hbit,
    eventually_all_unit_bounds hunit hlower hupper,
    eventually_all_core_budgets hrecovery hbudget] with n hs hu hc
  exact ⟨fun i => ⟨hs i, hu i⟩, hc⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.eventually_all_retained_bits
#print axioms PositiveQMetric.S17.eventually_all_unit_bounds
#print axioms PositiveQMetric.S17.eventually_all_core_budgets
#print axioms PositiveQMetric.S17.eventually_all_weighted_core_budgets
#print axioms PositiveQMetric.S17.eventually_retained_finite_data

#print axioms PositiveQMetric.S17.eventually_retained_allArm_successes
#print axioms PositiveQMetric.S17.eventually_retained_annular_data
