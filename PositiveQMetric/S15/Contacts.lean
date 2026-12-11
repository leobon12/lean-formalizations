import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Metric.Internal
import PositiveQMetric.Appendix.A12Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Compact carriers of bounded incoming arms

SV-15.17, the compact-carrier part of (13.12), paper text lines 3469–3479.
The carrier is the endpoint image of the closure of the original arm codes.
No closedness of the original set of geodesics, no nonsingularity of arbitrary
boundary points, and no full-boundary diameter assertion is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S15

variable {X : Type*} [TopologicalSpace X]

/-- Bounded incoming arms in a fixed compact closed collar: their two ends
belong to specified disjoint closed contact and outer collar sets. The speed
inequality is for the original extended metric, on its genuine carrier. -/
def boundedIncomingArms (D : LSCMetric X) (K A B : Set X) (M : ℝ≥0) :
    Set (unitInterval → K) :=
  {P | (P 0 : X) ∈ A ∧ (P 1 : X) ∈ B ∧
    ∀ s t, D (P s, P t) ≤ (M : ℝ≥0∞) * edist s t}

/-- Product-topology closedness retains the actual metric speed constraints.
This is the compact extraction argument before the later Lemma 13.21. -/
theorem boundedIncomingArms_isClosed (D : LSCMetric X) (K : Set X)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (M : ℝ≥0) :
    IsClosed (boundedIncomingArms D K A B M) := by
  refine (hA.preimage (by fun_prop)).inter
    ((hB.preimage (by fun_prop)).inter ?_)
  change IsClosed {P : unitInterval → K | ∀ s t,
    D (P s, P t) ≤ (M : ℝ≥0∞) * edist s t}
  simp only [ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
  exact (D.lowerSemicontinuous.comp
    (show Continuous (fun P : unitInterval → K => ((P s : X), (P t : X))) by
      fun_prop)).isClosed_preimage _

/-- Every code in this class is an actual finite incoming path. Separated
endpoint constraints ensure that it remains nonconstant under limits. -/
theorem incoming_arm_path (D : LSCMetric X) {K A B : Set X} {M : ℝ≥0}
    (hAB : Disjoint A B) {P : unitInterval → K}
    (hP : P ∈ boundedIncomingArms D K A B M) :
    (P 1 : X) ≠ (P 0 : X) ∧
    ∃ γ : Path (D.toExtMetric.pt (P 0)) (D.toExtMetric.pt (P 1)),
      (∀ t, γ t ∈ D.toExtMetric.pt '' K) ∧ pathLength γ ≤ (M : ℝ≥0∞) := by
  have hlip : LipschitzWith M (fun t => D.toExtMetric.pt (P t)) := hP.2.2
  have hne : (P 1 : X) ≠ (P 0 : X) := by
    intro heq
    exact Set.disjoint_left.mp hAB hP.1 (heq ▸ hP.2.1)
  let γ : Path (D.toExtMetric.pt (P 0)) (D.toExtMetric.pt (P 1)) :=
    ⟨⟨fun t => D.toExtMetric.pt (P t), hlip.continuous⟩, rfl, rfl⟩
  refine ⟨hne, γ, fun t => ⟨P t, (P t).2, rfl⟩, ?_⟩
  have hext : LipschitzOnWith M γ.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht
    rw [γ.extend_apply hs, γ.extend_apply ht]
    exact hlip ⟨s, hs⟩ ⟨t, ht⟩
  have hvar := hext.comp_eVariationOn_le
    (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  simpa only [pathLength, curveLength, Function.comp_id, eVariationOn_id_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hvar

/-- The compact contact carrier is the image of the closure of the original
arm codes. Its newly added contacts still have actual finite exterior arms
and are nonsingular. A local Hölder estimate is a separate quantitative step. -/
theorem compact_contact_carrier (D : LSCMetric X) {K A B : Set X}
    (hK : IsCompact K) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (M : ℝ≥0) (original : Set (unitInterval → K))
    (horiginal : original ⊆ boundedIncomingArms D K A B M) :
    ∃ C : Set X, (fun P : unitInterval → K => (P 0 : X)) '' original ⊆ C ∧
      C ⊆ closure ((fun P : unitInterval → K => (P 0 : X)) '' original) ∧
      IsCompact C ∧ C ⊆ A ∧
      ∀ x ∈ C, D.toExtMetric.Nonsingular x ∧
        ∃ y ∈ B, ∃ γ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y),
          (∀ t, γ t ∈ D.toExtMetric.pt '' K) ∧ pathLength γ ≤ (M : ℝ≥0∞) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let contact : (unitInterval → K) → X := fun P => P 0
  have hcontact : Continuous contact := by fun_prop
  let C : Set X := contact '' closure original
  have hclosure : closure original ⊆ boundedIncomingArms D K A B M :=
    closure_minimal horiginal (boundedIncomingArms_isClosed D K hA hB M)
  refine ⟨C, image_mono subset_closure, image_closure_subset_closure_image hcontact,
    isClosed_closure.isCompact.image hcontact, ?_, ?_⟩
  · rintro x ⟨P, hP, rfl⟩
    exact (hclosure hP).1
  · rintro x ⟨P, hP, rfl⟩
    obtain ⟨hne, γ, hγK, hγlen⟩ := incoming_arm_path D hAB (hclosure hP)
    refine ⟨⟨P 1, hne, ?_⟩, P 1, (hclosure hP).2.1, γ, hγK, hγlen⟩
    exact ((edist_le_pathLength γ).trans hγlen).trans_lt ENNReal.coe_lt_top

/-- The quantitative contact shortcut uses the *actual constrained paths*:
two incoming terminal pieces and their clipped connector. Concatenating them
in the closed exterior collar proves an estimate for its actual internal
metric; an unconstrained endpoint-distance estimate would not suffice. -/
theorem contact_internal_bound_of_terminal_arms (D : ExtMetric X) (W : Set X)
    (x y : W) (a b : X)
    (leftArm : Path (D.pt x) (D.pt a)) (rightArm : Path (D.pt y) (D.pt b))
    (connector : Path (D.pt a) (D.pt b))
    (hleft : ∀ t, leftArm t ∈ D.pt '' W)
    (hright : ∀ t, rightArm t ∈ D.pt '' W)
    (hconnector : ∀ t, connector t ∈ D.pt '' W)
    {A C : ℝ≥0∞} (hleft_len : pathLength leftArm ≤ A)
    (hright_len : pathLength rightArm ≤ A)
    (hconnector_len : pathLength connector ≤ C * (pathLength leftArm + pathLength rightArm)) :
    D.internal W (x, y) ≤ (1 + C) * (2 * A) := by
  let γ := (leftArm.trans connector).trans rightArm.symm
  have hγ : ∀ t, γ t ∈ D.pt '' W := by
    intro t
    dsimp [γ]
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact hleft _
      · exact hconnector _
    · exact hright _
  have hlen : pathLength γ = pathLength leftArm + pathLength connector + pathLength rightArm := by
    simp only [γ, pathLength_trans, pathLength_symm]
  calc
    D.internal W (x, y) ≤ pathLength γ := internalEDist_le_pathLength γ hγ
    _ ≤ (1 + C) * (pathLength leftArm + pathLength rightArm) := by
      rw [hlen]
      calc
        _ ≤ pathLength leftArm + C * (pathLength leftArm + pathLength rightArm) +
            pathLength rightArm := add_le_add (add_le_add le_rfl hconnector_len) le_rfl
        _ = _ := by ring
    _ ≤ (1 + C) * (2 * A) := by
      apply mul_le_mul' le_rfl
      simpa only [two_mul] using add_le_add hleft_len hright_len

/-- SV-15.17's exponent reserve after a common clipped annulus is chosen:
terminal bounds at relative radii `Δ^(1/4)` give exponent `β/4`; the smaller
exponent `β/8` absorbs the prescribed template slack. -/
theorem contact_holder_of_terminal_arms (D : ExtMetric X) (W : Set X)
    (x y : W) (a b : X)
    (leftArm : Path (D.pt x) (D.pt a)) (rightArm : Path (D.pt y) (D.pt b))
    (connector : Path (D.pt a) (D.pt b))
    (hleft : ∀ t, leftArm t ∈ D.pt '' W)
    (hright : ∀ t, rightArm t ∈ D.pt '' W)
    (hconnector : ∀ t, connector t ∈ D.pt '' W)
    {K s Δ β C : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hleft_len : pathLength leftArm ≤ ENNReal.ofReal (K * s * Δ ^ (β / 4)))
    (hright_len : pathLength rightArm ≤ ENNReal.ofReal (K * s * Δ ^ (β / 4)))
    (hconnector_len : pathLength connector ≤ ENNReal.ofReal C *
      (pathLength leftArm + pathLength rightArm)) :
    D.internal W (x, y) ≤ ENNReal.ofReal ((2 * (1 + C) * K) * s * Δ ^ (β / 8)) := by
  apply (contact_internal_bound_of_terminal_arms D W x y a b leftArm rightArm connector
    hleft hright hconnector hleft_len hright_len hconnector_len).trans
  have hpowers : Δ ^ (β / 4) ≤ Δ ^ (β / 8) :=
    Real.rpow_le_rpow_of_exponent_ge' hΔ hΔ1 (by positivity) (by linarith)
  rw [show (1 + ENNReal.ofReal C) = ENNReal.ofReal (1 + C) by
    rw [ENNReal.ofReal_add zero_le_one hC, ENNReal.ofReal_one],
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + C)]
  apply ENNReal.ofReal_le_ofReal
  have hmul := mul_le_mul_of_nonneg_left hpowers (show 0 ≤ 2 * (1 + C) * K * s by positivity)
  nlinarith

#print axioms boundedIncomingArms_isClosed
#print axioms incoming_arm_path
#print axioms compact_contact_carrier
#print axioms contact_holder_of_terminal_arms

end PositiveQMetric.S15
