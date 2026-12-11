import PositiveQMetric.S17.Comparison
import PositiveQMetric.S16.WallCrossing

/-!
# SV-17.13: compact wall tests and the local original-arm bound

Lemma 13.25, paper p. 74, text lines 3931–3952, with the reserve (13.18).
The lower test explicitly retains its compact constraint. This file proves the
wall argument from the literal coordinate and metric tests, without assuming
that a certificate already satisfies a universal signed contract.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The last lower-level hit preceding a first upper-level hit confines the
entire intervening interval to the closed slab. The scalar last/first-hit theorem is
reused from SV-16.12.1; it has no planar hypotheses. -/
theorem exists_slab_subinterval {g : ℝ → ℝ} {s t low high : ℝ}
    (hst : s ≤ t) (hg : ContinuousOn g (Icc s t))
    (hlh : low < high) (hs : g s ≤ low) (ht : high ≤ g t) :
    ∃ a b, s ≤ a ∧ a ≤ b ∧ b ≤ t ∧ g a = low ∧ g b = high ∧
      MapsTo g (Icc a b) (Icc low high) := by
  obtain ⟨a, b, ha, hb, hab, hga, hgb, hslab, _, _⟩ :=
    s16_exists_last_lower_first_upper hst hg hlh hs ht
  exact ⟨a, b, ha.1, hab.le, hb.2, hga, hgb, hslab⟩

/-- A literal compact lower test for one wall. The confinement field concerns
only points in the recorded traversal region and coordinate slab. It says
nothing about paths allowed to leave that region. -/
structure CompactWallTest {X : Type*} [TopologicalSpace X] (D : ExtMetric X) where
  coordinate : C(X, ℝ)
  low : ℝ
  high : ℝ
  low_lt_high : low < high
  region : Set X
  constraint : Set X
  holes : Set X
  compact_constraint : IsCompact constraint
  slab_confinement : region ∩ coordinate ⁻¹' Icc low high ⊆ constraint
  lowerCost : ℝ
  lowerCost_pos : 0 < lowerCost
  lower_test : ∀ x y : constraint,
    coordinate x = low → coordinate y = high →
      ENNReal.ofReal lowerCost ≤ D.internal constraint (x, y)

/-- SV-17.13: a wall traversal with weighted span at most `A` must meet a
hole, by its compact constrained lower test and (13.18). This conclusion is
about actual original path points. No exit from the constraint is ignored. -/
theorem wall_traversal_hits_hole {X : Type*} [TopologicalSpace X]
    {D : ExtMetric X} (wall : CompactWallTest D) {w : X → ℝ} {P : ℝ → X}
    {s t A B : ℝ} (hst : s ≤ t)
    (hP : ContinuousOn P (Icc s t)) (hcurve : D.IsCurve P s t)
    (hregion : MapsTo P (Icc s t) wall.region)
    (hs : wall.coordinate (P s) ≤ wall.low)
    (ht : wall.high ≤ wall.coordinate (P t))
    (hA : 0 ≤ A) (hB : 0 < B) (hreserve : 2 * A < B * wall.lowerCost)
    (hweight : ∀ x ∈ wall.constraint, x ∉ wall.holes →
      wall.low ≤ wall.coordinate x → wall.coordinate x ≤ wall.high → B ≤ w x)
    (hspan : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b →
      D.weightedLen w P a b ≤ ENNReal.ofReal A) :
    ∃ u ∈ Icc s t, P u ∈ wall.holes := by
  by_contra hn
  have hno : ∀ u ∈ Icc s t, P u ∉ wall.holes := by simpa only [not_exists, not_and] using hn
  obtain ⟨a, b, hsa, hab, hbt, hga, hgb, hslab⟩ := exists_slab_subinterval hst
    (wall.coordinate.continuous.comp_continuousOn hP) wall.low_lt_high hs ht
  have hsub : Icc a b ⊆ Icc s t := Icc_subset_Icc hsa hbt
  have hK : MapsTo P (Icc a b) wall.constraint := fun u hu =>
    wall.slab_confinement ⟨hregion (hsub hu), hslab hu⟩
  have hcurve' : D.IsCurve P a b := ⟨hab, hcurve.2.mono hsub⟩
  have hlen : ENNReal.ofReal wall.lowerCost ≤ D.len P a b :=
    (wall.lower_test ⟨P a, hK (left_mem_Icc.mpr hab)⟩
      ⟨P b, hK (right_mem_Icc.mpr hab)⟩ hga hgb).trans
      (D.internal_le_len wall.constraint hcurve' hK)
  have hw : ENNReal.ofReal B * D.len P a b ≤ D.weightedLen w P a b :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hab
      (fun u hu => hweight (P u) (hK hu) (hno u (hsub hu)) (hslab hu).1 (hslab hu).2)
  have hupper : ENNReal.ofReal (B * wall.lowerCost) ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul hB.le]
    exact ((mul_le_mul' le_rfl hlen).trans hw).trans
      (hspan a ⟨hsa, hab.trans hbt⟩ b ⟨hsa.trans hab, hbt⟩ hab)
  have hcontra : A < B * wall.lowerCost := (by linarith : A ≤ 2 * A).trans_lt hreserve
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff
    (mul_pos hB wall.lowerCost_pos)).mpr hcontra)) hupper

/-- SV-17.13: the cutoff is imposed on the original E-arm. The weighted
span and a positive lower weight bound give precisely `C A / λ`, including
zero-length arms. This theorem never applies a bound to an inserted route. -/
theorem original_arm_length_le {X : Type*} {D E : ExtMetric X} {c C : ℝ}
    (hcomp : MetricComparable D E c C) {w : X → ℝ} {P : ℝ → X}
    {s t A lam : ℝ} (hst : s ≤ t) (hA : 0 ≤ A) (hlam : 0 < lam)
    (hweight : ∀ u ∈ Icc s t, lam ≤ w (P u))
    (hspan : D.weightedLen w P s t ≤ ENNReal.ofReal A) :
    E.len P s t ≤ ENNReal.ofReal (C * A / lam) := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlow : ENNReal.ofReal lam * D.len P s t ≤ D.weightedLen w P s t :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hst hweight
  have hd : D.len P s t ≤ ENNReal.ofReal (A / lam) := by
    calc
      D.len P s t = (ENNReal.ofReal lam)⁻¹ *
          (ENNReal.ofReal lam * D.len P s t) :=
        (ENNReal.inv_mul_cancel_left hlam0 ENNReal.ofReal_ne_top).symm
      _ ≤ (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal A :=
        mul_le_mul' le_rfl (hlow.trans hspan)
      _ = ENNReal.ofReal (A / lam) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hA, ENNReal.ofReal_inv_of_pos hlam, mul_comm]
  calc
    E.len P s t ≤ ENNReal.ofReal C * D.len P s t := (hcomp.length_compare P s t).2
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (A / lam) := mul_le_mul' le_rfl hd
    _ = ENNReal.ofReal (C * A / lam) := by
      rw [← ENNReal.ofReal_mul (hcomp.lower_pos.le.trans hcomp.constants_le)]
      congr 1
      ring

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_slab_subinterval
#print axioms PositiveQMetric.S17.wall_traversal_hits_hole
#print axioms PositiveQMetric.S17.original_arm_length_le
