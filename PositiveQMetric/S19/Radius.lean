import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.Metric.Internal
import PositiveQMetric.Appendix.A12Distance
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

/-!
# SV-19.1: actual radius-dependent internal distances

Lemma 13.32, paper p. 85, text lines 4514–4530. The radius function below
is a continuous proper gauge; the application is the coordinate maximum norm,
so its strict sublevels are the paper's open cubes, not Euclidean balls.
Every distance in this file is the existing actual internal length distance.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- The source function `F(R)`, evaluated using the actual internal metric.
The definition includes the empty-path value at inadmissible radii. -/
def s19_openRadiusDistance {X : Type*} (E : ExtMetric X) (ρ : X → ℝ)
    (p q : X) (R : ℝ) : ℝ≥0∞ :=
  internalEDist (E.pt '' {x | ρ x < R}) (E.pt p) (E.pt q)

/-- The actual closed-constraint counterpart of `F(R)`, using the same path
length and metric topology, with no rational-array surrogate. -/
def s19_closedRadiusDistance {X : Type*} (E : ExtMetric X) (ρ : X → ℝ)
    (p q : X) (R : ℝ) : ℝ≥0∞ :=
  internalEDist (E.pt '' {x | ρ x ≤ R}) (E.pt p) (E.pt q)

/-- Adapter from A.2's compact-product formula to V-0's metric topology. -/
theorem s19_internal_eq_speed {X : Type*} (E : ExtMetric X) (U : Set X) (p q : X) :
    internalEDist (E.pt '' U) (E.pt p) (E.pt q) =
      Appendix.constrainedSpeedInf (fun x y => E (x, y)) U p q := by
  have hset : E.pt '' U = (U : Set E.Space) := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rw [hset]
  exact (Appendix.constrainedSpeedInf_eq_internalEDist (X := E.Space)
    U (E.pt p) (E.pt q)).symm

/-- SV-19.1: domain inclusion gives antitonicity, including infinite values. -/
theorem s19_openRadiusDistance_antitone {X : Type*} (E : ExtMetric X)
    (ρ : X → ℝ) (p q : X) : Antitone (s19_openRadiusDistance E ρ p q) := by
  intro R S hRS
  exact internalEDist_anti (image_mono (fun _ hx => lt_of_lt_of_le hx hRS)) _ _

/-- Closed constraints are contained in every strictly larger open cube. -/
theorem s19_open_le_closed_of_lt {X : Type*} (E : ExtMetric X)
    (ρ : X → ℝ) (p q : X) {R S : ℝ} (hRS : R < S) :
    s19_openRadiusDistance E ρ p q S ≤ s19_closedRadiusDistance E ρ p q R :=
  internalEDist_anti (image_mono (fun _ hx => lt_of_le_of_lt hx hRS)) _ _

/-- The closed constraint always allows at least the paths of the open cube. -/
theorem s19_closed_le_open {X : Type*} (E : ExtMetric X)
    (ρ : X → ℝ) (p q : X) (R : ℝ) :
    s19_closedRadiusDistance E ρ p q R ≤ s19_openRadiusDistance E ρ p q R := by
  have hsub : {x | ρ x < R} ⊆ {x | ρ x ≤ R} := by
    intro x hx
    exact (show ρ x < R from hx).le
  exact internalEDist_anti (image_mono hsub) _ _

/-- SV-19.1: countably many rational-radius finiteness statements suffice
for finiteness at every admissible radius on one realization. -/
theorem s19_radius_finite_of_rational {X : Type*} (E : ExtMetric X)
    (ρ : X → ℝ) (p q : X)
    (hfinite : ∀ t : ℚ, max (ρ p) (ρ q) < (t : ℝ) →
      s19_openRadiusDistance E ρ p q t < ∞)
    {R : ℝ} (hR : max (ρ p) (ρ q) < R) :
    s19_openRadiusDistance E ρ p q R < ∞ := by
  obtain ⟨t, hlt, htR⟩ := exists_rat_btwn hR
  exact ((s19_openRadiusDistance_antitone E ρ p q) htR.le).trans_lt (hfinite t hlt)

/-- SV-19.1: the compact image of a metric-continuous path in a bounded
open cube is contained in a strictly smaller cube. This proves the exact
left-exhaustion identity, before any probabilistic quantifier interchange. -/
theorem s19_openRadiusDistance_eq_iInf_left {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) (R : ℝ) :
    s19_openRadiusDistance E.toExtMetric ρ p q R =
      ⨅ t : Iio R, s19_openRadiusDistance E.toExtMetric ρ p q t := by
  apply le_antisymm
  · exact le_iInf fun t => (s19_openRadiusDistance_antitone _ ρ p q) t.2.le
  · unfold s19_openRadiusDistance internalEDist
    refine le_iInf fun γ => ?_
    let m : EMetricSpace X := inferInstanceAs (EMetricSpace E.toExtMetric.Space)
    have htrace : ∀ t, Appendix.ambientPoint (m := m) (γ.1 t) ∈ {x | ρ x ≤ R} := by
      intro t
      obtain ⟨x, hx, heq⟩ := γ.2 t
      change ρ (E.toExtMetric.val (γ.1 t)) ≤ R
      rw [← heq]
      exact hx.le
    have hc : Continuous (fun t => E.toExtMetric.val (γ.1 t)) :=
      Appendix.continuous_ambient_of_compact_range m E.lowerSemicontinuous
        (hcompact R) htrace γ.1.continuous
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set unitInterval).Nonempty)
      (hρ.comp hc).continuousOn
    have hlt : ρ (E.toExtMetric.val (γ.1 t₀)) < R := by
      obtain ⟨x, hx, heq⟩ := γ.2 t₀
      exact (congrArg E.toExtMetric.val heq) ▸ hx
    obtain ⟨t, ht₀t, htR⟩ := exists_between hlt
    refine (iInf_le _ (⟨t, htR⟩ : Iio R)).trans ?_
    apply internalEDist_le_pathLength γ.1
    intro u
    refine ⟨E.toExtMetric.val (γ.1 u), ?_, rfl⟩
    exact lt_of_le_of_lt (ht₀ (mem_univ u)) ht₀t

/-- SV-19.1: left continuity, in the order topology of extended distances. -/
theorem s19_openRadiusDistance_tendsto_left {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) (R : ℝ) :
    Tendsto (s19_openRadiusDistance E.toExtMetric ρ p q) (𝓝[<] R)
      (𝓝 (s19_openRadiusDistance E.toExtMetric ρ p q R)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le ((s19_openRadiusDistance_antitone _ ρ p q) ht.le)
  · intro b hb
    rw [s19_openRadiusDistance_eq_iInf_left E ρ hρ hcompact p q R] at hb
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp hb
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds t.2)] with u hu
    exact ((s19_openRadiusDistance_antitone _ ρ p q) hu.le).trans_lt ht

/-- Actual open distances are the countable compact exhaustion by rational
closed cubes. This is used for joint measurability in SV-19.2. -/
theorem s19_openRadiusDistance_eq_iInf_rational_closed {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) (R : ℝ) :
    s19_openRadiusDistance E.toExtMetric ρ p q R =
      ⨅ t : ℚ, ⨅ (_ : (t : ℝ) < R), s19_closedRadiusDistance E.toExtMetric ρ p q t := by
  apply le_antisymm
  · exact le_iInf fun t => le_iInf fun ht => s19_open_le_closed_of_lt _ ρ p q ht
  · rw [s19_openRadiusDistance_eq_iInf_left E ρ hρ hcompact p q R]
    refine le_iInf fun u => ?_
    obtain ⟨t, hut, htR⟩ := exists_rat_btwn (show (u : ℝ) < R from u.2)
    exact iInf_le_of_le t <| iInf_le_of_le htR <|
      (s19_closed_le_open _ ρ p q t).trans
        ((s19_openRadiusDistance_antitone _ ρ p q) hut.le)

private def radiusRestrictedDistance {X : Type*} (E : ExtMetric X) (ρ : X → ℝ)
    (R : ℝ) (x y : X) : ℝ≥0∞ :=
  if ρ x ≤ R ∧ ρ y ≤ R then E (x, y) else ∞

private theorem radiusRestrictedDistance_lsc {X : Type*} [TopologicalSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ) :
    LowerSemicontinuous (fun p : ℝ × (X × X) =>
      radiusRestrictedDistance E.toExtMetric ρ p.1 p.2.1 p.2.2) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  by_cases ha : a = ∞
  · subst a
    simp
  · have heq : (fun p : ℝ × (X × X) =>
          radiusRestrictedDistance E.toExtMetric ρ p.1 p.2.1 p.2.2) ⁻¹' Iic a =
        {p | ρ p.2.1 ≤ p.1} ∩ {p | ρ p.2.2 ≤ p.1} ∩
          (fun p : ℝ × (X × X) => E p.2) ⁻¹' Iic a := by
      ext p
      simp only [mem_preimage, mem_Iic, radiusRestrictedDistance,
        LSCMetric.toExtMetric, mem_inter_iff, mem_ofPred_eq]
      split_ifs with h
      · tauto
      · simp only [top_le_iff, ha, false_iff]
        tauto
    rw [heq]
    exact ((isClosed_le (hρ.comp (continuous_fst.comp continuous_snd)) continuous_fst).inter
      (isClosed_le (hρ.comp (continuous_snd.comp continuous_snd)) continuous_fst)).inter
        ((E.lowerSemicontinuous.comp continuous_snd).isClosed_preimage a)

private theorem capped_radius_speed_eq {X : Type*} (E : ExtMetric X)
    (ρ : X → ℝ) (p q : X) {R B : ℝ} (hRB : R ≤ B) :
    Appendix.constrainedSpeedInf (radiusRestrictedDistance E ρ R) {x | ρ x ≤ B} p q =
      Appendix.constrainedSpeedInf (fun x y => E (x, y)) {x | ρ x ≤ R} p q := by
  unfold Appendix.constrainedSpeedInf
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun hP => ?_
    let Q : unitInterval → {x | ρ x ≤ B} := fun t => ⟨P t, (P t).2.trans hRB⟩
    refine iInf_le_of_le c <| iInf_le_of_le Q <| iInf_le_of_le h0 <|
      iInf_le_of_le h1 <| iInf_le_of_le ?_ le_rfl
    intro s t
    change radiusRestrictedDistance E ρ R (P s) (P t) ≤ (c : ℝ≥0∞) * edist s t
    rw [radiusRestrictedDistance, ite_eq_left (show ρ (P s) ≤ R ∧ ρ (P t) ≤ R from
      ⟨(P s).2, (P t).2⟩)]
    exact hP s t
  · refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 =>
      le_iInf fun hP => ?_
    have hρP (t : unitInterval) : ρ (P t) ≤ R := by
      have hh := hP t t
      by_contra hn
      simp [radiusRestrictedDistance, hn] at hh
    let Q : unitInterval → {x | ρ x ≤ R} := fun t => ⟨P t, hρP t⟩
    refine iInf_le_of_le c <| iInf_le_of_le Q <| iInf_le_of_le h0 <|
      iInf_le_of_le h1 <| iInf_le_of_le ?_ le_rfl
    intro s t
    have hh := hP s t
    rw [radiusRestrictedDistance, ite_eq_left (show ρ (P s) ≤ R ∧ ρ (P t) ≤ R from
      ⟨hρP s, hρP t⟩)] at hh
    exact hh

/-- Compact-product feasibility from A.2 proves lower semicontinuity with
a moving radius as well as fixed endpoints. This supplies the compactness
argument in SV-19.1 without repeating Arzelà–Ascoli. -/
theorem s19_closedRadiusDistance_lowerSemicontinuous {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) :
    LowerSemicontinuous (s19_closedRadiusDistance E.toExtMetric ρ p q) := by
  intro R a ha
  let B := R + 1
  have hc := (Appendix.lowerSemicontinuous_constrainedSpeedInf
    (radiusRestrictedDistance E.toExtMetric ρ) (radiusRestrictedDistance_lsc E ρ hρ)
    (hcompact B)).comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => (p, q))))
  have heq (t : ℝ) (ht : t ≤ B) :
      Appendix.constrainedSpeedInf (radiusRestrictedDistance E.toExtMetric ρ t)
          {x | ρ x ≤ B} p q = s19_closedRadiusDistance E.toExtMetric ρ p q t := by
    rw [capped_radius_speed_eq _ _ _ _ ht]
    exact (s19_internal_eq_speed _ _ _ _).symm
  have hl : a < Appendix.constrainedSpeedInf (radiusRestrictedDistance E.toExtMetric ρ R)
      {x | ρ x ≤ B} p q := by rw [heq R (by dsimp [B]; linarith)]; exact ha
  filter_upwards [hc R a hl, ge_mem_nhds (show R < B by dsimp [B]; linarith)] with t ht htB
  change a < Appendix.constrainedSpeedInf (radiusRestrictedDistance E.toExtMetric ρ t)
    {x | ρ x ≤ B} p q at ht
  rwa [heq t htB] at ht

/-- SV-19.1: the right limit is the actual closed-constrained distance. -/
theorem s19_openRadiusDistance_tendsto_right {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) (R : ℝ) :
    Tendsto (s19_openRadiusDistance E.toExtMetric ρ p q) (𝓝[>] R)
      (𝓝 (s19_closedRadiusDistance E.toExtMetric ρ p q R)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hevent := s19_closedRadiusDistance_lowerSemicontinuous E ρ hρ hcompact p q R a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds hevent] with t ht
    exact ht.trans_le (s19_closed_le_open _ ρ p q t)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (s19_open_le_closed_of_lt _ ρ p q ht).trans_lt hb

/-- The blueprint's `rightLim` formulation of SV-19.1. -/
theorem s19_radius_right_limit {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) (R : ℝ) :
    Function.rightLim (s19_openRadiusDistance E.toExtMetric ρ p q) R =
      s19_closedRadiusDistance E.toExtMetric ρ p q R :=
  rightLim_eq_of_tendsto
    (s19_openRadiusDistance_tendsto_right E ρ hρ hcompact p q R)

/-- SV-19.2: the exceptional radii for each realization and endpoint pair
are countable. No finiteness assumption or change of measure is needed. -/
theorem s19_countable_open_ne_closed {X : Type*} [MetricSpace X]
    (E : LSCMetric X) (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) :
    {R | s19_openRadiusDistance E.toExtMetric ρ p q R ≠
      s19_closedRadiusDistance E.toExtMetric ρ p q R}.Countable := by
  refine ((s19_openRadiusDistance_antitone E.toExtMetric ρ p q).countable_not_continuousAt).mono ?_
  intro R hR hc
  apply hR
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (s19_openRadiusDistance_tendsto_right E ρ hρ hcompact p q R)

private theorem radiusRestrictedDistance_joint_lsc {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] (E : S → LSCMetric X)
    (hE : LowerSemicontinuous (fun p : S × (X × X) => E p.1 p.2))
    (ρ : X → ℝ) (hρ : Continuous ρ) :
    LowerSemicontinuous (fun p : (S × ℝ) × (X × X) =>
      radiusRestrictedDistance (E p.1.1).toExtMetric ρ p.1.2 p.2.1 p.2.2) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  by_cases ha : a = ∞
  · subst a
    simp
  · have heq : (fun p : (S × ℝ) × (X × X) =>
          radiusRestrictedDistance (E p.1.1).toExtMetric ρ p.1.2 p.2.1 p.2.2) ⁻¹' Iic a =
        {p | ρ p.2.1 ≤ p.1.2} ∩ {p | ρ p.2.2 ≤ p.1.2} ∩
          (fun p : (S × ℝ) × (X × X) => E p.1.1 p.2) ⁻¹' Iic a := by
      ext p
      simp only [mem_preimage, mem_Iic, radiusRestrictedDistance,
        LSCMetric.toExtMetric, mem_inter_iff, mem_ofPred_eq]
      split_ifs with h
      · tauto
      · simp only [top_le_iff, ha, false_iff]
        tauto
    rw [heq]
    exact ((isClosed_le (hρ.comp (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_fst)).inter
      (isClosed_le (hρ.comp (continuous_snd.comp continuous_snd))
        (continuous_snd.comp continuous_fst))).inter
      ((hE.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).isClosed_preimage a)

/-- A.2 adapted in SV-19.2: closed distances are jointly lower
semicontinuous in the metric parameter and the moving radius. -/
theorem s19_closedRadiusDistance_joint_lsc {S X : Type*}
    [TopologicalSpace S] [MetricSpace X] (E : S → LSCMetric X)
    (hE : LowerSemicontinuous (fun p : S × (X × X) => E p.1 p.2))
    (ρ : X → ℝ) (hρ : Continuous ρ)
    (hcompact : ∀ R : ℝ, IsCompact {x | ρ x ≤ R}) (p q : X) :
    LowerSemicontinuous (fun sr : S × ℝ =>
      s19_closedRadiusDistance (E sr.1).toExtMetric ρ p q sr.2) := by
  intro sr a ha
  let B := sr.2 + 1
  have hc := (Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun sr : S × ℝ => radiusRestrictedDistance (E sr.1).toExtMetric ρ sr.2)
    (radiusRestrictedDistance_joint_lsc E hE ρ hρ) (hcompact B)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : S × ℝ => (p, q))))
  have heq (t : S × ℝ) (ht : t.2 ≤ B) :
      Appendix.constrainedSpeedInf (radiusRestrictedDistance (E t.1).toExtMetric ρ t.2)
          {x | ρ x ≤ B} p q = s19_closedRadiusDistance (E t.1).toExtMetric ρ p q t.2 := by
    rw [capped_radius_speed_eq _ _ _ _ ht]
    exact (s19_internal_eq_speed _ _ _ _).symm
  have hl : a < Appendix.constrainedSpeedInf
      (radiusRestrictedDistance (E sr.1).toExtMetric ρ sr.2) {x | ρ x ≤ B} p q := by
    rw [heq sr (by dsimp [B]; linarith)]
    exact ha
  have hev : ∀ᶠ t : S × ℝ in 𝓝 sr, t.2 ≤ B :=
    continuous_snd.continuousAt (ge_mem_nhds (show sr.2 < B by dsimp [B]; linarith))
  filter_upwards [hc sr a hl, hev] with t ht htB
  change a < Appendix.constrainedSpeedInf
    (radiusRestrictedDistance (E t.1).toExtMetric ρ t.2) {x | ρ x ≤ B} p q at ht
  rwa [heq t htB] at ht

#print axioms s19_internal_eq_speed
#print axioms s19_openRadiusDistance_antitone
#print axioms s19_open_le_closed_of_lt
#print axioms s19_closed_le_open
#print axioms s19_radius_finite_of_rational
#print axioms s19_openRadiusDistance_eq_iInf_left
#print axioms s19_openRadiusDistance_tendsto_left
#print axioms s19_openRadiusDistance_eq_iInf_rational_closed
#print axioms s19_closedRadiusDistance_lowerSemicontinuous
#print axioms s19_openRadiusDistance_tendsto_right
#print axioms s19_radius_right_limit
#print axioms s19_countable_open_ne_closed
#print axioms s19_closedRadiusDistance_joint_lsc

end PositiveQMetric
