import PositiveQMetric.Metric.LowerSemicontinuous
import Mathlib.Topology.Order.Real

/-!
# Compact separation for the limiting metric

SV-11.11, deterministic part of Lemma 12.4, paper p. 43, text lines
2288–2299. All compactness and lower semicontinuity refer to the ambient
topology. The metric topology remains on `D.toExtMetric.Space`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric
namespace LSCMetric

section General
variable {X : Type*} [TopologicalSpace X]

/-- The infimum between disjoint ambient compact sets is positive, including
empty endpoint sets. This is the first assertion of SV-11.11. -/
theorem compact_set_distance_pos (D : LSCMetric X) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    0 < ⨅ (x ∈ K₁) (y ∈ K₂), D (x, y) := by
  classical
  by_cases hne : (K₁ ×ˢ K₂).Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      LowerSemicontinuousOn.exists_isMinOn hne (hK₁.prod hK₂)
        (D.lowerSemicontinuous.lowerSemicontinuousOn _)
    have hpne : p.1 ≠ p.2 := by
      intro heq
      exact Set.disjoint_left.mp hdisj hp.1 (heq ▸ hp.2)
    have hpos : 0 < D p := by
      exact bot_lt_iff_ne_bot.mpr (fun h => hpne ((D.toExtMetric.eq_zero_iff _ _).mp h))
    exact hpos.trans_le (le_iInf fun x => le_iInf fun hx => le_iInf fun y =>
      le_iInf fun hy => hmin ⟨hx, hy⟩)
  · have hempty : K₁ = ∅ ∨ K₂ = ∅ := by
      by_cases h₁ : K₁.Nonempty
      · right
        exact Set.not_nonempty_iff_eq_empty.mp fun h₂ => hne (h₁.prod h₂)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h₁)
    rcases hempty with rfl | rfl <;> simp

/-- Any positive lower-semicontinuous function on a compact set admits a finite
positive real lower bound. Empty sets are allowed. -/
theorem compact_positive_lower_bound {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ≥0∞} {K : Set Z} (hK : IsCompact K)
    (hf : LowerSemicontinuous f) (hpos : ∀ z ∈ K, 0 < f z) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, ENNReal.ofReal b ≤ f z := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK (hf.lowerSemicontinuousOn _)
    obtain ⟨b, hb, hbz⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hpos z hz)
    refine ⟨b, by exact_mod_cast hb, fun w hw => ?_⟩
    simpa only [ENNReal.ofReal_coe_nnreal] using (le_of_lt hbz).trans (hmin hw)
  · exact ⟨1, zero_lt_one, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

end General

section AmbientMetric
variable {X : Type*} [MetricSpace X]

/-- Compact pairs separated by a positive ambient distance have a common finite
positive metric barrier (SV-11.11, Lemma 12.4's separated-pair display). -/
theorem compact_pair_separation (D : LSCMetric X) {K : Set X}
    (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, ∀ y ∈ K, a ≤ dist x y →
      ENNReal.ofReal b ≤ D (x, y) := by
  let S : Set (X × X) := (K ×ˢ K) ∩ {p | a ≤ dist p.1 p.2}
  have hS : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  obtain ⟨b, hb, hbound⟩ := compact_positive_lower_bound hS D.lowerSemicontinuous
    (fun p hp => bot_lt_iff_ne_bot.mpr fun h => by
      have heq := (D.toExtMetric.eq_zero_iff _ _).mp h
      have hpa : a ≤ dist p.1 p.2 := hp.2
      have : a ≤ 0 := by simpa only [heq, dist_self] using hpa
      exact (not_le_of_gt ha) this)
  exact ⟨b, hb, fun x hx y hy hxy => hbound (x, y) ⟨⟨hx, hy⟩, hxy⟩⟩

/-- On a fixed ambient compact set, small metric distance forces small ambient
 distance. This supplies the deterministic topology control in SV-11.11–13. -/
theorem compact_metric_controls_ambient (D : LSCMetric X) {K : Set X}
    (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, ∀ y ∈ K,
      D (x, y) < ENNReal.ofReal b → dist x y < a := by
  obtain ⟨b, hb, hbar⟩ := D.compact_pair_separation hK ha
  refine ⟨b, hb, fun x hx y hy hxy => ?_⟩
  exact lt_of_not_ge fun hay => (not_lt_of_ge (hbar x hx y hy hay)) hxy

/-- The identity from the metric carrier to the ambient carrier is uniformly
continuous when restricted to an ambient compact set. -/
theorem uniformContinuousOn_val_compact (D : LSCMetric X) {K : Set X}
    (hK : IsCompact K) :
    UniformContinuousOn D.toExtMetric.val (D.toExtMetric.pt '' K) := by
  rw [EMetric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨b, hb, hcontrol⟩ := D.compact_metric_controls_ambient hK hepos
  refine ⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr hb, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  change edist x y < ε
  rw [edist_dist]
  have hdist := hcontrol x hx y hy hxy
  exact (show ENNReal.ofReal (dist x y) < (e : ℝ≥0∞) by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_lt_ofReal_iff hepos).mpr hdist).trans heε

/-- A metric-continuous curve with image in an ambient compact set is ambient
continuous (the fixed-compact topology argument used in SV-11.13). -/
theorem continuousOn_curve_of_compact_range (D : LSCMetric X) {K : Set X}
    (hK : IsCompact K) {P : ℝ → X} {a b : ℝ}
    (hP : D.toExtMetric.IsCurve P a b) (hPK : MapsTo P (Icc a b) K) :
    ContinuousOn P (Icc a b) := by
  have hc := (D.uniformContinuousOn_val_compact hK).continuousOn.comp hP.2
    (fun t ht => ⟨P t, hPK ht, rfl⟩)
  exact hc

end AmbientMetric
end LSCMetric
end PositiveQMetric
