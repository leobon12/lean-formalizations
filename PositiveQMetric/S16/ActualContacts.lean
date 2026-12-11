import PositiveQMetric.Metric.Internal
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Closed access reserves and actual contact paths

SV-16.10, Proposition 13.19, paper pp. 68–69, text lines 3645–3651 and
3672–3681. Closed access constraints with a strict reserve give compact
contact-time sets and actual paths with the larger open budget. No
attainment of an open-buffer path infimum is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set
open scoped ENNReal

/-- Compact-parameter form of the closed access projection argument. -/
theorem s16_compact_access_times_on_compact_parameter
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] [CompactSpace T]
    (P : C(T, X)) {K : Set X} (hK : IsCompact K)
    (F : X × X → ℝ≥0∞) (hF : LowerSemicontinuous F) (r : ℝ≥0∞) :
    IsCompact {t : T | ∃ x ∈ K, F (P t, x) ≤ r} := by
  let Q : T × X → X × X := fun p => (P p.1, p.2)
  have hQ : Continuous Q := (P.continuous.comp continuous_fst).prodMk continuous_snd
  have hclosed : IsClosed {p : T × X | F (Q p) ≤ r} :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp (hF.comp hQ)) r
  have hcompact : IsCompact ((univ ×ˢ K) ∩ {p : T × X | F (Q p) ≤ r}) :=
    (isCompact_univ.prod hK).inter_right hclosed
  have himage : Prod.fst '' ((univ ×ˢ K) ∩
      {p : T × X | F (Q p) ≤ r}) =
      {t : T | ∃ x ∈ K, F (P t, x) ≤ r} := by
    ext t
    constructor
    · rintro ⟨⟨s, x⟩, ⟨⟨_, hx⟩, hFx⟩, rfl⟩
      exact ⟨x, hx, hFx⟩
    · rintro ⟨x, hx, hFx⟩
      exact ⟨(t, x), ⟨⟨mem_univ _, hx⟩, hFx⟩, rfl⟩
  rw [← himage]
  exact hcompact.image continuous_fst

/-- A compact anchor set and a closed lower-semicontinuous access test give
a compact set of original parameter values. This is the compact-contact
argument of SV-16.10; `F` can be an actual internal distance. -/
theorem s16_compact_access_times {X : Type*} [TopologicalSpace X]
    {a b : ℝ} (P : C(Icc a b, X)) {K : Set X} (hK : IsCompact K)
    (F : X × X → ℝ≥0∞) (hF : LowerSemicontinuous F) (r : ℝ≥0∞) :
    IsCompact {t : Icc a b | ∃ x ∈ K, F (P t, x) ≤ r} :=
  s16_compact_access_times_on_compact_parameter P hK F hF r

/-- Compact contact-time constraints inside an open intrinsic buffer. The
original path is restricted to a compact spatial carrier `J ⊆ U` before
the actual internal lower-semicontinuity theorem is used on `U × U`.
No extension of the internal distance by infinity at the boundary is made. -/
theorem s16_compact_buffered_access_times {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : ExtMetric X) {a b : ℝ} (P : C(Icc a b, X)) (U : Set X)
    {J : Set X} (hJ : IsCompact J) (hJU : J ⊆ U)
    {K : Set U} (hK : IsCompact K)
    (hF : LowerSemicontinuous (E.internal U)) (r : ℝ≥0∞) :
    IsCompact {t : Icc a b | ∃ ht : P t ∈ J,
      ∃ x ∈ K, E.internal U (⟨P t, hJU ht⟩, x) ≤ r} := by
  let T := {t : Icc a b // P t ∈ J}
  let : CompactSpace T := isCompact_iff_compactSpace.mp
    ((hJ.isClosed.preimage P.continuous).isCompact)
  have hQ : Continuous (fun t : T => P t.val) :=
    P.continuous.comp continuous_subtype_val
  let Q : C(T, U) := ⟨fun t => ⟨P t.val, hJU t.property⟩, hQ.subtype_mk _⟩
  have hc := s16_compact_access_times_on_compact_parameter Q hK (E.internal U) hF r
  have hval : Continuous (Subtype.val : T → Icc a b) := continuous_subtype_val
  have heq : (Subtype.val : T → Icc a b) ''
      {t : T | ∃ x ∈ K, E.internal U (Q t, x) ≤ r} =
      {t : Icc a b | ∃ ht : P t ∈ J,
        ∃ x ∈ K, E.internal U (⟨P t, hJU ht⟩, x) ≤ r} := by
    ext t
    constructor
    · rintro ⟨s, ⟨x, hx, hdist⟩, rfl⟩
      exact ⟨s.property, x, hx, hdist⟩
    · rintro ⟨ht, x, hx, hdist⟩
      exact ⟨⟨t, ht⟩, ⟨x, hx, hdist⟩, rfl⟩
  rw [← heq]
  exact hc.image hval

/-- The strict reserve upgrades an actual internal-distance upper bound to
an actual metric-continuous path in the open buffer. The path infimum need
not be attained (SV-16.10). -/
theorem s16_actual_path_of_internal_reserve {X : Type*} (E : ExtMetric X)
    (U : Set X) (x y : U) {δ : ℝ} (hδ : 0 < δ)
    (haccess : E.internal U (x, y) ≤ ENNReal.ofReal (δ / 2)) :
    ∃ (Q : ℝ → X) (a b : ℝ), E.IsCurve Q a b ∧ MapsTo Q (Icc a b) U ∧
      Q a = x ∧ Q b = y ∧ E.len Q a b < ENNReal.ofReal δ := by
  have hlt : E.internal U (x, y) < ENNReal.ofReal δ :=
    haccess.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
  rw [E.internal_eq_iInf_len] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨Q, a, b, hQ, hU, hx, hy, hlen⟩ := hlt
  exact ⟨Q, a, b, hQ, hU, hx, hy, hlen⟩

end PositiveQMetric
