import PositiveQMetric.S21.DefectBudget
import PositiveQMetric.S21.IntervalCover

/-!
# SV-21.2: bad times and the endpoint test

Lemma 13.43, paper p. 94, text lines 4959–4980. The bad-time definition
has an explicit finite-time-square certificate, so real distances are used
only on their source domain. The measure estimate uses outer measure and
does not require a countable rational-endpoint representation of bad times.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The literal bad union on a finite constrained path. The finite-cost
certificate specifies the domain on which subtraction is meaningful. -/
def s21_badTimes {X : Type*} (E : ExtMetric X) (K : Set X) (P : ℝ → K) (L : ℝ)
    (_hfinite : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, E.internal K (P a, P b) ≠ ⊤)
    (C α : ℝ) : Set ℝ :=
  {t | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ L ∧
    α * (b - a) < C * (b - a) - (E.internal K (P a, P b)).toReal}

/-- Disjoint nonempty closed intervals have ordered, disjoint interiors. -/
theorem s21_interval_order_of_disjoint {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (h : Disjoint (Icc a b) (Icc c d)) :
    b ≤ c ∨ d ≤ a := by
  by_contra! hn
  have hx : max a c ∈ Icc a b := ⟨le_max_left _ _, max_le hab hn.1.le⟩
  have hy : max a c ∈ Icc c d := ⟨le_max_right _ _, max_le hn.2.le hcd⟩
  exact Set.disjoint_left.mp h hx hy

/-- SV-21.2: the bad union has outer measure at most `5Δ/α`. -/
theorem badTimes_volume_le_of_unitSpeed {X : Type*} (D E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C Δ α : ℝ} (hC : 0 < C) (hΔ : 0 ≤ Δ) (hα : 0 < α)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hnear : C * L - Δ ≤ (E.internal K (P 0, P L)).toReal) :
    volume (s21_badTimes E K P L
      (fun _ ha _ hb => s21_subarc_internal_ne_top D E K P hC hCE hP hunit ha hb) C α) ≤
        ENNReal.ofReal (5 * Δ / α) := by
  classical
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ L ∧
    α * (p.2 - p.1) < C * (p.2 - p.1) - (E.internal K (P p.1, P p.2)).toReal}
  have heq : s21_badTimes E K P L
      (fun _ ha _ hb => s21_subarc_internal_ne_top D E K P hC hCE hP hunit ha hb) C α =
      ⋃ p ∈ T, Icc p.1 p.2 := by
    ext t
    constructor
    · rintro ⟨a, b, ha, hat, htb, hb, hbad⟩
      have hab : a < b := by
        have hle := hat.trans htb
        rcases hle.eq_or_lt with rfl | hlt
        · simp only [sub_self, mul_zero, E.internal_self, ENNReal.toReal_zero] at hbad
          linarith
        · exact hlt
      exact mem_iUnion₂.mpr ⟨(a, b), ⟨ha, hab, hb, hbad⟩, hat, htb⟩
    · intro ht
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp ht
      exact ⟨p.1, p.2, hp.1, htp.1, htp.2, hp.2.2.1, hp.2.2.2⟩
  rw [heq]
  have hbudget (F : Finset (ℝ × ℝ)) (hFT : (↑F : Set (ℝ × ℝ)) ⊆ T)
      (hd : (↑F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Icc p.1 p.2)) :
      ∑ p ∈ F, (p.2 - p.1) ≤ Δ / α := by
    have hinside : ∀ p ∈ F, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ L := by
      intro p hp
      exact ⟨(hFT hp).1, (hFT hp).2.1, (hFT hp).2.2.1⟩
    have hord : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1 := by
      intro i hi j hj hij
      exact s21_interval_order_of_disjoint (hinside i hi).2.1.le
        (hinside j hj).2.1.le (hd hi hj hij)
    have hdef := finite_defect_budget_of_unitSpeed D E K P hC hΔ hCE hP hunit hnear
      F Prod.fst Prod.snd hinside hord
    have hsum : α * (∑ p ∈ F, (p.2 - p.1)) ≤
        ∑ p ∈ F, (C * (p.2 - p.1) - (E.internal K (P p.1, P p.2)).toReal) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun p hp => (hFT hp).2.2.2.le)
    exact (le_div_iff₀ hα).mpr (by nlinarith [hsum.trans hdef])
  have hvol := s21_interval_union_volume_le T Prod.fst Prod.snd (L / 2) (Δ / α)
    (fun p hp => hp.2.1) (fun p hp => by linarith [hp.1, hp.2.2.1]) hbudget
  simpa only [mul_div_assoc] using hvol

/-- SV-21.2 in the source's constrained-geodesic setting. -/
theorem badTimes_volume_le {X : Type*} [TopologicalSpace X]
    (D E : ExtMetric X) (_hD : D.IsLength) (_hE : E.IsLength)
    (K : Set X) (_hK : IsClosed K)
    (P : ℝ → K) {L C Δ α : ℝ} (hC : 0 < C) (hΔ : 0 ≤ Δ) (hα : 0 < α)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : ConstrainedGeodesic D K P 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hnear : C * L - Δ ≤ (E.internal K (P 0, P L)).toReal) :
    volume (s21_badTimes E K P L
      (fun _ ha _ hb => s21_subarc_internal_ne_top D E K P hC hCE hP.1 hunit ha hb) C α) ≤
        ENNReal.ofReal (5 * Δ / α) :=
  badTimes_volume_le_of_unitSpeed D E K P hC hΔ hα hCE hP.1 hunit hnear

/-- SV-21.2: every interval containing a good time has the lower real
endpoint cost, for any positive tolerance, including `α ≥ C`. -/
theorem goodTime_endpoint_lower {X : Type*} (E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C α t a b : ℝ}
    (hfinite : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, E.internal K (P a, P b) ≠ ⊤)
    (_ht : t ∈ Icc 0 L) (hgood : t ∉ s21_badTimes E K P L hfinite C α)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ L) :
    (C - α) * (b - a) ≤ (E.internal K (P a, P b)).toReal := by
  have hle : C * (b - a) - (E.internal K (P a, P b)).toReal ≤ α * (b - a) := by
    by_contra! hlt
    exact hgood ⟨a, b, ha, hat, htb, hb, hlt⟩
  nlinarith

/-- The extended-nonnegative version of the same endpoint test. -/
theorem goodTime_endpoint_lower_ennreal {X : Type*} (E : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C α t a b : ℝ}
    (hfinite : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, E.internal K (P a, P b) ≠ ⊤)
    (ht : t ∈ Icc 0 L) (hgood : t ∉ s21_badTimes E K P L hfinite C α)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ L) :
    ENNReal.ofReal ((C - α) * (b - a)) ≤ E.internal K (P a, P b) := by
  have hle := ENNReal.ofReal_le_ofReal
    (goodTime_endpoint_lower E K P hfinite ht hgood ha hat htb hb)
  rwa [ENNReal.ofReal_toReal (hfinite a ⟨ha, hat.trans (htb.trans hb)⟩
    b ⟨ha.trans (hat.trans htb), hb⟩)] at hle

end PositiveQMetric

#print axioms PositiveQMetric.badTimes_volume_le
#print axioms PositiveQMetric.badTimes_volume_le_of_unitSpeed
#print axioms PositiveQMetric.goodTime_endpoint_lower
#print axioms PositiveQMetric.goodTime_endpoint_lower_ennreal
