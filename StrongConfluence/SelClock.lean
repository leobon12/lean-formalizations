import StrongConfluence.SelDefs

/-!
# The selection problem: the elapsed clock

`IsClock p P`: `P : [0,t] → ℝ^d` is the timed path `p = (γ,t)` in its elapsed clock, `γ(u) = P(tu)`. All conditions in this clock;
`ofClock` makes a timed path of a continuous `P : [0,t] → ℝ^d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace StrongConfluence.Sel
variable {d : ℕ} {ι κ : Type} {Q : Plan d ι κ} {S : State d ι κ} {D : ExtMetric (Space d)} {p : TPath d} {P : ℝ → Space d} {i : ι}

/-- `P` on `[0,t]` is the timed path `p = (γ,t)` in its elapsed clock. -/
def IsClock (p : TPath d) (P : ℝ → Space d) : Prop := ∀ u : I, p.1 u = P (p.2 * u)

/-- `P` runs with unit speed and minimizes for `D_V` on each component of its visit to `V` (on each compact subinterval of `[0,t]` on which it stays in `V`). -/
def MinOnVisits (D : ExtMetric (Space d)) (V : Set (Space d)) (P : ℝ → Space d) (t : ℝ) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → MapsTo P (Icc a b) V → intDist D V (P a) (P b) = ENNReal.ofReal (b - a)

/-- The timed path of `P : [0,t] → ℝ^d`. -/
def ofClock (P : ℝ → Space d) (t : ℝ) (hP : ContinuousOn P (Icc 0 t)) (ht : 0 ≤ t) : TPath d :=
  (⟨fun u => P (t * u), hP.comp_continuous (by fun_prop) fun u => ⟨mul_nonneg ht u.2.1, mul_le_of_le_one_right ht u.2.2⟩⟩, t)

theorem isClock_ofClock (hP : ContinuousOn P (Icc 0 p.2)) (ht : 0 ≤ p.2) : IsClock (ofClock P p.2 hP ht) P := fun _ => rfl

theorem isClock_ofClock' {t : ℝ} (hP : ContinuousOn P (Icc 0 t)) (ht : 0 ≤ t) : IsClock (ofClock P t hP ht) P := fun _ => rfl

theorem mul_mem (ht : 0 ≤ p.2) (u : I) : p.2 * u ∈ Icc 0 p.2 := ⟨mul_nonneg ht u.2.1, mul_le_of_le_one_right ht u.2.2⟩

theorem exists_time {t s : ℝ} (hs : s ∈ Icc 0 t) : ∃ u : I, t * u = s := by
  rcases (hs.1.trans hs.2).eq_or_lt with h | h
  · exact ⟨0, by rw [← h, zero_mul]; exact le_antisymm hs.1 (h ▸ hs.2)⟩
  · exact ⟨⟨s / t, div_nonneg hs.1 h.le, (div_le_one h).2 hs.2⟩, mul_div_cancel₀ s h.ne'⟩

/-- Every timed path of positive duration has a clock. -/
theorem exists_clock (ht : 0 < p.2) : ∃ P, IsClock p P := ⟨fun s => p.1 (projIcc 0 1 zero_le_one (s / p.2)), fun u => by
  simp only [mul_div_cancel_left₀ (u : ℝ) ht.ne', projIcc_val]⟩

namespace IsClock
variable (h : IsClock p P) (ht : 0 ≤ p.2)
include h ht

theorem forall_iff {q : Space d → Prop} : (∀ u, q (p.1 u)) ↔ ∀ s ∈ Icc 0 p.2, q (P s) := by
  constructor
  · intro h1 s hs
    obtain ⟨u, rfl⟩ := exists_time hs
    exact h u ▸ h1 u
  · intro h1 u; rw [h u]; exact h1 _ (mul_mem ht u)

theorem exists_iff {q : Space d → Prop} : (∃ u, q (p.1 u)) ↔ ∃ s ∈ Icc 0 p.2, q (P s) := by
  constructor
  · rintro ⟨u, h1⟩; exact ⟨_, mul_mem ht u, h u ▸ h1⟩
  · rintro ⟨s, hs, h1⟩
    obtain ⟨u, rfl⟩ := exists_time hs
    exact ⟨u, h u ▸ h1⟩

theorem continuousOn : ContinuousOn P (Icc 0 p.2) := by
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0, Icc_self]; exact continuousOn_singleton _ _
  · have h1 : ContinuousOn (fun s => p.1 (projIcc 0 1 zero_le_one (s / p.2))) (Icc 0 p.2) :=
      (p.1.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
    refine h1.congr fun s hs => ?_
    have h2 : s / p.2 ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ht, (div_le_one h0).2 hs.2⟩
    change P s = p.1 (projIcc 0 1 zero_le_one (s / p.2))
    rw [projIcc_of_mem _ h2, h, mul_div_cancel₀ s h0.ne']

theorem speed_iff : (∀ u v : I, D (p.1 u, p.1 v) ≤ ENNReal.ofReal (p.2 * |(u : ℝ) - v|)) ↔
    ∀ s ∈ Icc 0 p.2, ∀ s' ∈ Icc 0 p.2, D (P s, P s') ≤ ENNReal.ofReal |s - s'| := by
  have h2 : ∀ u v : I, |p.2 * u - p.2 * v| = p.2 * |(u : ℝ) - v| := fun u v => by rw [← mul_sub, abs_mul, abs_of_nonneg ht]
  constructor
  · intro h1 s hs s' hs'
    obtain ⟨u, rfl⟩ := exists_time hs
    obtain ⟨v, rfl⟩ := exists_time hs'
    rw [← h, ← h, h2]; exact h1 u v
  · intro h1 u v
    rw [h, h, ← h2]; exact h1 _ (mul_mem ht u) _ (mul_mem ht v)

/-- Timed paths in the elapsed clock: `P : [0,t] → K` from `A` to `B` with `D(P(s),P(s')) ≤ |s-s'|`. -/
theorem timed_iff : Timed Q D p ↔ MapsTo P (Icc 0 p.2) Q.K ∧ P 0 ∈ Q.A ∧ P p.2 ∈ Q.B ∧ p.2 ≤ Q.cap ∧
    ∀ s ∈ Icc 0 p.2, ∀ s' ∈ Icc 0 p.2, D (P s, P s') ≤ ENNReal.ofReal |s - s'| := by
  have h0 : p.1 0 = P 0 := by rw [h 0]; simp
  have h1 : p.1 1 = P p.2 := by rw [h 1]; simp
  rw [← h0, ← h1, ← h.speed_iff ht]
  exact ⟨fun H => ⟨(h.forall_iff ht).1 H.mem, H.left, H.right, H.le_cap, H.speed⟩, fun H => ⟨(h.forall_iff ht).2 H.1, H.2.1, H.2.2.1, ht, H.2.2.2.1, H.2.2.2.2⟩⟩

theorem visits_iff : Q.Visits p i ↔ ∃ s ∈ Icc 0 p.2, P s ∈ Q.deep i := h.exists_iff ht

theorem avoids_iff : Q.Avoids S p ↔ ∀ i j, S.Active i j → ∀ s ∈ Icc 0 p.2, 0 ≤ Q.prof i j (P s) :=
  forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => h.forall_iff ht (q := fun x => 0 ≤ Q.prof i j x)

/-- Occupation is the time spent in `V`. -/
theorem occ_eq (V : Set (Space d)) : occ p V = volume {s ∈ Icc 0 p.2 | P s ∈ V} := by
  rcases ht.eq_or_lt with h0 | h0
  · have h1 : volume {s ∈ Icc 0 p.2 | P s ∈ V} = 0 := measure_mono_null (fun s hs => by rw [← h0, Icc_self] at hs; exact hs.1) (measure_singleton (0 : ℝ))
    rw [h1, occ, ← h0, ENNReal.ofReal_zero, zero_mul]
  · have h1 : (Subtype.val '' {u : I | p.1 u ∈ V} : Set ℝ) = (p.2 * ·) ⁻¹' {s ∈ Icc 0 p.2 | P s ∈ V} := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨mul_mem ht u, by rw [← h u]; exact hu⟩
      · rintro ⟨hx, hxV⟩
        refine ⟨⟨x, nonneg_of_mul_nonneg_right hx.1 h0, le_of_mul_le_mul_left (by rw [mul_one]; exact hx.2) h0⟩, ?_, rfl⟩
        change p.1 _ ∈ V; rw [h]; exact hxV
    rw [occ, unitInterval.volume_apply, h1, Real.volume_preimage_mul_left h0.ne', ← mul_assoc, abs_of_pos (inv_pos.2 h0),
      ← ENNReal.ofReal_mul ht, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]

theorem shortcut_iff : Q.Shortcut S p i ↔ ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ p.2 ∧ MapsTo P (Icc a b) (Q.T i) ∧
    intDist S.D (Q.Sb i) (P a) (P b) + ENNReal.ofReal (Q.g * S.s i) ≤ ENNReal.ofReal (b - a) := by
  constructor
  · rintro ⟨u, v, huv, hT, hD⟩
    refine ⟨p.2 * u, p.2 * v, (mul_mem ht u).1, mul_le_mul_of_nonneg_left huv ht, (mul_mem ht v).2, fun s hs => ?_, by rw [← h, ← h, ← mul_sub]; exact hD⟩
    rcases ht.eq_or_lt with h0 | h0
    · have h1 : s = p.2 * u := by rw [← h0, zero_mul, zero_mul, Icc_self] at hs; rw [← h0, zero_mul]; exact hs
      rw [h1, ← h]; exact hT u ⟨le_rfl, huv⟩
    · obtain ⟨w, rfl⟩ := exists_time ⟨(mul_mem ht u).1.trans hs.1, hs.2.trans (mul_mem ht v).2⟩
      rw [← h]; exact hT w ⟨(mul_le_mul_iff_right₀ h0).1 hs.1, (mul_le_mul_iff_right₀ h0).1 hs.2⟩
  · rintro ⟨a, b, ha, hab, hb, hT, hD⟩
    obtain ⟨u, rfl⟩ := exists_time ⟨ha, hab.trans hb⟩
    rcases ht.eq_or_lt with h0 | h0
    · have h1 : b = p.2 * u := by rw [← h0] at hb hab ⊢; rw [zero_mul] at hab ⊢; exact le_antisymm hb hab
      subst h1
      exact ⟨u, u, le_rfl, fun w hw => by rw [Icc_self] at hw; rw [mem_singleton_iff.1 hw, h]; exact hT ⟨le_rfl, le_rfl⟩, by rw [h, mul_sub]; exact hD⟩
    · obtain ⟨v, rfl⟩ := exists_time ⟨ha.trans hab, hb⟩
      refine ⟨u, v, (mul_le_mul_iff_right₀ h0).1 hab, fun w hw => ?_, by rw [h, h, mul_sub]; exact hD⟩
      rw [h]; exact hT ⟨mul_le_mul_of_nonneg_left hw.1 ht, mul_le_mul_of_nonneg_left hw.2 ht⟩

end IsClock

/-! ### Paths of speed at most one -/

theorem isCurve_of_speed {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, D (P s, P s') ≤ ENNReal.ofReal |s - s'|) : D.IsCurve P a b :=
  ⟨hab, (lip_iff.2 h).continuousOn⟩

theorem len_le_of_speed {a b : ℝ} (h : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, D (P s, P s') ≤ ENNReal.ofReal |s - s'|) : D.len P a b ≤ ENNReal.ofReal (b - a) :=
  len_le_of_lip (lip_iff.2 h)

theorem intDist_le_of_speed {X : Set (Space d)} {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, D (P s, P s') ≤ ENNReal.ofReal |s - s'|)
    (hX : MapsTo P (Icc a b) X) : intDist D X (P a) (P b) ≤ ENNReal.ofReal (b - a) :=
  (intDist_le_len (isCurve_of_speed hab h) hX).trans (len_le_of_speed h)

/-- Two pieces of speed at most one make one. -/
theorem speed_join {a b c : ℝ} (h1 : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, D (P s, P s') ≤ ENNReal.ofReal |s - s'|)
    (h2 : ∀ s ∈ Icc b c, ∀ s' ∈ Icc b c, D (P s, P s') ≤ ENNReal.ofReal |s - s'|) : ∀ s ∈ Icc a c, ∀ s' ∈ Icc a c, D (P s, P s') ≤ ENNReal.ofReal |s - s'| := by
  have key : ∀ s ∈ Icc a c, ∀ s' ∈ Icc a c, s ≤ s' → D (P s, P s') ≤ ENNReal.ofReal |s - s'| := fun s hs s' hs' hss => by
    rcases le_total s' b with h | h
    · exact h1 s ⟨hs.1, hss.trans h⟩ s' ⟨hs'.1, h⟩
    rcases le_total b s with h' | h'
    · exact h2 s ⟨h', hs.2⟩ s' ⟨h, hs'.2⟩
    refine (D.triangle (P s) (P b) (P s')).trans ((add_le_add (h1 s ⟨hs.1, h'⟩ b ⟨hs.1.trans h', le_rfl⟩) (h2 b ⟨le_rfl, h.trans hs'.2⟩ s' ⟨h, hs'.2⟩)).trans ?_)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro s hs s' hs'
  rcases le_total s s' with h | h
  · exact key s hs s' hs' h
  · rw [D.comm, abs_sub_comm]; exact key s' hs' s hs h

/-- The constrained distance on the image of the path is bounded by the clock. -/
theorem intDist_range_le (ht : 0 ≤ p.2) (h : ∀ u v : I, D (p.1 u, p.1 v) ≤ ENNReal.ofReal (p.2 * |(u : ℝ) - v|)) (u v : I) :
    intDist D (range p.1) (p.1 u) (p.1 v) ≤ ENNReal.ofReal (p.2 * |(u : ℝ) - v|) := by
  rcases ht.eq_or_lt with h0 | h0
  · have h1 : p.1 u = p.1 v := (D.eq_zero_iff _ _).1 (le_zero_iff.1 ((h u v).trans (by rw [← h0]; simp)))
    rw [h1, intDist_self (mem_range_self v)]; exact zero_le
  obtain ⟨P, hP⟩ := exists_clock h0
  have hs := (hP.speed_iff ht).1 h
  have key : ∀ u v : I, u ≤ v → intDist D (range p.1) (p.1 u) (p.1 v) ≤ ENNReal.ofReal (p.2 * |(u : ℝ) - v|) := fun u v huv => by
    have hsub : Icc (p.2 * (u : ℝ)) (p.2 * v) ⊆ Icc 0 p.2 := Icc_subset_Icc (mul_mem ht u).1 (mul_mem ht v).2
    rw [hP u, hP v, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 huv)), mul_sub]
    refine intDist_le_of_speed (mul_le_mul_of_nonneg_left huv ht) (fun s hs1 s' hs2 => hs s (hsub hs1) s' (hsub hs2)) fun s hs1 => ?_
    obtain ⟨w, rfl⟩ := exists_time (hsub hs1)
    exact ⟨w, hP w⟩
  rcases le_total u v with huv | huv
  · exact key u v huv
  · rw [intDist_comm, abs_sub_comm]; exact key v u huv

end StrongConfluence.Sel
