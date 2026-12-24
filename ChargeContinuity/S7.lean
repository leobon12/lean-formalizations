import ChargeContinuity.S8Cross
import ChargeContinuity.A6Defs

/-!
# `StS7`: from local to whole space, (8.4)

Deterministic, on `SimEvent`. `E_s ≤ M^{(j)}_s` holds since the weight is `≥ 1`. For the other inequality take a path of length `L` close to `E_s(x,y)`. If it leaves the plateau `B̄(0,2(j+1))` at a time `m`, then the path up to `m` and the reversed path up to `m` both cross `N` disjoint bands about `0` from the inside;
in one band the two FIRST outward arms have together length `≤ L/N` and are joined at cost `≤ CL/N` (`join_far`). The new path is in the plateau, where the weight is `1`.

* `exists_radii`: the bands, from the clause `large` of `SimEvent`.
* `main : Skel.StS7 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence ChargeContinuity.Skel
open StrongConfluence.Tkt (IsArc)
open NonposCharge (intDist)
open scoped ENNReal

namespace ChargeContinuity.S7
variable {d : ℕ} {D : ExtMetric (Space d)} {P Q : ℝ → Space d} {L M : ℝ}

/-- the first outward arm of a band about `0`; before its end the path is inside -/
theorem first_arm {S : Set (Space d)} (hP : IsArc D S P L) (hc : ContinuousOn P (Icc 0 L)) {r : ℝ} (hr : 0 < r) (h0 : ‖P 0‖ ≤ r * 6) (h1 : r * 7 ≤ ‖P L‖) :
    ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ IsArm .round D 0 r 6 7 P s t ∧ ∀ u ∈ Icc 0 t, ‖P u‖ ≤ r * 7 := by
  obtain ⟨s, t, h2, h3, h4, h5, h6, h7, h8⟩ := A7.exists_arm (f := fun x : Space d => ‖x‖) continuous_norm hc hP.nonneg (by linarith : r * 6 < r * 7) h0 h1
  have h9 : ∀ u ∈ Icc 0 t, ‖P u‖ ≤ r * 7 := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | hu2
    · exact h6.le
    · exact (h8 u ⟨hu.1, hu2⟩).le
  refine ⟨s, t, h2, h3.le, h4, ⟨A7.isPath_sub (A7.isPath_of_arc hP) h2 h3.le h4, fun u hu => ?_, Or.inl ⟨?_, ?_⟩⟩, h9⟩
  · change r * 6 ≤ ‖P u - 0‖ ∧ ‖P u - 0‖ ≤ r * 7
    rw [sub_zero]
    refine ⟨?_, h9 u ⟨h2.trans hu.1, hu.2⟩⟩
    rcases hu.1.eq_or_lt with rfl | hu1
    · exact h5.ge
    rcases hu.2.eq_or_lt with rfl | hu2
    · have : ‖P u‖ = r * 7 := h6
      linarith
    · exact (h7 u ⟨hu1, hu2⟩).1.le
  · change ‖P s - 0‖ = _; rw [sub_zero]; exact h5
  · change ‖P t - 0‖ = _; rw [sub_zero]; exact h6

theorem radii_mono {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (h : ∀ i, 2 * r i ≤ r (i + 1)) : Monotone r := monotone_nat_of_le_succ fun i => by linarith [hr i, h i]

theorem bands_disjoint {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (h : ∀ i, 2 * r i ≤ r (i + 1)) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (cband .round (0 : Space d) (r i) 6 7) (cband .round 0 (r j) 6 7) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (cband .round (0 : Space d) (r i) 6 7) (cband .round 0 (r j) 6 7) := fun i j hlt => disjoint_left.2 fun x hx hx' => by
    have h1 : ‖x - 0‖ ≤ r i * 7 := hx.2
    have h2 : r j * 6 ≤ ‖x - 0‖ := hx'.1
    linarith [(h i).trans (radii_mono hr h hlt), hr i]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key i j h1
  · exact (key j i h1).symm

/-- **Two paths from the inside to far away are joined inside `B̄(0,R)`.** -/
theorem join_far (hcP : ContinuousOn P (Icc 0 L)) (hcQ : ContinuousOn Q (Icc 0 M)) (hP : IsArc D univ P L) (hQ : IsArc D univ Q M) {C : ℝ} (hC : 0 ≤ C)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hh : ∀ i, 2 * r i ≤ r (i + 1)) {N : ℕ} (hN : 0 < N) (hJ : ∀ i, JoinBand D 0 (r i) C) {R : ℝ} (hR : 8 * r N ≤ R)
    (hP0 : ‖P 0‖ ≤ r 0) (hP1 : R ≤ ‖P L‖) (hQ0 : ‖Q 0‖ ≤ r 0) (hQ1 : R ≤ ‖Q M‖) :
    intDist D (Metric.closedBall 0 R) (P 0) (Q 0) ≤ ENNReal.ofReal ((L + M) * (1 + C / N)) := by
  have hmono := radii_mono hr hh
  have aP : ∀ i, ∃ s t, i < N → 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ IsArm .round D 0 (r i) 6 7 P s t ∧ ∀ u ∈ Icc 0 t, ‖P u‖ ≤ r i * 7 := fun i => by
    by_cases hi : i < N
    · obtain ⟨s, t, h⟩ := first_arm hP hcP (hr i) (by linarith [hmono (Nat.zero_le i), hr i]) (by linarith [hmono hi.le, hr i]); exact ⟨s, t, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  have aQ : ∀ i, ∃ s t, i < N → 0 ≤ s ∧ s ≤ t ∧ t ≤ M ∧ IsArm .round D 0 (r i) 6 7 Q s t ∧ ∀ u ∈ Icc 0 t, ‖Q u‖ ≤ r i * 7 := fun i => by
    by_cases hi : i < N
    · obtain ⟨s, t, h⟩ := first_arm hQ hcQ (hr i) (by linarith [hmono (Nat.zero_le i), hr i]) (by linarith [hmono hi.le, hr i]); exact ⟨s, t, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose s t hst using aP
  choose s' t' hst' using aQ
  have h1 := S8.sum_arms hP (bands_disjoint (d := d) hr hh) (N := N) (s := s) (t := t) fun i hi => ⟨(hst i hi).1, (hst i hi).2.1, (hst i hi).2.2.1, (hst i hi).2.2.2.1.mapsTo⟩
  have h2 := S8.sum_arms hQ (bands_disjoint (d := d) hr hh) (N := N) (s := s') (t := t') fun i hi => ⟨(hst' i hi).1, (hst' i hi).2.1, (hst' i hi).2.2.1, (hst' i hi).2.2.2.1.mapsTo⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ∑ i ∈ Finset.range N, ((t i - s i) + (t' i - s' i)) ≤ ∑ _i ∈ Finset.range N, (L + M) / N := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'.ne']; linarith
  obtain ⟨i, hi, h4⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hN⟩ h3
  have hi' := Finset.mem_range.1 hi
  obtain ⟨a1, a2, a3, a4, a5⟩ := hst i hi'
  obtain ⟨b1, b2, b3, b4, b5⟩ := hst' i hi'
  have hiR : 8 * r i ≤ R := by linarith [hmono hi'.le]
  obtain ⟨u, hu, u', hu', h5⟩ := hJ i P _ _ Q _ _ a4 b4
  rw [hP.len_eq _ _ a1 a2 a3, hQ.len_eq _ _ b1 b2 b3, ← ENNReal.ofReal_add (sub_nonneg.2 a2) (sub_nonneg.2 b2), ← ENNReal.ofReal_mul hC] at h5
  have hu0 : 0 ≤ u := a1.trans hu.1
  have hu0' : 0 ≤ u' := b1.trans hu'.1
  have piece : ∀ {P : ℝ → Space d} {L t u : ℝ}, IsArc D univ P L → t ≤ L → (∀ v ∈ Icc 0 t, ‖P v‖ ≤ r i * 7) → 0 ≤ u → u ≤ t →
      intDist D (Metric.closedBall 0 R) (P 0) (P u) ≤ ENNReal.ofReal u := fun {P L t u} hP htL hin h0 hut => by
    refine (Tkt.intDist_le_len' (S := Metric.closedBall 0 R) (P := P) (a := 0) (b := u) (A7.isPath_sub (A7.isPath_of_arc hP) le_rfl h0 (hut.trans htL)).curve (fun v hv => ?_) le_rfl h0 le_rfl).trans ?_
    · rw [mem_closedBall_zero_iff]; linarith [hin v ⟨hv.1, hv.2.trans hut⟩, hr i]
    · rw [hP.len_eq 0 u le_rfl h0 (hut.trans htL), sub_zero]
  have h6 := piece hP a3 a5 hu0 hu.2
  have h7 := piece hQ b3 b5 hu0' hu'.2
  rw [Tkt.intDist_comm] at h7
  have h5' : intDist D (Metric.closedBall 0 R) (P u) (Q u') ≤ ENNReal.ofReal (C * ((t i - s i) + (t' i - s' i))) := by
    refine (Tkt.intDist_anti (fun x hx => ?_) _ _).trans h5
    have hx2 : ‖x - 0‖ < r i * (15 / 2) := hx.2
    rw [sub_zero] at hx2
    rw [mem_closedBall_zero_iff]; linarith [hr i]
  have h8 : C * ((t i - s i) + (t' i - s' i)) ≤ C * ((L + M) / N) := mul_le_mul_of_nonneg_left h4 hC
  have h9 : 0 ≤ C * ((t i - s i) + (t' i - s' i)) := mul_nonneg hC (add_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2))
  refine (Tkt.intDist_triangle _ (P u) _).trans ((add_le_add h6 ((Tkt.intDist_triangle _ (Q u') _).trans (add_le_add h5' h7))).trans ?_)
  rw [← ENNReal.ofReal_add h9 hu0', ← ENNReal.ofReal_add hu0 (add_nonneg h9 hu0')]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (L + M) * (1 + C / N) = L + M + C * ((L + M) / N) := by ring
  linarith [hu.2, hu'.2]

/-- **The local distance in a large ball**: a path of length `L` between two points near `0` gives a path in `B̄(0,R)` of length `≤ (1+C/N)L` -/
theorem intDist_ball_le (hc : ContinuousOn P (Icc 0 L)) (hP : IsArc D univ P L) {C : ℝ} (hC : 0 ≤ C)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hh : ∀ i, 2 * r i ≤ r (i + 1)) {N : ℕ} (hN : 0 < N) (hJ : ∀ i, JoinBand D 0 (r i) C) {R : ℝ} (hR : 8 * r N ≤ R)
    (h0 : ‖P 0‖ ≤ r 0) (h1 : ‖P L‖ ≤ r 0) : intDist D (Metric.closedBall 0 R) (P 0) (P L) ≤ ENNReal.ofReal (L * (1 + C / N)) := by
  by_cases h : ∀ u ∈ Icc 0 L, ‖P u‖ ≤ R
  · have h2 : IsArc D (Metric.closedBall 0 R) P L := hP.of_mapsTo fun u hu => by rw [mem_closedBall_zero_iff]; exact h u hu
    refine (h2.intDist_le (left_mem_Icc.2 hP.nonneg) (right_mem_Icc.2 hP.nonneg)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [zero_sub, abs_neg, abs_of_nonneg hP.nonneg]
    exact le_mul_of_one_le_right hP.nonneg (le_add_of_nonneg_right (by positivity))
  · push Not at h
    obtain ⟨m, hm, h2⟩ := h
    have p1 := hP.sub le_rfl hm.1 hm.2
    have p2 := hP.reverse.sub le_rfl (sub_nonneg.2 hm.2) (sub_le_self L hm.1)
    simp only [zero_add, sub_zero] at p1 p2
    have hcr : ContinuousOn (fun u => P (L - u)) (Icc 0 (L - m)) := hc.comp (by fun_prop) fun u hu => ⟨by linarith [hu.2, hm.1], by linarith [hu.1]⟩
    have h3 := join_far (hc.mono (Icc_subset_Icc le_rfl hm.2)) hcr p1 p2 hC hr hh hN hJ hR h0 h2.le (by simpa using h1) (by simpa using h2.le)
    simpa using h3

/-- the bands from the clause `large` of `SimEvent` -/
theorem exists_radii {S I : Set ℝ} {E : ℝ → LSCMetric (Space d)} {p C : ℝ} {w : ℕ → Space d → ℝ} (h : SimEvent S I E p w C) (ρ : ℝ) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ρ ≤ r 0 ∧ (∀ i, 2 * r i ≤ r (i + 1)) ∧ ∀ i, ∀ s ∈ S, JoinBand (E s).toExtMetric 0 (r i) C := by
  choose R h1 h2 h3 using h.large
  let r : ℕ → ℝ := fun n => Nat.rec (R ρ) (fun _ x => R (2 * x)) n
  refine ⟨r, fun i => ?_, h1 ρ, fun i => h1 (2 * r i), fun i => ?_⟩
  · cases i with
    | zero => exact h2 _
    | succ n => exact h2 _
  · cases i with
    | zero => exact h3 _
    | succ n => exact h3 _

/-- where the weight is `1` it does not count -/
theorem wdist_le_intDist {w : Space d → ℝ} {U V : Set (Space d)} (hVU : V ⊆ U) (hw : ∀ x ∈ V, w x = 1) (x y : Space d) : wdist D w U x y ≤ intDist D V x y := by
  rw [← wdist_one]
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  rw [← h0, ← h1, ← A6.wlen_congr hP fun t ht => hw _ (hm ht)]
  exact A6.wdist_le hP (hm.mono_right hVU)

/-- **`StS7`, (8.4).** -/
theorem main (d : ℕ) [NeZero d] : Skel.StS7 d := by
  intro S I E p w C h ε ρ₀ hε
  have hC : 0 < C := one_pos.trans_le h.one_le
  obtain ⟨r, hr, hρ, hh, hJ⟩ := exists_radii h ρ₀
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hN' : (0 : ℝ) < N := (div_pos hC hε).trans hN
  have hCN : C / N ≤ ε := by rw [div_le_iff₀ hN']; rw [div_lt_iff₀ hε] at hN; linarith
  obtain ⟨J, hJ'⟩ := exists_nat_ge (8 * r N)
  refine ⟨J, fun j hj s hs x hx y hy => ⟨A6.le_wdist (D := (E s).toExtMetric) (U := Uj d j) (h.tpl j).weight.one_le x y, ?_⟩⟩
  rw [mem_closedBall_zero_iff] at hx hy
  have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
  have hR : 8 * r N ≤ 2 * ((j : ℝ) + 1) := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h1ε : ENNReal.ofReal (1 + ε) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  refine (wdist_le_intDist (h.tpl j).subset (h.tpl j).weight.plateau x y).trans ?_
  -- it is enough to compare with every number above `E_s(x,y)`
  rw [mul_comm, ← ENNReal.div_le_iff h1ε ENNReal.ofReal_ne_top]
  refine le_of_forall_gt fun c hc => ?_
  replace hc : intDist (E s).toExtMetric univ x y < c := (Tkt.intDist_univ (h.length s hs) x y).trans_lt hc
  obtain ⟨P, L, hP, rfl, rfl, hL⟩ := Tkt.exists_arc_lt hc
  refine lt_of_le_of_lt ?_ hL
  rw [ENNReal.div_le_iff h1ε ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hP.nonneg]
  have hreg : Tkt.Reg (E s).toExtMetric := Tkt.Reg.of_curves _ (h.length s hs) (h.curves s hs)
  refine (intDist_ball_le (hP.continuousOn hreg) hP hC.le hr hh (by exact_mod_cast hN') (fun i => hJ i s hs) hR (hx.trans hρ) (hy.trans hρ)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) hP.nonneg

end ChargeContinuity.S7
