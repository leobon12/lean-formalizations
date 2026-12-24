import ChargeContinuity.SkelS
import ChargeContinuity.A7Skel

/-!
# `StS8`, part 1: two paths which end near `y` are joined at small cost

`join_paths`: `N` bands about `y`, the radii at least halved from one to the next, on each of which arms are joined at cost `≤ C(ℓ+ℓ')`. A path from far away to near `y` and a path from near `y` to far away have together a small
arm in one of the bands; so the distance of the far ends is `≤ (L+M)(1+C/N)`. Nothing is assumed about the distance of the two ends near `y`. `exists_bands`: the bands from the clause `small` of `SimEvent`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence ChargeContinuity.Skel
open StrongConfluence.Tkt (IsArc)
open scoped ENNReal

namespace ChargeContinuity.S8
variable {d : ℕ} {D : ExtMetric (Space d)} {P Q : ℝ → Space d} {L M : ℝ}

/-- an arm of the band, from the outside to the inside -/
theorem arm_in {S : Set (Space d)} (hP : IsArc D S P L) (hc : ContinuousOn P (Icc 0 L)) {z : Space d} {r : ℝ} (hr : 0 < r) (h0 : r * 7 ≤ ‖P 0 - z‖) (h1 : ‖P L - z‖ ≤ r * 6) :
    ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ IsArm .round D z r 6 7 P s t := by
  obtain ⟨s, t, h2, h3, h4, h5, h6, h7, -⟩ := A7.exists_arm' (f := fun x => ‖x - z‖) (by fun_prop) hc hP.nonneg (by linarith : r * 6 < r * 7) h0 h1
  refine ⟨s, t, h2, h3.le, h4, A7.isPath_sub (A7.isPath_of_arc hP) h2 h3.le h4, fun u hu => ?_, Or.inr ⟨h5, h6⟩⟩
  rcases hu.1.eq_or_lt with rfl | hu1
  · exact ⟨by show r * 6 ≤ ‖_‖; rw [h5]; linarith, by show ‖_‖ ≤ _; rw [h5]⟩
  rcases hu.2.eq_or_lt with rfl | hu2
  · exact ⟨by show r * 6 ≤ ‖_‖; rw [h6], by show ‖_‖ ≤ _; rw [h6]; linarith⟩
  · exact ⟨(h7 u ⟨hu1, hu2⟩).1.le, (h7 u ⟨hu1, hu2⟩).2.le⟩

/-- an arm of the band, from the inside to the outside -/
theorem arm_out {S : Set (Space d)} (hP : IsArc D S P L) (hc : ContinuousOn P (Icc 0 L)) {z : Space d} {r : ℝ} (hr : 0 < r) (h0 : ‖P 0 - z‖ ≤ r * 6) (h1 : r * 7 ≤ ‖P L - z‖) :
    ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ IsArm .round D z r 6 7 P s t := by
  obtain ⟨s, t, h2, h3, h4, h5, h6, h7, -⟩ := A7.exists_arm (f := fun x => ‖x - z‖) (by fun_prop) hc hP.nonneg (by linarith : r * 6 < r * 7) h0 h1
  refine ⟨s, t, h2, h3.le, h4, A7.isPath_sub (A7.isPath_of_arc hP) h2 h3.le h4, fun u hu => ?_, Or.inl ⟨h5, h6⟩⟩
  rcases hu.1.eq_or_lt with rfl | hu1
  · exact ⟨by show r * 6 ≤ ‖_‖; rw [h5], by show ‖_‖ ≤ _; rw [h5]; linarith⟩
  rcases hu.2.eq_or_lt with rfl | hu2
  · exact ⟨by show r * 6 ≤ ‖_‖; rw [h6]; linarith, by show ‖_‖ ≤ _; rw [h6]⟩
  · exact ⟨(h7 u ⟨hu1, hu2⟩).1.le, (h7 u ⟨hu1, hu2⟩).2.le⟩

/-- the radii of the bands decrease -/
theorem radii_anti {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (h : ∀ i, r (i + 1) ≤ r i / 2) : Antitone r := antitone_nat_of_succ_le fun i => (h i).trans (by linarith [hr i])

theorem radii_half {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (h : ∀ i, r (i + 1) ≤ r i / 2) {i j : ℕ} (hij : i < j) : r j ≤ r i / 2 := (radii_anti hr h hij).trans (h i)

/-- bands with halved radii are disjoint -/
theorem bands_disjoint {y : Space d} {z : ℕ → Space d} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : ∀ i, ‖y - z i‖ ≤ r i) (h : ∀ i, r (i + 1) ≤ r i / 2) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (cband .round (z i) (r i) 6 7) (cband .round (z j) (r j) 6 7) := by
  have key : ∀ i j : ℕ, i < j → Disjoint (cband .round (z i) (r i) 6 7) (cband .round (z j) (r j) 6 7) := fun i j hlt => disjoint_left.2 fun x hx hx' => by
    have h1 : r i * 6 ≤ ‖x - z i‖ := hx.1
    have h2 : ‖x - z j‖ ≤ r j * 7 := hx'.2
    have h3 : ‖x - z i‖ ≤ ‖x - z j‖ + ‖y - z j‖ + ‖y - z i‖ := by
      calc ‖x - z i‖ = ‖(x - z j) - (y - z j) + (y - z i)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith [hz i, hz j, radii_half hr h hlt, hr i]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key i j h1
  · exact (key j i h1).symm

/-- the arms of one arc in disjoint bands have total length `≤ L` -/
theorem sum_arms {S : Set (Space d)} (hP : IsArc D S P L) {B : ℕ → Set (Space d)} (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {N : ℕ} {s t : ℕ → ℝ}
    (h : ∀ i < N, 0 ≤ s i ∧ s i ≤ t i ∧ t i ≤ L ∧ MapsTo P (Icc (s i) (t i)) (B i)) : ∑ i ∈ Finset.range N, (t i - s i) ≤ L := by
  have h1 := A7.sum_len_le hP.isCurve (Finset.range N) (s := s) (t := t) (fun i hi => ⟨(h i (Finset.mem_range.1 hi)).1, (h i (Finset.mem_range.1 hi)).2.1, (h i (Finset.mem_range.1 hi)).2.2.1⟩)
    fun i hi j hj hij => disjoint_left.2 fun u hu hu' =>
      disjoint_left.1 (hB i j hij) ((h i (Finset.mem_range.1 hi)).2.2.2 (Ioo_subset_Icc_self hu)) ((h j (Finset.mem_range.1 hj)).2.2.2 (Ioo_subset_Icc_self hu'))
  rw [hP.len, Finset.sum_congr rfl fun i hi => hP.len_eq _ _ (h i (Finset.mem_range.1 hi)).1 (h i (Finset.mem_range.1 hi)).2.1 (h i (Finset.mem_range.1 hi)).2.2.1,
    ← ENNReal.ofReal_sum_of_nonneg fun i hi => sub_nonneg.2 (h i (Finset.mem_range.1 hi)).2.1] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hP.nonneg).1 h1

/-- **Two paths which end near `y` are joined.** -/
theorem join_paths (hcP : ContinuousOn P (Icc 0 L)) (hcQ : ContinuousOn Q (Icc 0 M)) (hP : IsArc D univ P L) (hQ : IsArc D univ Q M) {C : ℝ} (hC : 0 ≤ C)
    {y : Space d} {z : ℕ → Space d} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hz : ∀ i, ‖y - z i‖ ≤ r i) (hh : ∀ i, r (i + 1) ≤ r i / 2) {N : ℕ} (hN : 0 < N) (hJ : ∀ i < N, JoinBand D (z i) (r i) C)
    (hP0 : 8 * r 0 ≤ ‖P 0 - y‖) (hP1 : ‖P L - y‖ ≤ r N) (hQ0 : ‖Q 0 - y‖ ≤ r N) (hQ1 : 8 * r 0 ≤ ‖Q M - y‖) :
    D (P 0, Q M) ≤ ENNReal.ofReal ((L + M) * (1 + C / N)) := by
  have hanti := radii_anti hr hh
  have far : ∀ x : Space d, 8 * r 0 ≤ ‖x - y‖ → ∀ i, r i * 7 ≤ ‖x - z i‖ := fun x hx i => by
    have h1 : ‖x - y‖ ≤ ‖x - z i‖ + ‖y - z i‖ := by
      calc ‖x - y‖ = ‖(x - z i) - (y - z i)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith [hz i, hanti (Nat.zero_le i)]
  have near : ∀ x : Space d, ‖x - y‖ ≤ r N → ∀ i < N, ‖x - z i‖ ≤ r i * 6 := fun x hx i hi => by
    have h1 : ‖x - z i‖ ≤ ‖x - y‖ + ‖y - z i‖ := by
      calc ‖x - z i‖ = ‖(x - y) + (y - z i)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith [hz i, hanti hi.le, hr i]
  have aP : ∀ i, ∃ s t, i < N → 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ IsArm .round D (z i) (r i) 6 7 P s t := fun i => by
    by_cases hi : i < N
    · obtain ⟨s, t, h⟩ := arm_in hP hcP (hr i) (far _ hP0 i) (near _ hP1 i hi); exact ⟨s, t, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  have aQ : ∀ i, ∃ s t, i < N → 0 ≤ s ∧ s ≤ t ∧ t ≤ M ∧ IsArm .round D (z i) (r i) 6 7 Q s t := fun i => by
    by_cases hi : i < N
    · obtain ⟨s, t, h⟩ := arm_out hQ hcQ (hr i) (near _ hQ0 i hi) (far _ hQ1 i); exact ⟨s, t, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose s t hst using aP
  choose s' t' hst' using aQ
  have h1 := sum_arms hP (fun i j => bands_disjoint hr hz hh) (N := N) (s := s) (t := t) fun i hi => ⟨(hst i hi).1, (hst i hi).2.1, (hst i hi).2.2.1, (hst i hi).2.2.2.mapsTo⟩
  have h2 := sum_arms hQ (fun i j => bands_disjoint hr hz hh) (N := N) (s := s') (t := t') fun i hi => ⟨(hst' i hi).1, (hst' i hi).2.1, (hst' i hi).2.2.1, (hst' i hi).2.2.2.mapsTo⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ∑ i ∈ Finset.range N, ((t i - s i) + (t' i - s' i)) ≤ ∑ _i ∈ Finset.range N, (L + M) / N := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'.ne']; linarith
  obtain ⟨i, hi, h4⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hN⟩ h3
  have hi' := Finset.mem_range.1 hi
  obtain ⟨a1, a2, a3, a4⟩ := hst i hi'
  obtain ⟨b1, b2, b3, b4⟩ := hst' i hi'
  obtain ⟨u, hu, u', hu', h5⟩ := hJ i hi' P _ _ Q _ _ a4 b4
  rw [hP.len_eq _ _ a1 a2 a3, hQ.len_eq _ _ b1 b2 b3, ← ENNReal.ofReal_add (sub_nonneg.2 a2) (sub_nonneg.2 b2), ← ENNReal.ofReal_mul hC] at h5
  have hu0 : u ∈ Icc 0 L := ⟨a1.trans hu.1, hu.2.trans a3⟩
  have hu0' : u' ∈ Icc 0 M := ⟨b1.trans hu'.1, hu'.2.trans b3⟩
  have h6 := hP.dist_le (left_mem_Icc.2 hP.nonneg) hu0
  have h7 := hQ.dist_le hu0' (right_mem_Icc.2 hQ.nonneg)
  rw [zero_sub, abs_neg, abs_of_nonneg hu0.1] at h6
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu0'.2)] at h7
  have h8 : C * ((t i - s i) + (t' i - s' i)) ≤ C * ((L + M) / N) := mul_le_mul_of_nonneg_left h4 hC
  have h9 : 0 ≤ C * ((t i - s i) + (t' i - s' i)) := mul_nonneg hC (add_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2))
  calc D (P 0, Q M) ≤ D (P 0, P u) + (D (P u, Q u') + D (Q u', Q M)) := (D.triangle _ (P u) _).trans (by gcongr; exact D.triangle _ _ _)
    _ ≤ ENNReal.ofReal u + (ENNReal.ofReal (C * ((t i - s i) + (t' i - s' i))) + ENNReal.ofReal (M - u')) := by gcongr; exact Tkt.le_intDist.trans h5
    _ = ENNReal.ofReal (u + (C * ((t i - s i) + (t' i - s' i)) + (M - u'))) := by
        rw [ENNReal.ofReal_add hu0.1 (add_nonneg h9 (sub_nonneg.2 hu0'.2)), ENNReal.ofReal_add h9 (sub_nonneg.2 hu0'.2)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have : (L + M) * (1 + C / N) = L + M + C * ((L + M) / N) := by ring
        linarith [hu0.2, hu0'.1])

/-- infinitely many bands about `y`, inside `B(y,8η)` -/
theorem exists_bands {S I : Set ℝ} {E : ℝ → LSCMetric (Space d)} {p C : ℝ} {w : ℕ → Space d → ℝ} (h : SimEvent S I E p w C) (y : Space d) {η : ℝ} (hη : 0 < η) :
    ∃ (z : ℕ → Space d) (r : ℕ → ℝ), (∀ i, 0 < r i) ∧ (∀ i, ‖y - z i‖ ≤ r i) ∧ (∀ i, r (i + 1) ≤ r i / 2) ∧ r 0 ≤ η ∧ ∀ i, ∀ s ∈ S, JoinBand (E s).toExtMetric (z i) (r i) C := by
  have h1 : ∀ ε : ℝ, ∃ (z : Space d) (r : ℝ), 0 < r ∧ (0 < ε → r ≤ ε) ∧ ‖y - z‖ ≤ r ∧ ∀ s ∈ S, JoinBand (E s).toExtMetric z r C := fun ε => by
    obtain ⟨z, r, a, b, c⟩ := h.small y (if 0 < ε then ε else 1) (by split_ifs <;> [assumption; exact one_pos])
    exact ⟨z, r, a, fun h0 => by rwa [ite_eq_left h0] at b, c⟩
  choose Z R h2 h3 h4 h5 using h1
  let e : ℕ → ℝ := fun n => Nat.rec η (fun _ x => R x / 2) n
  have he : ∀ n, 0 < e n := fun n => by
    cases n with
    | zero => exact hη
    | succ n => exact half_pos (h2 _)
  exact ⟨fun n => Z (e n), fun n => R (e n), fun i => h2 _, fun i => h4 _, fun i => h3 (e (i + 1)) (he (i + 1)), h3 _ (he 0), fun i => h5 _⟩

end ChargeContinuity.S8
