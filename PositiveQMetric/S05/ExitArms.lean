import PositiveQMetric.S04.PathStops
import PositiveQMetric.Field.WhiteNoise
import HigherDimLQGMetric.Sec6.Curves
import HigherDimLQGMetric.Metric.Partition
import HigherDimLFPP.Upper.LocalMeanShells
import HigherDimLFPP.Paths.Polygon

/-!
# Full Euclidean first-exit arms

SV-05.8, geometric half of Lemma 5.3, paper text lines 1269–1283
(PDF p. 24). Time intervals record repeated spatial visits separately.
Uniform continuity proves that only finitely many full exits occur.
The last incomplete interval is retained in the decomposition and omitted
only after its diameter bound has been proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- Literal successive first exits from Euclidean balls. The full pieces
are indexed by `i < count`; the final piece has strictly smaller radius.
There is no stochastic statement in this structure. -/
structure FiniteExitDecomposition {X : Type*} [MetricSpace X]
    (P : ℝ → X) (a b r : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  initial : time 0 = a
  terminal : time (count + 1) = b
  time_mem : ∀ i, time i ∈ Icc a b
  monotone : Monotone time
  confined : ∀ i ≤ count, ∀ t ∈ Icc (time i) (time (i + 1)),
    dist (P t) (P (time i)) ≤ r
  completed : ∀ i < count, time i < time (i + 1) ∧
    dist (P (time (i + 1))) (P (time i)) = r ∧
    ∀ t ∈ Ico (time i) (time (i + 1)), dist (P t) (P (time i)) < r
  incomplete : ∀ t ∈ Icc (time count) b, dist (P t) (P (time count)) < r

private theorem exists_next_ball_exit {X : Type*} [MetricSpace X]
    {P : ℝ → X} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) :
    ∃ s ∈ Icc a b,
      (∀ t ∈ Icc a s, dist (P t) (P a) ≤ r) ∧
      ((s = b ∧ ∀ t ∈ Icc a b, dist (P t) (P a) < r) ∨
        (a < s ∧ dist (P s) (P a) = r ∧
          ∀ t ∈ Ico a s, dist (P t) (P a) < r)) := by
  by_cases hex : ∃ t ∈ Icc a b, P t ∉ ball (P a) r
  · obtain ⟨t, ht, hout⟩ := hex
    obtain ⟨s, hs, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit
      isOpen_ball hP (by simpa using hr) ht hout
    have heq : dist (P s) (P a) = r := frontier_ball_subset_sphere hfront
    have has : a < s := lt_of_le_of_ne hs.1 fun h => by
      subst s
      have heq0 : (0 : ℝ) = r := by simpa using heq
      linarith
    refine ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, ?_, Or.inr ⟨has, heq, hbefore⟩⟩
    intro u hu
    rcases hu.2.eq_or_lt with h | h
    · subst u
      exact heq.le
    · exact (hbefore u ⟨hu.1, h⟩).le
  · push Not at hex
    exact ⟨b, ⟨hab, le_rfl⟩, fun t ht => (hex t ht).le, Or.inl ⟨rfl, hex⟩⟩

/-- Existence for every continuous compact-interval path. No finite-length
or differentiability assumption is needed for termination. -/
theorem exists_finiteExitDecomposition {X : Type*} [MetricSpace X]
    {P : ℝ → X} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) :
    Nonempty (FiniteExitDecomposition P a b r) := by
  classical
  have hstep : ∀ t : Icc a b, ∃ s : Icc a b, t.1 ≤ s.1 ∧
      (∀ u ∈ Icc t.1 s.1, dist (P u) (P t.1) ≤ r) ∧
      ((s.1 = b ∧ ∀ u ∈ Icc t.1 b, dist (P u) (P t.1) < r) ∨
        (t.1 < s.1 ∧ dist (P s.1) (P t.1) = r ∧
          ∀ u ∈ Ico t.1 s.1, dist (P u) (P t.1) < r)) := by
    intro t
    obtain ⟨s, hs, hconf, hlast⟩ := exists_next_ball_exit hr t.2.2
      (hP.mono (Icc_subset_Icc t.2.1 le_rfl))
    exact ⟨⟨s, t.2.1.trans hs.1, hs.2⟩, hs.1, hconf, hlast⟩
  choose next hnext using hstep
  let t : ℕ → Icc a b := fun n => (next^[n]) ⟨a, le_rfl, hab⟩
  have ht0 : (t 0).1 = a := rfl
  have hsucc : ∀ n, t (n + 1) = next (t n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hmono : Monotone (fun n => (t n).1) := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact (hnext (t n)).1
  obtain ⟨δ, hδ, hPδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) r hr
  have hterm : ∃ n, dist (P (t (n + 1)).1) (P (t n).1) < r := by
    by_contra hnot
    push Not at hnot
    have hgrow : ∀ n, δ ≤ (t (n + 1)).1 - (t n).1 := by
      intro n
      by_contra hsmall
      have hdist : dist (t (n + 1)).1 (t n).1 < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ n)))]
        exact not_le.mp hsmall
      exact (not_lt_of_ge (hnot n)) (hPδ _ (t (n + 1)).2 _ (t n).2 hdist)
    have hlinear : ∀ n, a + n * δ ≤ (t n).1 := by
      intro n
      induction n with
      | zero => simp [ht0]
      | succ n ih =>
        have := hgrow n
        push_cast
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hb := (hlinear n).trans (t n).2.2
    rw [div_lt_iff₀ hδ] at hn
    linarith
  let N := Nat.find hterm
  have hN : dist (P (t (N + 1)).1) (P (t N).1) < r := Nat.find_spec hterm
  have hlast := (hnext (t N)).2.2
  rw [← hsucc] at hlast
  obtain ⟨hend, hinc⟩ := hlast.resolve_right (fun h => by linarith [h.2.1])
  refine ⟨⟨N, fun n => (t n).1, ht0, hend, fun n => (t n).2, hmono,
    fun n _ => ?_, fun n hn => ?_, hinc⟩⟩
  · simpa only [hsucc] using (hnext (t n)).2.1
  · have hfull := (hnext (t n)).2.2
    rw [← hsucc] at hfull
    exact hfull.resolve_left fun h =>
      Nat.find_min hterm hn (by simpa only [h.1] using h.2 b ⟨(t n).2.2, le_rfl⟩)

/-- Disjoint time intervals preserve the old-path cost even for paths with
self-intersections and for infinite costs. -/
theorem FiniteExitDecomposition.sum_length_le {X : Type*} [MetricSpace X]
    {P : ℝ → X} {a b r : ℝ} (S : FiniteExitDecomposition P a b r)
    (D : X → X → ℝ≥0∞) :
    (∑ i ∈ Finset.range S.count,
      HigherDimLQGMetric.curveLengthWith D P (S.time i) (S.time (i + 1))) ≤
        HigherDimLQGMetric.curveLengthWith D P a b := by
  have hs := HigherDimLQGMetric.sum_curveLengthWith_le (δ := D) (P := P) S.monotone S.count
  rw [S.initial] at hs
  exact hs.trans (HigherDimLQGMetric.curveLengthWith_mono_interval
    (le_refl a) (S.time_mem S.count).1 (S.time_mem S.count).2)

/-- Full pieces stay in the radius `2r` ball about any center rounded to
within `r/2` of their starting point. -/
theorem FiniteExitDecomposition.arm_contained {d : ℕ}
    {P : ℝ → Space d} {a b r : ℝ} (S : FiniteExitDecomposition P a b r)
    (hr : 0 < r) {i : ℕ} (hi : i < S.count) {z : Space d}
    (hz : dist (P (S.time i)) z ≤ r / 2) :
    MapsTo P (Icc (S.time i) (S.time (i + 1))) (ball z (2 * r)) := by
  intro t ht
  have h := dist_triangle (P t) (P (S.time i)) z
  have hc := S.confined i hi.le t ht
  change dist (P t) z < 2 * r
  linarith

/-- The exact Euclidean-to-coordinate displacement used to choose a
coordinate interval on an arm. -/
theorem exists_large_coordinate {d : ℕ} (hd : 0 < d) (x : Space d) :
    ∃ i : Fin d, ‖x‖ / Real.sqrt d ≤ |x i| := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => |x j|)
    Finset.univ_nonempty
  refine ⟨i, (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))).mpr ?_⟩
  have hpi : ‖WithLp.ofLp x‖ ≤ |x i| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg (x i))).mpr fun j => by
      simpa only [Real.norm_eq_abs] using hmax j (Finset.mem_univ j)
  have hnorm := HigherDimLFPP.Upper.norm_le_sqrt_mul_sup x
  have := mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg (d : ℝ))
  nlinarith

theorem FiniteExitDecomposition.large_coordinate {d : ℕ} (hd : 0 < d)
    {P : ℝ → Space d} {a b r : ℝ} (S : FiniteExitDecomposition P a b r)
    {i : ℕ} (hi : i < S.count) :
    ∃ j : Fin d, r / Real.sqrt d ≤ |P (S.time (i + 1)) j - P (S.time i) j| := by
  obtain ⟨j, hj⟩ := exists_large_coordinate hd (P (S.time (i + 1)) - P (S.time i))
  rw [← dist_eq_norm, (S.completed i hi).2.1] at hj
  exact ⟨j, hj⟩

/-- Last lower-face hit before first upper-face hit. The path between the
two times lies in the closed slab, even when the old path backtracks. -/
theorem exists_slab_subpath {d : ℕ} {P : ℝ → Space d} {s t a b : ℝ}
    (hst : s ≤ t) (hab : a < b) (hP : ContinuousOn P (Icc s t))
    (i : Fin d) (hstart : P s i ≤ a) (hstop : b ≤ P t i) :
    ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧ P u i = a ∧ P v i = b ∧
      ∀ w ∈ Icc u v, P w i ∈ Icc a b := by
  let coord : Space d → ℝ := fun x => x i
  have hc : Continuous coord := PiLp.continuous_apply 2 _ i
  have hpair : HigherDimLQGMetric.DGZ.IsShellPair
      {x | coord x ≤ a} {x | coord x < a} {x | coord x ≤ b} {x | coord x < b} :=
    ⟨isClosed_le hc continuous_const, isOpen_lt hc continuous_const,
      isClosed_le hc continuous_const, isOpen_lt hc continuous_const,
      fun x hx => (show coord x ≤ a from le_of_lt hx),
      fun x hx => (show coord x < b from lt_of_le_of_lt hx hab),
      fun x hx => (show coord x ≤ b from le_of_lt hx)⟩
  obtain ⟨u, v, hu, huv, hv, hpu, hpv, hconf, -⟩ := hpair.exists_crossing_of_le hst hP
    hstart (by simpa only [mem_setOf_eq, not_lt] using hstop)
  refine ⟨u, v, hu, huv, hv, le_antisymm hpu.1 (not_lt.mp hpu.2),
    le_antisymm hpv.1 (not_lt.mp hpv.2), fun w hw => ?_⟩
  have h := hconf w hw
  exact ⟨not_lt.mp h.2, h.1⟩

/-- Omitting the incomplete tail leaves the endpoint of the full chord
chain within Euclidean distance `r` of the old endpoint. -/
theorem FiniteExitDecomposition.full_endpoint_close {X : Type*} [MetricSpace X]
    {P : ℝ → X} {a b r : ℝ} (S : FiniteExitDecomposition P a b r) :
    dist (P b) (P (S.time S.count)) < r :=
  S.incomplete b ⟨(S.time_mem S.count).2, le_rfl⟩

/-- The actual concatenated straight chords still traverse every level
of the fixed middle half of the slab. The strict `r < width/8` bound
justifies omitting the incomplete last piece. -/
theorem FiniteExitDecomposition.chords_cross_middle {d : ℕ}
    {P : ℝ → Space d} {s t r a b : ℝ}
    (S : FiniteExitDecomposition P s t r) (i : Fin d)
    (hstart : P s i = a) (hstop : P t i = b)
    (hwidth : a < b) (hr : r < (b - a) / 8) :
    ∀ y ∈ Icc (a + (b - a) / 4) (b - (b - a) / 4),
      ∃ u ∈ Icc (0 : ℝ) 1,
        HigherDimLFPP.polygonPath (fun j => P (S.time j)) S.count u i = y := by
  let Q := HigherDimLFPP.polygonPath (fun j => P (S.time j)) S.count
  have hQ : HigherDimLFPP.IsPcwC1Path Q (P (S.time 0)) (P (S.time S.count)) :=
    HigherDimLFPP.isPcwC1Path_polygonPath (fun j => P (S.time j)) S.count
  have hc : ContinuousOn (fun u => Q u i) (Icc (0 : ℝ) 1) :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hQ.continuousOn
  have h0 : Q 0 i = a := by rw [hQ.source, S.initial, hstart]
  have h1 : b - r < Q 1 i := by
    have hnorm := HigherDimLFPP.DGZ.abs_apply_le_norm (P t - P (S.time S.count)) i
    rw [PiLp.sub_apply, ← dist_eq_norm] at hnorm
    have hclose := S.full_endpoint_close
    rw [hstop] at hnorm
    rw [hQ.target]
    linarith [(abs_lt.mp (hnorm.trans_lt hclose)).2]
  intro y hy
  apply intermediate_value_Icc zero_le_one hc
  rw [h0]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Assembly of the full-exit and cost statements for a slab crossing.
The same decomposition supplies the chords and all old-cost bounds. -/
theorem exists_full_exit_arms {d : ℕ} {P : ℝ → Space d} {s t r a b : ℝ}
    (hr : 0 < r) (hst : s ≤ t) (hwidth : a < b) (hrsmall : r < (b - a) / 8)
    (hP : ContinuousOn P (Icc s t)) (i : Fin d)
    (hstart : P s i = a) (hstop : P t i = b) :
    ∃ S : FiniteExitDecomposition P s t r,
      (∀ y ∈ Icc (a + (b - a) / 4) (b - (b - a) / 4),
        ∃ u ∈ Icc (0 : ℝ) 1,
          HigherDimLFPP.polygonPath (fun j => P (S.time j)) S.count u i = y) ∧
      ∀ D : Space d → Space d → ℝ≥0∞,
        (∑ j ∈ Finset.range S.count,
          HigherDimLQGMetric.curveLengthWith D P (S.time j) (S.time (j + 1))) ≤
            HigherDimLQGMetric.curveLengthWith D P s t := by
  obtain ⟨S⟩ := exists_finiteExitDecomposition hr hst hP
  exact ⟨S, S.chords_cross_middle i hstart hstop hwidth hrsmall, S.sum_length_le⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_finiteExitDecomposition
#print axioms PositiveQMetric.FiniteExitDecomposition.sum_length_le
#print axioms PositiveQMetric.exists_slab_subpath
#print axioms PositiveQMetric.exists_full_exit_arms
