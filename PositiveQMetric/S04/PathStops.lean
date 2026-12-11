import HigherDimLQGMetric.DGZ.Crossing
import HigherDimLQGMetric.DGZ.Discretize
import LQGMetric.Metric.InternalOps
import Mathlib.Algebra.Order.Round
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Sort

/-!
# Finite mesh stops for deterministic cluster erasure

SV-04.5, the geometric part of Lemma 4.3, source text lines 1004–1036,
paper pp. 19–20. The cubes and lattice embedding are the existing LFPP objects.
Occurrences are indexed by stopping times, so visits to the same vertex are not identified.
-/

noncomputable section
open Set Filter Topology
open HigherDimLFPP
open HigherDimLFPP.DGZ (latPt cbox obox)
open LQGMetric.MetricGeometry

namespace PositiveQMetric
namespace S04

variable {d : ℕ}

/-- Nearest mesh rounding has coordinate error at most half the mesh. -/
theorem exists_nearest_mesh {r : ℝ} (hr : 0 < r) (x : Rd d) :
    ∃ z : Fin d → ℤ, ∀ i, |x i - latPt r z i| ≤ r / 2 := by
  refine ⟨fun i => round (x i / r), fun i => ?_⟩
  have h := abs_sub_round (x i / r)
  have he : x i - r * (round (x i / r) : ℝ) =
      r * (x i / r - (round (x i / r) : ℝ)) := by field_simp
  change |x i - r * (round (x i / r) : ℝ)| ≤ r / 2
  rw [he, abs_mul, abs_of_pos hr]
  nlinarith

/-- One stopped segment: either it reaches the terminal time, or it first exits
the radius `2r` cube about a nearest mesh vertex. -/
theorem exists_next_mesh_stop {P : ℝ → Rd d} {a b r : ℝ}
    (hr : 0 < r) (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) :
    ∃ (s : ℝ) (z : Fin d → ℤ), s ∈ Icc a b ∧
      (∀ i, |P a i - latPt r z i| ≤ r / 2) ∧
      MapsTo P (Icc a s) (cbox (latPt r z) (2 * r)) ∧
      (s = b ∨ (a < s ∧ P s ∉ obox (latPt r z) (2 * r))) := by
  classical
  obtain ⟨z, hz⟩ := exists_nearest_mesh hr (P a)
  have ha : P a ∈ obox (latPt r z) (2 * r) := fun i => by
    have := hz i; linarith
  by_cases hex : ∃ t ∈ Icc a b, P t ∉ obox (latPt r z) (2 * r)
  · obtain ⟨s, hs, hout, hbefore⟩ := exists_first_hit hP
      (HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl hex
    have has : a < s := lt_of_le_of_ne hs.1 fun he => by
      subst s; exact hout ha
    have hclosed : MapsTo P (Icc a s) (cbox (latPt r z) (2 * r)) := by
      intro t ht i
      rcases ht.2.eq_or_lt with h | h
      · subst t
        have hc : ContinuousWithinAt (fun t => |P t i - latPt r z i|) (Ico a s) s :=
          (((PiLp.continuous_apply 2 _ i).comp_continuousOn hP).sub continuousOn_const).abs
            |>.continuousWithinAt hs |>.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2))
        have : (𝓝[Ico a s] s).NeBot := right_nhdsWithin_Ico_neBot has
        exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht =>
          le_of_lt ((not_not.mp (hbefore t ht)) i))
      · exact le_of_lt ((not_not.mp (hbefore t ⟨ht.1, h⟩)) i)
    exact ⟨s, z, hs, hz, hclosed, Or.inr ⟨has, hout⟩⟩
  · push Not at hex
    exact ⟨b, z, ⟨hab, le_rfl⟩, hz,
      fun t ht i => (hex t ht i).le, Or.inl rfl⟩

/-- The finite stopping data. The last interval is allowed to be incomplete;
all earlier intervals complete a shell crossing. -/
structure MeshStops (P : ℝ → Rd d) (a b r : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  center : ℕ → (Fin d → ℤ)
  initial : time 0 = a
  terminal : time (count + 1) = b
  time_mem : ∀ i ≤ count + 1, time i ∈ Icc a b
  monotone : Monotone time
  rounding : ∀ i ≤ count, ∀ j, |P (time i) j - latPt r (center i) j| ≤ r / 2
  confined : ∀ i ≤ count,
    MapsTo P (Icc (time i) (time (i + 1))) (cbox (latPt r (center i)) (2 * r))
  completed : ∀ i < count, time i < time (i + 1) ∧
    P (time (i + 1)) ∉ obox (latPt r (center i)) (2 * r)

/-- Continuous paths admit finitely many first-exit stops. Compact-interval
uniform continuity supplies termination, so no differentiability premise is needed. -/
theorem exists_meshStops {P : ℝ → Rd d} {a b r : ℝ}
    (hr : 0 < r) (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) :
    Nonempty (MeshStops P a b r) := by
  classical
  have hstep : ∀ t : Icc a b, ∃ (s : Icc a b) (z : Fin d → ℤ),
      t.1 ≤ s.1 ∧ (∀ i, |P t.1 i - latPt r z i| ≤ r / 2) ∧
      MapsTo P (Icc t.1 s.1) (cbox (latPt r z) (2 * r)) ∧
      (s.1 = b ∨ (t.1 < s.1 ∧ P s.1 ∉ obox (latPt r z) (2 * r))) := by
    intro t
    obtain ⟨s, z, hs, hz, hconf, hlast⟩ := exists_next_mesh_stop hr t.2.2
      (hP.mono (Icc_subset_Icc t.2.1 le_rfl))
    exact ⟨⟨s, hs.1.trans' t.2.1, hs.2⟩, z, hs.1, hz, hconf, hlast⟩
  choose next center hn using hstep
  let t : ℕ → Icc a b := fun n => (next^[n]) ⟨a, le_rfl, hab⟩
  have ht0 : (t 0).1 = a := rfl
  have htsucc : ∀ n, t (n + 1) = next (t n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hmono : Monotone (fun n => (t n).1) := monotone_nat_of_le_succ fun n => by
    rw [htsucc]; exact (hn (t n)).1
  obtain ⟨δ, hδ, hPδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) r hr
  have hterminate : ∃ n, (t (n + 1)).1 = b := by
    by_contra hnot
    push Not at hnot
    have hgrow : ∀ n, δ ≤ (t (n + 1)).1 - (t n).1 := by
      intro n
      have hend : (next (t n)).1 ≠ b := by simpa [htsucc] using hnot n
      obtain ⟨hinc, hout⟩ := (hn (t n)).2.2.2.resolve_left hend
      by_contra hdist
      have htdist : dist (t (n + 1)).1 (t n).1 < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ n)))]
        exact not_le.mp hdist
      have hnorm := hPδ _ (t (n + 1)).2 _ (t n).2 htdist
      rw [dist_eq_norm] at hnorm
      have hout' : ¬ ∀ i, |P (t (n + 1)).1 i - latPt r (center (t n)) i| < 2 * r := by
        change ¬ ∀ i, |P (next (t n)).1 i - latPt r (center (t n)) i| < 2 * r at hout
        simpa only [htsucc] using hout
      push Not at hout'
      obtain ⟨i, hi⟩ := hout'
      have hcoord := HigherDimLFPP.DGZ.abs_apply_le_norm
        (P (t (n + 1)).1 - P (t n).1) i
      rw [PiLp.sub_apply] at hcoord
      have hround := (hn (t n)).2.1 i
      have htri := abs_sub_le (P (t (n + 1)).1 i) (P (t n).1 i)
        (latPt r (center (t n)) i)
      linarith
    have hlinear : ∀ n, a + n * δ ≤ (t n).1 := by
      intro n
      induction n with
      | zero => simp [ht0]
      | succ n ih =>
        have := hgrow n
        push_cast
        nlinarith
    obtain ⟨n, hnlarge⟩ := exists_nat_gt ((b - a) / δ)
    have hbound := (hlinear n).trans (t n).2.2
    rw [div_lt_iff₀ hδ] at hnlarge
    linarith
  let N := Nat.find hterminate
  have hN : (t (N + 1)).1 = b := Nat.find_spec hterminate
  refine ⟨⟨N, fun n => (t n).1, fun n => center (t n), ht0, hN,
    fun n _ => (t n).2, hmono, fun n _ => (hn (t n)).2.1, ?_, ?_⟩⟩
  · intro n hnN
    simpa only [htsucc] using (hn (t n)).2.2.1
  · intro n hnN
    have hend : (t (n + 1)).1 ≠ b := Nat.find_min hterminate hnN
    simpa only [htsucc] using (hn (t n)).2.2.2.resolve_left
      (by simpa only [← htsucc] using hend)

/-- Consecutive rounded centers are within three mesh units, even for the
last, incomplete interval. -/
theorem MeshStops.consecutive_centers {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {i : ℕ} (hi : i < S.count) :
    HigherDimLFPP.Perc.WithinInf 3 (S.center i) (S.center (i + 1)) := by
  intro j
  have hinside := S.confined i hi.le
    (right_mem_Icc.mpr (S.monotone (Nat.le_succ i))) j
  have hround := S.rounding (i + 1) hi j
  have htri := abs_sub_le (latPt r (S.center i) j)
    (P (S.time (i + 1)) j) (latPt r (S.center (i + 1)) j)
  have hinside' : |latPt r (S.center i) j - P (S.time (i + 1)) j| ≤ 2 * r := by
    simpa only [abs_sub_comm] using hinside
  have he : |latPt r (S.center i) j - latPt r (S.center (i + 1)) j| =
      r * |((S.center i j - S.center (i + 1) j : ℤ) : ℝ)| := by
    simp only [HigherDimLFPP.DGZ.latPt_apply, Int.cast_sub, ← mul_sub,
      abs_mul, abs_of_pos hr]
  rw [he] at htri
  have hreal : |((S.center i j - S.center (i + 1) j : ℤ) : ℝ)| ≤ 3 := by
    nlinarith
  exact_mod_cast hreal

/-- Radius-three adjacency restricted to bad mesh vertices. -/
def badMeshGraph (bad : (Fin d → ℤ) → Prop) : SimpleGraph (Fin d → ℤ) where
  Adj z z' := bad z ∧ bad z' ∧ z ≠ z' ∧ HigherDimLFPP.Perc.WithinInf 3 z z'
  symm := ⟨by
    intro z z' h
    exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨by intro z h; exact h.2.2.1 rfl⟩

/-- Every bad component has at most `L` vertices. The finite set is precisely
the reachable component, so this includes finiteness rather than using the zero
value of `Set.ncard` for an infinite component. -/
def BadComponentsSmall (bad : (Fin d → ℤ) → Prop) (L : ℕ) : Prop :=
  ∀ z, bad z → ∃ C : Finset (Fin d → ℤ), C.card ≤ L ∧
    ∀ z', z' ∈ C ↔ (badMeshGraph bad).Reachable z z'

/-- A radius-three walk has coordinate displacement at most three times its length. -/
theorem bad_walk_within {bad : (Fin d → ℤ) → Prop} {z z' : Fin d → ℤ}
    (p : (badMeshGraph bad).Walk z z') :
    HigherDimLFPP.Perc.WithinInf (3 * (p.length : ℤ)) z z' := by
  induction p with
  | nil => exact HigherDimLFPP.Perc.withinInf_refl (by simp) _
  | @cons x y z h p ih =>
    have ht := h.2.2.2.trans ih
    simpa only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm] using ht

/-- The cardinality bound on a bad component bounds its diameter. Repeated
visits in a time-indexed path do not enlarge this diameter. -/
theorem bad_component_diameter {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hsmall : BadComponentsSmall bad L) {z z' : Fin d → ℤ} (hz : bad z)
    (hconn : (badMeshGraph bad).Reachable z z') :
    HigherDimLFPP.Perc.WithinInf (3 * ((L : ℤ) - 1)) z z' := by
  classical
  obtain ⟨C, hC, hmem⟩ := hsmall z hz
  obtain ⟨p, hp⟩ := hconn.exists_isPath
  have hsub : p.support.toFinset ⊆ C := by
    intro w hw
    apply (hmem w).mpr
    exact (p.takeUntil w (List.mem_toFinset.mp hw)).reachable
  have hlen : p.length + 1 = p.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
  have hcard : p.length + 1 ≤ L :=
    hlen.trans_le ((Finset.card_le_card hsub).trans hC)
  exact (bad_walk_within p).mono (by omega)

/-- Bad occurrences in one consecutive time run belong to a single bad component. -/
theorem MeshStops.bad_run_connected {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {bad : (Fin d → ℤ) → Prop}
    {u v : ℕ} (huv : u ≤ v) (hv : v < S.count)
    (hbad : ∀ k, u ≤ k → k ≤ v → bad (S.center k)) :
    (badMeshGraph bad).Reachable (S.center u) (S.center v) := by
  induction v, huv using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.refl _
  | @succ v huv ih =>
    have hc := ih (by omega) (fun k hk hk' => hbad k hk (by omega))
    by_cases he : S.center v = S.center (v + 1)
    · exact he ▸ hc
    · exact hc.trans (SimpleGraph.Adj.reachable (G := badMeshGraph bad)
        ⟨hbad v huv (by omega), hbad (v + 1) (by omega) le_rfl,
          he, S.consecutive_centers hr (by omega)⟩)

/-- Erasing a consecutive run of bad completed stops costs only its component
size, including both endpoint rounding errors. -/
theorem MeshStops.bad_run_displacement {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hsmall : BadComponentsSmall bad L) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ S.count)
    (hbad : ∀ k, u ≤ k → k < v → bad (S.center k)) :
    ∀ j, |P (S.time u) j - P (S.time v) j| ≤ (3 * (L : ℝ) + 1) * r := by
  intro j
  rcases huv.eq_or_lt with rfl | huv
  · simp only [sub_self, abs_zero]
    positivity
  have hv0 : 0 < v := by omega
  have hvpred : v - 1 < S.count := by omega
  have hconn := S.bad_run_connected hr (u := u) (v := v - 1) (by omega) hvpred
    (fun k hk hk' => hbad k hk (by omega))
  have hdiam := bad_component_diameter hsmall (hbad u le_rfl huv) hconn j
  have hdreal : |((S.center u j : ℝ) - (S.center (v - 1) j : ℝ))| ≤
      3 * ((L : ℝ) - 1) := by exact_mod_cast hdiam
  have hstart := S.rounding u (by omega) j
  have hfinish := S.confined (v - 1) (by omega)
    (right_mem_Icc.mpr (S.monotone (Nat.le_succ (v - 1)))) j
  rw [Nat.sub_add_cancel hv0] at hfinish
  have hmesh : |latPt r (S.center u) j - latPt r (S.center (v - 1)) j| ≤
      r * (3 * ((L : ℝ) - 1)) := by
    change |r * (S.center u j : ℝ) - r * (S.center (v - 1) j : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hdreal hr.le
  have htri : |P (S.time u) j - P (S.time v) j| ≤
      |P (S.time u) j - latPt r (S.center u) j| +
      |latPt r (S.center u) j - latPt r (S.center (v - 1)) j| +
      |P (S.time v) j - latPt r (S.center (v - 1)) j| := by
    calc _ ≤ |P (S.time u) j - latPt r (S.center u) j| +
          |latPt r (S.center u) j - P (S.time v) j| := abs_sub_le _ _ _
      _ ≤ _ := by
        have := abs_sub_le (latPt r (S.center u) j)
          (latPt r (S.center (v - 1)) j) (P (S.time v) j)
        rw [abs_sub_comm (latPt r (S.center (v - 1)) j)] at this
        linarith
  nlinarith

/-- A single completed or terminal interval has coordinate displacement at most `5r/2`. -/
theorem MeshStops.step_displacement {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) {i : ℕ} (hi : i ≤ S.count) :
    ∀ j, |P (S.time i) j - P (S.time (i + 1)) j| ≤ 5 * r / 2 := by
  intro j
  have hstart := S.rounding i hi j
  have hend := S.confined i hi
    (right_mem_Icc.mpr (S.monotone (Nat.le_succ i))) j
  have ht := abs_sub_le (P (S.time i) j) (latPt r (S.center i) j)
    (P (S.time (i + 1)) j)
  rw [abs_sub_comm (latPt r (S.center i) j)] at ht
  linarith

/-- A sufficiently separated path has a good completed occurrence. -/
theorem MeshStops.exists_good {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hsmall : BadComponentsSmall bad L)
    (hsep : ∃ j, 6 * ((L : ℝ) + 1) * r < |P a j - P b j|) :
    ∃ i < S.count, ¬ bad (S.center i) := by
  by_contra h
  push Not at h
  obtain ⟨j, hj⟩ := hsep
  have hrun := S.bad_run_displacement hr hsmall (u := 0) (v := S.count)
    (Nat.zero_le _) le_rfl (fun k _ hk => h k hk) j
  have hlast := S.step_displacement (i := S.count) le_rfl j
  rw [S.initial] at hrun
  rw [S.terminal] at hlast
  have htri := abs_sub_le (P a j) (P (S.time S.count) j) (P b j)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith

/-- Chord between successive retained good starts, after deleting the bad time run. -/
theorem MeshStops.gap_chord {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hsmall : BadComponentsSmall bad L) {u v : ℕ} (huv : u < v) (hv : v ≤ S.count)
    (hbad : ∀ k, u < k → k < v → bad (S.center k)) :
    ∀ j, |P (S.time u) j - P (S.time v) j| ≤ 6 * ((L : ℝ) + 1) * r := by
  intro j
  have hstep := S.step_displacement (i := u) (by omega) j
  have hrun := S.bad_run_displacement hr hsmall (u := u + 1) (v := v)
    huv hv (fun k hk hk' => hbad k (by omega) hk') j
  have htri := abs_sub_le (P (S.time u) j) (P (S.time (u + 1)) j) (P (S.time v) j)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith

/-- Initial chord, charged to the first good occurrence. -/
theorem MeshStops.initial_chord {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hsmall : BadComponentsSmall bad L) {v : ℕ} (hv : v < S.count)
    (hbad : ∀ k < v, bad (S.center k)) :
    ∀ j, |P a j - P (S.time v) j| ≤ 6 * ((L : ℝ) + 1) * r := by
  intro j
  have hrun := S.bad_run_displacement hr hsmall (u := 0) (v := v)
    (Nat.zero_le _) hv.le (fun k _ hk => hbad k hk) j
  rw [S.initial] at hrun
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith

/-- Final chord, including the terminal incomplete stopped segment. -/
theorem MeshStops.terminal_chord {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hsmall : BadComponentsSmall bad L) {u : ℕ} (hu : u < S.count)
    (hbad : ∀ k, u < k → k < S.count → bad (S.center k)) :
    ∀ j, |P (S.time u) j - P b j| ≤ 6 * ((L : ℝ) + 1) * r := by
  intro j
  have hstep := S.step_displacement (i := u) hu.le j
  have hrun := S.bad_run_displacement hr hsmall (u := u + 1) (v := S.count)
    hu le_rfl (fun k hk hk' => hbad k (by omega) hk') j
  have hlast := S.step_displacement (i := S.count) le_rfl j
  rw [S.terminal] at hlast
  have htri := abs_sub_le (P (S.time u) j) (P (S.time (u + 1)) j) (P b j)
  have htri' := abs_sub_le (P (S.time (u + 1)) j) (P (S.time S.count) j) (P b j)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith

/-- The retained, time-indexed good occurrences, with a terminal sentinel.
The straight chords run from the original start to `index 0`, then successively
from `index i` to `index (i+1)`. The sentinel is the original endpoint. -/
structure ErasedMeshChain {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) (bad : (Fin d → ℤ) → Prop) where
  count : ℕ
  count_pos : 0 < count
  index : ℕ → ℕ
  index_strict : StrictMonoOn index (Iio count)
  good : ∀ i < count, index i < S.count ∧ ¬ bad (S.center (index i))
  exhaustive : ∀ j < S.count, ¬ bad (S.center j) → ∃ i < count, index i = j
  terminal : index count = S.count + 1
  initial_bad : ∀ j < index 0, bad (S.center j)
  gap_bad : ∀ i < count, ∀ j, index i < j → j < index (i + 1) →
    j < S.count → bad (S.center j)
  index_step : ∀ i < count, index i < index (i + 1)

/-- Erasing the bad time runs retains each good occurrence exactly once,
including repeated visits to the same spatial vertex as separate occurrences. -/
theorem MeshStops.exists_erasedChain {P : ℝ → Rd d} {a b r : ℝ}
    (S : MeshStops P a b r) {bad : (Fin d → ℤ) → Prop}
    (hgood : ∃ i < S.count, ¬ bad (S.center i)) :
    Nonempty (ErasedMeshChain S bad) := by
  classical
  let G := (Finset.range S.count).filter fun i => ¬ bad (S.center i)
  have hG : ∀ j, j ∈ G ↔ j < S.count ∧ ¬ bad (S.center j) := by simp [G]
  have hGpos : 0 < G.card := Finset.card_pos.mpr (by
    obtain ⟨j, hj, hbad⟩ := hgood
    exact ⟨j, (hG j).mpr ⟨hj, hbad⟩⟩)
  let index : ℕ → ℕ := fun i =>
    if hi : i < G.card then G.orderEmbOfFin rfl ⟨i, hi⟩ else S.count + 1
  have hindex : ∀ i (hi : i < G.card), index i = G.orderEmbOfFin rfl ⟨i, hi⟩ :=
    fun i hi => dite_eq_left hi
  have hmem : ∀ i < G.card, index i ∈ G := by
    intro i hi
    rw [hindex i hi]
    exact G.orderEmbOfFin_mem rfl _
  have hstrict : StrictMonoOn index (Iio G.card) := by
    intro i hi j hj hij
    rw [hindex i hi, hindex j hj]
    exact (G.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin G.card) < ⟨j, hj⟩ from hij)
  have hex : ∀ j ∈ G, ∃ i < G.card, index i = j := by
    intro j hj
    let i := (G.orderIsoOfFin rfl).symm ⟨j, hj⟩
    refine ⟨i.val, i.isLt, ?_⟩
    rw [hindex i.val i.isLt]
    exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
  have hterminal : index G.card = S.count + 1 := dite_eq_right (lt_irrefl _)
  refine ⟨⟨G.card, hGpos, index, hstrict, fun i hi => (hG _).mp (hmem i hi),
    fun j hj hbad => hex j ((hG j).mpr ⟨hj, hbad⟩), hterminal, ?_, ?_, ?_⟩⟩
  · intro j hj
    by_contra hb
    have hjcount : j < S.count := hj.trans ((hG _).mp (hmem 0 hGpos)).1
    obtain ⟨i, hi, he⟩ := hex j ((hG j).mpr ⟨hjcount, hb⟩)
    rcases i.eq_zero_or_pos with rfl | hi0
    · omega
    · have := hstrict hGpos hi hi0
      omega
  · intro i hi j hij hjnext hjcount
    by_contra hb
    obtain ⟨t, ht, he⟩ := hex j ((hG j).mpr ⟨hjcount, hb⟩)
    have hit : i < t := by
      by_contra h
      have hle : index t ≤ index i := hstrict.monotoneOn ht hi (by omega)
      omega
    by_cases hi1 : i + 1 < G.card
    · have hti : t < i + 1 := by
        by_contra h
        have hle : index (i + 1) ≤ index t := hstrict.monotoneOn hi1 ht (by omega)
        omega
      omega
    · omega
  · intro i hi
    by_cases hi1 : i + 1 < G.card
    · exact hstrict hi hi1 (Nat.lt_succ_self i)
    · have he : i + 1 = G.card := by omega
      rw [he, hterminal]
      exact ((hG _).mp (hmem i hi)).1.trans (Nat.lt_succ_self _)

/-- The initial and outgoing erased chords obey exactly the constant in SV-04.5. -/
theorem ErasedMeshChain.chord_bounds {P : ℝ → Rd d} {a b r : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r) {L : ℕ}
    (hsmall : BadComponentsSmall bad L) :
    (∀ j, |P a j - P (S.time (C.index 0)) j| ≤ 6 * ((L : ℝ) + 1) * r) ∧
    (∀ i < C.count, ∀ j,
      |P (S.time (C.index i)) j - P (S.time (C.index (i + 1))) j| ≤
        6 * ((L : ℝ) + 1) * r) := by
  constructor
  · exact S.initial_chord hr hsmall (C.good 0 C.count_pos).1 C.initial_bad
  · intro i hi
    by_cases hi1 : i + 1 < C.count
    · exact S.gap_chord hr hsmall (C.index_step i hi) (C.good (i + 1) hi1).1.le
        (fun k hk hk' => C.gap_bad i hi k hk hk' (hk'.trans (C.good (i + 1) hi1).1))
    · have he : i + 1 = C.count := by omega
      rw [he, C.terminal, S.terminal]
      exact S.terminal_chord hr hsmall (C.good i hi).1
        (fun k hk hk' => C.gap_bad i hi k hk (by rw [he, C.terminal]; omega) hk')

/-- The initial chord is charged to occurrence zero, and outgoing chord `i+1`
to occurrence `i`. Thus only occurrence zero can receive two charges. -/
theorem erased_charge_at_most_two {n : ℕ} (_hn : 0 < n) (i : Fin n) :
    ((Finset.range (n + 1)).filter fun j => (if j = 0 then 0 else j - 1) = i.val).card ≤ 2 := by
  have hsub : ((Finset.range (n + 1)).filter fun j =>
      (if j = 0 then 0 else j - 1) = i.val) ⊆ {0, i.val + 1} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      simp only [ite_eq_right hj0] at hj
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))

/-- SV-04.5: the actual erased polygonal chain in the convex constraint, with
finite completed stops, retained good occurrences and the stated chord bounds.
The charge fibers are bounded in `erased_charge_at_most_two`. -/
theorem exists_erasedPolygon {P : ℝ → Rd d} {a b r : ℝ}
    (hr : 0 < r) (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) (hPΩ : MapsTo P (Icc a b) Ω)
    {bad : (Fin d → ℤ) → Prop} {L : ℕ} (hsmall : BadComponentsSmall bad L)
    (hsep : ∃ j, 6 * ((L : ℝ) + 1) * r < |P a j - P b j|) :
    ∃ (S : MeshStops P a b r) (C : ErasedMeshChain S bad),
      (∀ j, |P a j - P (S.time (C.index 0)) j| ≤ 6 * ((L : ℝ) + 1) * r) ∧
      (∀ i < C.count, ∀ j,
        |P (S.time (C.index i)) j - P (S.time (C.index (i + 1))) j| ≤
          6 * ((L : ℝ) + 1) * r) ∧
      MapsTo (segPath (P a) (P (S.time (C.index 0)))) (Icc 0 1) Ω ∧
      (∀ i < C.count, MapsTo
        (segPath (P (S.time (C.index i))) (P (S.time (C.index (i + 1)))))
        (Icc 0 1) Ω) := by
  obtain ⟨S⟩ := exists_meshStops hr hab hP
  obtain ⟨C⟩ := S.exists_erasedChain (S.exists_good hr hsmall hsep)
  have hretained : ∀ i ≤ C.count, P (S.time (C.index i)) ∈ Ω := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [C.terminal, S.terminal]
      exact hPΩ (right_mem_Icc.mpr hab)
    · exact hPΩ (S.time_mem _ (by have := (C.good i hi).1; omega))
  exact ⟨S, C, (C.chord_bounds hr hsmall).1, (C.chord_bounds hr hsmall).2,
    mapsTo_segPath hΩ (hPΩ (left_mem_Icc.mpr hab)) (hretained 0 (Nat.zero_le _)),
    fun i hi => mapsTo_segPath hΩ (hretained i hi.le) (hretained (i + 1) hi)⟩

end S04
end PositiveQMetric
