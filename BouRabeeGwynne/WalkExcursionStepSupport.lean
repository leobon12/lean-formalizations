import BouRabeeGwynne.WalkEdgeSupport
import BouRabeeGwynne.WalkSkeletonLaw

/-! The spatial step bound is a measurable property of the actual rich
excursion sequence, so it passes to the coupling's walk marginal directly. -/

open MeasureTheory ProbabilityTheory Set

namespace BouRabeeGwynne

def walkExcursionStepsBound {d : ℕ} (ε : ℝ) : Set (ℕ → Bool × ClockedWalkExcursion d) :=
  {e | ∀ i k, dist ((e i).2.2 k) ((e i).2.2 (k + 1)) ≤ ε}

lemma measurableSet_walkExcursionStepsBound {d : ℕ} (ε : ℝ) :
    MeasurableSet (walkExcursionStepsBound (d := d) ε) := by
  simp only [walkExcursionStepsBound, Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_le
    (((measurable_pi_apply k).comp (measurable_pi_apply i).snd.snd).dist
      ((measurable_pi_apply (k + 1)).comp (measurable_pi_apply i).snd.snd)) measurable_const

namespace FiniteConductanceNetwork

lemma clockedWalkSegment_step_dist_le {d : ℕ} {V : Type*} (pos : V → Euc d)
    (ω : ℕ → V) {ε : ℝ} (hstep : ∀ k, dist (pos (ω k)) (pos (ω (k + 1))) ≤ ε)
    (a b k : ℕ) :
    dist ((clockedWalkSegment pos ω a b).2 k)
      ((clockedWalkSegment pos ω a b).2 (k + 1)) ≤ ε := by
  by_cases hk : k < b - a
  · simpa only [clockedWalkSegment, min_eq_left hk.le,
      min_eq_left (Nat.succ_le_of_lt hk), Nat.add_assoc] using hstep (a + k)
  · have hbk : b - a ≤ k := Nat.le_of_not_gt hk
    simp only [clockedWalkSegment, min_eq_right hbk,
      min_eq_right (hbk.trans (Nat.le_succ k)), dist_self]
    exact dist_nonneg.trans (hstep 0)

variable {d : ℕ} {V J : Type*} [Fintype V] [MeasurableSpace V]
  [MeasurableSingletonClass V] [Countable J]
  [MeasurableSpace (Option J)] [MeasurableSingletonClass (Option J)]

lemma actualWalkStage_step_dist_le (pos : V → Euc d) (B : J → Set V)
    (initial : J) (select : ℕ → V → Option J) (ω : ℕ → V) (n : ℕ)
    (hfinite : (actualWalkStage pos B initial select n ω).1 ≠ ⊤)
    {ε : ℝ} (hstep : ∀ k, dist (pos (ω k)) (pos (ω (k + 1))) ≤ ε) (k : ℕ) :
    dist ((actualWalkStage pos B initial select n ω).2.2.2 k)
      ((actualWalkStage pos B initial select n ω).2.2.2 (k + 1)) ≤ ε := by
  cases n with
  | zero =>
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfinite
    rw [actualWalkStage_zero_segment pos B initial select ω m hm.symm]
    exact clockedWalkSegment_step_dist_le pos ω hstep 0 m k
  | succ n =>
    have hprevious : (actualWalkStage pos B initial select n ω).1 ≠ ⊤ :=
      ne_top_of_le_ne_top hfinite
        (actualWalkStage_clock_mono pos B initial select ω (Nat.le_succ n))
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hprevious
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfinite
    rw [actualWalkStage_succ_segment pos B initial select n ω a b ha.symm hb.symm]
    exact clockedWalkSegment_step_dist_le pos ω hstep a b k

theorem trajectoryLaw_map_ae_excursionStepsBound (N : FiniteConductanceNetwork V)
    (pos : V → Euc d) {A : Set V} (B : J → Set V) (hBA : ∀ j, B j ⊆ A)
    (hA : ∀ v ∈ A, 0 < N.totalConductance v) (haccess : N.BoundaryAccessible A)
    (initial : J) (select : ℕ → Euc d → Option J) (v : V) {ε : ℝ}
    (hsteps : ∀ᵐ ω ∂N.trajectoryLaw A hA v, ∀ k,
      dist (pos (ω k)) (pos (ω (k + 1))) ≤ ε) :
    ∀ᵐ e ∂(N.trajectoryLaw A hA v).map (actualWalkExcursionSequence pos B initial select),
      e ∈ walkExcursionStepsBound ε := by
  apply (ae_map_iff (measurable_actualWalkExcursionSequence pos B initial select).aemeasurable
    (measurableSet_walkExcursionStepsBound ε)).mpr
  filter_upwards [hsteps, N.actualWalkStage_ae_all_clocks_finite pos B hBA hA haccess initial
    (fun i v => select i (pos v)) v] with ω hω hfinite
  intro i k
  exact actualWalkStage_step_dist_le pos B initial (fun i v => select i (pos v))
    ω i (hfinite i) hω k

end FiniteConductanceNetwork
end BouRabeeGwynne
