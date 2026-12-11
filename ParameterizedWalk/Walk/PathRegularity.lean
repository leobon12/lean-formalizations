import ParameterizedWalk.Walk.PathEvents
import ParameterizedWalk.Walk.TimeSum

/-!
# [GS25, Lemmas 3.11–3.13] for every reflected walk with `∑ π/w < ∞`

The dyadic events of `Walk/PathEvents.lean` hold almost surely for the construction of [GS25]; they are measurable, so by uniqueness in
law they hold almost surely for every reflected walk. With the deterministic consequences of `Walk/PathEvents.lean` this gives:

* `ae_avoidsFiniteSetsNearInfinityTimes`: [GS25, Lemma 3.11(2)];
* `ae_altCount_bounded`: the number of passages from a vertex is bounded on the dyadic grids, the content of [GS25, Lemma 3.11(1)];
* `ae_exists_mem_Icc_of_separates`: [GS25, Lemma 3.12];
* `ae_leftVertexConstant`: [GS25, Lemma 3.13] for a locally finite graph;
* `ae_hasCompleteHoldingIntervals`, `ae_holdingIntervalsChain`: requests Q61, Q62 (R1, and the chain part of R2) of PW-WP4A.

The proofs of Lemmas 3.11, 3.12 on the construction use the level-`N` chain directly: the transitions of `Yᴺ` have positive
probability, so they are carried by paths of the graph (`exists_walk_of_transProb_pos`), and no strong Markov property is needed.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

universe u

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.IndexSet ReflectedWalk.MarkovChain

section Step

/-- Almost surely all transitions of a Markov chain have positive probability. -/
theorem chainLaw_ae_step_pos {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] (z : S) : ∀ᵐ ω ∂chainLaw κ z, ∀ j, κ (ω j) {ω (j + 1)} ≠ 0 := by
  rw [ae_all_iff]
  intro j
  set bad : Set (ℕ → S) := {p | κ (p 0) {p 1} = 0} with hbad
  have hbadm : MeasurableSet bad := by
    have hf : Measurable fun p : ℕ → S => κ (p 0) {p 1} := by
      have h : Measurable fun q : S × S => κ q.1 {q.2} := measurable_of_countable _
      have h2 : Measurable fun p : ℕ → S => (p 0, p 1) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      exact h.comp h2
    exact hf (measurableSet_singleton 0)
  set F : (ℕ → S) → ℝ := bad.indicator fun _ => 1 with hF
  have hFm : Measurable F := measurable_const.indicator hbadm
  have hFbd : ∀ p, |F p| ≤ 1 := fun p => by
    by_cases hp : p ∈ bad <;> simp [hF, hp]
  have hF0 : ∀ y, ∫ p, F p ∂chainLaw κ y = 0 := by
    intro y
    set N : Set S := {u | κ y {u} = 0} with hN
    have hNnull : κ y N = 0 := by
      rw [← Set.biUnion_of_singleton N]
      exact (measure_biUnion_null_iff (Set.to_countable N)).2 fun u hu => hu
    have hmap : ∀ᵐ u ∂(chainLaw κ y).map (fun p => p 1), u ∉ N := by
      rw [chainLaw_marginal_one]
      exact measure_eq_zero_iff_ae_notMem.1 hNnull
    have hae1 := ae_of_ae_map (measurable_pi_apply 1).aemeasurable hmap
    have hae : F =ᵐ[chainLaw κ y] 0 := by
      filter_upwards [chainLaw_ae_start κ y, hae1] with p hp0 hp1
      have : p ∉ bad := by
        simp only [hbad, mem_ofPred_eq, hp0]
        exact hp1
      simp [hF, this]
    rw [integral_congr_ae hae]
    simp
  have hzero : ∫ ω, F (walkShift j ω) ∂chainLaw κ z = 0 := by
    rw [integral_walkShift κ z j hFm 1 hFbd]
    simp [hF0]
  have hint : Integrable (fun ω => F (walkShift j ω)) (chainLaw κ z) :=
    integrable_of_bounded _ (hFm.comp (measurable_walkShift j)).aestronglyMeasurable 1 fun ω => hFbd _
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => by
    show 0 ≤ F (walkShift j ω)
    by_cases hp : walkShift j ω ∈ bad <;> simp [hF, hp]) hint).1 hzero
  filter_upwards [h0] with ω hω hne
  have : walkShift j ω ∈ bad := by
    simp only [hbad, mem_ofPred_eq, walkShift_apply, add_zero]
    exact hne
  have hone : F (walkShift j ω) = 1 := by simp [hF, this]
  have hzero' : F (walkShift j ω) = 0 := hω
  rw [hone] at hzero'
  exact one_ne_zero hzero'

variable {V : Type*} {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)

/-- A transition of `Yⁿ` with positive probability is carried by a path of the graph which avoids a given subset of `S`, unless an
end point is in that subset. For `a ∉ S` this says that the harmonic measure `hm^a_S(b)` vanishes when `S ∖ {b}` separates `a` from
`b`. -/
theorem exists_walk_of_transProb_pos [Nontrivial V] {S T : Finset V} (hS : S.Nonempty) (hTS : T ⊆ S) {a b : V}
    (hpos : 0 < G.transProb hG S a b) (ha : a ∉ T) (hb : b ∉ T) :
    ∃ w : G.toSimpleGraph.Walk a b, ∀ z ∈ w.support, z ∉ T := by
  by_cases haS : a ∈ S
  · rw [G.transProb_of_mem hG haS] at hpos
    have hπ : 0 ≤ G.pi a := G.pi_nonneg a
    have hc : G.toSimpleGraph.Adj a b := by
      by_contra hc
      have hc0 : G.c a b = 0 := le_antisymm (not_lt.mp hc) (G.c_nonneg a b)
      simp [hc0] at hpos
    refine ⟨SimpleGraph.Walk.cons hc SimpleGraph.Walk.nil, fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  by_cases hbS : b ∈ S
  swap
  · rw [G.transProb_of_not_mem_of_not_mem hG haS hbS] at hpos
    exact absurd hpos (lt_irrefl _)
  rw [G.transProb_of_not_mem_of_mem hG haS hbS] at hpos
  by_contra hno
  push Not at hno
  -- `S ∖ {b}` separates `a` from `b`, so the minimiser equal to `1` on `S ∖ {b}` and `0` at `b` equals `1` at `a`
  set A : Set V := ↑(S.erase b) with hA
  set φ : V → ℝ := fun z => if z ∈ S.erase b then 1 else 0 with hφ
  have hset : A ∪ {b} = (↑S : Set V) := by
    ext z
    simp only [hA, mem_union, Finset.mem_coe, Finset.mem_erase, mem_singleton_iff]
    constructor
    · rintro (⟨-, h⟩ | rfl)
      · exact h
      · exact hbS
    · intro h
      by_cases hzb : z = b
      · exact Or.inr hzb
      · exact Or.inl ⟨hzb, h⟩
  have hu : IsKilledMinimizer G (fun _ => 0) (A ∪ {b}) φ (G.energyMin hG S φ) := by
    rw [hset]
    exact isKilledMinimizer_energyMin hG hS φ
  have hone : G.energyMin hG S φ a = 1 := by
    refine IsKilledMinimizer.eq_one_of_separates (A := A) (B' := {b}) hG
      (fun h => haS (Finset.mem_of_mem_erase (Finset.mem_coe.mp h)))
      (fun y hy w => ?_) ⟨b, Or.inr rfl⟩ (fun y hy => if_pos (Finset.mem_coe.mp hy)) hu
    obtain rfl : y = b := hy
    obtain ⟨z, hz, hzT⟩ := hno w
    refine ⟨z, hz, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun e => hb (e ▸ hzT), hTS hzT⟩)⟩
  rw [G.energyMin_eq_sum_harmonicMeasure hG hS] at hone
  have hsplit : ∑ y ∈ S, φ y * G.harmonicMeasure hG S a y = ∑ y ∈ S.erase b, G.harmonicMeasure hG S a y := by
    have hφb : φ b = 0 := if_neg (by simp)
    rw [← Finset.sum_erase (a := b) S (by rw [hφb, zero_mul])]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [show φ y = 1 from if_pos hy, one_mul]
  have htot := G.sum_harmonicMeasure hG hS a
  rw [← Finset.add_sum_erase S _ hbS] at htot
  rw [hsplit] at hone
  linarith

end Step

section Deterministic

variable {V : Type u} {Gs : ℕ → Set V} {Y : ℕ → ℕ → V} {w : V → ℝ} {e : (ℕ →₀ ℕ) → ℝ}

/-- The hypotheses on one sample. -/
structure GoodSample (Gs : ℕ → Set V) (Y : ℕ → ℕ → V) (w : V → ℝ) (e : (ℕ →₀ ℕ) → ℝ) (G : ConductanceGraph V) : Prop where
  consistent : Consistent Gs Y
  mono : Monotone Gs
  cover : ∀ x, ∃ n, x ∈ Gs n
  summable : HoldingTimesSummable Gs Y w e
  pos : ∀ a, 0 < e a
  rate : ∀ x, 0 < w x
  noSelf : ∀ i j, Y i j ∈ Gs i → Y i (j + 1) ≠ Y i j
  path : ∀ i j (T : Finset V), (↑T : Set V) ⊆ Gs i → Y i j ∉ T → Y i (j + 1) ∉ T →
    ∃ q : G.toSimpleGraph.Walk (Y i j) (Y i (j + 1)), ∀ z ∈ q.support, z ∉ T

variable {G : ConductanceGraph V} (h : GoodSample Gs Y w e G)
include h

lemma GoodSample.exists_inInterval {t : ℝ≥0} {v : V} (ht : X Gs Y w e t = some v) :
    ∃ η, InInterval Gs Y w e η t ∧ Yxi Gs Y η = v := by
  obtain ⟨η, hη⟩ : ∃ η, InInterval Gs Y w e η t := by
    by_contra hcon
    rw [(X_eq_none_iff Gs Y w e t).mpr hcon] at ht
    exact absurd ht (by simp)
  refine ⟨η, hη, ?_⟩
  rw [h.consistent.X_eq_of_inInterval Gs Y w e h.mono h.cover hη] at ht
  exact Option.some.inj ht

lemma GoodSample.X_of_inInterval {η : ℕ →₀ ℕ} {t : ℝ≥0} (ht : InInterval Gs Y w e η t) :
    X Gs Y w e t = some (Yxi Gs Y η) :=
  h.consistent.X_eq_of_inInterval Gs Y w e h.mono h.cover ht

lemma GoodSample.tau_lt_succ {η : ℕ →₀ ℕ} (hη : Realized Gs Y η) : tau Gs Y w e η < tau Gs Y w e (succ Gs Y η) := by
  rw [PathProperties.tau_succ Gs Y w e h.consistent h.mono h.cover hη]
  exact ENNReal.lt_add_right (h.summable.2 η hη).ne (Existence.holding_pos Gs Y w e h.rate (h.pos _)).ne'

lemma GoodSample.tau_ne_top {η : ℕ →₀ ℕ} (hη : Realized Gs Y η) : tau Gs Y w e η ≠ ⊤ := (h.summable.2 η hη).ne

lemma GoodSample.realized_succ {η : ℕ →₀ ℕ} (hη : Realized Gs Y η) : Realized Gs Y (succ Gs Y η) :=
  (h.consistent.succ_spec Gs Y h.mono h.cover hη).1

/-- A dyadic time in a holding interval. -/
lemma GoodSample.exists_dyadic_mem {η : ℕ →₀ ℕ} (hη : Realized Gs Y η) :
    ∃ k j, tau Gs Y w e η < dyadicTime k j ∧ ((dyadicTime k j : ℝ≥0) : ℝ≥0∞) < tau Gs Y w e (succ Gs Y η) := by
  have h1 := h.tau_lt_succ hη
  have h2 := h.tau_ne_top (h.realized_succ hη)
  have h3 := h.tau_ne_top hη
  have hlt : (tau Gs Y w e η).toNNReal < (tau Gs Y w e (succ Gs Y η)).toNNReal := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h2, ENNReal.coe_toNNReal h3]
    exact h1
  obtain ⟨k, j, h4, h5⟩ := exists_dyadicTime_mem_Ioo hlt
  refine ⟨k, j, ?_, ?_⟩
  · rw [← ENNReal.coe_toNNReal h3]
    exact ENNReal.coe_lt_coe.2 h4
  · rw [← ENNReal.coe_toNNReal h2]
    exact ENNReal.coe_lt_coe.2 h5

/-- Consecutive elements of `Ξ` carry different vertices. -/
lemma GoodSample.Yxi_succ_ne {η : ℕ →₀ ℕ} (hη : Realized Gs Y η) : Yxi Gs Y (succ Gs Y η) ≠ Yxi Gs Y η := by
  have hx := exists_level_le_mem Gs Y h.mono h.cover η
  have hspec := Classical.choose_spec hx
  set m := Classical.choose hx with hm
  have hrep : addr Gs Y m (tm Gs Y m η) = η := addr_tm_of_level_le Gs Y hη hspec.1
  have hsucc : succ Gs Y η = addr Gs Y m (tm Gs Y m η + 1) := by
    unfold succ
    rw [dif_pos hx]
    rfl
  have hv : Yxi Gs Y η = Y m (tm Gs Y m η) := by
    conv_lhs => rw [← hrep]
    exact h.consistent.Yxi_addr Gs Y m _
  rw [hsucc, h.consistent.Yxi_addr Gs Y m, hv]
  refine h.noSelf m _ ?_
  rw [← hv]
  exact hspec.2

/-- **The event of exits, on the construction.** -/
theorem GoodSample.mem_exitEvent : (fun t => X Gs Y w e t) ∈ exitEvent := by
  intro k j v hq
  obtain ⟨η, hη, hηv⟩ := h.exists_inInterval hq
  have hη₁ := h.realized_succ hη.1
  refine ⟨Yxi Gs Y (succ Gs Y η), hηv ▸ h.Yxi_succ_ne hη.1, ?_⟩
  obtain ⟨k', j', hr1, hr2⟩ := h.exists_dyadic_mem hη₁
  have hqr : dyadicTime k j < dyadicTime k' j' := by
    rw [← ENNReal.coe_lt_coe]
    exact hη.2.2.trans hr1
  refine ⟨k', j', hqr, h.X_of_inInterval ⟨hη₁, hr1.le, hr2⟩, ?_⟩
  have hval : ∀ k₁ j₁, dyadicTime k j ≤ dyadicTime k₁ j₁ → dyadicTime k₁ j₁ ≤ dyadicTime k' j' →
      (((dyadicTime k₁ j₁ : ℝ≥0) : ℝ≥0∞) < tau Gs Y w e (succ Gs Y η) →
        X Gs Y w e (dyadicTime k₁ j₁) = some v) ∧
      (tau Gs Y w e (succ Gs Y η) ≤ ((dyadicTime k₁ j₁ : ℝ≥0) : ℝ≥0∞) →
        X Gs Y w e (dyadicTime k₁ j₁) = some (Yxi Gs Y (succ Gs Y η))) := by
    intro k₁ j₁ h1 h2
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · rw [← hηv]
      exact h.X_of_inInterval ⟨hη.1, hη.2.1.trans (ENNReal.coe_le_coe.2 h1), hlt⟩
    · exact h.X_of_inInterval ⟨hη₁, hge, lt_of_le_of_lt (ENNReal.coe_le_coe.2 h2) hr2⟩
  intro k₁ j₁ k₂ j₂ h1 h12 h2
  have hne : v ≠ Yxi Gs Y (succ Gs Y η) := by
    rw [← hηv]
    exact (h.Yxi_succ_ne hη.1).symm
  refine ⟨?_, fun hw => ?_⟩
  · rcases lt_or_ge ((dyadicTime k₁ j₁ : ℝ≥0) : ℝ≥0∞) (tau Gs Y w e (succ Gs Y η)) with hlt | hge
    · exact Or.inl ((hval k₁ j₁ h1 (h12.trans h2)).1 hlt)
    · exact Or.inr ((hval k₁ j₁ h1 (h12.trans h2)).2 hge)
  · have hge : tau Gs Y w e (succ Gs Y η) ≤ ((dyadicTime k₁ j₁ : ℝ≥0) : ℝ≥0∞) := by
      by_contra hlt
      have := (hval k₁ j₁ h1 (h12.trans h2)).1 (not_le.mp hlt)
      have hw' : X Gs Y w e (dyadicTime k₁ j₁) = some (Yxi Gs Y (succ Gs Y η)) := hw
      rw [this] at hw'
      exact hne (Option.some.inj hw')
    exact (hval k₂ j₂ (h1.trans h12) h2).2 (hge.trans (ENNReal.coe_le_coe.2 h12))

/-- **The bound of the number of passages, on the construction**, [GS25, Lemma 3.11(1)]: a passage at level `k` from `y` before the
horizon `n` determines the visit to `y` in whose holding interval it lies. -/
theorem GoodSample.mem_altEvent : (fun t => X Gs Y w e t) ∈ altEvent := by
  intro y n
  obtain ⟨K, hK⟩ := PathProperties.exists_lt_tau_addr_zero Gs Y w e h.summable.1 (s := (n : ℝ≥0∞)) (by simp)
  have hfin := finite_visits Gs Y h.consistent h.mono h.cover K y
  refine ⟨hfin.toFinset.card, fun k => ?_⟩
  set P : Finset ℕ := (Finset.range (n * 2 ^ k)).filter fun j =>
    X Gs Y w e (dyadicTime k j) = some y ∧ X Gs Y w e (dyadicTime k (j + 1)) ≠ some y with hP
  have hlabel : ∀ j ∈ P, ∃ η, InInterval Gs Y w e η (dyadicTime k j) ∧ Yxi Gs Y η = y := fun j hj =>
    h.exists_inInterval (Finset.mem_filter.mp hj).2.1
  choose! lab hlab using hlabel
  refine Finset.card_le_card_of_injOn lab (fun j hj => ?_) (fun i hi j hj hij => ?_)
  · obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    obtain ⟨hη, hηv⟩ := hlab j (Finset.mem_coe.mp hj)
    refine Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ⟨⟨hη.1, ?_⟩, hηv⟩)
    by_contra hge
    have hle := tau_mono Gs Y w e (not_lt.mp hge)
    have hlt : dyadicTime k j < (n : ℝ≥0) := by
      have := dyadicTime_lt_iff (k := k) (i := j) (j := n * 2 ^ k)
      have h2 : dyadicTime k (n * 2 ^ k) = n := by
        simp only [dyadicTime]
        push_cast
        field_simp
      rw [← h2]
      exact this.2 (Finset.mem_range.mp hj1)
    have hcon : tau Gs Y w e (addr Gs Y 0 K) ≤ ((dyadicTime k j : ℝ≥0) : ℝ≥0∞) := hle.trans hη.2.1
    have hcon2 : (n : ℝ≥0∞) < ((n : ℝ≥0) : ℝ≥0∞) := by
      calc (n : ℝ≥0∞) < tau Gs Y w e (addr Gs Y 0 K) := hK
        _ ≤ ((dyadicTime k j : ℝ≥0) : ℝ≥0∞) := hcon
        _ ≤ ((n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hlt.le
    simp at hcon2
  · have hP' : ∀ l, l ∈ (↑((Finset.range (n * 2 ^ k)).filter fun j =>
        (fun t => X Gs Y w e t) (dyadicTime k j) = some y ∧
          (fun t => X Gs Y w e t) (dyadicTime k (j + 1)) ≠ some y) : Set ℕ) → l ∈ P := fun l hl => Finset.mem_coe.mp hl
    have hmain : ∀ i j, i ∈ P → j ∈ P → i < j → lab i ≠ lab j := by
      intro i j hi hj hlt hij
      obtain ⟨-, -, hj3⟩ := Finset.mem_filter.mp hi
      obtain ⟨hη, hηv⟩ := hlab i hi
      obtain ⟨hη', -⟩ := hlab j hj
      rw [← hij] at hη'
      have hin : InInterval Gs Y w e (lab i) (dyadicTime k (i + 1)) := by
        refine ⟨hη.1, hη.2.1.trans (ENNReal.coe_le_coe.2 (dyadicTime_le_iff.2 (Nat.le_succ i))), ?_⟩
        exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyadicTime_le_iff.2 hlt)) hη'.2.2
      refine hj3 ?_
      rw [h.X_of_inInterval hin, hηv]
    rcases lt_trichotomy i j with hlt | heq | hlt
    · exact absurd hij (hmain i j (hP' i hi) (hP' j hj) hlt)
    · exact heq
    · exact absurd hij.symm (hmain j i (hP' j hj) (hP' i hi) hlt)

/-- **[GS25, Lemma 3.12] on the construction**, at dyadic times. -/
theorem GoodSample.mem_sepEvent : (fun t => X Gs Y w e t) ∈ sepEvent G := by
  intro k j k' j' x y S hqq hS hx hy
  obtain ⟨ξ, hξ, hξv⟩ := h.exists_inInterval hx
  obtain ⟨η, hη, hηv⟩ := h.exists_inInterval hy
  have hle : toLex ξ ≤ toLex η := by
    by_contra hlt
    have h1 := h.consistent.tau_succ_le Gs Y w e h.mono h.cover hη.1 hξ.1 (not_le.mp hlt)
    have h2 : tau Gs Y w e (succ Gs Y η) ≤ ((dyadicTime k' j' : ℝ≥0) : ℝ≥0∞) :=
      (h1.trans hξ.2.1).trans (ENNReal.coe_le_coe.2 hqq.le)
    exact absurd (lt_of_lt_of_le hη.2.2 h2) (lt_irrefl _)
  -- a level containing `S`, `x`, `y`
  obtain ⟨N, hNS, hNx, hNy⟩ : ∃ N, (↑S : Set V) ⊆ Gs N ∧ x ∈ Gs N ∧ y ∈ Gs N := by
    choose g hg using h.cover
    refine ⟨(S.sup g) ⊔ g x ⊔ g y, fun z hz => ?_, ?_, ?_⟩
    · exact h.mono (le_sup_of_le_left (le_sup_of_le_left (Finset.le_sup (Finset.mem_coe.mp hz)))) (hg z)
    · exact h.mono (le_sup_of_le_left le_sup_right) (hg x)
    · exact h.mono le_sup_right (hg y)
  obtain ⟨a, ha⟩ := h.consistent.exists_addr_eq_of_mem Gs Y h.mono hξ.1 (by rw [hξv]; exact hNx)
  obtain ⟨b, hb⟩ := h.consistent.exists_addr_eq_of_mem Gs Y h.mono hη.1 (by rw [hηv]; exact hNy)
  have hab : a ≤ b := (addr_le_addr_iff Gs Y).1 (by rw [ha, hb]; exact hle)
  have hYa : Y N a = x := by rw [← h.consistent.Yxi_addr Gs Y N a, ha, hξv]
  have hYb : Y N b = y := by rw [← h.consistent.Yxi_addr Gs Y N b, hb, hηv]
  -- the level-`N` path between `a` and `b` meets `S`
  obtain ⟨i, hai, hib, hiS⟩ : ∃ i, a ≤ i ∧ i ≤ b ∧ Y N i ∈ S := by
    by_contra hno
    push Not at hno
    subst hYa
    subst hYb
    have hwalk : ∀ l, a ≤ l → l ≤ b → ∃ q : G.toSimpleGraph.Walk (Y N a) (Y N l), ∀ z ∈ q.support, z ∉ S := by
      intro l hal
      induction l, hal using Nat.le_induction with
      | base =>
        intro _
        refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rw [hz]
        exact hno a le_rfl hab
      | succ l hal ih =>
        intro hlb
        obtain ⟨q, hq⟩ := ih (by omega)
        obtain ⟨q', hq'⟩ := h.path N l S hNS (hno l hal (by omega)) (hno (l + 1) (by omega) hlb)
        refine ⟨q.append q', fun z hz => ?_⟩
        rcases SimpleGraph.Walk.mem_support_append_iff q q' |>.1 hz with hz | hz
        · exact hq z hz
        · exact hq' z hz
    obtain ⟨q, hq⟩ := hwalk b hab le_rfl
    obtain ⟨z, hz, hzS⟩ := hS q
    exact hq z hz hzS
  set ζ := addr Gs Y N i with hζ
  have hζr : Realized Gs Y ζ := realized_addr Gs Y N i
  have hval : ∀ (t : ℝ≥0), InInterval Gs Y w e ζ t → X Gs Y w e t ∈ some '' (↑S : Set V) := fun t ht => by
    rw [h.X_of_inInterval ht, hζ, h.consistent.Yxi_addr Gs Y N i]
    exact ⟨_, Finset.mem_coe.mpr hiS, rfl⟩
  rcases hai.eq_or_lt with rfl | hlt1
  · exact ⟨k, j, le_rfl, hqq.le, hval _ (by rw [hζ, ha]; exact hξ)⟩
  rcases hib.eq_or_lt with rfl | hlt2
  · exact ⟨k', j', hqq.le, le_rfl, hval _ (by rw [hζ, hb]; exact hη)⟩
  have hξζ : toLex ξ < toLex ζ := by
    rw [← ha, hζ]
    exact (addr_lt_addr_iff Gs Y).2 hlt1
  have hζη : toLex ζ < toLex η := by
    rw [← hb, hζ]
    exact (addr_lt_addr_iff Gs Y).2 hlt2
  obtain ⟨k₁, j₁, hu1, hu2⟩ := h.exists_dyadic_mem hζr
  have hup : ((dyadicTime k₁ j₁ : ℝ≥0) : ℝ≥0∞) < tau Gs Y w e η :=
    lt_of_lt_of_le hu2 (h.consistent.tau_succ_le Gs Y w e h.mono h.cover hζr hη.1 hζη)
  have hlo : ((dyadicTime k j : ℝ≥0) : ℝ≥0∞) < tau Gs Y w e ζ :=
    lt_of_lt_of_le hξ.2.2 (h.consistent.tau_succ_le Gs Y w e h.mono h.cover hξ.1 hζr hξζ)
  refine ⟨k₁, j₁, ENNReal.coe_le_coe.1 (hlo.trans hu1).le, ENNReal.coe_le_coe.1 (hup.le.trans hη.2.1), ?_⟩
  exact hval _ ⟨hζr, hu1.le, hu2⟩

end Deterministic

section Construction

variable {V : Type u} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} (E : G.Exhaustion) (hG : G.toSimpleGraph.Connected) {w : V → ℝ}

/-- Almost surely a sample of the construction of [GS25] is good. -/
theorem ae_goodSample (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x) (z : V) :
    ∀ᵐ p ∂Existence.sampleLaw E hG z, p.1 0 0 = z ∧ GoodSample (E.levelSets (E.nz z)) p.1 w p.2 G := by
  set n₀ := E.nz z with hn₀
  have hstep : ∀ᵐ p ∂Existence.sampleLaw E hG z, ∀ i j,
      0 < G.transProb hG (E.Gsub (n₀ + i)) (p.1 i j) (p.1 i (j + 1)) := by
    rw [ae_all_iff]
    intro i
    refine Existence.sampleLaw_ae_level E hG (q := fun r => ∀ j,
      0 < G.transProb hG (E.Gsub (n₀ + i)) (r j) (r (j + 1))) i ?_
    filter_upwards [chainLaw_ae_step_pos (E.stepKernel hG (n₀ + i)) z] with q hq j
    have hne := hq j
    rw [E.stepKernel_singleton hG (n₀ + i), Ne, ENNReal.ofReal_eq_zero, not_le] at hne
    exact hne
  filter_upwards [Existence.sampleLaw_ae_consistent E hG z, Existence.sampleLaw_ae_start E hG z,
    Existence.sampleLaw_ae_pos E hG z, sampleLaw_ae_holdingTimesSummable E hG hw hsum z, hstep]
    with p hc h0 hpos hs hp
  refine ⟨h0 0, hc, E.levelSets_mono _, E.exists_mem_levelSets _, hs, hpos, hw, fun i j hmem hself => ?_,
    fun i j T hT h1 h2 => ?_⟩
  · have hq := hp i j
    rw [hself, G.transProb_of_mem hG hmem, G.c_self, zero_div] at hq
    exact lt_irrefl _ hq
  · exact exists_walk_of_transProb_pos hG (E.nonempty (n₀ + i)) (fun y hy => hT (Finset.mem_coe.mpr hy)) (hp i j) h1 h2

/-- The dyadic events hold a.s. for the construction of [GS25]. -/
theorem ae_trajectory_mem_pathEvents (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x) (z : V) :
    ∀ᵐ p ∂Existence.sampleLaw E hG z, (Existence.processFamily E hG w).trajectory p ∈
      exitEvent ∩ altEvent ∩ sepEvent G := by
  filter_upwards [ae_goodSample E hG hw hsum z, Existence.sampleLaw_ae_start E hG z] with p hg h0
  have hgood := hg.2
  have heq : (Existence.processFamily E hG w).trajectory p = fun t => X (E.levelSets (E.nz z)) p.1 w p.2 t := by
    funext t
    exact Existence.process_eq E w (h0 0) hgood.consistent t
  rw [heq]
  exact ⟨⟨hgood.mem_exitEvent, hgood.mem_altEvent⟩, hgood.mem_sepEvent⟩

end Construction

section Family

variable {V : Type u} [Countable V] [Nontrivial V] {G : ConductanceGraph V} (hG : G.toSimpleGraph.Connected)
  {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}

include hG in
/-- **The dyadic events hold a.s. for every reflected walk** with a rate `w > 0`, `∑ π/w < ∞`. -/
theorem ae_trajectory_mem_pathEvents_of_isReflectedWalk (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, 𝓧.trajectory ω ∈ exitEvent ∩ altEvent ∩ sepEvent G := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  obtain ⟨E⟩ := Existence.exists_exhaustion hG
  have hrw := isReflectedWalk_processFamily E hG hmin hw hsum
  have hcon := ae_trajectory_mem_pathEvents E hG hw hsum z
  have hid := identDistrib_of_isReflectedWalk hG hw hrw h z
  have hmeas : MeasurableSet (exitEvent (V := V) ∩ altEvent ∩ sepEvent G) :=
    (measurableSet_exitEvent.inter measurableSet_altEvent).inter (measurableSet_sepEvent G)
  have h1 : ((Existence.processFamily E hG w).P z)
      ((Existence.processFamily E hG w).trajectory ⁻¹' (exitEvent ∩ altEvent ∩ sepEvent G)) = 1 :=
    (mem_ae_iff_prob_eq_one ((measurable_pi_iff.mpr (Existence.processFamily E hG w).measurable_X) hmeas)).1 hcon
  have h2 := hid.measure_mem_eq hmeas
  rw [h1] at h2
  exact (mem_ae_iff_prob_eq_one ((measurable_pi_iff.mpr 𝓧.measurable_X) hmeas)).2 h2

omit [Countable V] [Nontrivial V] in
/-- A reflected walk has right-regular paths (properties (ii), (ii at `∞`)). -/
theorem ae_rightRegular (h : IsReflectedWalk G w hmin 𝓧) (z : V) : ∀ᵐ ω ∂𝓧.P z, RightRegular (𝓧.trajectory ω) := by
  obtain ⟨-, -, h1, h2, -, -, -, -⟩ := h z
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨hω1, hω2⟩

omit [Countable V] [Nontrivial V] in
/-- A reflected walk is at a vertex at all dyadic times (property (i)). -/
theorem ae_forall_dyadic_exists_some (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ k j, ∃ v, 𝓧.trajectory ω (dyadicTime k j) = some v := by
  obtain ⟨-, hdef, -, -, -, -, -, -⟩ := h z
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro j
  filter_upwards [hdef (dyadicTime k j)] with ω hω
  exact hω.1

include hG in
/-- **[GS25, Lemma 3.11(2)]**, with the right-continuity at `∞`: a.s., at every `∞`-time the path avoids every finite set on a
neighbourhood of that time. -/
theorem ae_avoidsFiniteSetsNearInfinityTimes (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (z : V) : ∀ᵐ ω ∂𝓧.P z, AvoidsFiniteSetsNearInfinityTimes (𝓧.trajectory ω) := by
  filter_upwards [ae_rightRegular h z, ae_trajectory_mem_pathEvents_of_isReflectedWalk hG hw hsum h z] with ω h1 h2
  exact avoidsFiniteSets_of_mem h1 h2.1.1 h2.1.2

include hG in
/-- **The content of [GS25, Lemma 3.11(1)]:** a.s., for each vertex and horizon, the number of passages from the vertex along the
dyadic grids is bounded. -/
theorem ae_altCount_bounded (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ (y : V) (n : ℕ), ∃ M, ∀ k, altCount y n k (𝓧.trajectory ω) ≤ M := by
  filter_upwards [ae_trajectory_mem_pathEvents_of_isReflectedWalk hG hw hsum h z] with ω h2
  exact h2.1.2

include hG in
/-- **[GS25, Lemma 3.12].** A.s., for all `s < t` with `X_s = x`, `X_t = y` and every finite set `S` which meets all paths from `x` to
`y`, there is `u ∈ [s, t]` with `X_u ∈ S`. -/
theorem ae_exists_mem_Icc_of_separates (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ (s t : ℝ≥0) (x y : V) (S : Finset V), s < t → 𝓧.trajectory ω s = some x → 𝓧.trajectory ω t = some y →
      (∀ q : G.toSimpleGraph.Walk x y, ∃ c ∈ q.support, c ∈ S) → ∃ u ∈ Icc s t, 𝓧.trajectory ω u ∈ some '' (↑S : Set V) := by
  filter_upwards [ae_rightRegular h z, ae_trajectory_mem_pathEvents_of_isReflectedWalk hG hw hsum h z] with ω h1 h2
  intro s t x y S hst hx hy hS
  exact exists_mem_Icc_of_mem_sepEvent h1 h2.2 hst hx hy hS

include hG in
/-- **[GS25, Lemma 3.13].** On a locally finite graph, a.s., at each time `t > 0` with `X_t` a vertex, the path is constant at a vertex
on a left neighbourhood of `t`. -/
theorem ae_leftVertexConstant (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (hlf : ∀ y, {c | G.Adj y c}.Finite) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, ∀ t : ℝ≥0, 0 < t → (∃ v, 𝓧.trajectory ω t = some v) → LeftVertexConstant (𝓧.trajectory ω) t := by
  filter_upwards [ae_rightRegular h z, ae_trajectory_mem_pathEvents_of_isReflectedWalk hG hw hsum h z,
    ae_forall_dyadic_exists_some h z] with ω h1 h2 h3
  rintro t ht ⟨v, hv⟩
  exact leftVertexConstant_of_mem h1 h2.1.2 h2.2 h3 ht hv (hlf v)

include hG in
/-- **Request Q61 (R1 of PW-WP4A).** A.s. every vertex time lies in a complete holding interval. -/
theorem ae_hasCompleteHoldingIntervals (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (z : V) : ∀ᵐ ω ∂𝓧.P z, HasCompleteHoldingIntervals (𝓧.trajectory ω) := by
  filter_upwards [ae_rightRegular h z, ae_trajectory_mem_pathEvents_of_isReflectedWalk hG hw hsum h z] with ω h1 h2
  exact hasCompleteHoldingIntervals_of_forall_exit h1 (forall_exit_of_mem_exitEvent h1 h2.1.1)

include hG in
/-- **Request Q62, chain part (R2 of PW-WP4A).** On a locally finite graph, a.s. every holding interval starting at a positive time
is preceded by a holding interval ending at that time. -/
theorem ae_holdingIntervalsChain (hw : ∀ x, 0 < w x) (hsum : Summable fun x => G.pi x / w x)
    (h : IsReflectedWalk G w hmin 𝓧) (hlf : ∀ y, {c | G.Adj y c}.Finite) (z : V) :
    ∀ᵐ ω ∂𝓧.P z, HoldingIntervalsChain (𝓧.trajectory ω) := by
  filter_upwards [ae_rightRegular h z, ae_leftVertexConstant hG hw hsum h hlf z] with ω h1 h2
  exact holdingIntervalsChain_of_leftVertexConstant h1 h2

end Family

end ParameterizedWalk
