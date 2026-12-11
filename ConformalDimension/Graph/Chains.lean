import ConformalDimension.Graph.Weights

/-!
# Chains of balls: the reduction A8.C0 and the trimming A8.TRIM (blueprint A §A8.1; packet PA-2)

A *chain* is `x : ℕ → E` with indices `0, …, n` (or a sub-range `a, …, b`) whose consecutive open `D`-balls
`C_i = B_{4r}(x_i)` overlap (`ChainOverlap D (4r) x n`).

* `dist_le_sum_diam_of_chain`: in a chain of overlapping bounded sets, `|p − q| ≤ Σ_{l=i}^{i'} diam C_l` for
  `p ∈ C_i`, `q ∈ C_{i'}`;
* **Lemma A8.C0** (`one_le_sum_sigmaW_of_escape`): if all `σ(x_i, j) < 1` on `[a, b]` and every `x_i` has a point
  `q_i ∈ C := ⋃_{[a,b]} C_{i'}` with `e_{x_i}(q_i) ≥ u_j`, then `Σ_{i=a}^b σ(x_i, j) ≥ 1`;
* **Lemma A8.TRIM** (`exists_trim`): for a `1`-Lipschitz `Λ` and `μ − λ > 16r`, the sub-chain between the last ball
  meeting `{Λ ≤ λ}` before the first ball meeting `{Λ ≥ μ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Graph

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull

variable {d : ℕ}

/-- Consecutive open `D`-balls of radius `ρ` around `x_i` and `x_{i+1}` overlap, for every `i < n`. -/
def ChainOverlap (D : ContMetric d) (ρ : ℝ) (x : ℕ → Rd d) (n : ℕ) : Prop :=
  ∀ i < n, ∃ m, D.1 (x i, m) < ρ ∧ D.1 (x (i + 1), m) < ρ

variable {D : ContMetric d}

/-- Centres at distance `< 2ρ` give overlapping `ρ`-balls (geodesic midpoints; needs (SH)). -/
theorem ChainOverlap.of_metric_lt (hL : D.IsLength) [ProperSpace D.Space] {ρ : ℝ} {x : ℕ → Rd d} {n : ℕ}
    (h : ∀ i < n, D.1 (x i, x (i + 1)) < 2 * ρ) : ChainOverlap D ρ x n :=
  fun i hi => exists_mid_of_lt D hL (h i hi)

/-- The reversed chain `i ↦ x_{n−i}`. -/
theorem ChainOverlap.reverse {ρ : ℝ} {x : ℕ → Rd d} {n : ℕ} (h : ChainOverlap D ρ x n) :
    ChainOverlap D ρ (fun i => x (n - i)) n := by
  intro i hi
  obtain ⟨m, hm1, hm2⟩ := h (n - i - 1) (by omega)
  refine ⟨m, ?_, ?_⟩
  · have e : n - i - 1 + 1 = n - i := by omega
    rw [e] at hm2
    exact hm2
  · have e : n - (i + 1) = n - i - 1 := by omega
    simp only [e]
    exact hm1

/-- In a chain of overlapping bounded sets, `dist p q ≤ Σ_{l=i}^{i+k} diam C_l` for `p ∈ C_i`, `q ∈ C_{i+k}`. -/
theorem dist_le_sum_diam_of_chain {X : Type*} [PseudoMetricSpace X] {C : ℕ → Set X} {i : ℕ}
    (hb : ∀ l, Bornology.IsBounded (C l)) :
    ∀ k : ℕ, (∀ l, i ≤ l → l < i + k → (C l ∩ C (l + 1)).Nonempty) →
      ∀ p ∈ C i, ∀ q ∈ C (i + k), dist p q ≤ ∑ l ∈ Finset.Icc i (i + k), Metric.diam (C l)
  | 0, _, p, hp, q, hq => by
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact Metric.dist_le_diam_of_mem (hb i) hp hq
  | k + 1, hov, p, hp, q, hq => by
      obtain ⟨m, hm1, hm2⟩ := hov (i + k) (by omega) (by omega)
      have ih := dist_le_sum_diam_of_chain hb k (fun l h1 h2 => hov l h1 (by omega)) p hp m hm1
      have e : i + (k + 1) = i + k + 1 := by omega
      rw [e] at hq ⊢
      have h2 := Metric.dist_le_diam_of_mem (hb (i + k + 1)) hm2 hq
      rw [Finset.sum_Icc_succ_top (by omega)]
      calc dist p q ≤ dist p m + dist m q := dist_triangle _ _ _
        _ ≤ _ := add_le_add ih h2

/-- **Lemma A8.C0 (reduction).** Let `x_a, …, x_b` have consecutive overlapping balls `C_i = B_{4r_j}(x_i)` and all
`σ(x_i, j) < 1`. If every `x_i` (`i ∈ [a, b]`) has a point `q_i ∈ ⋃_{i' ∈ [a,b]} C_{i'}` with `e_{x_i}(q_i) ≥ u_j`,
then `Σ_{i=a}^b σ(x_i, j) ≥ 1`. -/
theorem one_le_sum_sigmaW_of_escape (hd : 0 < d) (hL : D.IsLength) [ProperSpace D.Space] {α ζ R₀ : ℝ} {j : ℤ}
    (hr : 0 < rScale α R₀ j) (hu : 0 < uScale α ζ R₀ j) {x : ℕ → Rd d} {a b : ℕ} (hab : a ≤ b)
    (hov : ∀ i, a ≤ i → i < b → ∃ m, D.1 (x i, m) < 4 * rScale α R₀ j ∧ D.1 (x (i + 1), m) < 4 * rScale α R₀ j)
    (hσ : ∀ i, a ≤ i → i ≤ b → sigmaW D α ζ R₀ j (x i) < 1)
    (hq : ∀ i, a ≤ i → i ≤ b → ∃ q, (∃ i', a ≤ i' ∧ i' ≤ b ∧ D.1 (x i', q) < 4 * rScale α R₀ j) ∧
      uScale α ζ R₀ j ≤ escLevel D (cocompact (Rd d)) (x i) q) :
    1 ≤ ∑ i ∈ Finset.Icc a b, sigmaW D α ζ R₀ j (x i) := by
  set r := rScale α R₀ j with hrdef
  set u := uScale α ζ R₀ j with hudef
  set C : ℕ → Set (Rd d) := fun i => {y | D.1 (x i, y) < 4 * r} with hC
  have hb : ∀ l, Bornology.IsBounded (C l) := fun l => isBounded_ballD D (x l) _
  have hself : ∀ l, x l ∈ C l := fun l => by
    show D.1 (x l, x l) < 4 * r
    rw [D.apply_self]
    linarith
  set S := ∑ l ∈ Finset.Icc a b, Metric.diam (C l) with hS
  have key : ∀ i i', a ≤ i → i ≤ i' → i' ≤ b → ∀ p ∈ C i, ∀ q ∈ C i', dist p q ≤ S := by
    intro i i' hai hii' hi'b p hp q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hii'
    have h1 := dist_le_sum_diam_of_chain hb k (fun l h1 h2 => hov l (by omega) (by omega)) p hp q hq
    refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Metric.diam_nonneg)
    intro l hl
    simp only [Finset.mem_Icc] at hl ⊢
    omega
  have hdist : ∀ i i', a ≤ i → i ≤ b → a ≤ i' → i' ≤ b → ∀ p ∈ C i, ∀ q ∈ C i', dist p q ≤ S := by
    intro i i' hai hib hai' hib' p hp q hq
    rcases le_total i i' with h | h
    · exact key i i' hai h hib' p hp q hq
    · rw [dist_comm]
      exact key i' i hai' h hib q hq p hp
  have hterm : ∀ i ∈ Finset.Icc a b, Metric.diam (C i) / S ≤ sigmaW D α ζ R₀ j (x i) ∧ 0 < S := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨q, ⟨i', hai', hi'b, hq'⟩, hqu⟩ := hq i hi.1 hi.2
    have hin_pos : 0 < inRad (x i) (hullOpen D (x i) u) := inRad_hullOpen_pos hd hL (x i) hu
    have hin_le : inRad (x i) (hullOpen D (x i) u) ≤ S := by
      have h1 := inRad_hullOpen_le (D := D) hqu
      have h2 := hdist i' i hai' hi'b hi.1 hi.2 q hq' (x i) (hself i)
      rw [dist_eq_norm] at h2
      linarith
    refine ⟨?_, hin_pos.trans_le hin_le⟩
    rw [sigmaW_eq_of_lt_one (hσ i hi.1 hi.2)]
    exact div_le_div_of_nonneg_left Metric.diam_nonneg hin_pos hin_le
  have hSpos : 0 < S := (hterm a (Finset.mem_Icc.2 ⟨le_rfl, hab⟩)).2
  calc (1 : ℝ) = ∑ i ∈ Finset.Icc a b, Metric.diam (C i) / S := by
        rw [← Finset.sum_div, div_self hSpos.ne']
    _ ≤ ∑ i ∈ Finset.Icc a b, sigmaW D α ζ R₀ j (x i) := Finset.sum_le_sum fun i hi => (hterm i hi).1

/-- **Lemma A8.TRIM (trimming).** Let `Λ` be `1`-Lipschitz for `D`, `μ − λ > 16r` (`r > 0`), and `x_0, …, x_n` a chain
with consecutive overlapping `C_i = B_{4r}(x_i)`, `C_0 ∩ {Λ ≤ λ} ≠ ∅`, `C_n ∩ {Λ ≥ μ} ≠ ∅`. Then there are
`a + 2 ≤ b ≤ n` with `C_a ∩ {Λ ≤ λ} ≠ ∅`, `C_b ∩ {Λ ≥ μ} ≠ ∅`, `C_i ⊆ {λ < Λ < μ}` for `a < i < b`, and
`Λ(x_i) ∈ (λ − 4r, μ + 4r)` for all `i ∈ [a, b]`. (`b` is the first index meeting `{Λ ≥ μ}`, `a` the last index
`≤ b` meeting `{Λ ≤ λ}`.) -/
theorem exists_trim {Λ : Rd d → ℝ} (hΛ : ∀ p q, |Λ p - Λ q| ≤ D.1 (p, q)) {r lo hi : ℝ} (hr : 0 < r)
    (hgap : 16 * r < hi - lo) {x : ℕ → Rd d} {n : ℕ} (hov : ChainOverlap D (4 * r) x n)
    (h0 : ∃ p, D.1 (x 0, p) < 4 * r ∧ Λ p ≤ lo) (hn : ∃ q, D.1 (x n, q) < 4 * r ∧ hi ≤ Λ q) :
    ∃ a b, a + 2 ≤ b ∧ b ≤ n ∧ (∃ p, D.1 (x a, p) < 4 * r ∧ Λ p ≤ lo) ∧
      (∃ q, D.1 (x b, q) < 4 * r ∧ hi ≤ Λ q) ∧
      (∀ i, a < i → i < b → ∀ y, D.1 (x i, y) < 4 * r → lo < Λ y ∧ Λ y < hi) ∧
      ∀ i, a ≤ i → i ≤ b → lo - 4 * r < Λ (x i) ∧ Λ (x i) < hi + 4 * r := by
  classical
  have hLip : ∀ p q, Λ p - Λ q ≤ D.1 (p, q) := fun p q => (abs_le.1 (hΛ p q)).2
  have hex : ∃ i, ∃ q, D.1 (x i, q) < 4 * r ∧ hi ≤ Λ q := ⟨n, hn⟩
  set b := Nat.find hex with hbdef
  have hPb : ∃ q, D.1 (x b, q) < 4 * r ∧ hi ≤ Λ q := Nat.find_spec hex
  have hbn : b ≤ n := Nat.find_min' hex hn
  have hPlt : ∀ i < b, ¬∃ q, D.1 (x i, q) < 4 * r ∧ hi ≤ Λ q := fun i hi' => Nat.find_min hex hi'
  set Q : ℕ → Prop := fun i => ∃ p, D.1 (x i, p) < 4 * r ∧ Λ p ≤ lo with hQdef
  set a := Nat.findGreatest Q b with hadef
  have hQa : Q a := Nat.findGreatest_spec (P := Q) (Nat.zero_le b) h0
  have hab : a ≤ b := Nat.findGreatest_le (P := Q) b
  have hQgt : ∀ i, a < i → i ≤ b → ¬Q i := fun i h1 h2 => Nat.findGreatest_is_greatest (P := Q) h1 h2
  obtain ⟨p, hp, hpΛ⟩ := hQa
  obtain ⟨q, hq, hqΛ⟩ := hPb
  -- `a ≠ b`
  have hab1 : a ≠ b := by
    intro h
    rw [h] at hp
    have t := D.apply_triangle p (x b) q
    rw [D.apply_comm p (x b)] at t
    have := hLip q p
    rw [D.apply_comm q p] at this
    linarith
  -- `a + 1 ≠ b`
  have hab2 : a + 1 ≠ b := by
    intro h
    obtain ⟨m, hm1, hm2⟩ := hov a (by omega)
    rw [h] at hm2
    have t1 := D.apply_triangle p (x a) q
    have t2 := D.apply_triangle (x a) m q
    have t3 := D.apply_triangle m (x b) q
    rw [D.apply_comm p (x a)] at t1
    rw [D.apply_comm m (x b)] at t3
    have := hLip q p
    rw [D.apply_comm q p] at this
    linarith
  have hab' : a + 2 ≤ b := by omega
  -- the middle balls lie in the band
  have hmid : ∀ i, a < i → i < b → ∀ y, D.1 (x i, y) < 4 * r → lo < Λ y ∧ Λ y < hi := by
    intro i h1 h2 y hy
    constructor
    · by_contra hle
      push Not at hle
      exact hQgt i h1 h2.le ⟨y, hy, hle⟩
    · by_contra hle
      push Not at hle
      exact hPlt i h2 ⟨y, hy, hle⟩
  refine ⟨a, b, hab', hbn, ⟨p, hp, hpΛ⟩, ⟨q, hq, hqΛ⟩, hmid, ?_⟩
  -- the bounds `Λ(x_i) ∈ (λ − 4r, μ + 4r)`
  have hnear : ∀ i m, D.1 (x i, m) < 4 * r → lo < Λ m ∧ Λ m < hi → lo - 4 * r < Λ (x i) ∧ Λ (x i) < hi + 4 * r := by
    intro i m hm hΛm
    have h1 := hLip (x i) m
    have h2 := hLip m (x i)
    rw [D.apply_comm m (x i)] at h2
    constructor <;> linarith [hΛm.1, hΛm.2]
  intro i hai hib
  rcases eq_or_lt_of_le hai with h | h
  · -- `i = a`
    subst h
    obtain ⟨m, hm1, hm2⟩ := hov a (by omega)
    exact hnear a m hm1 (hmid (a + 1) (by omega) (by omega) m hm2)
  rcases eq_or_lt_of_le hib with h' | h'
  · -- `i = b`
    rw [h']
    obtain ⟨m, hm1, hm2⟩ := hov (b - 1) (by omega)
    have e : b - 1 + 1 = b := by omega
    rw [e] at hm2
    exact hnear b m hm2 (hmid (b - 1) (by omega) (by omega) m hm1)
  · -- `a < i < b`
    refine hnear i (x i) (by rw [D.apply_self]; linarith) (hmid i h h' (x i) ?_)
    rw [D.apply_self]
    linarith

end ConformalDimension.Graph
