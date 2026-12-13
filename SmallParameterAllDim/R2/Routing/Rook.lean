import SmallParameterAllDim.R2.Routing.AxisGrid

/-!
# Rook edges on a planar lattice (packet RB-LEAD2, lemma (R2))

`planning/reports/RB-LEAD2.md` §2.6 (R2). The lattice is `o' + ηℤ²` (HDLC's `OnGrid η o'`); a rook edge joins two lattice
points that differ by `±η` in one coordinate (`RookAdj η a b`).

* `rook_edge_inter` — two rook edges that meet either meet in a common endpoint or are the same edge;
* `RookPath` — a rook path `y 0, …, y n` with distinct vertices;
* `RookPath.disjoint_of_nonconsec` — non-consecutive edges are disjoint;
* `RookPath.inc` — consecutive edges meet only in their common vertex;
* `RookPath.le_dist_nonconsec` — non-consecutive edges are `≥ η` apart (with (R1)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Routing (OnGrid)

namespace SmallParameterAllDim.R2.Routing

/-- Rook adjacency: `b - a = ±η e_k` for some coordinate `k`. -/
def RookAdj (η : ℝ) (a b : Rd 2) : Prop :=
  (a 1 = b 1 ∧ (b 0 = a 0 + η ∨ b 0 = a 0 - η)) ∨ (a 0 = b 0 ∧ (b 1 = a 1 + η ∨ b 1 = a 1 - η))

lemma RookAdj.axisSeg {η : ℝ} {a b : Rd 2} (h : RookAdj η a b) : AxisSeg a b := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

lemma RookAdj.symm {η : ℝ} {a b : Rd 2} (h : RookAdj η a b) : RookAdj η b a := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr (by linarith)⟩
  · exact Or.inl ⟨h1.symm, Or.inl (by linarith)⟩
  · exact Or.inr ⟨h1.symm, Or.inr (by linarith)⟩
  · exact Or.inr ⟨h1.symm, Or.inl (by linarith)⟩

lemma RookAdj.ne {η : ℝ} (hη : 0 < η) {a b : Rd 2} (h : RookAdj η a b) : a ≠ b := by
  rintro rfl
  rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> linarith

/-- A grid point adjacent to a grid point is a grid point. -/
lemma RookAdj.onGrid {η : ℝ} {o a b : Rd 2} (h : RookAdj η a b) (ha : OnGrid η o a) :
    OnGrid η o b := by
  obtain ⟨k, hk⟩ := ha
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h2 with h2 | h2
    · refine ⟨fun i => if i = 0 then k 0 + 1 else k 1, fun i => ?_⟩
      fin_cases i <;> simp [← h1, h2, hk]; ring
    · refine ⟨fun i => if i = 0 then k 0 - 1 else k 1, fun i => ?_⟩
      fin_cases i <;> simp [← h1, h2, hk]; ring
  · rcases h2 with h2 | h2
    · refine ⟨fun i => if i = 0 then k 0 else k 1 + 1, fun i => ?_⟩
      fin_cases i <;> simp [← h1, h2, hk]; ring
    · refine ⟨fun i => if i = 0 then k 0 else k 1 - 1, fun i => ?_⟩
      fin_cases i <;> simp [← h1, h2, hk]; ring

/-- A coordinate is a grid value. -/
def GridVal (η c u : ℝ) : Prop := ∃ p : ℤ, u = c + η * p

lemma gridVal_of_onGrid {η : ℝ} {o z : Rd 2} (h : OnGrid η o z) (k : Fin 2) : GridVal η (o k) (z k) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p k, hp k⟩

lemma GridVal.add {η c u : ℝ} (h : GridVal η c u) : GridVal η c (u + η) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p + 1, by rw [hp]; push_cast; ring⟩

lemma GridVal.sub {η c u : ℝ} (h : GridVal η c u) : GridVal η c (u - η) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p - 1, by rw [hp]; push_cast; ring⟩

/-- Two grid values closer than `η` are equal. -/
lemma GridVal.eq_of_abs_lt {η c u v : ℝ} (hη : 0 < η) (hu : GridVal η c u) (hv : GridVal η c v)
    (h : |u - v| < η) : u = v := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  have h' : |(p : ℝ) - q| < 1 := by
    have e : c + η * p - (c + η * q) = η * ((p : ℝ) - q) := by ring
    rw [e, abs_mul, abs_of_pos hη] at h
    exact (mul_lt_iff_lt_one_right hη).1 h
  have : p = q := by
    have h2 : |p - q| < 1 := by exact_mod_cast h'
    rw [abs_lt] at h2
    omega
  rw [this]

/-- A grid value in `[u, u + η]` (with `u` a grid value) is an endpoint. -/
lemma GridVal.eq_or_eq_of_mem {η c u w : ℝ} (hη : 0 < η) (hu : GridVal η c u) (hw : GridVal η c w)
    (h1 : u ≤ w) (h2 : w ≤ u + η) : w = u ∨ w = u + η := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hw
  have hpq : p ≤ q ∧ q ≤ p + 1 := by
    constructor
    · have : η * (p : ℝ) ≤ η * q := by linarith
      exact_mod_cast le_of_mul_le_mul_left this hη
    · have : η * (q : ℝ) ≤ η * ((p + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast le_of_mul_le_mul_left this hη
  rcases (show q = p ∨ q = p + 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by push_cast; ring)

/-- Description of a point of a rook edge: one coordinate is fixed, the other ranges over `[g, g + η]` with `g` the
smaller endpoint coordinate. -/
lemma mem_rook_edge {η : ℝ} (hη : 0 < η) {a b z : Rd 2} (hab : RookAdj η a b)
    (hz : z ∈ segment ℝ a b) :
    (z 1 = a 1 ∧ a 1 = b 1 ∧ min (a 0) (b 0) ≤ z 0 ∧ z 0 ≤ min (a 0) (b 0) + η ∧
        max (a 0) (b 0) = min (a 0) (b 0) + η) ∨
      (z 0 = a 0 ∧ a 0 = b 0 ∧ min (a 1) (b 1) ≤ z 1 ∧ z 1 ≤ min (a 1) (b 1) + η ∧
        max (a 1) (b 1) = min (a 1) (b 1) + η) := by
  have h0 := coord_bounds_of_mem_segment hz 0
  have h1 := coord_bounds_of_mem_segment hz 1
  rcases hab with ⟨he, h2⟩ | ⟨he, h2⟩
  · left
    have hmx : max (a 0) (b 0) = min (a 0) (b 0) + η := by
      rcases h2 with h2 | h2 <;> rw [h2]
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    rw [← he, min_self, max_self] at h1
    exact ⟨le_antisymm h1.2 h1.1, he, h0.1, hmx ▸ h0.2, hmx⟩
  · right
    have hmx : max (a 1) (b 1) = min (a 1) (b 1) + η := by
      rcases h2 with h2 | h2 <;> rw [h2]
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    rw [← he, min_self, max_self] at h0
    exact ⟨le_antisymm h0.2 h0.1, he, h1.1, hmx ▸ h1.2, hmx⟩

/-- On a rook edge, a point with both coordinates grid values is an endpoint. -/
lemma eq_endpoint_of_gridVal {η : ℝ} (hη : 0 < η) {o a b z : Rd 2} (ha : OnGrid η o a)
    (hab : RookAdj η a b) (hz : z ∈ segment ℝ a b) (hz0 : GridVal η (o 0) (z 0))
    (hz1 : GridVal η (o 1) (z 1)) : z = a ∨ z = b := by
  have hb := hab.onGrid ha
  rcases mem_rook_edge hη hab hz with ⟨e1, e2, l, u, m⟩ | ⟨e1, e2, l, u, m⟩
  · have hmin : GridVal η (o 0) (min (a 0) (b 0)) := by
      rcases le_total (a 0) (b 0) with h | h
      · rw [min_eq_left h]; exact gridVal_of_onGrid ha 0
      · rw [min_eq_right h]; exact gridVal_of_onGrid hb 0
    have hz' : z 0 = a 0 ∨ z 0 = b 0 := by
      rcases GridVal.eq_or_eq_of_mem hη hmin hz0 l u with h | h
      · rcases le_total (a 0) (b 0) with h' | h'
        · rw [min_eq_left h'] at h; exact Or.inl h
        · rw [min_eq_right h'] at h; exact Or.inr h
      · rcases hab with ⟨-, h2 | h2⟩ | ⟨h3, -⟩
        · rw [min_eq_left (by linarith)] at h; exact Or.inr (by linarith)
        · rw [min_eq_right (by linarith)] at h; exact Or.inl (by linarith)
        · exfalso
          rw [← h3, min_self, max_self] at m
          linarith
    rcases hz' with h | h
    · left; ext i; fin_cases i
      · exact h
      · exact e1
    · right; ext i; fin_cases i
      · exact h
      · exact e1.trans e2
  · have hmin : GridVal η (o 1) (min (a 1) (b 1)) := by
      rcases le_total (a 1) (b 1) with h | h
      · rw [min_eq_left h]; exact gridVal_of_onGrid ha 1
      · rw [min_eq_right h]; exact gridVal_of_onGrid hb 1
    have hz' : z 1 = a 1 ∨ z 1 = b 1 := by
      rcases GridVal.eq_or_eq_of_mem hη hmin hz1 l u with h | h
      · rcases le_total (a 1) (b 1) with h' | h'
        · rw [min_eq_left h'] at h; exact Or.inl h
        · rw [min_eq_right h'] at h; exact Or.inr h
      · rcases hab with ⟨h3, -⟩ | ⟨-, h2 | h2⟩
        · exfalso
          rw [← h3, min_self, max_self] at m
          linarith
        · rw [min_eq_left (by linarith)] at h; exact Or.inr (by linarith)
        · rw [min_eq_right (by linarith)] at h; exact Or.inl (by linarith)
    rcases hz' with h | h
    · left; ext i; fin_cases i
      · exact e1
      · exact h
    · right; ext i; fin_cases i
      · exact e1.trans e2
      · exact h

/-- **(R2)** Two rook edges of one lattice that meet either meet in a common endpoint (of both) or are the same
edge. -/
theorem rook_edge_inter {η : ℝ} (hη : 0 < η) {o a b c d z : Rd 2} (ha : OnGrid η o a)
    (hc : OnGrid η o c) (hab : RookAdj η a b) (hcd : RookAdj η c d) (hz1 : z ∈ segment ℝ a b)
    (hz2 : z ∈ segment ℝ c d) :
    ((z = a ∨ z = b) ∧ (z = c ∨ z = d)) ∨ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have hb := hab.onGrid ha
  have hd := hcd.onGrid hc
  by_cases hg : GridVal η (o 0) (z 0) ∧ GridVal η (o 1) (z 1)
  · exact Or.inl ⟨eq_endpoint_of_gridVal hη ha hab hz1 hg.1 hg.2,
      eq_endpoint_of_gridVal hη hc hcd hz2 hg.1 hg.2⟩
  right
  -- some coordinate of `z` is off-grid; then both edges run along that coordinate, with the same endpoints
  have key : ∀ (k k' : Fin 2), k ≠ k' → ¬ GridVal η (o k) (z k) →
      (a k' = b k' ∧ c k' = d k' ∧ z k' = a k' ∧ z k' = c k') ∧
      min (a k) (b k) = min (c k) (d k) ∧ max (a k) (b k) = max (c k) (d k) := by
    intro k k' hkk' hnot
    -- along an edge the fixed coordinate is a grid value, so the edge cannot be fixed in coordinate `k`
    have hdir : ∀ {e f : Rd 2}, OnGrid η o e → RookAdj η e f → z ∈ segment ℝ e f →
        e k' = f k' ∧ z k' = e k' ∧ min (e k) (f k) ≤ z k ∧ z k ≤ min (e k) (f k) + η ∧
          max (e k) (f k) = min (e k) (f k) + η := by
      intro e f he hef hzef
      have hk : k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0 := by
        fin_cases k <;> fin_cases k' <;> simp_all
      rcases mem_rook_edge hη hef hzef with ⟨e1, e2, l, u, m⟩ | ⟨e1, e2, l, u, m⟩
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨e2, e1, l, u, m⟩
        · exact absurd (e1 ▸ gridVal_of_onGrid he 1) hnot
      · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (e1 ▸ gridVal_of_onGrid he 0) hnot
        · exact ⟨e2, e1, l, u, m⟩
    obtain ⟨p1, p2, p3, p4, p5⟩ := hdir ha hab hz1
    obtain ⟨q1, q2, q3, q4, q5⟩ := hdir hc hcd hz2
    have hm1 : GridVal η (o k) (min (a k) (b k)) := by
      rcases le_total (a k) (b k) with h | h
      · rw [min_eq_left h]; exact gridVal_of_onGrid ha k
      · rw [min_eq_right h]; exact gridVal_of_onGrid hb k
    have hm2 : GridVal η (o k) (min (c k) (d k)) := by
      rcases le_total (c k) (d k) with h | h
      · rw [min_eq_left h]; exact gridVal_of_onGrid hc k
      · rw [min_eq_right h]; exact gridVal_of_onGrid hd k
    -- `z k` is strictly inside both intervals (it is not a grid value)
    have s1 : min (a k) (b k) < z k := lt_of_le_of_ne p3 fun h => hnot (h ▸ hm1)
    have s2 : z k < min (a k) (b k) + η := lt_of_le_of_ne p4 fun h => hnot (h ▸ hm1.add)
    have s3 : min (c k) (d k) < z k := lt_of_le_of_ne q3 fun h => hnot (h ▸ hm2)
    have s4 : z k < min (c k) (d k) + η := lt_of_le_of_ne q4 fun h => hnot (h ▸ hm2.add)
    have hmin : min (a k) (b k) = min (c k) (d k) :=
      GridVal.eq_of_abs_lt hη hm1 hm2 (by rw [abs_lt]; constructor <;> linarith)
    exact ⟨⟨p1, q1, p2, q2⟩, hmin, by rw [p5, q5, hmin]⟩
  -- conclude: the two edges have the same coordinate data, hence the same endpoints
  have hfin : ∀ (k k' : Fin 2), k ≠ k' → ¬ GridVal η (o k) (z k) →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro k k' hkk' hnot
    obtain ⟨⟨e1, e2, e3, e4⟩, hmin, hmax⟩ := key k k' hkk' hnot
    have hk : ∀ i : Fin 2, i = k ∨ i = k' := by
      intro i; fin_cases i <;> fin_cases k <;> fin_cases k' <;> simp_all
    have hab' : a k ≠ b k := by
      intro h
      have := hab.ne hη
      apply this
      ext i; rcases hk i with rfl | rfl
      · exact h
      · exact e1
    rcases lt_or_gt_of_ne hab' with h1 | h1
    · rcases le_total (c k) (d k) with h2 | h2
      · left
        rw [min_eq_left h1.le, min_eq_left h2] at hmin
        rw [max_eq_right h1.le, max_eq_right h2] at hmax
        constructor <;> (ext i; rcases hk i with rfl | rfl) <;> [exact hmin; linarith; exact hmax;
          linarith]
      · right
        rw [min_eq_left h1.le, min_eq_right h2] at hmin
        rw [max_eq_right h1.le, max_eq_left h2] at hmax
        constructor <;> (ext i; rcases hk i with rfl | rfl) <;> [exact hmin; linarith; exact hmax;
          linarith]
    · rcases le_total (c k) (d k) with h2 | h2
      · right
        rw [min_eq_right h1.le, min_eq_left h2] at hmin
        rw [max_eq_left h1.le, max_eq_right h2] at hmax
        constructor <;> (ext i; rcases hk i with rfl | rfl) <;> [exact hmax; linarith; exact hmin;
          linarith]
      · left
        rw [min_eq_right h1.le, min_eq_right h2] at hmin
        rw [max_eq_left h1.le, max_eq_left h2] at hmax
        constructor <;> (ext i; rcases hk i with rfl | rfl) <;> [exact hmax; linarith; exact hmin;
          linarith]
  rcases not_and_or.1 hg with h | h
  · exact hfin 0 1 (by decide) h
  · exact hfin 1 0 (by decide) h

/-- A point of the coarse lattice `o' + (νK)ℤ²` is on the fine grid `o + νℤ²` when `o'` is. -/
lemma onGrid_of_coarse {ν : ℝ} {K : ℤ} {o o' z : Rd 2} (ho' : OnGrid ν o o')
    (hz : OnGrid (ν * K) o' z) : OnGrid ν o z := by
  obtain ⟨p, hp⟩ := ho'
  obtain ⟨q, hq⟩ := hz
  exact ⟨fun i => p i + K * q i, fun i => by rw [hq, hp]; push_cast; ring⟩

/-! ### Rook paths -/

/-- A rook path `y 0, …, y n` on `o + ηℤ²` with distinct vertices. -/
structure IsRookPath (η : ℝ) (o : Rd 2) (y : ℕ → Rd 2) (n : ℕ) : Prop where
  start : OnGrid η o (y 0)
  adj : ∀ j < n, RookAdj η (y j) (y (j + 1))
  inj : ∀ j ≤ n, ∀ j' ≤ n, y j = y j' → j = j'

lemma IsRookPath.onGrid {η : ℝ} {o : Rd 2} {y : ℕ → Rd 2} {n : ℕ} (h : IsRookPath η o y n) :
    ∀ j ≤ n, OnGrid η o (y j) := by
  intro j
  induction j with
  | zero => intro _; exact h.start
  | succ j ih => intro hj; exact (h.adj j (by omega)).onGrid (ih (by omega))

/-- Non-consecutive edges of a rook path are disjoint. -/
theorem IsRookPath.disjoint {η : ℝ} (hη : 0 < η) {o : Rd 2} {y : ℕ → Rd 2} {n : ℕ}
    (h : IsRookPath η o y n) {j j' : ℕ} (hjj' : j + 2 ≤ j') (hj' : j' < n) :
    Disjoint (segment ℝ (y j) (y (j + 1))) (segment ℝ (y j') (y (j' + 1))) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hg := h.onGrid
  have hne : ∀ i i', i ≤ n → i' ≤ n → i ≠ i' → y i ≠ y i' := fun i i' hi hi' hii' he =>
    hii' (h.inj i hi i' hi' he)
  rcases rook_edge_inter hη (hg j (by omega)) (hg j' (by omega)) (h.adj j (by omega)) (h.adj j' hj')
    hz1 hz2 with ⟨h1 | h1, h2 | h2⟩ | ⟨⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact hne j j' (by omega) (by omega) (by omega) (h1 ▸ h2)
  · exact hne j (j' + 1) (by omega) (by omega) (by omega) (h1 ▸ h2)
  · exact hne (j + 1) j' (by omega) (by omega) (by omega) (h1 ▸ h2)
  · exact hne (j + 1) (j' + 1) (by omega) (by omega) (by omega) (h1 ▸ h2)
  · exact hne j j' (by omega) (by omega) (by omega) h1
  · exact hne j (j' + 1) (by omega) (by omega) (by omega) h1

/-- Consecutive edges of a rook path meet only in their common vertex. -/
theorem IsRookPath.inc {η : ℝ} (hη : 0 < η) {o : Rd 2} {y : ℕ → Rd 2} {n : ℕ}
    (h : IsRookPath η o y n) {j : ℕ} (hj : j + 1 < n) :
    segment ℝ (y j) (y (j + 1)) ∩ segment ℝ (y (j + 1)) (y (j + 2)) = {y (j + 1)} := by
  apply Subset.antisymm
  · rintro z ⟨hz1, hz2⟩
    have hg := h.onGrid
    have hne : ∀ i i', i ≤ n → i' ≤ n → i ≠ i' → y i ≠ y i' := fun i i' hi hi' hii' he =>
      hii' (h.inj i hi i' hi' he)
    rcases rook_edge_inter hη (hg j (by omega)) (hg (j + 1) (by omega)) (h.adj j (by omega))
      (h.adj (j + 1) hj) hz1 hz2 with ⟨h1 | h1, h2 | h2⟩ | ⟨⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact absurd (h1 ▸ h2) (hne j (j + 1) (by omega) (by omega) (by omega))
    · exact absurd (h1 ▸ h2) (hne j (j + 2) (by omega) (by omega) (by omega))
    · exact h1
    · exact h1
    · exact absurd h1 (hne j (j + 1) (by omega) (by omega) (by omega))
    · exact absurd h1 (hne j (j + 2) (by omega) (by omega) (by omega))
  · rintro z rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- Non-consecutive edges of a rook path on `o + ηℤ²` are at distance `≥ η`. -/
theorem IsRookPath.le_dist {η : ℝ} (hη : 0 < η) {o : Rd 2} {y : ℕ → Rd 2} {n : ℕ}
    (h : IsRookPath η o y n) {j j' : ℕ} (hjj' : j + 2 ≤ j') (hj' : j' < n) {x x' : Rd 2}
    (hx : x ∈ segment ℝ (y j) (y (j + 1))) (hx' : x' ∈ segment ℝ (y j') (y (j' + 1))) :
    η ≤ dist x x' :=
  le_dist_of_disjoint_axisSeg hη (h.onGrid j (by omega)) (h.onGrid (j + 1) (by omega))
    (h.onGrid j' (by omega)) (h.onGrid (j' + 1) (by omega)) (h.adj j (by omega)).axisSeg
    (h.adj j' hj').axisSeg (h.disjoint hη hjj' hj') hx hx'

end SmallParameterAllDim.R2.Routing
