import ChargeContinuity.A1

/-!
# `S3`, deterministic part of the chaining (paper, page 40)

`S ⊂ ℝ` any set (not only dyadic points), `m_0 < m_1 < …`. Level `i` cuts ℝ into cells of length
`2^{-(m_i+1)}`; `q i s ∈ S` is a representative of the cell of `s`. `edges i` is a finite list of pairs:
`(q (i+1) s, q i s)`, representatives of adjacent cells, and `(e n, q i (e n))` for `n ≤ i`, where `e` enumerates `S`.
If from a level on all edges have cost `≤ 2^{-i}`, then `|s-t| ≤ 2^{-(m_i+1)}` gives `ρ(s,t) ≤ 5·2^{-i}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ENNReal

namespace ChargeContinuity.S3

/-- a pseudometric on `S` with values in `[0,∞]`; nothing is said off `S` -/
structure IsPseudo (S : Set ℝ) (d : ℝ → ℝ → ℝ≥0∞) : Prop where
  self : ∀ s ∈ S, d s s = 0
  symm : ∀ s ∈ S, ∀ t ∈ S, d s t = d t s
  tri : ∀ s ∈ S, ∀ t ∈ S, ∀ r ∈ S, d s r ≤ d s t + d t r

theorem IsPseudo.mono {S T : Set ℝ} {d : ℝ → ℝ → ℝ≥0∞} (h : IsPseudo T d) (hST : S ⊆ T) : IsPseudo S d :=
  ⟨fun s hs => h.self s (hST hs), fun s hs t ht => h.symm s (hST hs) t (hST ht),
    fun s hs t ht r hr => h.tri s (hST hs) t (hST ht) r (hST hr)⟩

variable {S : Set ℝ} {m : ℕ → ℕ}

/-- the index of the cell of `x` at depth `n` (length `2^{-n}`) -/
def cell (n : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ) ^ n * x⌋

theorem cell_dist {n : ℕ} {x y : ℝ} {k : ℤ} (hx : cell n x = k) (hy : cell n y = k) : |x - y| ≤ (2 ^ n)⁻¹ := by
  have h := Int.abs_sub_lt_one_of_floor_eq_floor (hx.trans hy.symm)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] at h
  rw [← one_div, le_div_iff₀' (by positivity)]; exact h.le

theorem cell_adj {n : ℕ} {x y : ℝ} (h : cell n y = cell n x + 1) : |x - y| ≤ 2 * (2 ^ n)⁻¹ := by
  have hx1 := Int.floor_le ((2 : ℝ) ^ n * x); have hx2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have hy1 := Int.floor_le ((2 : ℝ) ^ n * y); have hy2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
  have h' : (⌊(2 : ℝ) ^ n * y⌋ : ℝ) = ⌊(2 : ℝ) ^ n * x⌋ + 1 := by
    rw [cell, cell] at h; rw [h]; push_cast; rfl
  have h3 : |(2 : ℝ) ^ n * (x - y)| ≤ 2 := by rw [mul_sub, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (by positivity)] at h3
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]; exact h3

/-- cells are nested -/
theorem cell_nested {n k : ℕ} (hnk : n ≤ k) {x y : ℝ} (h : cell k x = cell k y) : cell n x = cell n y := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have key : ∀ z : ℝ, cell n z = cell (n + l) z / ((2 ^ l : ℕ) : ℤ) := by
    intro z
    unfold cell
    rw [← Int.floor_div_natCast]
    congr 1
    rw [pow_add]; push_cast; field_simp
  rw [key x, key y, h]

theorem cell_close {n : ℕ} {x y : ℝ} (h : |x - y| ≤ (2 ^ n)⁻¹) :
    cell n x = cell n y ∨ cell n y = cell n x + 1 ∨ cell n x = cell n y + 1 := by
  have h1 : |(2 : ℝ) ^ n * x - 2 ^ n * y| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ n * |x - y| ≤ 2 ^ n * (2 ^ n)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  rw [abs_le] at h1
  have h2 : cell n x ≤ cell n y + 1 := by
    unfold cell; rw [← Int.floor_add_one]; exact Int.floor_le_floor (by linarith)
  have h3 : cell n y ≤ cell n x + 1 := by
    unfold cell; rw [← Int.floor_add_one]; exact Int.floor_le_floor (by linarith)
  omega

open Classical in
/-- a representative in `S` of the cell `k` -/
def rep (S : Set ℝ) (n : ℕ) (k : ℤ) : ℝ := if h : ∃ s ∈ S, cell n s = k then h.choose else 0

/-- the representative of the cell of `s` -/
def q (S : Set ℝ) (n : ℕ) (s : ℝ) : ℝ := rep S n (cell n s)

theorem q_mem {s : ℝ} (hs : s ∈ S) (n : ℕ) : q S n s ∈ S := by
  have h : ∃ t ∈ S, cell n t = cell n s := ⟨s, hs, rfl⟩
  rw [q, rep, dite_eq_left h]; exact h.choose_spec.1

theorem cell_q {s : ℝ} (hs : s ∈ S) (n : ℕ) : cell n (q S n s) = cell n s := by
  have h : ∃ t ∈ S, cell n t = cell n s := ⟨s, hs, rfl⟩
  rw [q, rep, dite_eq_left h]; exact h.choose_spec.2

/-- the cells which meet `[a,b]` -/
def cells (a b : ℝ) (n : ℕ) : Finset ℤ := Finset.Icc (cell n a) (cell n b)

theorem mem_cells {a b s : ℝ} (hs : s ∈ Icc a b) (n : ℕ) : cell n s ∈ cells a b n :=
  Finset.mem_Icc.2 ⟨Int.floor_le_floor (by have := hs.1; gcongr), Int.floor_le_floor (by have := hs.2; gcongr)⟩

theorem card_cells {a b : ℝ} (hab : a ≤ b) (n : ℕ) : ((cells a b n).card : ℝ) ≤ (b - a + 2) * 2 ^ n := by
  have h0 : cell n a ≤ cell n b := Int.floor_le_floor (by gcongr)
  have h1 : (((cells a b n).card : ℤ) : ℝ) = cell n b + 1 - cell n a := by
    rw [cells, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [Int.cast_natCast] at h1
  have h2 : (cell n b : ℝ) ≤ 2 ^ n * b := Int.floor_le _
  have h3 : (2 : ℝ) ^ n * a < cell n a + 1 := Int.lt_floor_add_one _
  have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [h1]; nlinarith

open Classical in
/-- the edges of level `i`: pairs in `S` at separation `≤ 2^{-m_i}` -/
def edges (S : Set ℝ) (m : ℕ → ℕ) (e : ℕ → ℝ) (a b : ℝ) (i : ℕ) : Finset (ℝ × ℝ) :=
  (((cells a b (m (i + 1) + 1)).image fun k => (rep S (m (i + 1) + 1) k, q S (m i + 1) (rep S (m (i + 1) + 1) k))) ∪
    ((cells a b (m i + 1)).image fun k => (rep S (m i + 1) k, rep S (m i + 1) (k + 1))) ∪
    ((Finset.range (i + 1)).image fun n => (e n, q S (m i + 1) (e n)))).filter
  fun p : ℝ × ℝ => p.1 ∈ S ∧ p.2 ∈ S ∧ |p.1 - p.2| ≤ (2 ^ m i)⁻¹

theorem edges_prop {e : ℕ → ℝ} {a b : ℝ} {i : ℕ} {p : ℝ × ℝ} (h : p ∈ edges S m e a b i) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ |p.1 - p.2| ≤ (2 ^ m i)⁻¹ := by
  classical
  unfold edges at h; exact (Finset.mem_filter.1 h).2

theorem card_edges (hm : StrictMono m) (e : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) (i : ℕ) :
    ((edges S m e a b i).card : ℝ) ≤ (4 * (b - a + 2) + 1) * 2 ^ m (i + 1) := by
  have h1 : (edges S m e a b i).card ≤
      (cells a b (m (i + 1) + 1)).card + (cells a b (m i + 1)).card + (i + 1) := by
    classical
    unfold edges
    refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    refine add_le_add ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)) ?_
    exact Finset.card_image_le.trans (Finset.card_range _).le
  have h2 : ((edges S m e a b i).card : ℝ) ≤
      (cells a b (m (i + 1) + 1)).card + (cells a b (m i + 1)).card + ((i + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 := card_cells hab (m (i + 1) + 1)
  have h4 := card_cells hab (m i + 1)
  have h5 : (2 : ℝ) ^ m i ≤ 2 ^ m (i + 1) := pow_le_pow_right₀ (by norm_num) (hm.monotone (Nat.le_succ i))
  have h6 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ m (i + 1) := by
    exact_mod_cast (hm.id_le (i + 1)).trans (Nat.lt_two_pow_self (n := m (i + 1))).le
  have h7 : (b - a + 2) * (2 : ℝ) ^ m i ≤ (b - a + 2) * 2 ^ m (i + 1) := by
    gcongr
  rw [pow_succ] at h3 h4
  linarith

variable {e : ℕ → ℝ} {a b : ℝ}

theorem half (n : ℕ) : 2 * ((2 : ℝ) ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ := by rw [pow_succ]; field_simp

theorem edge_parent (hm : StrictMono m) (hS : S ⊆ Icc a b) {s : ℝ} (hs : s ∈ S) (i : ℕ) :
    (q S (m (i + 1) + 1) s, q S (m i + 1) s) ∈ edges S m e a b i := by
  classical
  have h1 : m i + 1 ≤ m (i + 1) + 1 := by have := hm (Nat.lt_succ_self i); simp only [Nat.succ_eq_add_one] at this; omega
  have hc : cell (m i + 1) (q S (m (i + 1) + 1) s) = cell (m i + 1) s := cell_nested h1 (cell_q hs _)
  have h2 : q S (m i + 1) (q S (m (i + 1) + 1) s) = q S (m i + 1) s := by
    rw [q, hc]; rfl
  refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
    ⟨_, mem_cells (hS hs) _, ?_⟩)), q_mem hs _, q_mem hs _, ?_⟩
  · rw [← h2]; rfl
  · refine (cell_dist hc (cell_q hs _)).trans ?_
    have := half (m i); have : 0 < ((2 : ℝ) ^ (m i + 1))⁻¹ := by positivity
    linarith

theorem edge_adj (hS : S ⊆ Icc a b) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) {i : ℕ}
    (h : cell (m i + 1) t = cell (m i + 1) s + 1) :
    (q S (m i + 1) s, q S (m i + 1) t) ∈ edges S m e a b i := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
    ⟨_, mem_cells (hS hs) _, ?_⟩)), q_mem hs _, q_mem ht _, ?_⟩
  · rw [← h]; rfl
  · exact (cell_adj (by rw [cell_q ht, cell_q hs, h])).trans (half _).le

theorem edge_enum {n i : ℕ} (hn : n ≤ i) (he : e n ∈ S) :
    (e n, q S (m i + 1) (e n)) ∈ edges S m e a b i := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2
    ⟨n, Finset.mem_range.2 (by omega), rfl⟩), he, q_mem he _, ?_⟩
  refine (cell_dist rfl (cell_q he _)).trans ?_
  have := half (m i); have : 0 < ((2 : ℝ) ^ (m i + 1))⁻¹ := by positivity
  linarith

/-- **The deterministic chaining.** If from level `J` on all edges are cheap, then `ρ` has a modulus on all of `S`. -/
theorem chain (hm : StrictMono m) (hS : S ⊆ Icc a b) (he : S ⊆ range e) {d : ℝ → ℝ → ℝ≥0∞} (hd : IsPseudo S d)
    {J : ℕ} (hJ : ∀ i, J ≤ i → ∀ p ∈ edges S m e a b i, d p.1 p.2 ≤ (2⁻¹ : ℝ≥0∞) ^ i)
    {i : ℕ} (hi : J ≤ i) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : |s - t| ≤ (2 ^ (m i + 1))⁻¹) :
    d s t ≤ 5 * (2⁻¹ : ℝ≥0∞) ^ i := by
  have hu : ∀ j : ℕ, 2 * (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 2⁻¹ ^ j := fun j => by
    rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have key : ∀ x ∈ S, d x (q S (m i + 1) x) ≤ 2 * 2⁻¹ ^ i := by
    intro x hx
    obtain ⟨n, rfl⟩ := he hx
    have h : ∀ l j : ℕ, i ≤ j → j + l = max n i → d (e n) (q S (m j + 1) (e n)) ≤ 2 * 2⁻¹ ^ j := by
      intro l
      induction l with
      | zero =>
        intro j hj hjl
        refine (hJ j (hi.trans hj) _ (edge_enum (by omega) hx)).trans ?_
        exact le_mul_of_one_le_left zero_le (by norm_num)
      | succ l ih =>
        intro j hj hjl
        have h1 := ih (j + 1) (by omega) (by omega)
        have h2 := hJ j (hi.trans hj) _ (edge_parent hm hS hx j)
        rw [hu] at h1
        calc _ ≤ _ := hd.tri _ hx _ (q_mem hx (m (j + 1) + 1)) _ (q_mem hx _)
          _ ≤ 2⁻¹ ^ j + 2⁻¹ ^ j := add_le_add h1 h2
          _ = _ := (two_mul _).symm
    exact h (max n i - i) i le_rfl (by omega)
  have hmid : d (q S (m i + 1) s) (q S (m i + 1) t) ≤ 2⁻¹ ^ i := by
    rcases cell_close hst with h | h | h
    · rw [q, q, h, ← q, hd.self _ (q_mem ht _)]; exact zero_le
    · exact hJ i hi _ (edge_adj hS hs ht h)
    · rw [hd.symm _ (q_mem hs _) _ (q_mem ht _)]; exact hJ i hi _ (edge_adj hS ht hs h)
  have h2 := key t ht
  rw [hd.symm _ ht _ (q_mem ht _)] at h2
  calc d s t ≤ d s (q S (m i + 1) s) + d (q S (m i + 1) s) t := hd.tri _ hs _ (q_mem hs _) _ ht
    _ ≤ d s (q S (m i + 1) s) + (d (q S (m i + 1) s) (q S (m i + 1) t) + d (q S (m i + 1) t) t) := by
        gcongr; exact hd.tri _ (q_mem hs _) _ (q_mem ht _) _ ht
    _ ≤ 2 * 2⁻¹ ^ i + (2⁻¹ ^ i + 2 * 2⁻¹ ^ i) := by gcongr; exact key s hs
    _ = _ := by ring

end ChargeContinuity.S3
