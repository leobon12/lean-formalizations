import Mathlib.Tactic
import LQGMetric.Perc.DualityMain

/-!
# Two colours on a rectangular grid of `ℤ²`

The planar duality `LQGMetric.percGoodLR_or_percBadTB` (combinatorial, no Brouwer) gives more:
the crossing of one of the two colours, chosen in advance, is a nearest-neighbour path, and rectangles are allowed.
-/

set_option autoImplicit false
open Relation

namespace ThickPoints.Ga

/-- Star adjacency: the sites differ by at most `1` in each coordinate (equal sites are allowed). -/
def StarAdj (u v : ℤ × ℤ) : Prop := |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1

/-- Nearest neighbours: the sites share an edge. -/
def EdgeAdj (u v : ℤ × ℤ) : Prop := |u.1 - v.1| + |u.2 - v.2| = 1

/-- The sites of the grid `{0,…,M} × {0,…,N}`. -/
def GridSite (M N : ℕ) (v : ℤ × ℤ) : Prop := (0 ≤ v.1 ∧ v.1 ≤ M) ∧ (0 ≤ v.2 ∧ v.2 ≤ N)

/-- `p 0, …, p n` is a sequence of sites of the grid with colour `C`, consecutive ones being `Adj`-related. -/
structure IsChainIn (Adj : ℤ × ℤ → ℤ × ℤ → Prop) (M N : ℕ) (C : ℤ × ℤ → Prop) (n : ℕ) (p : ℕ → ℤ × ℤ) : Prop where
  grid : ∀ k ≤ n, GridSite M N (p k)
  colour : ∀ k ≤ n, C (p k)
  adj : ∀ k < n, Adj (p k) (p (k + 1))

/-- A crossing with colour `C` from the column `x₁ = 0` to the column `x₁ = M`. -/
def CrossLR (Adj : ℤ × ℤ → ℤ × ℤ → Prop) (M N : ℕ) (C : ℤ × ℤ → Prop) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), IsChainIn Adj M N C n p ∧ (p 0).1 = 0 ∧ (p n).1 = M

/-- A crossing with colour `C` from the row `x₂ = 0` to the row `x₂ = N`. -/
def CrossBT (Adj : ℤ × ℤ → ℤ × ℤ → Prop) (M N : ℕ) (C : ℤ × ℤ → Prop) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), IsChainIn Adj M N C n p ∧ (p 0).2 = 0 ∧ (p n).2 = N

/-- A chain of a relation as a sequence. -/
theorem exists_seq {α : Type*} {r : α → α → Prop} {a b : α} (h : ReflTransGen r a b) :
    ∃ (n : ℕ) (p : ℕ → α), p 0 = a ∧ p n = b ∧ ∀ k < n, r (p k) (p (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, p, h0, hn, hp⟩ := ih
    refine ⟨n + 1, fun k => if k ≤ n then p k else c, by simp [h0], by simp, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hp k h
    · simpa [hn] using hbc

theorem EdgeAdj.star {u v : ℤ × ℤ} (h : EdgeAdj u v) : StarAdj u v := by
  unfold EdgeAdj at h
  exact ⟨by linarith [abs_nonneg (u.2 - v.2)], by linarith [abs_nonneg (u.1 - v.1)]⟩

theorem CrossLR.mono {A A' : ℤ × ℤ → ℤ × ℤ → Prop} {M N : ℕ} {C C' : ℤ × ℤ → Prop} (hA : ∀ u v, A u v → A' u v)
    (hC : ∀ v, GridSite M N v → C v → C' v) (h : CrossLR A M N C) : CrossLR A' M N C' := by
  obtain ⟨n, p, hp, h0, h1⟩ := h
  exact ⟨n, p, ⟨hp.grid, fun k hk => hC _ (hp.grid k hk) (hp.colour k hk), fun k hk => hA _ _ (hp.adj k hk)⟩, h0, h1⟩

theorem CrossBT.mono {A A' : ℤ × ℤ → ℤ × ℤ → Prop} {M N : ℕ} {C C' : ℤ × ℤ → Prop} (hA : ∀ u v, A u v → A' u v)
    (hC : ∀ v, GridSite M N v → C v → C' v) (h : CrossBT A M N C) : CrossBT A' M N C' := by
  obtain ⟨n, p, hp, h0, h1⟩ := h
  exact ⟨n, p, ⟨hp.grid, fun k hk => hC _ (hp.grid k hk) (hp.colour k hk), fun k hk => hA _ _ (hp.adj k hk)⟩, h0, h1⟩

/-- Exchange of the two coordinates. -/
theorem CrossLR.swap {A : ℤ × ℤ → ℤ × ℤ → Prop} {M N : ℕ} {C : ℤ × ℤ → Prop} (h : CrossLR A M N C) :
    CrossBT (fun u v => A u.swap v.swap) N M fun v => C v.swap := by
  obtain ⟨n, p, hp, h0, h1⟩ := h
  exact ⟨n, fun k => (p k).swap, ⟨fun k hk => (hp.grid k hk).symm, hp.colour, hp.adj⟩, h0, h1⟩

/-- Exchange of the two coordinates. -/
theorem CrossBT.swap {A : ℤ × ℤ → ℤ × ℤ → Prop} {M N : ℕ} {C : ℤ × ℤ → Prop} (h : CrossBT A M N C) :
    CrossLR (fun u v => A u.swap v.swap) N M fun v => C v.swap := by
  obtain ⟨n, p, hp, h0, h1⟩ := h
  exact ⟨n, fun k => (p k).swap, ⟨fun k hk => (hp.grid k hk).symm, hp.colour, hp.adj⟩, h0, h1⟩

/-- **Duality, first strong form**, in a rectangle: the white crossing is a nearest-neighbour path, and the black sites of the
other crossing are not white. -/
theorem crossLR_edge_or_crossBT_star (M N : ℕ) (W : ℤ × ℤ → Prop) :
    CrossLR EdgeAdj M N W ∨ CrossBT StarAdj M N fun v => ¬ W v := by
  have key : ∀ v, LQGMetric.percInGrid (M + 1) (N + 1) v → GridSite M N v := by
    rintro v ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by omega⟩, h3, by omega⟩
  rcases LQGMetric.percGoodLR_or_percBadTB (M + 1) (N + 1) W (by omega) (by omega) with h | h
  · left
    obtain ⟨a, b, ha, hb, hag, haW, hab⟩ := h
    obtain ⟨n, p, h0, hn, hp⟩ := exists_seq hab
    have hs : ∀ k ≤ n, GridSite M N (p k) ∧ W (p k) := by
      rintro (_ | k) hk
      · rw [h0]; exact ⟨key _ hag, haW⟩
      · obtain ⟨-, -, h3, h4, -⟩ := hp k hk; exact ⟨key _ h3, h4⟩
    refine ⟨n, p, ⟨fun k hk => (hs k hk).1, fun k hk => (hs k hk).2, fun k hk => ?_⟩, by rw [h0, ha], by rw [hn, hb]; ring⟩
    obtain ⟨-, -, -, -, h5⟩ := hp k hk
    simp only [LQGMetric.PercAdj4] at h5; simp only [EdgeAdj, abs]; omega
  · right
    obtain ⟨a, b, ha, hb, hag, haW, hab⟩ := h
    obtain ⟨n, p, h0, hn, hp⟩ := exists_seq hab
    have hs : ∀ k ≤ n, GridSite M N (p k) ∧ ¬ W (p k) := by
      rintro (_ | k) hk
      · rw [h0]; exact ⟨key _ hag, haW⟩
      · obtain ⟨-, -, h3, h4, -⟩ := hp k hk; exact ⟨key _ h3, h4⟩
    refine ⟨n, fun k => p (n - k), ⟨fun k _ => (hs _ (Nat.sub_le n k)).1, fun k _ => (hs _ (Nat.sub_le n k)).2,
      fun k hk => ?_⟩, by simp [hn, hb], by simp [h0, ha]⟩
    obtain ⟨-, -, -, -, h5⟩ := hp (n - (k + 1)) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at h5
    simp only [LQGMetric.PercAdjK] at h5; simp only [StarAdj, abs]; omega

/-- **Duality, second strong form**, in a rectangle: the black crossing is a nearest-neighbour path. -/
theorem crossLR_star_or_crossBT_edge (M N : ℕ) (B : ℤ × ℤ → Prop) :
    CrossLR StarAdj M N (fun v => ¬ B v) ∨ CrossBT EdgeAdj M N B := by
  rcases crossLR_edge_or_crossBT_star N M fun v => B v.swap with h | h
  · exact Or.inr (h.swap.mono (fun u v h => (add_comm _ _).trans h) fun _ _ h => h)
  · exact Or.inl (h.swap.mono (fun u v h => h.symm) fun _ _ h => h)

/-- **Two colours in a rectangle `{0,…,M} × {0,…,N}`.** -/
theorem two_colours (M N : ℕ) {W B : ℤ × ℤ → Prop} (h : ∀ v, GridSite M N v → W v ∨ B v) :
    CrossLR StarAdj M N W ∨ CrossBT StarAdj M N B :=
  (crossLR_edge_or_crossBT_star M N W).imp (CrossLR.mono (fun _ _ => EdgeAdj.star) fun _ _ h => h)
    (CrossBT.mono (fun _ _ h => h) fun v hv hW => (h v hv).resolve_left hW)

end ThickPoints.Ga
