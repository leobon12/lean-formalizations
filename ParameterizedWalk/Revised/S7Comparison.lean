import ParameterizedWalk.Coupling.PathComparison
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.CompleteLattice.Basic

/-!
# Lemmas 7.2 and 7.3 of the revised paper in their printed form (packet PW2-M3)

Revised paper of 7 Dec 2026, §7, PDF p. 46. The printed lemmas compare two functions on intervals, `f : [0, A] → ℝ^d`,
`g : [0, B] → ℝ^d`, through suprema of distances. Here the functions are maps on the subtypes `Icc 0 A`, `Icc 0 B`, the
suprema are taken in `[0, ∞]` (`ℝ≥0∞`, so that unbounded functions are allowed and an empty supremum is `0`), and each
supremum ranges exactly over the printed index set (points of the domains with the printed constraints).

* `lemma72_enorm`: Lemma 7.2, (7.3), for functions with values in any seminormed group, from the existing
  `norm_sub_le_of_chain` (the version with real bounds and `Option`-valued `g`);
* `lemma73_enorm`: Lemma 7.3, (7.6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A bound in `[0, ∞]` on `edist x y` gives the bound `‖x - y‖ ≤ a.toReal` when `a < ∞`. -/
lemma norm_sub_le_toReal_of_edist_le {x y : E} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : edist x y ≤ a) : ‖x - y‖ ≤ a.toReal := by
  rw [edist_dist, dist_eq_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal ha).1 h

/-- A chain of inequalities `u i ≤ u (i + 1)` for `i < N` gives `u i ≤ u j` for `i ≤ j ≤ N`. -/
lemma le_of_chain {u : ℕ → ℝ} {N : ℕ} (hu : ∀ i < N, u i ≤ u (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hu k (by omega))

/-- **Paper Lemma 7.2** (revised paper, PDF p. 46), inequality (7.3), in its printed form, for functions with values in a
seminormed group. `f : [0, A] → E`, `g : [0, B] → E`; `0 = t_0 ≤ … ≤ t_{n+1} = A`, `0 = s_0 ≤ … ≤ s_{n+1} = B` with (7.2)
`max_{0 ≤ i ≤ n+1} |s_i - t_i| ≤ ½ min_{0 ≤ i ≤ n} |t_i - t_{i+1}|`. Then
`sup_{0 ≤ t ≤ t_n} |f(t) - g(t)| ≤ sup{|f(t) - f(t_i)| : 0 ≤ i ≤ n-1, t_i ≤ t ≤ t_{i+1}} + max_{0 ≤ i ≤ n} |f(t_i) - g(s_i)|
+ 2 sup{|g(t) - g(s)| : 0 ≤ i ≤ n, s_i ≤ s, t ≤ s_{i+1}}`. The suprema are in `[0, ∞]`; the left one ranges over the points
`r ∈ [0, t_n]` (as points of both domains: `t_n ≤ A, B` follows from (7.2)). Proof: `norm_sub_le_of_chain` (case `n ≥ 1`;
for `n = 0` the left side is `|f(0) - g(0)|`, the `i = 0` term of the maximum). -/
theorem lemma72_enorm {A B : ℝ} (f : Icc (0 : ℝ) A → E) (g : Icc (0 : ℝ) B → E) (n : ℕ) (t s : ℕ → ℝ)
    (ht0 : t 0 = 0) (ht : ∀ i ≤ n, t i ≤ t (i + 1)) (htA : t (n + 1) = A)
    (hs0 : s 0 = 0) (hs : ∀ i ≤ n, s i ≤ s (i + 1)) (hsB : s (n + 1) = B)
    (h72 : (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one (fun i => |s i - t i|) ≤
      1 / 2 * (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun i => |t i - t (i + 1)|)) :
    ⨆ (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) B) (_ : (r : ℝ) = r') (_ : (r : ℝ) ≤ t n), edist (f r) (g r') ≤
      (⨆ (i : ℕ) (_ : i + 1 ≤ n) (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) A) (_ : (r' : ℝ) = t i)
          (_ : t i ≤ r ∧ (r : ℝ) ≤ t (i + 1)), edist (f r) (f r')) +
      (⨆ (i : ℕ) (_ : i ≤ n) (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) B) (_ : (r : ℝ) = t i) (_ : (r' : ℝ) = s i),
          edist (f r) (g r')) +
      2 * ⨆ (i : ℕ) (_ : i ≤ n) (r : Icc (0 : ℝ) B) (r' : Icc (0 : ℝ) B) (_ : s i ≤ r ∧ (r : ℝ) ≤ s (i + 1))
          (_ : s i ≤ r' ∧ (r' : ℝ) ≤ s (i + 1)), edist (g r) (g r') := by
  classical
  set a₁ := ⨆ (i : ℕ) (_ : i + 1 ≤ n) (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) A) (_ : (r' : ℝ) = t i)
    (_ : t i ≤ r ∧ (r : ℝ) ≤ t (i + 1)), edist (f r) (f r') with ha₁
  set a₂ := ⨆ (i : ℕ) (_ : i ≤ n) (r : Icc (0 : ℝ) A) (r' : Icc (0 : ℝ) B) (_ : (r : ℝ) = t i)
    (_ : (r' : ℝ) = s i), edist (f r) (g r') with ha₂
  set a₃ := ⨆ (i : ℕ) (_ : i ≤ n) (r : Icc (0 : ℝ) B) (r' : Icc (0 : ℝ) B) (_ : s i ≤ r ∧ (r : ℝ) ≤ s (i + 1))
    (_ : s i ≤ r' ∧ (r' : ℝ) ≤ s (i + 1)), edist (g r) (g r') with ha₃
  -- the consequences of (7.2)
  set gap := (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun i => |t i - t (i + 1)|) with hgapdef
  have hgap0 : 0 ≤ gap := Finset.le_inf' _ _ fun i _ => abs_nonneg _
  have hgap : ∀ i ≤ n, gap ≤ t (i + 1) - t i := by
    intro i hi
    have h := Finset.inf'_le (fun i => |t i - t (i + 1)|) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ht i hi))] at h
  have hclose : ∀ i ≤ n + 1, |s i - t i| ≤ gap / 2 := by
    intro i hi
    have h := (Finset.sup'_le_iff _ _).1 h72 i (Finset.mem_range.2 (by omega))
    linarith
  -- positions of the partition points
  have htle : ∀ i j, i ≤ j → j ≤ n + 1 → t i ≤ t j := fun i j hij hj =>
    le_of_chain (u := t) (N := n + 1) (fun k hk => ht k (by omega)) hij hj
  have hsle : ∀ i j, i ≤ j → j ≤ n + 1 → s i ≤ s j := fun i j hij hj =>
    le_of_chain (u := s) (N := n + 1) (fun k hk => hs k (by omega)) hij hj
  have htmem : ∀ i ≤ n + 1, t i ∈ Icc (0 : ℝ) A := fun i hi =>
    ⟨ht0 ▸ htle 0 i (Nat.zero_le _) hi, htA ▸ htle i (n + 1) hi le_rfl⟩
  have hsmem : ∀ i ≤ n + 1, s i ∈ Icc (0 : ℝ) B := fun i hi =>
    ⟨hs0 ▸ hsle 0 i (Nat.zero_le _) hi, hsB ▸ hsle i (n + 1) hi le_rfl⟩
  -- trivial cases: an infinite supremum on the right
  rcases eq_or_ne a₁ ⊤ with h1 | h1
  · rw [h1, top_add, top_add]; exact le_top
  rcases eq_or_ne a₂ ⊤ with h2 | h2
  · rw [h2, add_top, top_add]; exact le_top
  rcases eq_or_ne a₃ ⊤ with h3 | h3
  · rw [h3, ENNReal.mul_top (by norm_num), add_top]; exact le_top
  have hsum : a₁ + a₂ + 2 * a₃ = ENNReal.ofReal (a₁.toReal + a₂.toReal + 2 * a₃.toReal) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2, ENNReal.ofReal_toReal h3]
    norm_num
  rw [hsum]
  refine iSup_le fun r => iSup_le fun r' => iSup_le fun hrr' => iSup_le fun hrn => ?_
  rw [edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: the only point is `r = 0 = t_0 = s_0`
    subst hn
    have hr0 : (r : ℝ) = t 0 := le_antisymm hrn (by rw [ht0]; exact r.2.1)
    have hr'0 : (r' : ℝ) = s 0 := by rw [← hrr', hr0, ht0, hs0]
    have hle : edist (f r) (g r') ≤ a₂ := le_iSup₂_of_le 0 le_rfl (le_iSup₂_of_le r r' (le_iSup₂_of_le hr0 hr'0 le_rfl))
    have := norm_sub_le_toReal_of_edist_le h2 hle
    have h1' : 0 ≤ a₁.toReal := ENNReal.toReal_nonneg
    have h3' : 0 ≤ a₃.toReal := ENNReal.toReal_nonneg
    linarith
  · -- `n ≥ 1`: the chain comparison `norm_sub_le_of_chain`
    set F : ℝ → E := fun x => if h : x ∈ Icc (0 : ℝ) A then f ⟨x, h⟩ else 0 with hFdef
    set Gx : ℝ → E := fun x => if h : x ∈ Icc (0 : ℝ) B then g ⟨x, h⟩ else 0 with hGxdef
    set Go : ℝ → Option E := fun x => if x ∈ Icc (0 : ℝ) B then some (Gx x) else none with hGodef
    have hF : ∀ x (h : x ∈ Icc (0 : ℝ) A), F x = f ⟨x, h⟩ := fun x h => by simp only [hFdef, h, dite_true]
    have hGx : ∀ x (h : x ∈ Icc (0 : ℝ) B), Gx x = g ⟨x, h⟩ := fun x h => by simp only [hGxdef, h, dite_true]
    have hGo : ∀ x, x ∈ Icc (0 : ℝ) B → Go x = some (Gx x) := fun x h => by simp only [hGodef, h, ite_true]
    have hGo' : ∀ x a, Go x = some a → ∃ h : x ∈ Icc (0 : ℝ) B, a = g ⟨x, h⟩ := by
      intro x a hx
      by_cases h : x ∈ Icc (0 : ℝ) B
      · rw [hGo x h, Option.some.injEq] at hx
        exact ⟨h, by rw [← hx, hGx x h]⟩
      · simp only [hGodef, h, ite_false, reduceCtorEq] at hx
    have hchain := norm_sub_le_of_chain (E := E) (f := F) (g := Go) (N := n) (t := t) (s := s)
      (G := fun i => Gx (s i)) (gap := gap) (Cf := a₁.toReal) (Cm := a₂.toReal) (Cg := a₃.toReal) hn
      (by rw [hs0, ht0]) hs (fun i hi => hGo _ (hsmem i hi)) hgap hclose hgap0
      (fun i hi x hx => by
        have hxA : x ∈ Icc (0 : ℝ) A :=
          ⟨(htmem i (by omega)).1.trans hx.1, hx.2.trans (htmem (i + 1) (by omega)).2⟩
        rw [hF x hxA, hF (t i) (htmem i (by omega))]
        exact norm_sub_le_toReal_of_edist_le h1 (le_iSup₂_of_le i (by omega)
          (le_iSup₂_of_le ⟨x, hxA⟩ ⟨t i, htmem i (by omega)⟩ (le_iSup₂_of_le rfl ⟨hx.1, hx.2⟩ le_rfl))))
      (fun i hi => by
        rw [hF (t i) (htmem i (by omega)), hGx (s i) (hsmem i (by omega))]
        exact norm_sub_le_toReal_of_edist_le h2 (le_iSup₂_of_le i hi
          (le_iSup₂_of_le ⟨t i, htmem i (by omega)⟩ ⟨s i, hsmem i (by omega)⟩ (le_iSup₂_of_le rfl rfl le_rfl))))
      (fun i hi x x' hx hx' a b ha hb => by
        obtain ⟨hxB, rfl⟩ := hGo' x a ha
        obtain ⟨hx'B, rfl⟩ := hGo' x' b hb
        exact norm_sub_le_toReal_of_edist_le h3 (le_iSup₂_of_le i hi
          (le_iSup₂_of_le ⟨x, hxB⟩ ⟨x', hx'B⟩ (le_iSup₂_of_le ⟨hx.1, hx.2⟩ ⟨hx'.1, hx'.2⟩ le_rfl))))
      (r := r) (by rw [ht0]; exact r.2.1) hrn (a := g r') (by rw [hrr', hGo _ r'.2, hGx _ r'.2])
    rwa [hF r r.2] at hchain

/-- **Paper Lemma 7.3** (revised paper, PDF p. 46), inequality (7.6), in its printed form, for functions with values in a
seminormed group: `f, g : [0, T] → E`, `0 ≤ c ≤ a, b ≤ T` (points `a, b, c` of `[0, T]` with `c ≤ a`, `c ≤ b`). Then
`sup_{0 ≤ t ≤ T} |f(t ∧ a) - g(t ∧ b)| ≤ sup_{0 ≤ t ≤ T} |f(t) - g(t)| + sup_{c ≤ s, t ≤ T} |f(s) - f(t)|`, the suprema in
`[0, ∞]`. Proof: the triangle inequality at `t ∧ b`; `t ∧ a = t ∧ b` if `t ≤ c`, and `t ∧ a, t ∧ b ∈ [c, T]` otherwise. -/
theorem lemma73_enorm {T : ℝ} (f g : Icc (0 : ℝ) T → E) (a b c : Icc (0 : ℝ) T) (hca : c ≤ a) (hcb : c ≤ b) :
    ⨆ t : Icc (0 : ℝ) T, edist (f (min t a)) (g (min t b)) ≤
      (⨆ t : Icc (0 : ℝ) T, edist (f t) (g t)) +
        ⨆ (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) T) (_ : c ≤ s ∧ c ≤ t), edist (f s) (f t) := by
  refine iSup_le fun t => ?_
  calc edist (f (min t a)) (g (min t b)) ≤ edist (f (min t a)) (f (min t b)) + edist (f (min t b)) (g (min t b)) :=
        edist_triangle _ _ _
    _ ≤ (⨆ (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) T) (_ : c ≤ s ∧ c ≤ t), edist (f s) (f t)) +
          ⨆ t : Icc (0 : ℝ) T, edist (f t) (g t) := by
        refine add_le_add ?_ (le_iSup (fun t : Icc (0 : ℝ) T => edist (f t) (g t)) (min t b))
        rcases le_total t c with htc | hct
        · rw [min_eq_left (htc.trans hca), min_eq_left (htc.trans hcb), edist_self]
          exact zero_le
        · exact le_iSup₂_of_le (min t a) (min t b) (le_iSup_of_le ⟨le_min hct hca, le_min hct hcb⟩ le_rfl)
    _ = _ := add_comm _ _

end ParameterizedWalk.Revised
