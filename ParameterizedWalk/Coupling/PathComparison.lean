import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Real.Basic

/-!
# Deterministic path comparison (Paper Lemmas 7.2, 7.3)

Blueprint W4 §7. The second function `g` takes values in `Option E` (`none` is the point `∞` of the paper); all suprema
are written as universally quantified bounds, so that no boundedness of the paths is needed.

* `norm_sub_le_of_chain`: Paper Lemma 7.2, inequality (7.3);
* `norm_stopped_sub_le`: Paper Lemma 7.3, inequality (7.6).
-/

open Set

namespace ParameterizedWalk

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A point between `t 0` and `t N`, `1 ≤ N`, lies in some `[t i, t (i + 1)]`, `i < N`. -/
lemma exists_mem_Icc_of_le_of_le {t : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (h0 : t 0 ≤ r) (hrN : r ≤ t N) :
    ∃ i < N, t i ≤ r ∧ r ≤ t (i + 1) := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨0, by omega, h0, hrN⟩
  | succ M hM ih =>
    by_cases hr : r ≤ t M
    · obtain ⟨i, hi, h⟩ := ih hr
      exact ⟨i, by omega, h⟩
    · exact ⟨M, by omega, (not_le.mp hr).le, hrN⟩

/-- The consequences of (7.2) on the partitions, used in Paper Lemma 7.2: the point `s i` lies to the left of `t (i + 1)` and
the point `s (i + 1)` lies to the right of `t i`. -/
lemma chain_order_of_close {N : ℕ} {t s : ℕ → ℝ} {gap : ℝ} (hgap : ∀ i ≤ N, gap ≤ t (i + 1) - t i)
    (hclose : ∀ i ≤ N + 1, |s i - t i| ≤ gap / 2) (hgap0 : 0 ≤ gap) :
    (∀ i < N + 1, s i ≤ t (i + 1)) ∧ (∀ i < N + 1, t i ≤ s (i + 1)) := by
  constructor
  · intro i hi
    have h₁ := hgap i (by omega)
    have h₂ := abs_le.mp (hclose i (by omega))
    linarith [h₂.2]
  · intro i hi
    have h₁ := hgap i (by omega)
    have h₂ := abs_le.mp (hclose (i + 1) (by omega))
    linarith [h₂.1]

/-- Paper Lemma 7.2, inequality (7.3). Let `f : ℝ → E` and `g : ℝ → Option E`, `1 ≤ N`, and let `s` be nondecreasing on
`{0, …, N + 1}` with `s 0 = t 0`, and suppose (7.2): `|s i - t i| ≤ gap / 2` for `i ≤ N + 1`, where `gap ≤ t (i + 1) - t i`
for `i ≤ N`. Suppose that `f` moves by at most `Cf` from `t i` on `[t i, t (i + 1)]`, `i < N`, that
`‖f (t i) - g (s i)‖ ≤ Cm` for `i ≤ N`, and that `g` oscillates by at most `Cg` on each `[s i, s (i + 1)]`, `i ≤ N`, over
finite values. Then `‖f r - g r‖ ≤ Cf + Cm + 2 Cg` for all `r ∈ [t 0, t N]` with `g r` finite.

Here `G i` is the (finite) value `g (s i)`, which is the paper's hypothesis `g (s i) ≠ ∞`. -/
theorem norm_sub_le_of_chain {f : ℝ → E} {g : ℝ → Option E} {N : ℕ} (hN : 1 ≤ N) {t s : ℕ → ℝ} {G : ℕ → E}
    {gap Cf Cm Cg : ℝ} (hs0 : s 0 = t 0) (hsmono : ∀ i ≤ N, s i ≤ s (i + 1))
    (hsG : ∀ i ≤ N + 1, g (s i) = some (G i)) (hgap : ∀ i ≤ N, gap ≤ t (i + 1) - t i)
    (hclose : ∀ i ≤ N + 1, |s i - t i| ≤ gap / 2) (hgap0 : 0 ≤ gap)
    (hf : ∀ i < N, ∀ r ∈ Icc (t i) (t (i + 1)), ‖f r - f (t i)‖ ≤ Cf)
    (hm : ∀ i ≤ N, ‖f (t i) - G i‖ ≤ Cm)
    (hg : ∀ i ≤ N, ∀ r r' : ℝ, r ∈ Icc (s i) (s (i + 1)) → r' ∈ Icc (s i) (s (i + 1)) →
      ∀ a b : E, g r = some a → g r' = some b → ‖a - b‖ ≤ Cg)
    {r : ℝ} (hr0 : t 0 ≤ r) (hrN : r ≤ t N) {a : E} (hra : g r = some a) :
    ‖f r - a‖ ≤ Cf + Cm + 2 * Cg := by
  obtain ⟨hleft, hright⟩ := chain_order_of_close hgap hclose hgap0
  obtain ⟨i, hi, hir, hri⟩ := exists_mem_Icc_of_le_of_le hN hr0 hrN
  have hCg : 0 ≤ Cg :=
    (norm_nonneg _).trans (hg 0 (by omega) (s 0) (s 0) ⟨le_rfl, hsmono 0 (by omega)⟩ ⟨le_rfl, hsmono 0 (by omega)⟩
      _ _ (hsG 0 (by omega)) (hsG 0 (by omega)))
  have h₁ := hf i hi r ⟨hir, hri⟩
  have h₂ := hm i (by omega)
  have hrs : ‖G i - a‖ ≤ 2 * Cg := by
    rcases le_total r (s i) with hrsi | hrsi
    · -- `r ∈ [s (i - 1), s i]`.
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have hreq : r = s 0 := le_antisymm hrsi (hs0 ▸ hr0)
        have : ‖G 0 - a‖ ≤ Cg :=
          hg 0 (by omega) (s 0) r ⟨le_rfl, hsmono 0 (by omega)⟩ ⟨hreq.ge, hreq.le.trans (hsmono 0 (by omega))⟩ _ _
            (hsG 0 (by omega)) hra
        linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hsj : s j ≤ r := (hleft j (by omega)).trans hir
        have : ‖G (j + 1) - a‖ ≤ Cg :=
          hg j (by omega) (s (j + 1)) r ⟨hsmono j (by omega), le_rfl⟩ ⟨hsj, hrsi⟩ _ _ (hsG (j + 1) (by omega)) hra
        linarith
    · rcases le_total r (s (i + 1)) with hrs' | hrs'
      · have : ‖G i - a‖ ≤ Cg :=
          hg i (by omega) (s i) r ⟨le_rfl, hsmono i (by omega)⟩ ⟨hrsi, hrs'⟩ _ _ (hsG i (by omega)) hra
        linarith
      · -- `r ∈ [s (i + 1), s (i + 2)]`, as `r ≤ t (i + 1) ≤ s (i + 2)`.
        have hr2 : r ≤ s (i + 2) := hri.trans (hright (i + 1) (by omega))
        have h₃ : ‖G i - G (i + 1)‖ ≤ Cg :=
          hg i (by omega) (s i) (s (i + 1)) ⟨le_rfl, hsmono i (by omega)⟩ ⟨hsmono i (by omega), le_rfl⟩ _ _
            (hsG i (by omega)) (hsG (i + 1) (by omega))
        have h₄ : ‖G (i + 1) - a‖ ≤ Cg :=
          hg (i + 1) (by omega) (s (i + 1)) r ⟨le_rfl, hsmono (i + 1) (by omega)⟩ ⟨hrs', hr2⟩ _ _
            (hsG (i + 1) (by omega)) hra
        calc ‖G i - a‖ = ‖(G i - G (i + 1)) + (G (i + 1) - a)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖G i - G (i + 1)‖ + ‖G (i + 1) - a‖ := norm_add_le _ _
          _ ≤ 2 * Cg := by linarith
  calc ‖f r - a‖ = ‖(f r - f (t i)) + (f (t i) - G i) + (G i - a)‖ := by
        rw [sub_add_sub_cancel, sub_add_sub_cancel]
    _ ≤ ‖f r - f (t i)‖ + ‖f (t i) - G i‖ + ‖G i - a‖ := norm_add₃_le
    _ ≤ Cf + Cm + 2 * Cg := by linarith

/-- Paper Lemma 7.3, inequality (7.6), for times in any linear order. If `g (min t q)` is finite, equal to `a`, and `f` is
within `C₁` of `g` at the finite values of `g` up to time `q`, and `f` oscillates by at most `C₂` on `[min p q, max p q]`, then
`‖f (min t p) - a‖ ≤ C₁ + C₂`. -/
theorem norm_stopped_sub_le {T : Type*} [LinearOrder T] {f : T → E} {g : T → Option E} {p q t : T} {a : E} {C₁ C₂ : ℝ}
    (ha : g (min t q) = some a) (h₁ : ∀ s ≤ q, ∀ b, g s = some b → ‖f s - b‖ ≤ C₁)
    (h₂ : ∀ s s', s ∈ Icc (min p q) (max p q) → s' ∈ Icc (min p q) (max p q) → ‖f s - f s'‖ ≤ C₂) :
    ‖f (min t p) - a‖ ≤ C₁ + C₂ := by
  have hfirst : ‖f (min t q) - a‖ ≤ C₁ := h₁ _ (min_le_right _ _) a ha
  have hC₂ : 0 ≤ C₂ :=
    (norm_nonneg _).trans (h₂ (min p q) (min p q) ⟨le_rfl, min_le_of_left_le (le_max_left _ _)⟩
      ⟨le_rfl, min_le_of_left_le (le_max_left _ _)⟩)
  have hsecond : ‖f (min t p) - f (min t q)‖ ≤ C₂ := by
    rcases le_total t (min p q) with ht | ht
    · have hp : min t p = t := min_eq_left (ht.trans (min_le_left _ _))
      have hq : min t q = t := min_eq_left (ht.trans (min_le_right _ _))
      rw [hp, hq, sub_self, norm_zero]
      exact hC₂
    · have mem : ∀ u, u = p ∨ u = q → min t u ∈ Icc (min p q) (max p q) := by
        rintro u (rfl | rfl)
        · exact ⟨le_min ht (min_le_left _ _), (min_le_right _ _).trans (le_max_left _ _)⟩
        · exact ⟨le_min ht (min_le_right _ _), (min_le_right _ _).trans (le_max_right _ _)⟩
      exact h₂ _ _ (mem p (Or.inl rfl)) (mem q (Or.inr rfl))
  calc ‖f (min t p) - a‖ = ‖(f (min t p) - f (min t q)) + (f (min t q) - a)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f (min t p) - f (min t q)‖ + ‖f (min t q) - a‖ := norm_add_le _ _
    _ ≤ C₁ + C₂ := by linarith

end ParameterizedWalk
