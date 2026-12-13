import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# H6b — Lemma A2 (random signs), deterministic form (`HESS:lemA2`, `HESS:lemA2#sign-variance`)

Packet P-LS-H6b (ruling LS18) of `planning/PACKETS-LS.md`; LS-HESS §6 Lemma A2 (blueprint `blueprint/LS-HESS.md`
L521–L536).

For a dot-orthonormal family `φ_1, …, φ_k` of vectors on `ι × α` (sites `ι`, coordinates `α` in a site) and signs
`ε ∈ {±1}^k`, put `x_ε = Σ_l ε_l φ_l`, `|P_j x|² = Σ_a x(j,a)²` and `T_j = Σ_l |P_j φ_l|²`. Then

* `sum_sum_sgn_sq_le` (**`HESS:lemA2#sign-variance`**): `Σ_ε Σ_j (|P_j x_ε|² − T_j)² ≤ 2^k · 2k`, from
  `|P_j x_ε|² − T_j = Σ_{l ≠ l'} ε_l ε_l' ⟨P_jφ_l, P_jφ_l'⟩`, the sign sums `sum_sgn_four` (a sign that occurs once is
  flipped by an involution) and Bessel's inequality `sum_dot_sq_le`;
* `exists_signs_balanced` (**`HESS:lemA2`**, the averaging step): some sign vector has
  `Σ_j (|P_j x|² − T_j)² ≤ 2k`.

The source's `w_ε = Σ ε_i √f(λ_i) φ_i` with a weight `F = f(X)` is used here with `F` a projection (`f ∈ {0,1}`); the
weights enter in `SiteBalance.lean` through the choice of a window (see that file).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset

namespace LFPPSmallDisorder

namespace SiteBalance

section Bessel

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Bessel's inequality** for a dot-orthonormal family: `Σ_l (y·φ_l)² ≤ y·y`. -/
theorem sum_dot_sq_le {φ : ι → κ → ℝ} (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0)
    (y : κ → ℝ) : ∑ l, (y ⬝ᵥ φ l) ^ 2 ≤ y ⬝ᵥ y := by
  set c : ι → ℝ := fun l => y ⬝ᵥ φ l with hc
  set z : κ → ℝ := y - ∑ l, c l • φ l with hz
  have h0 : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hyz : y ⬝ᵥ (∑ l, c l • φ l) = ∑ l, c l ^ 2 := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, smul_eq_mul, hc, sq]
  have hzz : (∑ l, c l • φ l) ⬝ᵥ (∑ l, c l • φ l) = ∑ l, c l ^ 2 := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, hφ, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [sq]
  have hexp : z ⬝ᵥ z = y ⬝ᵥ y - 2 * (y ⬝ᵥ (∑ l, c l • φ l)) +
      (∑ l, c l • φ l) ⬝ᵥ (∑ l, c l • φ l) := by
    rw [hz, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (∑ l, c l • φ l) y]
    ring
  rw [hexp, hyz, hzz] at h0
  linarith

end Bessel

section Signs

/-- The sign `±1` of a Boolean. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

/-- Flip the `r`-th sign. -/
def flipSign {k : ℕ} (r : Fin k) (ε : Fin k → Bool) : Fin k → Bool := Function.update ε r (!ε r)

theorem flipSign_involutive {k : ℕ} (r : Fin k) : Function.Involutive (flipSign r) := by
  intro ε
  funext q
  by_cases h : q = r
  · subst h; simp [flipSign]
  · simp [flipSign, Function.update_of_ne h]

theorem boolSign_flipSign {k : ℕ} (r : Fin k) (ε : Fin k → Bool) (q : Fin k) :
    boolSign (flipSign r ε q) = (if q = r then -1 else 1) * boolSign (ε q) := by
  by_cases h : q = r
  · subst h
    cases hb : ε q <;> simp [flipSign, hb, boolSign]
  · simp [flipSign, h]

/-- A sum over sign vectors vanishes if flipping one sign negates the summand. -/
theorem sum_eq_zero_of_flip {k : ℕ} (r : Fin k) (g : (Fin k → Bool) → ℝ)
    (hg : ∀ ε, g (flipSign r ε) = -g ε) : ∑ ε, g ε = 0 := by
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ (flipSign_involutive r)) g
  simp only [Function.Involutive.coe_toPerm, hg, Finset.sum_neg_distrib] at h
  linarith

theorem card_signs (k : ℕ) : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast; ring

/-- **Sign sums of degree four.** For `l ≠ l'` and `p ≠ p'`,
`Σ_ε ε_l ε_l' ε_p ε_p' = 2^k ([l = p ∧ l' = p'] + [l = p' ∧ l' = p])`. -/
theorem sum_sgn_four {k : ℕ} {l l' p p' : Fin k} (hl : l ≠ l') (hp : p ≠ p') :
    ∑ ε : Fin k → Bool, boolSign (ε l) * boolSign (ε l') * (boolSign (ε p) * boolSign (ε p')) =
      2 ^ k * ((if l = p ∧ l' = p' then 1 else 0) + (if l = p' ∧ l' = p then 1 else 0)) := by
  by_cases h1 : l = p ∧ l' = p'
  · obtain ⟨rfl, rfl⟩ := h1
    have h2 : ¬ (l = l' ∧ l' = l) := fun h => hl h.1
    simp only [h2, and_self, ↓reduceIte, add_zero, mul_one]
    have : ∀ ε : Fin k → Bool, boolSign (ε l) * boolSign (ε l') * (boolSign (ε l) * boolSign (ε l')) = 1 := by
      intro ε
      have h1 := boolSign_mul_self (ε l)
      have h2 := boolSign_mul_self (ε l')
      calc boolSign (ε l) * boolSign (ε l') * (boolSign (ε l) * boolSign (ε l'))
          = (boolSign (ε l) * boolSign (ε l)) * (boolSign (ε l') * boolSign (ε l')) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_signs k
  by_cases h2 : l = p' ∧ l' = p
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [h1, ↓reduceIte, and_self, zero_add, mul_one]
    have : ∀ ε : Fin k → Bool, boolSign (ε l) * boolSign (ε l') * (boolSign (ε l') * boolSign (ε l)) = 1 := by
      intro ε
      have h1 := boolSign_mul_self (ε l)
      have h2 := boolSign_mul_self (ε l')
      calc boolSign (ε l) * boolSign (ε l') * (boolSign (ε l') * boolSign (ε l))
          = (boolSign (ε l) * boolSign (ε l)) * (boolSign (ε l') * boolSign (ε l')) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_signs k
  simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
  -- some index occurs exactly once
  by_cases hA : l ≠ p ∧ l ≠ p'
  · refine sum_eq_zero_of_flip l _ fun ε => ?_
    simp only [boolSign_flipSign, hl.symm, hA.1.symm, hA.2.symm, ↓reduceIte]
    ring
  · have hA' : l = p ∨ l = p' := by
      rcases not_and_or.1 hA with h | h
      · exact Or.inl (not_not.1 h)
      · exact Or.inr (not_not.1 h)
    have hl'1 : l' ≠ p := by
      intro h
      rcases hA' with h' | h'
      · exact hl (h'.trans h.symm)
      · exact h2 ⟨h', h⟩
    have hl'2 : l' ≠ p' := by
      intro h
      rcases hA' with h' | h'
      · exact h1 ⟨h', h⟩
      · exact hl (h'.trans h.symm)
    refine sum_eq_zero_of_flip l' _ fun ε => ?_
    simp only [boolSign_flipSign, hl, hl'1.symm, hl'2.symm, ↓reduceIte]
    ring

end Signs

section A2

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- The site dot product `⟨P_j x, P_j y⟩ = Σ_a x(j,a) y(j,a)`. -/
def siteDot (x y : ι × α → ℝ) (j : ι) : ℝ := ∑ a, x (j, a) * y (j, a)

/-- `Σ_j ⟨P_j x, P_j y⟩ = x · y`. -/
theorem sum_siteDot (x y : ι × α → ℝ) : ∑ j, siteDot x y j = x ⬝ᵥ y := by
  simp only [siteDot, dotProduct, Fintype.sum_prod_type]

/-- Bessel for the site restriction: `Σ_{l'} ⟨P_jφ_l, P_jφ_l'⟩² ≤ |P_jφ_l|²`. -/
theorem sum_siteDot_sq_le {k : ℕ} {φ : Fin k → ι × α → ℝ}
    (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0) (l : Fin k) (j : ι) :
    ∑ l', siteDot (φ l) (φ l') j ^ 2 ≤ siteDot (φ l) (φ l) j := by
  classical
  set y : ι × α → ℝ := fun p => if p.1 = j then φ l p else 0 with hy
  have h := sum_dot_sq_le hφ y
  have e : ∀ x : ι × α → ℝ, y ⬝ᵥ x = siteDot (φ l) x j := by
    intro x
    simp only [hy, dotProduct, siteDot, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · simp
  have e2 : siteDot (φ l) y j = siteDot (φ l) (φ l) j := by simp [hy, siteDot]
  simp only [e, e2] at h
  exact h

/-- `|P_j (Σ_l s_l φ_l)|² = Σ_l Σ_l' s_l s_l' ⟨P_jφ_l, P_jφ_l'⟩`. -/
theorem siteDot_sum_smul {k : ℕ} (φ : Fin k → ι × α → ℝ) (s : Fin k → ℝ) (j : ι) :
    ∑ a, (∑ l, s l * φ l (j, a)) ^ 2 = ∑ l, ∑ l', s l * s l' * siteDot (φ l) (φ l') j := by
  have h : ∀ a, (∑ l, s l * φ l (j, a)) ^ 2 = ∑ l, ∑ l', s l * s l' * (φ l (j, a) * φ l' (j, a)) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
  simp only [h, siteDot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

/-- The deviation `|P_j x_ε|² − T_j` of a sign vector. -/
def signDev {k : ℕ} (φ : Fin k → ι × α → ℝ) (ε : Fin k → Bool) (j : ι) : ℝ :=
  ∑ a, (∑ l, boolSign (ε l) * φ l (j, a)) ^ 2 - ∑ l, siteDot (φ l) (φ l) j

/-- The off-diagonal site Gram matrix. -/
def offGram {k : ℕ} (φ : Fin k → ι × α → ℝ) (j : ι) (q : Fin k × Fin k) : ℝ :=
  if q.1 = q.2 then 0 else siteDot (φ q.1) (φ q.2) j

theorem offGram_eq {k : ℕ} (φ : Fin k → ι × α → ℝ) (j : ι) (l l' : Fin k) :
    offGram φ j (l, l') = siteDot (φ l) (φ l') j - if l = l' then siteDot (φ l) (φ l') j else 0 := by
  simp only [offGram]
  split_ifs <;> ring

theorem signDev_eq {k : ℕ} (φ : Fin k → ι × α → ℝ) (ε : Fin k → Bool) (j : ι) :
    signDev φ ε j = ∑ q : Fin k × Fin k, boolSign (ε q.1) * boolSign (ε q.2) * offGram φ j q := by
  rw [signDev, siteDot_sum_smul, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [offGram_eq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, boolSign_mul_self, one_mul]

theorem offGram_swap {k : ℕ} (φ : Fin k → ι × α → ℝ) (j : ι) (q : Fin k × Fin k) :
    offGram φ j q.swap = offGram φ j q := by
  simp only [offGram, Prod.fst_swap, Prod.snd_swap, siteDot]
  by_cases h : q.1 = q.2
  · simp [h]
  · simp only [Ne.symm h, h, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **`HESS:lemA2#sign-variance`, per site**: `Σ_ε (|P_j x_ε|² − T_j)² = 2^k · 2 Σ_{l ≠ l'} ⟨P_jφ_l, P_jφ_l'⟩²`. -/
theorem sum_signDev_sq {k : ℕ} (φ : Fin k → ι × α → ℝ) (j : ι) :
    ∑ ε, signDev φ ε j ^ 2 = 2 ^ k * (2 * ∑ q, offGram φ j q ^ 2) := by
  classical
  have h1 : ∀ ε, signDev φ ε j ^ 2 = ∑ q : Fin k × Fin k, ∑ q' : Fin k × Fin k,
      offGram φ j q * offGram φ j q' * (boolSign (ε q.1) * boolSign (ε q.2) * (boolSign (ε q'.1) * boolSign (ε q'.2))) := by
    intro ε
    rw [signDev_eq, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    ring
  have h2 : ∀ q q' : Fin k × Fin k, ∑ ε : Fin k → Bool,
      offGram φ j q * offGram φ j q' * (boolSign (ε q.1) * boolSign (ε q.2) * (boolSign (ε q'.1) * boolSign (ε q'.2))) =
      2 ^ k * (offGram φ j q * offGram φ j q' *
        ((if q = q' then 1 else 0) + (if q = q'.swap then 1 else 0))) := by
    intro q q'
    rw [← Finset.mul_sum]
    by_cases hq : q.1 = q.2
    · simp [offGram, hq]
    by_cases hq' : q'.1 = q'.2
    · simp [offGram, hq']
    rw [sum_sgn_four hq hq']
    have e1 : (q = q') ↔ (q.1 = q'.1 ∧ q.2 = q'.2) := Prod.ext_iff
    have e2 : (q = q'.swap) ↔ (q.1 = q'.2 ∧ q.2 = q'.1) := by
      rw [Prod.ext_iff]; simp
    simp only [e1, e2]
    ring
  calc ∑ ε, signDev φ ε j ^ 2
      = ∑ q : Fin k × Fin k, ∑ q' : Fin k × Fin k, ∑ ε : Fin k → Bool,
          offGram φ j q * offGram φ j q' * (boolSign (ε q.1) * boolSign (ε q.2) * (boolSign (ε q'.1) * boolSign (ε q'.2))) := by
        simp only [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ q : Fin k × Fin k, ∑ q' : Fin k × Fin k, 2 ^ k * (offGram φ j q * offGram φ j q' *
          ((if q = q' then 1 else 0) + (if q = q'.swap then 1 else 0))) := by
        simp only [h2]
    _ = 2 ^ k * (2 * ∑ q, offGram φ j q ^ 2) := by
        simp only [← Finset.mul_sum]
        congr 1
        have h3 : ∀ q : Fin k × Fin k, ∑ q' : Fin k × Fin k, offGram φ j q * offGram φ j q' *
            ((if q = q' then 1 else 0) + (if q = q'.swap then 1 else 0)) =
            offGram φ j q ^ 2 + offGram φ j q * offGram φ j q.swap := by
          intro q
          simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq]
          have : ∀ q' : Fin k × Fin k, (q = q'.swap) ↔ (q' = q.swap) := by
            intro q'; constructor <;> intro h <;> subst h <;> simp
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
        simp only [h3, offGram_swap, Finset.sum_add_distrib, sq]
        ring

/-- `Σ_{q} offGram_q² ≤ T_j`. -/
theorem sum_offGram_sq_le {k : ℕ} {φ : Fin k → ι × α → ℝ}
    (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0) (j : ι) :
    ∑ q, offGram φ j q ^ 2 ≤ ∑ l, siteDot (φ l) (φ l) j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun l _ => ?_
  refine le_trans (Finset.sum_le_sum fun l' _ => ?_) (sum_siteDot_sq_le hφ l j)
  simp only [offGram]
  split_ifs
  · simpa using sq_nonneg (siteDot (φ l) (φ l') j)
  · exact le_rfl

/-- **`HESS:lemA2#sign-variance`**: `Σ_ε Σ_j (|P_j x_ε|² − T_j)² ≤ 2^k · 2k`. -/
theorem sum_sum_signDev_sq_le {k : ℕ} {φ : Fin k → ι × α → ℝ}
    (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0) :
    ∑ ε, ∑ j, signDev φ ε j ^ 2 ≤ 2 ^ k * (2 * k) := by
  rw [Finset.sum_comm]
  simp only [sum_signDev_sq]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ j, ∑ q, offGram φ j q ^ 2 ≤ k := by
    calc ∑ j, ∑ q, offGram φ j q ^ 2 ≤ ∑ j, ∑ l, siteDot (φ l) (φ l) j :=
          Finset.sum_le_sum fun j _ => sum_offGram_sq_le hφ j
      _ = ∑ l, φ l ⬝ᵥ φ l := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => sum_siteDot (φ l) (φ l)
      _ = k := by simp [hφ]
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  nlinarith

/-- **Lemma A2 (`HESS:lemA2`), deterministic form.** For a dot-orthonormal family `φ_1, …, φ_k` on `ι × α` there
are signs `s ∈ {±1}^k` with `Σ_j (|P_j x|² − T_j)² ≤ 2k`, where `x = Σ_l s_l φ_l` and `T_j = Σ_l |P_jφ_l|²`. -/
theorem exists_signs_balanced {k : ℕ} (φ : Fin k → ι × α → ℝ)
    (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0) :
    ∃ s : Fin k → ℝ, (∀ l, s l = 1 ∨ s l = -1) ∧
      ∑ j, (∑ a, (∑ l, s l * φ l (j, a)) ^ 2 - ∑ l, siteDot (φ l) (φ l) j) ^ 2 ≤ 2 * k := by
  have hsum := sum_sum_signDev_sq_le hφ
  have hle : ∑ ε : Fin k → Bool, ∑ j, signDev φ ε j ^ 2 ≤ ∑ _ε : Fin k → Bool, (2 * k : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signs]
    linarith
  obtain ⟨ε, -, hε⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  refine ⟨fun l => boolSign (ε l), fun l => ?_, hε⟩
  cases h : ε l <;> simp [boolSign, h]

/-- The norm of a signed combination: `|Σ_l s_l φ_l|² = k` for signs `s ∈ {±1}^k`. -/
theorem dot_sum_signs {κ : Type} [Fintype κ] {k : ℕ} {φ : Fin k → κ → ℝ}
    (hφ : ∀ l l', φ l ⬝ᵥ φ l' = if l = l' then 1 else 0) {s : Fin k → ℝ} (hs : ∀ l, s l = 1 ∨ s l = -1) :
    (∑ l, s l • φ l) ⬝ᵥ (∑ l, s l • φ l) = k := by
  rw [sum_dotProduct]
  have : ∀ l, (s l • φ l) ⬝ᵥ (∑ l', s l' • φ l') = 1 := by
    intro l
    rw [smul_dotProduct, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, hφ, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    rcases hs l with h | h <;> simp [h]
  simp [this]

end A2

end SiteBalance

end LFPPSmallDisorder
