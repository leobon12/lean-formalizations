import SubcriticalLimit.A05Main
import SubcriticalLimit.A04Skel

/-!
# `StA05` for the clusters of two configurations (`Tp`, `Jd`, `Jok` of `SkelDef.lean`)

* `strong`: any indices `j`, `j'` which satisfy `Jok`.
* `meet`: levels `l ≥ λ(n) + Jd n z`, `l ≥ λ(n') + Jd n' z'`. The point `x` is arbitrary, not only near `z` and `z'`,
  and the common vertex is within `e^{-max(n,n')}/10` of `x`. **The hypotheses `∃ j, Jok j`** say that `Jd` is not its default value `0`; they follow from a finite `Er`
  (`exists_jok_of_er_lt_top`, `of_er_le`).
* `meet_succ`, `meet_same`: the two uses in `StA06` (scales `n`, `n + 1`; one scale `m` with two centres).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd)
open HigherDimLQGMetric.DGZ
open SubcriticalLimit.Skel SubcriticalLimit.A04

namespace SubcriticalLimit.A05

/-! ### Numbers -/

/-- `2^{-λ(n)} ≤ e^{-n}` -/
theorem msh_lam_le (n : ℕ) : msh (lam n) ≤ Real.exp (-n) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [msh_eq_rpow, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
  have h := (div_le_iff₀ h2).1 (le_lam n)
  linarith

/-- `2^i 2^{-(λ(n)+i)} ≤ e^{-n}` -/
theorem two_pow_mul_msh_le (n i : ℕ) : 2 ^ i * msh (lam n + i) ≤ Real.exp (-n) := by
  refine le_trans (le_of_eq ?_) (msh_lam_le n)
  rw [msh, msh, pow_add, mul_comm, mul_assoc, ← mul_pow]
  norm_num

/-- `e^{-n} ≤ 2.72 e^{-max(n,n')}` if `n' ≤ n + 1` -/
theorem exp_le_mul {n n' : ℕ} (h : n' ≤ n + 1) : Real.exp (-(n : ℝ)) ≤ 2.72 * Real.exp (-((max n n' : ℕ) : ℝ)) := by
  have h1 : ((max n n' : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast max_le (Nat.le_succ n) h
  calc Real.exp (-(n : ℝ)) ≤ Real.exp (1 + -((max n n' : ℕ) : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 * Real.exp (-((max n n' : ℕ) : ℝ)) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {D : ℝ → Distribution d → LSCMetric (Space d)} {Λ : Set ℝ} {A : ℝ} {n n' : ℕ} {z z' x : Space d} {l j j' : ℕ} {ω : Ω}

/-- The holes of `Tp n z l` at a level `l ≥ λ(n) + j`, `Jok j`: diameter `L` in lattice units, with `(L + 3) 2^{-l}` small against `e^{-n}`. -/
theorem holes_of_jok (h : Jok S D Λ A n z j ω) (hl : lam n + j ≤ l) :
    ∃ L : ℝ, 0 ≤ L ∧ SmallHoles (Tp S D Λ A n z l ω) L ∧ (L + 3) * msh l ≤ Real.exp (-n) * (4 / 1000) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hl)
  have hji : j ≤ i := by omega
  refine ⟨2 ^ i / 1000, by positivity, h.2 i hji, ?_⟩
  have h1 := two_pow_mul_msh_le n i
  have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (h.1.trans hji)
  have h3 := mul_le_mul_of_nonneg_right h2 (msh_pos (lam n + i)).le
  norm_num at h3
  have h4 := Real.exp_pos (-(n : ℝ))
  linarith

/-- **`StA05`, strong form**: any indices `j`, `j'` with `Jok`, any point `x`, and a vertex within `e^{-max(n,n')}/10` of `x`. The centres `z`, `z'` need not be near `x`. -/
theorem strong (hd : 3 ≤ d) (hn : n ≤ n' + 1) (hn' : n' ≤ n + 1) (hj : Jok S D Λ A n z j ω) (hj' : Jok S D Λ A n' z' j' ω)
    (hl : lam n + j ≤ l) (hl' : lam n' + j' ≤ l) (x : Space d) :
    ∃ w ∈ infCluster (Tp S D Λ A n z l ω) ∩ infCluster (Tp S D Λ A n' z' l ω), latPt (msh l) w ∈ cbox x (Real.exp (-((max n n' : ℕ) : ℝ)) / 10) := by
  obtain ⟨L, hL, hT, hLs⟩ := holes_of_jok hj hl
  obtain ⟨L', hL', hT', hLs'⟩ := holes_of_jok hj' hl'
  have he := exp_le_mul hn'
  have he' := exp_le_mul hn
  rw [max_comm] at he'
  have hs := msh_pos l
  have hM := Real.exp_pos (-((max n n' : ℕ) : ℝ))
  exact core hd (Tp_compl_finite S D Λ A n z l ω) (Tp_compl_finite S D Λ A n' z' l ω) hs hL hL' hT hT' (by linarith) (by linarith) x

/-- **`StA05`. Two configurations meet.** `|n - n'| ≤ 1`, `l` a level from which both configurations are nice: then near every point `x` the two infinite clusters of good⁺ vertices of
level `l` have a common vertex, within `e^{-max(n,n')}/10` of `x`. -/
theorem meet (hd : 3 ≤ d) (hn : n ≤ n' + 1) (hn' : n' ≤ n + 1) (hj : ∃ j, Jok S D Λ A n z j ω) (hj' : ∃ j, Jok S D Λ A n' z' j ω)
    (hl : lam n + Jd S D Λ A n z ω ≤ l) (hl' : lam n' + Jd S D Λ A n' z' ω ≤ l) (x : Space d) :
    ∃ w ∈ infCluster (Tp S D Λ A n z l ω) ∩ infCluster (Tp S D Λ A n' z' l ω), latPt (msh l) w ∈ cbox x (Real.exp (-((max n n' : ℕ) : ℝ)) / 10) :=
  strong hd hn hn' (jok_jd hj) (jok_jd hj') hl hl' x

/-- **First use in `StA06`**: the scales `n` and `n + 1`, any centres (there `near n x`, `near (n+1) x`). -/
theorem meet_succ (hd : 3 ≤ d) (hj : ∃ j, Jok S D Λ A n z j ω) (hj' : ∃ j, Jok S D Λ A (n + 1) z' j ω)
    (hl : lam n + Jd S D Λ A n z ω ≤ l) (hl' : lam (n + 1) + Jd S D Λ A (n + 1) z' ω ≤ l) (x : Space d) :
    ∃ w ∈ infCluster (Tp S D Λ A n z l ω) ∩ infCluster (Tp S D Λ A (n + 1) z' l ω), latPt (msh l) w ∈ cbox x (Real.exp (-((n + 1 : ℕ) : ℝ)) / 10) := by
  have h := meet hd (Nat.le_succ_of_le (Nat.le_succ n)) le_rfl hj hj' hl hl' x
  rwa [max_eq_right (Nat.le_succ n)] at h

/-- **Second use in `StA06`**: one scale `m`, any centres (there `near m x`, `near m y`). -/
theorem meet_same (hd : 3 ≤ d) {m : ℕ} (hj : ∃ j, Jok S D Λ A m z j ω) (hj' : ∃ j, Jok S D Λ A m z' j ω)
    (hl : lam m + Jd S D Λ A m z ω ≤ l) (hl' : lam m + Jd S D Λ A m z' ω ≤ l) (x : Space d) :
    ∃ w ∈ infCluster (Tp S D Λ A m z l ω) ∩ infCluster (Tp S D Λ A m z' l ω), latPt (msh l) w ∈ cbox x (Real.exp (-m) / 10) := by
  have h := meet hd (Nat.le_succ m) (Nat.le_succ m) hj hj' hl hl' x
  rwa [max_self] at h

end SubcriticalLimit.A05
