import HigherDimLFPP.Lower.Frames
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# G §6: the deterministic endpoint chains (packet G2-P6a of PLAN-G)

Source: G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, §6 (6.1), Lemma 6.1 Step 1 (pp. 16–17), and the
power form (7.8) of Lemma 7.4 Step 1 (p. 20). Everything here is deterministic Euclidean geometry in `ℝ^d`, `d ≥ 1`.

Coordinates: `horiz z = ⟪e₁, z⟫` (longitudinal coordinate `t`) and `transv z = z - horiz z • e₁` (transverse part `v`), from
`HigherDimLFPP.Lower` (`HigherDimLFPP/Lower/Frames.lean`, with Pythagoras `norm_sq_eq_horiz_sq_add`).

* `chainLen κ n = ℓ_n = κ 2^{-n}`; `chainMesh β κ R n = R ℓ_n^β` (the transverse mesh at level `n`).
* `lonPlus h t = h (⌊t/h⌋ + 3)` (G's `t⁺_n` with `h = h_n = τ ℓ_n`).
* `roundMesh m v`: componentwise nearest lattice point of `v` at mesh `m` (Mathlib `round`).
* `chainPlus β κ τ R z n = z⁺_n = (t⁺_n, v_n)`: the plus chain (anchored at `0`).
* `chainMinus β κ τ R z n = e₁ - chainPlus β κ τ R (e₁ - z) n`: the minus chain (anchored at `e₁`), defined as the point
  reflection `x ↦ e₁ - x` of a plus chain (G: "Reflection about t = 1/2 gives the corresponding estimate"). Its longitudinal
  coordinates are `1 - h_n (⌊(1-t)/h_n⌋ + 3)`; they increase to `t` with increments in `[h_n, 3h_n/2]`, as G's `t⁻_n`.
* `Jint k`, `tauK k`: the intervals `J_k` and scales `τ_k` of (6.1); `cyl J R` = `C(J,R)`.

Main results: (6.5) (`norm_transv_chainPlus_sub_le`, `norm_transv_chainPlus_succ_le`, `norm_chainPlus_succ_le`), the
longitudinal increments (`horiz_chainPlus_sub_succ_mem`), convergence (`tendsto_chainPlus`), the per-edge Euclidean loss
(`chainPlus_edge_loss_le`), (6.6) (`chainPlus_euclid_finite`, `chainPlus_euclid`, and the minus-chain versions), the two
triangle altitudes of Step 3 (`infDist_chainPlus_succ_le`, `infDist_chainPlus_e₁_le`), and the power form (7.8)
(`chainPlus_power_finite`, `chainPlus_power`, `chainMinus_power`, `chainMinus_power_finite`); the intervals of (6.1):
`Jint_cover`, `Jint_bounds`, `Jint_bounds_refl`, `Jint_subset`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SmallParameterAllDim.G.Chain

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-! ## Definitions -/

/-- `ℓ_n = κ 2^{-n}` (G p. 17). -/
def chainLen (κ : ℝ) (n : ℕ) : ℝ := κ * (1 / 2 : ℝ) ^ n

/-- The transverse mesh at level `n`: `R ℓ_n^β` (G p. 17). -/
def chainMesh (β κ R : ℝ) (n : ℕ) : ℝ := R * chainLen κ n ^ β

/-- `t⁺ = h (⌊t/h⌋ + 3)` (G p. 17, with `h = h_n`). -/
def lonPlus (h t : ℝ) : ℝ := h * ((⌊t / h⌋ : ℝ) + 3)

/-- Componentwise nearest lattice point at mesh `m`. -/
def roundMesh (m : ℝ) (v : Rd d) : Rd d := WithLp.toLp 2 (fun i => m * (round (v i / m) : ℝ))

/-- The plus chain `z⁺_n = (t⁺_n, v_n)` of G Lemma 6.1 Step 1, `h_n = τ ℓ_n`, mesh `R ℓ_n^β`. -/
def chainPlus (β κ τ R : ℝ) (z : Rd d) (n : ℕ) : Rd d :=
  lonPlus (τ * chainLen κ n) (horiz z) • e₁ d + roundMesh (chainMesh β κ R n) (transv z)

/-- The minus chain, anchored at `e₁`: the point reflection `x ↦ e₁ - x` of the plus chain of `e₁ - z`. -/
def chainMinus (β κ τ R : ℝ) (z : Rd d) (n : ℕ) : Rd d := e₁ d - chainPlus β κ τ R (e₁ d - z) n

/-- The longitudinal intervals of (6.1): `J₀ = [1/4, 3/4]`, `J_k = [2^{-k-1}, 2^{-k}]` (`k ≥ 1`; G skips `k = 1`, which is
harmless: `J₁ ⊂ J₀`). -/
def Jint (k : ℕ) : Set ℝ := if k = 0 then Icc (1 / 4) (3 / 4) else Icc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)

/-- The scales of (6.1): `τ₀ = 1`, `τ_k = 2^{-k}`. -/
def tauK (k : ℕ) : ℝ := if k = 0 then 1 else (1 / 2 : ℝ) ^ k

/-- The cylinder `C(J, R) = {(t, v) : t ∈ J, v ⊥ e₁, |v| ≤ 2R}` of G p. 16. -/
def cyl (J : Set ℝ) (R : ℝ) : Set (Rd d) := {z | horiz z ∈ J ∧ ‖transv z‖ ≤ 2 * R}

/-! ## Scalars -/

theorem chainLen_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 < chainLen κ n := by
  unfold chainLen; positivity

theorem chainLen_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : 0 ≤ chainLen κ n := by
  unfold chainLen; positivity

theorem chainLen_zero (κ : ℝ) : chainLen κ 0 = κ := by simp [chainLen]

theorem chainLen_succ (κ : ℝ) (n : ℕ) : chainLen κ (n + 1) = chainLen κ n / 2 := by
  unfold chainLen; rw [pow_succ]; ring

theorem chainLen_le {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : chainLen κ n ≤ κ := by
  unfold chainLen
  have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem chainLen_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (n : ℕ) : chainLen κ n ≤ 1 :=
  (chainLen_le hκ0 n).trans hκ1

/-- `ℓ_n^γ = κ^γ (2^{-γ})^n`. -/
theorem chainLen_rpow {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) (n : ℕ) :
    chainLen κ n ^ γ = κ ^ γ * ((1 / 2 : ℝ) ^ γ) ^ n := by
  unfold chainLen
  rw [Real.mul_rpow hκ (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) γ, mul_comm]

theorem chainLen_le_rpow {κ β : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : β ≤ 1) (n : ℕ) :
    chainLen κ n ≤ chainLen κ n ^ β :=
  Real.self_le_rpow_of_le_one (chainLen_nonneg hκ0 n) (chainLen_le_one hκ0 hκ1 n) hβ

theorem chainLen_rpow_le_one {κ β : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : 0 ≤ β) (n : ℕ) :
    chainLen κ n ^ β ≤ 1 :=
  Real.rpow_le_one (chainLen_nonneg hκ0 n) (chainLen_le_one hκ0 hκ1 n) hβ

theorem chainLen_succ_rpow_le {κ β : ℝ} (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (n : ℕ) :
    chainLen κ (n + 1) ^ β ≤ chainLen κ n ^ β := by
  apply Real.rpow_le_rpow (chainLen_nonneg hκ _) _ hβ
  rw [chainLen_succ]; linarith [chainLen_nonneg hκ n]

theorem chainMesh_nonneg {β κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (n : ℕ) : 0 ≤ chainMesh β κ R n :=
  mul_nonneg hR (Real.rpow_nonneg (chainLen_nonneg hκ n) _)

theorem chainMesh_pos {β κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (n : ℕ) : 0 < chainMesh β κ R n :=
  mul_pos hR (Real.rpow_pos_of_pos (chainLen_pos hκ n) _)

theorem chainMesh_succ_le {β κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hβ : 0 ≤ β) (n : ℕ) :
    chainMesh β κ R (n + 1) ≤ chainMesh β κ R n :=
  mul_le_mul_of_nonneg_left (chainLen_succ_rpow_le hκ hβ n) hR

theorem chainMesh_le {β κ R : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 ≤ R) (hβ : 0 ≤ β) (n : ℕ) :
    chainMesh β κ R n ≤ R := by
  unfold chainMesh
  have := chainLen_rpow_le_one hκ0 hκ1 hβ n
  nlinarith

/-! ## The longitudinal approximants -/

/-- `2h < t⁺ - t ≤ 3h`. -/
theorem lonPlus_sub_mem {h : ℝ} (hh : 0 < h) (t : ℝ) : 2 * h < lonPlus h t - t ∧ lonPlus h t - t ≤ 3 * h := by
  unfold lonPlus
  have h1 : (⌊t / h⌋ : ℝ) ≤ t / h := Int.floor_le _
  have h2 : t / h < (⌊t / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have e : t = h * (t / h) := by field_simp
  constructor <;> nlinarith

/-- Successive longitudinal increments: `t⁺(h) - t⁺(h/2) ∈ [h, 3h/2]`. -/
theorem lonPlus_sub_half_mem {h : ℝ} (hh : 0 < h) (t : ℝ) :
    h ≤ lonPlus h t - lonPlus (h / 2) t ∧ lonPlus h t - lonPlus (h / 2) t ≤ 3 * h / 2 := by
  unfold lonPlus
  have e : t / (h / 2) = 2 * (t / h) := by field_simp
  rw [e]
  set x := t / h
  have hf1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le _
  have hf2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hg1 : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ := by
    apply Int.le_floor.mpr; push_cast; linarith
  have hg2 : ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := by
    have : ⌊2 * x⌋ < 2 * ⌊x⌋ + 2 := by
      apply Int.floor_lt.mpr; push_cast; linarith
    omega
  have hg1' : 2 * (⌊x⌋ : ℝ) ≤ (⌊2 * x⌋ : ℝ) := by exact_mod_cast hg1
  have hg2' : (⌊2 * x⌋ : ℝ) ≤ 2 * (⌊x⌋ : ℝ) + 1 := by exact_mod_cast hg2
  constructor <;> nlinarith

/-! ## Rounding -/

theorem roundMesh_apply (m : ℝ) (v : Rd d) (i : Fin d) : roundMesh m v i = m * (round (v i / m) : ℝ) := rfl

theorem horiz_roundMesh (hd : 0 < d) (m : ℝ) (v : Rd d) :
    horiz (roundMesh m v) = m * (round (horiz v / m) : ℝ) := by
  rw [HigherDimLFPP.Lower.horiz_apply hd, HigherDimLFPP.Lower.horiz_apply hd]
  rfl

theorem horiz_roundMesh_transv (hd : 0 < d) (m : ℝ) (z : Rd d) : horiz (roundMesh m (transv z)) = 0 := by
  rw [horiz_roundMesh hd, HigherDimLFPP.Lower.horiz_transv hd]; simp

/-- A vector whose coordinates are at most `c` in absolute value has norm at most `√d c`. -/
theorem norm_le_sqrt_mul_of_abs_le {w : Rd d} {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, |w i| ≤ c) : ‖w‖ ≤ √d * c := by
  have h2 : ‖w‖ ^ 2 ≤ (√d * c) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i, (w i) ^ 2 ≤ ∑ _i : Fin d, c ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          have := hw i
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = d * c ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- Rounding error: `|roundMesh m v - v| ≤ √d m / 2`. -/
theorem norm_roundMesh_sub_le {m : ℝ} (hm : 0 < m) (v : Rd d) : ‖roundMesh m v - v‖ ≤ √d * (m / 2) := by
  apply norm_le_sqrt_mul_of_abs_le (by positivity)
  intro i
  rw [PiLp.sub_apply, roundMesh_apply]
  have h := abs_sub_round (v i / m)
  have e : m * (round (v i / m) : ℝ) - v i = -(m * (v i / m - round (v i / m))) := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos hm]
  nlinarith

/-! ## Coordinates of the plus chain -/

section Plus

variable {β κ τ R : ℝ}

theorem horiz_chainPlus (hd : 0 < d) (z : Rd d) (n : ℕ) :
    horiz (chainPlus β κ τ R z n) = lonPlus (τ * chainLen κ n) (horiz z) := by
  rw [chainPlus, HigherDimLFPP.Lower.horiz_add, HigherDimLFPP.Lower.horiz_smul_e₁ hd, horiz_roundMesh_transv hd,
    add_zero]

theorem transv_chainPlus (hd : 0 < d) (z : Rd d) (n : ℕ) :
    transv (chainPlus β κ τ R z n) = roundMesh (chainMesh β κ R n) (transv z) :=
  HigherDimLFPP.Lower.transv_smul_e₁_add hd _ (horiz_roundMesh_transv hd _ z)

/-- `‖x‖ ≤ |horiz x| + ‖transv x‖`. -/
theorem norm_le_abs_horiz_add (hd : 0 < d) (x : Rd d) : ‖x‖ ≤ |horiz x| + ‖transv x‖ := by
  conv_lhs => rw [← HigherDimLFPP.Lower.horiz_add_transv x]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, mul_one, Real.norm_eq_abs]

/-- `2 h_n < t⁺_n - t ≤ 3 h_n`. -/
theorem horiz_chainPlus_sub_mem (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (z : Rd d) (n : ℕ) :
    2 * (τ * chainLen κ n) < horiz (chainPlus β κ τ R z n) - horiz z ∧
      horiz (chainPlus β κ τ R z n) - horiz z ≤ 3 * (τ * chainLen κ n) := by
  rw [horiz_chainPlus hd]
  exact lonPlus_sub_mem (mul_pos hτ (chainLen_pos hκ n)) _

/-- The longitudinal increments `t⁺_n - t⁺_{n+1}` lie in `[h_n, 3h_n/2]` (G p. 17). -/
theorem horiz_chainPlus_sub_succ_mem (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (z : Rd d) (n : ℕ) :
    τ * chainLen κ n ≤ horiz (chainPlus β κ τ R z n) - horiz (chainPlus β κ τ R z (n + 1)) ∧
      horiz (chainPlus β κ τ R z n) - horiz (chainPlus β κ τ R z (n + 1)) ≤ 3 * (τ * chainLen κ n) / 2 := by
  rw [horiz_chainPlus hd, horiz_chainPlus hd, chainLen_succ, ← mul_div_assoc]
  exact lonPlus_sub_half_mem (mul_pos hτ (chainLen_pos hκ n)) _

/-- (6.5), first part: `|v_n - v| ≤ √d R ℓ_n^β / 2`. -/
theorem norm_transv_chainPlus_sub_le (hd : 0 < d) (hκ : 0 < κ) (hR : 0 < R) (z : Rd d) (n : ℕ) :
    ‖transv (chainPlus β κ τ R z n) - transv z‖ ≤ √d * (chainMesh β κ R n / 2) := by
  rw [transv_chainPlus hd]
  exact norm_roundMesh_sub_le (chainMesh_pos hκ hR n) _

/-- (6.5), second part: `|v_n - v_{n+1}| ≤ √d R ℓ_n^β`. -/
theorem norm_transv_chainPlus_succ_le (hd : 0 < d) (hκ : 0 < κ) (hR : 0 < R) (hβ : 0 ≤ β) (z : Rd d) (n : ℕ) :
    ‖transv (chainPlus β κ τ R z n) - transv (chainPlus β κ τ R z (n + 1))‖ ≤ √d * chainMesh β κ R n := by
  have h1 := norm_transv_chainPlus_sub_le (β := β) (τ := τ) hd hκ hR z n
  have h2 := norm_transv_chainPlus_sub_le (β := β) (τ := τ) hd hκ hR z (n + 1)
  have h3 := chainMesh_succ_le (β := β) hκ.le hR.le hβ n
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  calc _ = ‖(transv (chainPlus β κ τ R z n) - transv z) - (transv (chainPlus β κ τ R z (n + 1)) - transv z)‖ := by
          congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ √d * (chainMesh β κ R n / 2) + √d * (chainMesh β κ R (n + 1) / 2) := add_le_add h1 h2
    _ ≤ √d * chainMesh β κ R n := by nlinarith

/-- `|transv z⁺_n| ≤ |transv z| + √d R ℓ_n^β / 2`. -/
theorem norm_transv_chainPlus_le (hd : 0 < d) (hκ : 0 < κ) (hR : 0 < R) (z : Rd d) (n : ℕ) :
    ‖transv (chainPlus β κ τ R z n)‖ ≤ ‖transv z‖ + √d * (chainMesh β κ R n / 2) := by
  have h := norm_transv_chainPlus_sub_le (β := β) (τ := τ) hd hκ hR z n
  calc _ = ‖(transv (chainPlus β κ τ R z n) - transv z) + transv z‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Norm of a difference through its coordinates. -/
theorem norm_sub_le_horiz_transv (hd : 0 < d) (x y : Rd d) :
    ‖x - y‖ ≤ |horiz x - horiz y| + ‖transv x - transv y‖ := by
  have := norm_le_abs_horiz_add hd (x - y)
  rwa [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.transv_sub] at this

/-- (6.5), edge lengths: `|z⁺_n - z⁺_{n+1}| ≤ (3/2) τ ℓ_n + √d R ℓ_n^β`. -/
theorem norm_chainPlus_succ_le (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (hR : 0 < R) (hβ : 0 ≤ β) (z : Rd d)
    (n : ℕ) : ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖ ≤
      3 * (τ * chainLen κ n) / 2 + √d * chainMesh β κ R n := by
  refine (norm_sub_le_horiz_transv hd _ _).trans (add_le_add ?_ (norm_transv_chainPlus_succ_le hd hκ hR hβ z n))
  obtain ⟨h1, h2⟩ := horiz_chainPlus_sub_succ_mem (β := β) (R := R) hd hκ hτ z n
  rw [abs_of_nonneg (by nlinarith [chainLen_pos hκ n])]
  exact h2

/-- (6.5) in G's form: `|z⁺_n - z⁺_{n+1}| ≤ (3/2 + √d) τ ℓ_n^β` when `κ ≤ 1`, `R ≤ τ`, `β ≤ 1`. -/
theorem norm_chainPlus_succ_le' (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R) (hRτ : R ≤ τ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (z : Rd d) (n : ℕ) :
    ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖ ≤ (3 / 2 + √d) * (τ * chainLen κ n ^ β) := by
  refine (norm_chainPlus_succ_le hd hκ hτ hR hβ0 z n).trans ?_
  have h1 := chainLen_le_rpow hκ.le hκ1 hβ1 n
  have h2 : 0 ≤ chainLen κ n ^ β := Real.rpow_nonneg (chainLen_nonneg hκ.le n) _
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  unfold chainMesh
  have h3 : R * chainLen κ n ^ β ≤ τ * chainLen κ n ^ β := mul_le_mul_of_nonneg_right hRτ h2
  nlinarith

/-- `|z⁺_n - z| ≤ 3 τ ℓ_n + √d R ℓ_n^β / 2`. -/
theorem norm_chainPlus_sub_le (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (hR : 0 < R) (z : Rd d) (n : ℕ) :
    ‖chainPlus β κ τ R z n - z‖ ≤ 3 * (τ * chainLen κ n) + √d * (chainMesh β κ R n / 2) := by
  refine (norm_sub_le_horiz_transv hd _ _).trans (add_le_add ?_ (norm_transv_chainPlus_sub_le hd hκ hR z n))
  obtain ⟨h1, h2⟩ := horiz_chainPlus_sub_mem (β := β) (R := R) hd hκ hτ z n
  rw [abs_of_nonneg (by nlinarith [chainLen_pos hκ n])]
  exact h2

/-- Both chains converge to `z` (G p. 17). -/
theorem tendsto_chainPlus (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (hR : 0 < R) (hβ : 0 < β) (z : Rd d) :
    Tendsto (chainPlus β κ τ R z) atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (chainLen κ) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul κ
    rw [mul_zero] at this
    exact this
  have hlb : Tendsto (fun n => chainLen κ n ^ β) atTop (𝓝 0) := by
    have := hl.rpow_const (p := β) (Or.inr hβ.le)
    rwa [Real.zero_rpow hβ.ne'] at this
  have hb : Tendsto (fun n => 3 * (τ * chainLen κ n) + √d * (R * chainLen κ n ^ β / 2)) atTop (𝓝 0) := by
    have := ((hl.const_mul τ).const_mul 3).add (((hlb.const_mul R).div_const 2).const_mul √(d : ℝ))
    simpa using this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_chainPlus_sub_le hd hκ hτ hR z n) hb

end Plus

/-! ## The Euclidean loss of one edge (G p. 17, "Convexity of the Euclidean norm") -/

/-- Scalar core of the per-edge loss: with `A² = s² + U²`, `N² = h² + W²`, `AB ≥ A² + sh + P`, `P ≥ -UW`,
`A + N - B ≤ W²/h + hU²/s²`. -/
theorem loss_real {A s h U W N B P : ℝ} (hs : 0 < s) (hh : 0 < h) (hA2 : A ^ 2 = s ^ 2 + U ^ 2) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hN2 : N ^ 2 = h ^ 2 + W ^ 2) (hN : 0 ≤ N) (hP : -(U * W) ≤ P)
    (hB : A ^ 2 + s * h + P ≤ A * B) : A + N - B ≤ W ^ 2 / h + h * U ^ 2 / s ^ 2 := by
  have hAs : s ≤ A := by
    have : s ^ 2 ≤ A ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hs.le hA two_ne_zero).mp this
  have hApos : 0 < A := lt_of_lt_of_le hs hAs
  have hN' : N ≤ h + W ^ 2 / (2 * h) := by
    have h0 : 0 ≤ h + W ^ 2 / (2 * h) := by positivity
    refine (pow_le_pow_iff_left₀ hN h0 two_ne_zero).mp ?_
    rw [hN2]
    have : (h + W ^ 2 / (2 * h)) ^ 2 = h ^ 2 + W ^ 2 + (W ^ 2 / (2 * h)) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (W ^ 2 / (2 * h))]
  have hB' : A + (s * h - U * W) / A ≤ B := by
    have : A * (A + (s * h - U * W) / A) = A ^ 2 + s * h - U * W := by field_simp; ring
    have h2 : A * (A + (s * h - U * W) / A) ≤ A * B := by rw [this]; linarith
    exact le_of_mul_le_mul_left h2 hApos
  have c1 : h * (A - s) / A ≤ h * U ^ 2 / (2 * s ^ 2) := by
    rw [div_le_div_iff₀ hApos (by positivity)]
    have hU2 : U ^ 2 = (A - s) * (A + s) := by nlinarith
    rw [hU2]
    have : 0 ≤ A - s := by linarith
    have h3 : 2 * s ^ 2 ≤ (A + s) * A := by nlinarith
    have h4 : 0 ≤ h * (A - s) := mul_nonneg hh.le this
    nlinarith
  have c2 : U * W / A ≤ W ^ 2 / (2 * h) + h * U ^ 2 / (2 * s ^ 2) := by
    have e1 : U * W / A ≤ U * W / s := div_le_div_of_nonneg_left (mul_nonneg hU hW) hs hAs
    refine e1.trans ?_
    have : W ^ 2 / (2 * h) + h * U ^ 2 / (2 * s ^ 2) - U * W / s = (s * W - h * U) ^ 2 / (2 * h * s ^ 2) := by
      field_simp; ring
    have : 0 ≤ (s * W - h * U) ^ 2 / (2 * h * s ^ 2) := by positivity
    linarith
  have e2 : h - (s * h - U * W) / A = h * (A - s) / A + U * W / A := by field_simp; ring
  have e3 : W ^ 2 / h = W ^ 2 / (2 * h) + W ^ 2 / (2 * h) := by field_simp; ring
  have e4 : h * U ^ 2 / s ^ 2 = h * U ^ 2 / (2 * s ^ 2) + h * U ^ 2 / (2 * s ^ 2) := by field_simp; ring
  linarith

/-- **The Euclidean loss of one edge** (G p. 17): in a real inner product space, with a unit vector `e`, `⟪e, a⟫ = s > 0`
and `⟪e, b - a⟫ = h > 0`, `|a| + |b - a| - |b| ≤ |w|²/h + h|u|²/s²`, where `u = a - s e` and `w = b - a - h e` are the
transverse parts. (Supporting functional at `a`, `√(h² + |w|²) - h ≤ |w|²/(2h)`, and AM–GM for the mixed term.) -/
theorem edge_loss_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e a b : E} (he : ‖e‖ = 1)
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (ha : ⟪e, a⟫ = s) (hb : ⟪e, b - a⟫ = h) :
    ‖a‖ + ‖b - a‖ - ‖b‖ ≤ ‖b - a - h • e‖ ^ 2 / h + h * ‖a - s • e‖ ^ 2 / s ^ 2 := by
  set u := a - s • e with hu
  set w := b - a - h • e with hw
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have heu : ⟪e, u⟫ = 0 := by rw [hu, inner_sub_right, inner_smul_right, ha, hee]; ring
  have hew : ⟪e, w⟫ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hb, hee]; ring
  have ha' : a = s • e + u := by rw [hu]; abel
  have hba : b - a = h • e + w := by rw [hw]; abel
  have hA2 : ‖a‖ ^ 2 = s ^ 2 + ‖u‖ ^ 2 := by
    rw [ha', norm_add_sq_real, inner_smul_left, heu, norm_smul, he, Real.norm_eq_abs]; simp [sq_abs]
  have hN2 : ‖b - a‖ ^ 2 = h ^ 2 + ‖w‖ ^ 2 := by
    rw [hba, norm_add_sq_real, inner_smul_left, hew, norm_smul, he, Real.norm_eq_abs]; simp [sq_abs]
  have hab : ⟪a, b - a⟫ = s * h + ⟪u, w⟫ := by
    rw [hba, ha', inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hee, hew, real_inner_comm, heu]
    simp
  have hB : ‖a‖ ^ 2 + s * h + ⟪u, w⟫ ≤ ‖a‖ * ‖b‖ := by
    have h1 : ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
    have h2 : ⟪a, b⟫ = ‖a‖ ^ 2 + ⟪a, b - a⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    linarith
  have hP : -(‖u‖ * ‖w‖) ≤ ⟪u, w⟫ := by
    have := abs_real_inner_le_norm u w
    linarith [neg_abs_le ⟪u, w⟫]
  exact loss_real hs hh hA2 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hN2 (norm_nonneg _) hP hB

/-- The constant of the per-edge loss: `d + 24 (2 + √d)²`. -/
def lossConst (d : ℕ) : ℝ := d + 24 * (2 + √d) ^ 2

theorem lossConst_pos (d : ℕ) : 0 < lossConst d := by unfold lossConst; positivity

/-- The constant of (6.6): `lossConst d / (1 - 2^{-(2β-1)})`. -/
def chainLossConst (d : ℕ) (β : ℝ) : ℝ := lossConst d / (1 - (1 / 2 : ℝ) ^ (2 * β - 1))

theorem half_rpow_lt_one {γ : ℝ} (hγ : 0 < γ) : (1 / 2 : ℝ) ^ γ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hγ

theorem chainLossConst_pos (d : ℕ) {β : ℝ} (hβ : 1 / 2 < β) : 0 < chainLossConst d β := by
  unfold chainLossConst
  have := half_rpow_lt_one (γ := 2 * β - 1) (by linarith)
  exact div_pos (lossConst_pos d) (by linarith)

/-- `ℓ^{2β} = ℓ^{2β-1} ℓ`. -/
theorem rpow_sq_eq {ℓ β : ℝ} (hℓ : 0 < ℓ) : (ℓ ^ β) ^ 2 = ℓ ^ (2 * β - 1) * ℓ := by
  rw [← Real.rpow_add_one hℓ.ne', ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
  congr 1; push_cast; ring

section Plus

variable {β κ τ R : ℝ}

/-- `|transv z⁺_n| ≤ (2 + √d) R` on the cylinder. -/
theorem norm_transv_chainPlus_le' (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hβ0 : 0 ≤ β) {z : Rd d}
    (hv : ‖transv z‖ ≤ 2 * R) (n : ℕ) : ‖transv (chainPlus β κ τ R z n)‖ ≤ (2 + √d) * R := by
  have h1 := norm_transv_chainPlus_le (β := β) (τ := τ) hd hκ hR z n
  have h2 := chainMesh_le (β := β) hκ.le hκ1 hR.le hβ0 n
  have hs : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- **Per-edge Euclidean loss of the plus chain** (G p. 17):
`|z⁺_{n+1}| + |z⁺_n - z⁺_{n+1}| - |z⁺_n| ≤ C_d (R²/τ) ℓ_n^{2β-1}`, for `z` with `t ≥ τ/4` and `|v| ≤ 2R`. -/
theorem chainPlus_edge_loss_le (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ horiz z) (hv : ‖transv z‖ ≤ 2 * R) (n : ℕ) :
    ‖chainPlus β κ τ R z (n + 1)‖ + ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖ -
        ‖chainPlus β κ τ R z n‖ ≤ lossConst d * (R ^ 2 / τ) * chainLen κ n ^ (2 * β - 1) := by
  set a := chainPlus β κ τ R z (n + 1)
  set b := chainPlus β κ τ R z n
  set ℓ := chainLen κ n with hℓdef
  have hℓ : 0 < ℓ := chainLen_pos hκ n
  have hℓ1 : ℓ ≤ 1 := chainLen_le_one hκ.le hκ1 n
  set s := horiz a
  set h := horiz b - horiz a
  obtain ⟨hh1, hh2⟩ := horiz_chainPlus_sub_succ_mem (β := β) (R := R) hd hκ hτ z n
  have hsz := (horiz_chainPlus_sub_mem (β := β) (R := R) hd hκ hτ z (n + 1)).1
  have hs : τ / 4 ≤ s := by have := chainLen_pos hκ (n + 1); nlinarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hh0 : 0 < h := lt_of_lt_of_le (mul_pos hτ hℓ) hh1
  have key := edge_loss_le (e := e₁ d) (a := a) (b := b) (HigherDimLFPP.Lower.norm_e₁ hd) hs0 hh0 rfl
    (by show horiz (b - a) = h; rw [HigherDimLFPP.Lower.horiz_sub])
  have hw : b - a - h • e₁ d = transv b - transv a := by
    rw [← HigherDimLFPP.Lower.transv_sub]; show _ = b - a - horiz (b - a) • e₁ d
    rw [HigherDimLFPP.Lower.horiz_sub]
  have hu : a - s • e₁ d = transv a := rfl
  rw [hw, hu] at key
  -- bounds on the transverse parts
  have hW : ‖transv b - transv a‖ ≤ √d * (R * ℓ ^ β) := norm_transv_chainPlus_succ_le hd hκ hR hβ0 z n
  have hU : ‖transv a‖ ≤ (2 + √d) * R := norm_transv_chainPlus_le' hd hκ hκ1 hR hβ0 hv (n + 1)
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hLb : 0 ≤ ℓ ^ β := Real.rpow_nonneg hℓ.le _
  have hLg : ℓ ≤ ℓ ^ (2 * β - 1) := Real.self_le_rpow_of_le_one hℓ.le hℓ1 (by linarith)
  have hsq := rpow_sq_eq (β := β) hℓ
  have t1 : ‖transv b - transv a‖ ^ 2 / h ≤ d * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) := by
    rw [div_le_iff₀ hh0]
    have w2 : ‖transv b - transv a‖ ^ 2 ≤ (√d * (R * ℓ ^ β)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hW 2
    have : (√d * (R * ℓ ^ β)) ^ 2 = d * R ^ 2 * ℓ ^ (2 * β - 1) * ℓ := by
      rw [mul_pow, mul_pow, hsq, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    rw [this] at w2
    have : d * R ^ 2 * ℓ ^ (2 * β - 1) * ℓ = d * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) * (τ * ℓ) := by
      field_simp
    rw [this] at w2
    have : 0 ≤ d * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) := by positivity
    nlinarith
  have t2 : h * ‖transv a‖ ^ 2 / s ^ 2 ≤ 24 * (2 + √d) ^ 2 * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) := by
    rw [div_le_iff₀ (by positivity)]
    have u2 : ‖transv a‖ ^ 2 ≤ ((2 + √d) * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
    have s2 : (τ / 4) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    calc h * ‖transv a‖ ^ 2 ≤ (3 * (τ * ℓ) / 2) * ((2 + √d) * R) ^ 2 := by gcongr
      _ = 24 * (2 + √d) ^ 2 * (R ^ 2 / τ) * ℓ * (τ / 4) ^ 2 := by field_simp; ring
      _ ≤ 24 * (2 + √d) ^ 2 * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) * s ^ 2 := by gcongr
  calc _ ≤ _ := key
    _ ≤ d * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) + 24 * (2 + √d) ^ 2 * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) := add_le_add t1 t2
    _ = lossConst d * (R ^ 2 / τ) * ℓ ^ (2 * β - 1) := by unfold lossConst; ring

/-- Telescoped losses: `|z⁺_N| + Σ_{n<N} |z⁺_n - z⁺_{n+1}| - |z⁺_0| ≤ Σ_{n<N} C_d (R²/τ) ℓ_n^{2β-1}`. -/
theorem chainPlus_telescope (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ horiz z) (hv : ‖transv z‖ ≤ 2 * R) (N : ℕ) :
    ‖chainPlus β κ τ R z N‖ + ∑ n ∈ Finset.range N, ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖ -
        ‖chainPlus β κ τ R z 0‖ ≤
      ∑ n ∈ Finset.range N, lossConst d * (R ^ 2 / τ) * chainLen κ n ^ (2 * β - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := chainPlus_edge_loss_le hd hκ hκ1 hτ hR hβ0 hβ1 ht hv N
    linarith

/-- `Σ_{n<N} ℓ_n^{2β-1} ≤ κ^{2β-1} / (1 - 2^{-(2β-1)})`. -/
theorem sum_chainLen_rpow_le {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) (N : ℕ) :
    ∑ n ∈ Finset.range N, chainLen κ n ^ γ ≤ κ ^ γ / (1 - (1 / 2 : ℝ) ^ γ) := by
  simp_rw [chainLen_rpow hκ]
  rw [← Finset.mul_sum, div_eq_mul_one_div (κ ^ γ)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hκ _)
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) γ)
    (half_rpow_lt_one hγ)
  rw [← Finset.range_eq_Ico, pow_zero] at h
  exact h

/-- **(6.6), finite form**: `|z⁺_0| - Σ_{n<N} |z⁺_n - z⁺_{n+1}| ≥ |z⁺_N| - K_{d,β} (R²/τ) κ^{2β-1}`. -/
theorem chainPlus_euclid_finite (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ horiz z) (hv : ‖transv z‖ ≤ 2 * R) (N : ℕ) :
    ‖chainPlus β κ τ R z N‖ - chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1) ≤
      ‖chainPlus β κ τ R z 0‖ -
        ∑ n ∈ Finset.range N, ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖ := by
  have h1 := chainPlus_telescope hd hκ hκ1 hτ hR (by linarith) hβ1 ht hv N
  have h2 := sum_chainLen_rpow_le hκ.le (γ := 2 * β - 1) (by linarith) N
  rw [← Finset.mul_sum] at h1
  have hc : 0 ≤ lossConst d * (R ^ 2 / τ) := by have := lossConst_pos d; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have e : lossConst d * (R ^ 2 / τ) * (κ ^ (2 * β - 1) / (1 - (1 / 2 : ℝ) ^ (2 * β - 1))) =
      chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1) := by unfold chainLossConst; ring
  linarith

/-- The edge lengths of the plus chain are summable (dominated by two geometric series). -/
theorem summable_chainPlus_edges (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (hR : 0 < R) (hβ : 0 < β) (z : Rd d) :
    Summable (fun n => ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_chainPlus_succ_le hd hκ hτ hR hβ.le z n) ?_
  have g1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have g2 : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ β) ^ n) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) (half_rpow_lt_one hβ)
  have e : (fun n => 3 * (τ * chainLen κ n) / 2 + √d * chainMesh β κ R n) =
      fun n : ℕ => (3 * τ * κ / 2) * (1 / 2 : ℝ) ^ n + (√d * R * κ ^ β) * ((1 / 2 : ℝ) ^ β) ^ n := by
    funext n; unfold chainMesh; rw [chainLen_rpow hκ.le]; unfold chainLen; ring
  rw [e]
  exact (g1.mul_left _).add (g2.mul_left _)

/-- **(6.6)** (G p. 17): `|z⁺_0| - Σ_n |z⁺_n - z⁺_{n+1}| ≥ |z| - K_{d,β} (R²/τ) κ^{2β-1}`, the series being summable. -/
theorem chainPlus_euclid (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ horiz z) (hv : ‖transv z‖ ≤ 2 * R) :
    Summable (fun n => ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖) ∧
      ‖z‖ - chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1) ≤
        ‖chainPlus β κ τ R z 0‖ - ∑' n, ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖ := by
  have hS := summable_chainPlus_edges hd hκ hτ hR (by linarith : 0 < β) z
  refine ⟨hS, ?_⟩
  have hL : Tendsto (fun N => ‖chainPlus β κ τ R z N‖ - chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1))
      atTop (𝓝 (‖z‖ - chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1))) :=
    ((tendsto_chainPlus hd hκ hτ hR (by linarith) z).norm).sub_const _
  have hRt : Tendsto (fun N => ‖chainPlus β κ τ R z 0‖ -
      ∑ n ∈ Finset.range N, ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖) atTop
      (𝓝 (‖chainPlus β κ τ R z 0‖ - ∑' n, ‖chainPlus β κ τ R z n - chainPlus β κ τ R z (n + 1)‖)) :=
    hS.hasSum.tendsto_sum_nat.const_sub _
  exact le_of_tendsto_of_tendsto' hL hRt (fun N => chainPlus_euclid_finite hd hκ hκ1 hτ hR hβ hβ1 ht hv N)

end Plus

/-! ## The minus chain (reflection `x ↦ e₁ - x`) -/

section Minus

variable {β κ τ R : ℝ}

theorem horiz_e₁_sub (hd : 0 < d) (z : Rd d) : horiz (e₁ d - z) = 1 - horiz z := by
  rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_e₁ hd]

theorem transv_e₁ (hd : 0 < d) : transv (e₁ d) = 0 := by
  have := HigherDimLFPP.Lower.transv_smul_e₁ hd 1
  rwa [one_smul] at this

theorem norm_transv_e₁_sub (hd : 0 < d) (z : Rd d) : ‖transv (e₁ d - z)‖ = ‖transv z‖ := by
  rw [HigherDimLFPP.Lower.transv_sub, transv_e₁ hd, zero_sub, norm_neg]

theorem e₁_sub_chainMinus (z : Rd d) (n : ℕ) : e₁ d - chainMinus β κ τ R z n = chainPlus β κ τ R (e₁ d - z) n := by
  rw [chainMinus, sub_sub_cancel]

theorem norm_chainMinus_succ (z : Rd d) (n : ℕ) :
    ‖chainMinus β κ τ R z n - chainMinus β κ τ R z (n + 1)‖ =
      ‖chainPlus β κ τ R (e₁ d - z) n - chainPlus β κ τ R (e₁ d - z) (n + 1)‖ := by
  rw [chainMinus, chainMinus, sub_sub_sub_cancel_left, norm_sub_rev]

theorem tendsto_chainMinus (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (hR : 0 < R) (hβ : 0 < β) (z : Rd d) :
    Tendsto (chainMinus β κ τ R z) atTop (𝓝 z) := by
  have := (tendsto_chainPlus hd hκ hτ hR hβ (e₁ d - z)).const_sub (e₁ d)
  rw [sub_sub_cancel] at this
  exact this

/-- The longitudinal increments of the minus chain: `t⁻_{n+1} - t⁻_n ∈ [h_n, 3h_n/2]`. -/
theorem horiz_chainMinus_succ_sub_mem (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (z : Rd d) (n : ℕ) :
    τ * chainLen κ n ≤ horiz (chainMinus β κ τ R z (n + 1)) - horiz (chainMinus β κ τ R z n) ∧
      horiz (chainMinus β κ τ R z (n + 1)) - horiz (chainMinus β κ τ R z n) ≤ 3 * (τ * chainLen κ n) / 2 := by
  have h := horiz_chainPlus_sub_succ_mem (β := β) (R := R) hd hκ hτ (e₁ d - z) n
  simp only [chainMinus, horiz_e₁_sub hd] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- `2 h_n < t - t⁻_n ≤ 3 h_n`. -/
theorem horiz_chainMinus_sub_mem (hd : 0 < d) (hκ : 0 < κ) (hτ : 0 < τ) (z : Rd d) (n : ℕ) :
    2 * (τ * chainLen κ n) < horiz z - horiz (chainMinus β κ τ R z n) ∧
      horiz z - horiz (chainMinus β κ τ R z n) ≤ 3 * (τ * chainLen κ n) := by
  have h := horiz_chainPlus_sub_mem (β := β) (R := R) hd hκ hτ (e₁ d - z) n
  simp only [chainMinus, horiz_e₁_sub hd] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **(6.6) for the minus chain** (anchored at `e₁`, for `1 - t ≥ τ/4`), finite form. -/
theorem chainMinus_euclid_finite (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ 1 - horiz z) (hv : ‖transv z‖ ≤ 2 * R) (N : ℕ) :
    ‖e₁ d - chainMinus β κ τ R z N‖ - chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1) ≤
      ‖e₁ d - chainMinus β κ τ R z 0‖ -
        ∑ n ∈ Finset.range N, ‖chainMinus β κ τ R z n - chainMinus β κ τ R z (n + 1)‖ := by
  simp only [e₁_sub_chainMinus, norm_chainMinus_succ]
  exact chainPlus_euclid_finite hd hκ hκ1 hτ hR hβ hβ1 (by rwa [horiz_e₁_sub hd])
    (by rwa [norm_transv_e₁_sub hd]) N

/-- **(6.6) for the minus chain**: `|e₁ - z⁻_0| - Σ_n |z⁻_n - z⁻_{n+1}| ≥ |e₁ - z| - K_{d,β} (R²/τ) κ^{2β-1}`. -/
theorem chainMinus_euclid (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ 1 - horiz z) (hv : ‖transv z‖ ≤ 2 * R) :
    Summable (fun n => ‖chainMinus β κ τ R z n - chainMinus β κ τ R z (n + 1)‖) ∧
      ‖e₁ d - z‖ - chainLossConst d β * (R ^ 2 / τ) * κ ^ (2 * β - 1) ≤
        ‖e₁ d - chainMinus β κ τ R z 0‖ - ∑' n, ‖chainMinus β κ τ R z n - chainMinus β κ τ R z (n + 1)‖ := by
  simp only [e₁_sub_chainMinus, norm_chainMinus_succ]
  exact chainPlus_euclid hd hκ hκ1 hτ hR hβ hβ1 (by rwa [horiz_e₁_sub hd]) (by rwa [norm_transv_e₁_sub hd])

end Minus

/-! ## Position of the chain and the triangle altitudes (G Steps 1 and 3) -/

/-- The altitude constant `√d + 12 (2 + √d)`. -/
def altConst (d : ℕ) : ℝ := √d + 12 * (2 + √d)

section Alt

variable {β κ τ R : ℝ}

/-- For `κ ≤ 1/24` and `t, 1 - t ≥ τ/4`, every plus-chain point has `t⁺_n ≥ τ/4` and `1 - t⁺_n ≥ τ/8` (G p. 17: "their
longitudinal distances to each endpoint are at least cτ"). -/
theorem horiz_chainPlus_bounds (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hτ : 0 < τ) {z : Rd d}
    (ht : τ / 4 ≤ horiz z) (ht' : τ / 4 ≤ 1 - horiz z) (n : ℕ) :
    τ / 4 ≤ horiz (chainPlus β κ τ R z n) ∧ τ / 8 ≤ 1 - horiz (chainPlus β κ τ R z n) := by
  obtain ⟨h1, h2⟩ := horiz_chainPlus_sub_mem (β := β) (R := R) hd hκ hτ z n
  have hl := chainLen_le hκ.le n
  have hl0 := chainLen_pos hκ n
  constructor
  · nlinarith
  · have : τ * chainLen κ n ≤ τ * (1 / 24) := mul_le_mul_of_nonneg_left (hl.trans hκ') hτ.le
    nlinarith

/-- The first altitude (G p. 17, triangle `0, z⁺_{n+1}, z⁺_n`): `dist(z⁺_{n+1}, [0, z⁺_n]) ≤ C_d R ℓ_n^β`, for `t ≥ τ/4`
(G: "compare z⁺_{n+1} with (t⁺_{n+1}/t⁺_n) z⁺_n"). -/
theorem infDist_chainPlus_succ_le (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hτ : 0 < τ) (hR : 0 < R)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ horiz z) (hv : ‖transv z‖ ≤ 2 * R) (n : ℕ) :
    Metric.infDist (chainPlus β κ τ R z (n + 1)) (segment ℝ 0 (chainPlus β κ τ R z n)) ≤
      altConst d * (R * chainLen κ n ^ β) := by
  set a := chainPlus β κ τ R z (n + 1)
  set b := chainPlus β κ τ R z n
  set ℓ := chainLen κ n
  have hℓ : 0 < ℓ := chainLen_pos hκ n
  obtain ⟨hh1, hh2⟩ := horiz_chainPlus_sub_succ_mem (β := β) (R := R) hd hκ hτ z n
  have hsz := (horiz_chainPlus_sub_mem (β := β) (R := R) hd hκ hτ z (n + 1)).1
  have hl1 := chainLen_pos hκ (n + 1)
  have hs' : τ / 4 ≤ horiz a := by nlinarith
  have hs : τ / 4 ≤ horiz b := by nlinarith
  have hb0 : 0 < horiz b := lt_of_lt_of_le (by positivity) hs
  set c := horiz a / horiz b
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hb0.le
  have hc1 : c ≤ 1 := (div_le_one hb0).mpr (by nlinarith)
  have hmem : c • b ∈ segment ℝ 0 b := ⟨1 - c, c, by linarith, hc0, by ring, by simp⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm]
  have hx : horiz (a - c • b) = 0 := by
    rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_smul]
    simp only [c]; field_simp; ring
  have hnorm : ‖a - c • b‖ ≤ ‖transv a - c • transv b‖ := by
    have := norm_le_abs_horiz_add hd (a - c • b)
    rwa [hx, abs_zero, zero_add, HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul] at this
  refine hnorm.trans ?_
  have hW : ‖transv b - transv a‖ ≤ √d * (R * ℓ ^ β) := norm_transv_chainPlus_succ_le hd hκ hR hβ0 z n
  have hU : ‖transv b‖ ≤ (2 + √d) * R := norm_transv_chainPlus_le' hd hκ hκ1 hR hβ0 hv n
  have h1c : 1 - c ≤ 6 * ℓ := by
    have e : 1 - c = (horiz b - horiz a) / horiz b := by simp only [c]; field_simp
    rw [e, div_le_iff₀ hb0]
    nlinarith
  have hLb : ℓ ≤ ℓ ^ β := chainLen_le_rpow hκ.le hκ1 hβ1 n
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  calc ‖transv a - c • transv b‖ = ‖(1 - c) • transv b - (transv b - transv a)‖ := by
        congr 1; rw [sub_smul, one_smul]; abel
    _ ≤ ‖(1 - c) • transv b‖ + ‖transv b - transv a‖ := norm_sub_le _ _
    _ ≤ (6 * ℓ) * ((2 + √d) * R) + √d * (R * ℓ ^ β) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        gcongr
    _ ≤ (6 * ℓ ^ β) * ((2 + √d) * R) + √d * (R * ℓ ^ β) := by gcongr
    _ ≤ altConst d * (R * ℓ ^ β) := by
        unfold altConst
        have : 0 ≤ R * ℓ ^ β := by positivity
        nlinarith

/-- The second altitude (G p. 18, triangle anchored at `e₁` with middle vertex `z⁺_n`):
`dist(z⁺_n, [e₁, z⁺_{n+1}]) ≤ C_d R ℓ_n^β`, for `κ ≤ 1/24` and `t, 1 - t ≥ τ/4`. -/
theorem infDist_chainPlus_e₁_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hτ : 0 < τ) (hR : 0 < R)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {z : Rd d} (ht : τ / 4 ≤ horiz z) (ht' : τ / 4 ≤ 1 - horiz z)
    (hv : ‖transv z‖ ≤ 2 * R) (n : ℕ) :
    Metric.infDist (chainPlus β κ τ R z n) (segment ℝ (e₁ d) (chainPlus β κ τ R z (n + 1))) ≤
      altConst d * (R * chainLen κ n ^ β) := by
  have hκ1 : κ ≤ 1 := by linarith
  set a := chainPlus β κ τ R z (n + 1)
  set b := chainPlus β κ τ R z n
  set ℓ := chainLen κ n
  have hℓ : 0 < ℓ := chainLen_pos hκ n
  obtain ⟨hh1, hh2⟩ := horiz_chainPlus_sub_succ_mem (β := β) (R := R) hd hκ hτ z n
  have hb8 := (horiz_chainPlus_bounds (β := β) (R := R) hd hκ hκ' hτ ht ht' n).2
  have ha8 : τ / 8 ≤ 1 - horiz a := by nlinarith
  have ha0 : 0 < 1 - horiz a := lt_of_lt_of_le (by positivity) ha8
  set σ := (1 - horiz b) / (1 - horiz a)
  have hσ0 : 0 ≤ σ := div_nonneg (by linarith) ha0.le
  have hσ1 : σ ≤ 1 := (div_le_one ha0).mpr (by nlinarith)
  have hmem : (1 - σ) • e₁ d + σ • a ∈ segment ℝ (e₁ d) a := ⟨1 - σ, σ, by linarith, hσ0, by ring, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm]
  have hx : horiz (b - ((1 - σ) • e₁ d + σ • a)) = 0 := by
    rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_add, HigherDimLFPP.Lower.horiz_smul,
      HigherDimLFPP.Lower.horiz_smul, HigherDimLFPP.Lower.horiz_e₁ hd]
    simp only [σ]; field_simp; ring
  have hnorm : ‖b - ((1 - σ) • e₁ d + σ • a)‖ ≤ ‖transv b - σ • transv a‖ := by
    have := norm_le_abs_horiz_add hd (b - ((1 - σ) • e₁ d + σ • a))
    rwa [hx, abs_zero, zero_add, HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_add,
      HigherDimLFPP.Lower.transv_smul, HigherDimLFPP.Lower.transv_smul, transv_e₁ hd, smul_zero, zero_add] at this
  refine hnorm.trans ?_
  have hW : ‖transv b - transv a‖ ≤ √d * (R * ℓ ^ β) := norm_transv_chainPlus_succ_le hd hκ hR hβ0 z n
  have hU : ‖transv a‖ ≤ (2 + √d) * R := norm_transv_chainPlus_le' hd hκ hκ1 hR hβ0 hv (n + 1)
  have h1σ : 1 - σ ≤ 12 * ℓ := by
    have e : 1 - σ = (horiz b - horiz a) / (1 - horiz a) := by simp only [σ]; field_simp; ring
    rw [e, div_le_iff₀ ha0]
    nlinarith
  have hLb : ℓ ≤ ℓ ^ β := chainLen_le_rpow hκ.le hκ1 hβ1 n
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  calc ‖transv b - σ • transv a‖ = ‖(1 - σ) • transv a + (transv b - transv a)‖ := by
        congr 1; rw [sub_smul, one_smul]; abel
    _ ≤ ‖(1 - σ) • transv a‖ + ‖transv b - transv a‖ := norm_add_le _ _
    _ ≤ (12 * ℓ) * ((2 + √d) * R) + √d * (R * ℓ ^ β) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        gcongr
    _ ≤ (12 * ℓ ^ β) * ((2 + √d) * R) + √d * (R * ℓ ^ β) := by gcongr
    _ ≤ altConst d * (R * ℓ ^ β) := by
        unfold altConst
        have : 0 ≤ R * ℓ ^ β := by positivity
        nlinarith

/-- The coarse points are within `(2 + √d) R` of the segment `[0, e₁]` (G p. 18: "the coarse point has distance at most
CR from [0, e₁]"); in fact every chain point is. -/
theorem infDist_chainPlus_segment_le (hd : 0 < d) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 24) (hτ : 0 < τ) (hR : 0 < R)
    (hβ0 : 0 ≤ β) {z : Rd d} (ht : τ / 4 ≤ horiz z) (ht' : τ / 4 ≤ 1 - horiz z) (hv : ‖transv z‖ ≤ 2 * R)
    (n : ℕ) : Metric.infDist (chainPlus β κ τ R z n) (segment ℝ 0 (e₁ d)) ≤ (2 + √d) * R := by
  set b := chainPlus β κ τ R z n
  obtain ⟨h1, h2⟩ := horiz_chainPlus_bounds (β := β) (R := R) hd hκ hκ' hτ ht ht' n
  have hmem : horiz b • e₁ d ∈ segment ℝ 0 (e₁ d) :=
    ⟨1 - horiz b, horiz b, by linarith, by linarith, by ring, by simp⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm]
  exact norm_transv_chainPlus_le' hd hκ (by linarith) hR hβ0 hv n

end Alt

/-! ## The intervals of (6.1) -/

theorem tauK_pos (k : ℕ) : 0 < tauK k := by unfold tauK; split_ifs <;> positivity

theorem tauK_le_one (k : ℕ) : tauK k ≤ 1 := by
  unfold tauK; split_ifs
  · rfl
  · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- On `J_k`: `τ_k/4 ≤ t` and `τ_k/4 ≤ 1 - t` (in fact `t ≥ τ_k/4`, `1 - t ≥ 1/4`). -/
theorem Jint_bounds {k : ℕ} {t : ℝ} (ht : t ∈ Jint k) : tauK k / 4 ≤ t ∧ tauK k / 4 ≤ 1 - t := by
  unfold Jint tauK at *
  split_ifs at ht ⊢ with hk
  · obtain ⟨h1, h2⟩ := ht; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := ht
    have e : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
    have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
    constructor <;> linarith

/-- Same bounds on the reflected interval `1 - J_k`. -/
theorem Jint_bounds_refl {k : ℕ} {t : ℝ} (ht : 1 - t ∈ Jint k) : tauK k / 4 ≤ t ∧ tauK k / 4 ≤ 1 - t := by
  have := Jint_bounds ht
  exact ⟨by linarith [this.2], this.1⟩

/-- `J_k = [lo, lo + τ_k/2]`: each interval has length `τ_k/2`. -/
theorem Jint_subset (k : ℕ) : ∃ lo : ℝ, Jint k ⊆ Icc lo (lo + tauK k) := by
  unfold Jint tauK
  split_ifs with hk
  · exact ⟨1 / 4, Icc_subset_Icc le_rfl (by norm_num)⟩
  · refine ⟨(1 / 2 : ℝ) ^ (k + 1), Icc_subset_Icc le_rfl ?_⟩
    have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    linarith

/-- The intervals `J_k` (`k ≠ 1`) and their reflections cover `(0, 1)` (G p. 16). -/
theorem Jint_cover {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ k, k ≠ 1 ∧ (t ∈ Jint k ∨ 1 - t ∈ Jint k) := by
  obtain ⟨h0, h1⟩ := ht
  have small : ∀ x : ℝ, 0 < x → x < 1 / 4 → ∃ k, k ≠ 1 ∧ x ∈ Jint k := by
    intro x hx0 hx
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hx0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hn : 2 ≤ n := by
      by_contra hcon
      interval_cases n <;> norm_num at hn1 <;> linarith
    refine ⟨n, by omega, ?_⟩
    unfold Jint
    split_ifs with h
    · omega
    · exact ⟨hn1.le, hn2⟩
  by_cases ha : t < 1 / 4
  · obtain ⟨k, hk, hx⟩ := small t h0 ha
    exact ⟨k, hk, Or.inl hx⟩
  by_cases hb : 1 - t < 1 / 4
  · obtain ⟨k, hk, hx⟩ := small (1 - t) (by linarith) hb
    exact ⟨k, hk, Or.inr hx⟩
  refine ⟨0, by norm_num, Or.inl ?_⟩
  simp only [Jint, ↓reduceIte, mem_Icc]
  constructor <;> linarith

/-! ## The power form (7.8) (G Lemma 7.4 Step 1, p. 20) -/

/-- Short edges: `e^{1-λ} - e ≤ 8 λ e^{3/4}` for `e ≥ 0`, `0 ≤ λ ≤ 1/8` (G: `0 ≤ e^a - e ≤ λ e^{1-λ} log(1/e)`, and
`e^{1/8} log(1/e) ≤ 8`). -/
theorem rpow_one_sub_sub_le {e l : ℝ} (he : 0 ≤ e) (hl0 : 0 ≤ l) (hl : l ≤ 1 / 8) :
    e ^ (1 - l) - e ≤ 8 * l * e ^ (3 / 4 : ℝ) := by
  rcases he.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]; simp
  by_cases h1 : 1 ≤ e
  · have : e ^ (1 - l) ≤ e := by
      have := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 1 - l ≤ 1)
      rwa [Real.rpow_one] at this
    have : 0 ≤ 8 * l * e ^ (3 / 4 : ℝ) := by positivity
    linarith
  push Not at h1
  have k1 : e = e ^ (1 - l) * e ^ l := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have k2 : 1 - e ^ l ≤ l * (-Real.log e) := by
    rw [Real.rpow_def_of_pos hpos]
    have := Real.add_one_le_exp (Real.log e * l)
    linarith
  have k3 : e ^ (1 - l) ≤ e ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos h1.le (by linarith)
  have hL : 0 ≤ -Real.log e := by have := Real.log_nonpos hpos.le h1.le; linarith
  have k4 : -Real.log e * e ^ (1 / 8 : ℝ) ≤ 8 := by
    set y := e ^ (1 / 8 : ℝ) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos hpos _
    have hy1 : y ≤ 1 := Real.rpow_le_one hpos.le h1.le (by norm_num)
    have hlog : Real.log y = (1 / 8) * Real.log e := Real.log_rpow hpos _
    have h5 : Real.log (1 / y) ≤ 1 / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv] at h5
    have h6 : -Real.log y * y ≤ (y⁻¹ - 1) * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
    have h7 : (y⁻¹ - 1) * y = 1 - y := by field_simp
    nlinarith
  have k5 : e ^ (7 / 8 : ℝ) = e ^ (3 / 4 : ℝ) * e ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  have hp : 0 ≤ e ^ (1 - l) := Real.rpow_nonneg hpos.le _
  have hq : 0 ≤ e ^ (3 / 4 : ℝ) := Real.rpow_nonneg hpos.le _
  calc e ^ (1 - l) - e = e ^ (1 - l) * (1 - e ^ l) := by nth_rewrite 2 [k1]; ring
    _ ≤ e ^ (1 - l) * (l * (-Real.log e)) := mul_le_mul_of_nonneg_left k2 hp
    _ ≤ e ^ (7 / 8 : ℝ) * (l * (-Real.log e)) := mul_le_mul_of_nonneg_right k3 (by positivity)
    _ = l * e ^ (3 / 4 : ℝ) * (-Real.log e * e ^ (1 / 8 : ℝ)) := by rw [k5]; ring
    _ ≤ l * e ^ (3 / 4 : ℝ) * 8 := mul_le_mul_of_nonneg_left k4 (by positivity)
    _ = 8 * l * e ^ (3 / 4 : ℝ) := by ring

/-- Long chords: for `1/4 ≤ r ≤ M`, `M ≥ 3`, `0 ≤ λ ≤ 1`, `x ≥ 0`:
`(r^{1-λ} - r) ≥ (x^{1-λ} - x) - M λ |r - x|` (G: "the derivative of r^a − r has absolute value at most Cλ"; here via the
tangent line of the concave power at `r`). -/
theorem rpow_sub_self_ge {r x M l : ℝ} (hr : 1 / 4 ≤ r) (hrM : r ≤ M) (hM : 3 ≤ M) (hx : 0 ≤ x) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : x ^ (1 - l) - x - M * l * |r - x| ≤ r ^ (1 - l) - r := by
  have hr0 : 0 < r := by linarith
  set a := 1 - l
  -- tangent line
  have ht : x ^ a ≤ r ^ a + a * (r ^ a / r) * (x - r) := by
    have h := rpow_one_add_le_one_add_mul_self (s := x / r - 1) (by linarith [div_nonneg hx hr0.le])
      (p := a) (by simp only [a]; linarith) (by simp only [a]; linarith)
    rw [add_sub_cancel, Real.div_rpow hx hr0.le] at h
    have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
    have := mul_le_mul_of_nonneg_left h hra.le
    rw [mul_div_cancel₀ _ hra.ne'] at this
    calc x ^ a ≤ r ^ a * (1 + a * (x / r - 1)) := this
      _ = r ^ a + a * (r ^ a / r) * (x - r) := by field_simp
  have hP : r ^ a / r = 1 / r ^ l := by
    have hrl : 0 < r ^ l := Real.rpow_pos_of_pos hr0 _
    simp only [a]; rw [Real.rpow_sub hr0, Real.rpow_one]; field_simp
  set Q := r ^ l with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hr0 _
  -- bounds on Q
  have hQ1 : 1 ≤ Q * (1 + 3 * l) := by
    have b1 : (1 / 4 : ℝ) ^ l ≤ Q := Real.rpow_le_rpow (by norm_num) hr hl0
    have b2 : (4 : ℝ) ^ l ≤ 1 + 3 * l := by
      have := rpow_one_add_le_one_add_mul_self (s := 3) (by norm_num) hl0 hl1
      norm_num at this; linarith
    have b3 : (1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have b4 : 0 ≤ (4 : ℝ) ^ l := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hQ2 : Q ≤ 1 + (M - 1) * l := by
    have b1 : Q ≤ M ^ l := Real.rpow_le_rpow hr0.le hrM hl0
    have := rpow_one_add_le_one_add_mul_self (s := M - 1) (by linarith) hl0 hl1
    rw [add_sub_cancel] at this
    linarith
  have hD : |a * (1 / Q) - 1| ≤ M * l := by
    rw [abs_le]
    constructor
    · rw [← sub_nonneg]
      have e : a * (1 / Q) - 1 - -(M * l) = ((1 - l) - (1 - M * l) * Q) / Q := by simp only [a]; field_simp; ring
      rw [e]; apply div_nonneg _ hQ0.le
      by_cases hc : 1 - M * l ≤ 0
      · nlinarith
      · push Not at hc
        have : (1 - M * l) * Q ≤ (1 - M * l) * (1 + (M - 1) * l) := mul_le_mul_of_nonneg_left hQ2 hc.le
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M) (by linarith : (0 : ℝ) ≤ M - 1)) (sq_nonneg l)]
    · rw [← sub_nonneg]
      have e : M * l - (a * (1 / Q) - 1) = ((1 + M * l) * Q - (1 - l)) / Q := by simp only [a]; field_simp; ring
      rw [e]; apply div_nonneg _ hQ0.le
      nlinarith
  have hprod : (a * (1 / Q) - 1) * (x - r) ≤ M * l * |r - x| := by
    calc (a * (1 / Q) - 1) * (x - r) ≤ |a * (1 / Q) - 1| * |x - r| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ M * l * |x - r| := mul_le_mul_of_nonneg_right hD (abs_nonneg _)
      _ = M * l * |r - x| := by rw [abs_sub_comm]
  rw [hP] at ht
  nlinarith

/-- The constant `B` of (7.8): `(6 + √d)² + 8 (3/2 + √d)^{3/4} / (1 - 2^{-3β/4})`. -/
def powerConst (d : ℕ) (β : ℝ) : ℝ :=
  (6 + √d) ^ 2 + 8 * (3 / 2 + √d) ^ (3 / 4 : ℝ) / (1 - (1 / 2 : ℝ) ^ (3 * β / 4))

theorem powerConst_pos (d : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < powerConst d β := by
  unfold powerConst
  have := half_rpow_lt_one (γ := 3 * β / 4) (by linarith)
  have : 0 < 1 - (1 / 2 : ℝ) ^ (3 * β / 4) := by linarith
  positivity

section Power

variable {β κ R : ℝ}

/-- `|z⁺_n - z⁺_{n+1}|^{3/4} ≤ (3/2 + √d)^{3/4} κ^{3β/4} (2^{-3β/4})^n` (τ = 1, R ≤ 1). -/
theorem chainPlus_edge_rpow_le (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (z : Rd d) (n : ℕ) :
    ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ (3 / 4 : ℝ) ≤
      (3 / 2 + √d) ^ (3 / 4 : ℝ) * κ ^ (3 * β / 4) * ((1 / 2 : ℝ) ^ (3 * β / 4)) ^ n := by
  have h := norm_chainPlus_succ_le' hd hκ hκ1 one_pos hR hR1 hβ0 hβ1 z n
  rw [one_mul] at h
  have hl := chainLen_nonneg hκ.le n
  calc _ ≤ ((3 / 2 + √d) * chainLen κ n ^ β) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) h (by norm_num)
    _ = (3 / 2 + √d) ^ (3 / 4 : ℝ) * chainLen κ n ^ (3 * β / 4) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hl _), ← Real.rpow_mul hl]; congr 2; ring
    _ = _ := by rw [chainLen_rpow hκ.le]; ring

/-- **(7.8), finite form** (G p. 20): for `τ = 1`, `1/4 ≤ t ≤ 1`, `|v| ≤ 2R ≤ 2`, `κ ≤ 1`, and every exponent
`a ∈ [7/8, 1]`:
`|z⁺_0|^a - Σ_{n<N} |z⁺_n - z⁺_{n+1}|^a ≥ |z⁺_N|^a - A κ^{2β-1} R² - B κ^{3β/4} (1 - a)`,
with `A = chainLossConst d β`, `B = powerConst d β` depending only on `d, β`. -/
theorem chainPlus_power_finite (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : 1 / 4 ≤ horiz z) (ht1 : horiz z ≤ 1)
    (hv : ‖transv z‖ ≤ 2 * R) {a : ℝ} (ha : a ∈ Icc (7 / 8 : ℝ) 1) (N : ℕ) :
    ‖chainPlus β κ 1 R z N‖ ^ a - chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 -
        powerConst d β * κ ^ (3 * β / 4) * (1 - a) ≤
      ‖chainPlus β κ 1 R z 0‖ ^ a -
        ∑ n ∈ Finset.range N, ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ a := by
  obtain ⟨ha1, ha2⟩ := ha
  set l := 1 - a with hl
  have hl0 : 0 ≤ l := by linarith
  have hl8 : l ≤ 1 / 8 := by linarith
  have haeq : a = 1 - l := by ring
  rw [haeq]
  set e := fun n => ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ with he
  set r₀ := ‖chainPlus β κ 1 R z 0‖
  set x := ‖chainPlus β κ 1 R z N‖
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := by linarith
  -- (i) the Euclidean chain inequality
  have hE := chainPlus_euclid_finite hd hκ hκ1 one_pos hR hβ hβ1 (by linarith) hv N
  rw [div_one] at hE
  have hE' : x - chainLossConst d β * R ^ 2 * κ ^ (2 * β - 1) ≤ r₀ - ∑ n ∈ Finset.range N, e n := hE
  -- (ii) the short edges
  set γ := 3 * β / 4
  have hγ : 0 < γ := by simp only [γ]; linarith
  have hsum34 : ∑ n ∈ Finset.range N, e n ^ (3 / 4 : ℝ) ≤
      (3 / 2 + √d) ^ (3 / 4 : ℝ) * (κ ^ γ / (1 - (1 / 2 : ℝ) ^ γ)) := by
    calc ∑ n ∈ Finset.range N, e n ^ (3 / 4 : ℝ) ≤
          ∑ n ∈ Finset.range N, (3 / 2 + √d) ^ (3 / 4 : ℝ) * chainLen κ n ^ γ := by
          apply Finset.sum_le_sum; intro n _
          have := chainPlus_edge_rpow_le hd hκ hκ1 hR hR1 hβ0 hβ1 z n
          rw [chainLen_rpow hκ.le]
          calc e n ^ (3 / 4 : ℝ) ≤ _ := this
            _ = _ := by ring
      _ = (3 / 2 + √d) ^ (3 / 4 : ℝ) * ∑ n ∈ Finset.range N, chainLen κ n ^ γ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_chainLen_rpow_le hκ.le hγ N) (by positivity)
  have hshort : ∑ n ∈ Finset.range N, (e n ^ (1 - l) - e n) ≤
      8 * l * ((3 / 2 + √d) ^ (3 / 4 : ℝ) * (κ ^ γ / (1 - (1 / 2 : ℝ) ^ γ))) := by
    calc ∑ n ∈ Finset.range N, (e n ^ (1 - l) - e n) ≤ ∑ n ∈ Finset.range N, 8 * l * e n ^ (3 / 4 : ℝ) :=
          Finset.sum_le_sum fun n _ => rpow_one_sub_sub_le (norm_nonneg _) hl0 hl8
      _ = 8 * l * ∑ n ∈ Finset.range N, e n ^ (3 / 4 : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum34 (by positivity)
  -- (iii) the long chords
  have hz0 := horiz_chainPlus_sub_mem (β := β) (R := R) hd hκ one_pos z 0
  rw [chainLen_zero, one_mul] at hz0
  have hr₀1 : 1 / 4 ≤ r₀ := by
    have := HigherDimLFPP.Lower.abs_horiz_le (chainPlus β κ 1 R z 0) hd
    have := le_abs_self (horiz (chainPlus β κ 1 R z 0))
    linarith
  have hr₀M : r₀ ≤ 6 + √d := by
    have h1 := norm_le_abs_horiz_add hd (chainPlus β κ 1 R z 0)
    have h2 := norm_transv_chainPlus_le' (τ := 1) hd hκ hκ1 hR hβ0 hv 0
    rw [abs_of_nonneg (by linarith)] at h1
    nlinarith
  have hdist : ∀ n, ‖chainPlus β κ 1 R z n - z‖ ≤ (3 + √d / 2) * κ ^ γ := by
    intro n
    have h1 := norm_chainPlus_sub_le (β := β) hd hκ one_pos hR z n
    have hl := chainLen_nonneg hκ.le n
    have h2 : chainLen κ n ≤ chainLen κ n ^ β := chainLen_le_rpow hκ.le hκ1 hβ1 n
    have h3 : chainLen κ n ^ β ≤ κ ^ β := Real.rpow_le_rpow hl (chainLen_le hκ.le n) hβ0
    have h4 : κ ^ β ≤ κ ^ γ := Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by simp only [γ]; linarith)
    unfold chainMesh at h1
    have h5 : R * chainLen κ n ^ β ≤ chainLen κ n ^ β := by
      have := Real.rpow_nonneg hl β; nlinarith
    nlinarith
  have hrx : |r₀ - x| ≤ (6 + √d) * κ ^ γ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have := norm_sub_le (chainPlus β κ 1 R z 0 - z) (chainPlus β κ 1 R z N - z)
    rw [sub_sub_sub_cancel_right] at this
    linarith [hdist 0, hdist N]
  have hlong := rpow_sub_self_ge (x := x) hr₀1 hr₀M (by linarith) (norm_nonneg _) hl0 (by linarith)
  have hlong' : (6 + √d) * l * |r₀ - x| ≤ (6 + √d) ^ 2 * κ ^ γ * l := by
    have := mul_le_mul_of_nonneg_left hrx (by positivity : 0 ≤ (6 + √d) * l)
    nlinarith
  -- combine
  have hsplit : ∑ n ∈ Finset.range N, e n ^ (1 - l) =
      ∑ n ∈ Finset.range N, e n + ∑ n ∈ Finset.range N, (e n ^ (1 - l) - e n) := by
    rw [← Finset.sum_add_distrib]; congr 1; funext n; ring
  rw [hsplit]
  have hB : powerConst d β * κ ^ γ * l = (6 + √d) ^ 2 * κ ^ γ * l +
      8 * l * ((3 / 2 + √d) ^ (3 / 4 : ℝ) * (κ ^ γ / (1 - (1 / 2 : ℝ) ^ γ))) := by
    unfold powerConst; simp only [γ]; ring
  rw [hB]
  have e1 : chainLossConst d β * (R ^ 2) * κ ^ (2 * β - 1) = chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 := by ring
  linarith

/-- The `a`-th powers of the edge lengths are summable (`a ∈ [7/8, 1]`, `τ = 1`, `R ≤ 1`). -/
theorem summable_chainPlus_edges_rpow (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (z : Rd d) {a : ℝ} (ha : a ∈ Icc (7 / 8 : ℝ) 1) :
    Summable (fun n => ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ a) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hS1 := summable_chainPlus_edges hd hκ one_pos hR hβ z
  have hS2 : Summable (fun n => ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ (3 / 4 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) _)
      (fun n => chainPlus_edge_rpow_le hd hκ hκ1 hR hR1 hβ.le hβ1 z n) ?_
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (half_rpow_lt_one (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) _) (fun n => ?_)
    (hS1.add (hS2.mul_left 8))
  have := rpow_one_sub_sub_le (e := ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖) (l := 1 - a)
    (norm_nonneg _) (by linarith) (by linarith)
  rw [sub_sub_cancel] at this
  have h0 : 0 ≤ ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ (3 / 4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have : 8 * (1 - a) * ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ (3 / 4 : ℝ) ≤
      8 * ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ (3 / 4 : ℝ) := by nlinarith
  linarith

/-- **(7.8)** (G p. 20): for `τ = 1`, `1/4 ≤ t ≤ 1`, `|v| ≤ 2R ≤ 2`, `κ ≤ 1` and `a ∈ [7/8, 1]`,
`r_0^a - Σ_n e_n^a ≥ r^a - A(κ) R² - B(κ) λ`, `λ = 1 - a`, with `A(κ) = A κ^{2β-1}` and `B(κ) = B κ^{3β/4}`, which tend
to `0` as `κ ↓ 0` uniformly in `R` and `λ`. -/
theorem chainPlus_power (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : 1 / 4 ≤ horiz z) (ht1 : horiz z ≤ 1)
    (hv : ‖transv z‖ ≤ 2 * R) {a : ℝ} (ha : a ∈ Icc (7 / 8 : ℝ) 1) :
    Summable (fun n => ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ a) ∧
      ‖z‖ ^ a - chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 - powerConst d β * κ ^ (3 * β / 4) * (1 - a) ≤
        ‖chainPlus β κ 1 R z 0‖ ^ a - ∑' n, ‖chainPlus β κ 1 R z n - chainPlus β κ 1 R z (n + 1)‖ ^ a := by
  have hS := summable_chainPlus_edges_rpow hd hκ hκ1 hR hR1 (by linarith) hβ1 z ha
  refine ⟨hS, ?_⟩
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hL : Tendsto (fun N => ‖chainPlus β κ 1 R z N‖ ^ a - chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 -
      powerConst d β * κ ^ (3 * β / 4) * (1 - a)) atTop
      (𝓝 (‖z‖ ^ a - chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 - powerConst d β * κ ^ (3 * β / 4) * (1 - a))) :=
    ((((Real.continuous_rpow_const ha0).tendsto _).comp
      (tendsto_chainPlus hd hκ one_pos hR (by linarith) z).norm).sub_const _).sub_const _
  have hRt := hS.hasSum.tendsto_sum_nat.const_sub (‖chainPlus β κ 1 R z 0‖ ^ a)
  exact le_of_tendsto_of_tendsto' hL hRt (fun N => chainPlus_power_finite hd hκ hκ1 hR hR1 hβ hβ1 ht ht1 hv ha N)

/-- **(7.8) for the chain from `e₁`** (G p. 20, "The same statement holds for the chain from e₁"): for `0 ≤ t ≤ 3/4`. -/
theorem chainMinus_power (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : 0 ≤ horiz z) (ht1 : horiz z ≤ 3 / 4)
    (hv : ‖transv z‖ ≤ 2 * R) {a : ℝ} (ha : a ∈ Icc (7 / 8 : ℝ) 1) :
    Summable (fun n => ‖chainMinus β κ 1 R z n - chainMinus β κ 1 R z (n + 1)‖ ^ a) ∧
      ‖e₁ d - z‖ ^ a - chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 - powerConst d β * κ ^ (3 * β / 4) * (1 - a) ≤
        ‖e₁ d - chainMinus β κ 1 R z 0‖ ^ a -
          ∑' n, ‖chainMinus β κ 1 R z n - chainMinus β κ 1 R z (n + 1)‖ ^ a := by
  simp only [e₁_sub_chainMinus, norm_chainMinus_succ]
  exact chainPlus_power hd hκ hκ1 hR hR1 hβ hβ1 (by rw [horiz_e₁_sub hd]; linarith)
    (by rw [horiz_e₁_sub hd]; linarith) (by rwa [norm_transv_e₁_sub hd]) ha

/-- **(7.8) for the chain from `e₁`, finite form.** -/
theorem chainMinus_power_finite (hd : 0 < d) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) {z : Rd d} (ht : 0 ≤ horiz z) (ht1 : horiz z ≤ 3 / 4)
    (hv : ‖transv z‖ ≤ 2 * R) {a : ℝ} (ha : a ∈ Icc (7 / 8 : ℝ) 1) (N : ℕ) :
    ‖e₁ d - chainMinus β κ 1 R z N‖ ^ a - chainLossConst d β * κ ^ (2 * β - 1) * R ^ 2 -
        powerConst d β * κ ^ (3 * β / 4) * (1 - a) ≤
      ‖e₁ d - chainMinus β κ 1 R z 0‖ ^ a -
        ∑ n ∈ Finset.range N, ‖chainMinus β κ 1 R z n - chainMinus β κ 1 R z (n + 1)‖ ^ a := by
  simp only [e₁_sub_chainMinus, norm_chainMinus_succ]
  exact chainPlus_power_finite hd hκ hκ1 hR hR1 hβ hβ1 (by rw [horiz_e₁_sub hd]; linarith)
    (by rw [horiz_e₁_sub hd]; linarith) (by rwa [norm_transv_e₁_sub hd]) ha N

end Power

end SmallParameterAllDim.G.Chain
