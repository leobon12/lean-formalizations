import HigherDimLFPP.Lower.Frames
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# G §8.1: first-hit times and the dyadic interpolation (packet G2-P8c of PLAN-G, deterministic)

G p. 25–26 (proof of the tightness assertions of Theorem C). Everything here is deterministic; the hypotheses are the
explicit Euclidean consequences of `ApproxGeodRd` (PG-AG) that G uses:
* (8.2) `|⟪η t, e₁⟫ − t| ≤ ε` for every `t` (G: `ε = 5Δ`; PG-AG proves it with `ε = 2Δ`);
* the chord bound `‖η t − η t'‖ ≤ L |t − t'| + E` (G: geodesicity and the constant-speed identity give `L = 1 + Δ`,
  `E = Δ`).

Contents.
* `pathR η t = η (projIcc 0 1 t)`: the path on `ℝ` (constant outside `[0,1]`).
* `firstHit η s` (`t_s`): `0` for `s ≤ 0`, `1` for `s ≥ 1` (G's terminal-time convention), and for `s ∈ (0,1)` the first
  time the path hits the plane `{x₁ = s}` (`sInf` of the closed hit set; it is a hit, `inner_firstHit`).
  `firstHit_mono`: increasing in `s`; `abs_firstHit_sub_le`: `|t_s − s| ≤ ε`.
* `hitVal η s = v_s = P^⊥(η(t_s))` (`HigherDimLFPP.Lower.transv`).
* `plInterp a m x`: the piecewise affine interpolation on `[0,m]` of the values `a 0, …, a m` at the integers;
  `dyInterp v n t = plInterp (k ↦ v (k/2ⁿ)) 2ⁿ (2ⁿ t)`: the interpolation `V_n` of `v` on the dyadic grid of mesh `2⁻ⁿ`.
* `norm_dyInterp_succ_sub_le`: `‖V_{n+1} − V_n‖_∞ ≤` the largest midpoint defect `W_{s,2⁻ⁿ}` at level `n`;
  `norm_dyInterp_sub_le_geom`: `‖V_N − V_{n₀}‖_∞ ≤ (2+√2) δ 2^{−n₀/2}` if every level-`n` defect is `≤ δ 2^{−n/2}`
  (`n₀ ≤ n < N`; G: `Cδ2^{−n₀/2}`); `norm_dyInterp_le` (sup bound) and `norm_dyInterp_sub_dyInterp_le` (Lipschitz
  constant `2ⁿ L` if adjacent grid values differ by `≤ L`); `continuousOn_dyInterp`.
* `norm_transv_sub_dyInterp_le`: `‖P^⊥(η t) − V_N(t)‖ ≤ L (2⁻ᴺ + ε) + E` (G: `‖P^⊥ − V_N‖_∞ ≤ C(τ_N + Δ)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

/-! ## The path on `ℝ` and first-hit times -/

/-- The path extended to `ℝ` by `η ∘ projIcc 0 1` (constant before `0` and after `1`). -/
def pathR (η : C(unitInterval, Rd d)) (t : ℝ) : Rd d := η (projIcc 0 1 zero_le_one t)

theorem continuous_pathR (η : C(unitInterval, Rd d)) : Continuous (pathR η) :=
  η.continuous.comp continuous_projIcc

theorem pathR_of_mem (η : C(unitInterval, Rd d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathR η t = η ⟨t, ht⟩ := by
  simp only [pathR, projIcc_of_mem _ ht]

@[simp] theorem pathR_coe (η : C(unitInterval, Rd d)) (t : unitInterval) : pathR η t = η t :=
  pathR_of_mem η t.2

/-- The set of times in `[0,1]` at which the path is on the plane `{x₁ = s}`. -/
def hitSet (η : C(unitInterval, Rd d)) (s : ℝ) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ ⟪pathR η t, e₁ d⟫ = s}

/-- **First-hit time** `t_s` (G p. 25): `0` for `s ≤ 0`, `1` for `1 ≤ s` (terminal-time convention, even if the plane was
hit earlier), and the first time the path hits `{x₁ = s}` for `s ∈ (0,1)`. -/
def firstHit (η : C(unitInterval, Rd d)) (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else sInf (hitSet η s)

/-- `v_s = P^⊥(η(t_s))`: the transverse part of the path at the first-hit time. -/
def hitVal (η : C(unitInterval, Rd d)) (s : ℝ) : Rd d := transv (pathR η (firstHit η s))

theorem isClosed_hitSet (η : C(unitInterval, Rd d)) (s : ℝ) : IsClosed (hitSet η s) :=
  isClosed_Icc.inter (isClosed_eq ((continuous_pathR η).inner continuous_const) continuous_const)

theorem hitSet_subset (η : C(unitInterval, Rd d)) (s : ℝ) : hitSet η s ⊆ Icc 0 1 := fun _ h => h.1

theorem bddBelow_hitSet (η : C(unitInterval, Rd d)) (s : ℝ) : BddBelow (hitSet η s) :=
  ⟨0, fun _ h => h.1.1⟩

/-- Between a start on or below the plane and an end on or above it, the path hits the plane (IVT). -/
theorem exists_hit_le (η : C(unitInterval, Rd d)) {s u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : ⟪η 0, e₁ d⟫ ≤ s) (hs : s ≤ ⟪pathR η u, e₁ d⟫) : ∃ t ∈ hitSet η s, t ≤ u := by
  have hc : ContinuousOn (fun t => ⟪pathR η t, e₁ d⟫) (Icc 0 u) :=
    ((continuous_pathR η).inner continuous_const).continuousOn
  have h0' : ⟪pathR η 0, e₁ d⟫ ≤ s := by
    rw [pathR_of_mem η (left_mem_Icc.2 zero_le_one)]; exact h0
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hu.1 hc ⟨h0', hs⟩
  exact ⟨t, ⟨⟨ht.1, ht.2.trans hu.2⟩, hts⟩, ht.2⟩

theorem hitSet_nonempty (η : C(unitInterval, Rd d)) {s : ℝ} (h0 : ⟪η 0, e₁ d⟫ ≤ s)
    (h1 : s ≤ ⟪η 1, e₁ d⟫) : (hitSet η s).Nonempty := by
  have h1' : s ≤ ⟪pathR η 1, e₁ d⟫ := by
    rw [pathR_of_mem η (right_mem_Icc.2 zero_le_one)]; exact h1
  obtain ⟨t, ht, -⟩ := exists_hit_le η (right_mem_Icc.2 zero_le_one) h0 h1'
  exact ⟨t, ht⟩

theorem firstHit_of_mem_Ioo (η : C(unitInterval, Rd d)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    firstHit η s = sInf (hitSet η s) := by
  simp [firstHit, not_le.2 hs.1, not_le.2 hs.2]

theorem firstHit_of_nonpos (η : C(unitInterval, Rd d)) {s : ℝ} (hs : s ≤ 0) : firstHit η s = 0 := by
  simp [firstHit, hs]

theorem firstHit_of_one_le (η : C(unitInterval, Rd d)) {s : ℝ} (hs : 1 ≤ s) : firstHit η s = 1 := by
  have : ¬ s ≤ 0 := by linarith
  simp [firstHit, this, hs]

@[simp] theorem firstHit_zero (η : C(unitInterval, Rd d)) : firstHit η 0 = 0 :=
  firstHit_of_nonpos η le_rfl

@[simp] theorem firstHit_one (η : C(unitInterval, Rd d)) : firstHit η 1 = 1 :=
  firstHit_of_one_le η le_rfl

/-- For `s ∈ (0,1)`, the first-hit time is a hit (the infimum of the closed nonempty hit set is attained). -/
theorem firstHit_mem_hitSet (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ ≤ 0) (h1 : 1 ≤ ⟪η 1, e₁ d⟫)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : firstHit η s ∈ hitSet η s := by
  rw [firstHit_of_mem_Ioo η hs]
  exact (isClosed_hitSet η s).csInf_mem (hitSet_nonempty η (h0.trans hs.1.le) (hs.2.le.trans h1))
    (bddBelow_hitSet η s)

theorem firstHit_mem_Icc (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ ≤ 0) (h1 : 1 ≤ ⟪η 1, e₁ d⟫)
    (s : ℝ) : firstHit η s ∈ Icc (0 : ℝ) 1 := by
  by_cases hs0 : s ≤ 0
  · rw [firstHit_of_nonpos η hs0]; exact left_mem_Icc.2 zero_le_one
  by_cases hs1 : 1 ≤ s
  · rw [firstHit_of_one_le η hs1]; exact right_mem_Icc.2 zero_le_one
  exact (firstHit_mem_hitSet η h0 h1 ⟨not_le.1 hs0, not_le.1 hs1⟩).1

/-- For `s ∈ (0,1)` the path is on the plane `{x₁ = s}` at time `t_s`. -/
theorem inner_firstHit (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ ≤ 0) (h1 : 1 ≤ ⟪η 1, e₁ d⟫)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ⟪pathR η (firstHit η s), e₁ d⟫ = s :=
  (firstHit_mem_hitSet η h0 h1 hs).2

/-- No hit of `{x₁ = s}` happens before `t_s`. -/
theorem firstHit_le_of_mem_hitSet (η : C(unitInterval, Rd d)) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ hitSet η s) : firstHit η s ≤ t := by
  rw [firstHit_of_mem_Ioo η hs]
  exact csInf_le (bddBelow_hitSet η s) ht

/-- **The first-hit times are increasing in `s`** (G p. 25), for a path starting on or below `{x₁ = 0}` and ending on or
above `{x₁ = 1}`. -/
theorem firstHit_mono (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ ≤ 0) (h1 : 1 ≤ ⟪η 1, e₁ d⟫) :
    Monotone (firstHit η) := by
  intro s s' hss'
  by_cases hs0 : s ≤ 0
  · rw [firstHit_of_nonpos η hs0]; exact (firstHit_mem_Icc η h0 h1 s').1
  by_cases hs'1 : 1 ≤ s'
  · rw [firstHit_of_one_le η hs'1]; exact (firstHit_mem_Icc η h0 h1 s).2
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 hs0, lt_of_le_of_lt hss' (not_le.1 hs'1)⟩
  have hs' : s' ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hs.1 hss', not_le.1 hs'1⟩
  have hmem := firstHit_mem_hitSet η h0 h1 hs'
  obtain ⟨t, ht, htle⟩ := exists_hit_le η hmem.1 (h0.trans hs.1.le) (hmem.2.symm ▸ hss')
  exact (firstHit_le_of_mem_hitSet η hs ht).trans htle

/-- **`|t_s − s| ≤ ε`** (G p. 25, from (8.2)), for `s ∈ [0,1]`. -/
theorem abs_firstHit_sub_le (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ ≤ 0) (h1 : 1 ≤ ⟪η 1, e₁ d⟫)
    {ε : ℝ} (hlong : ∀ t : unitInterval, |⟪η t, e₁ d⟫ - t| ≤ ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |firstHit η s - s| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hlong 0)
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simpa using hε
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · subst h'; simpa using hε
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨h, h'⟩
  have hm := firstHit_mem_Icc η h0 h1 s
  have := hlong ⟨firstHit η s, hm⟩
  rw [← pathR_of_mem η hm, inner_firstHit η h0 h1 hs'] at this
  rwa [abs_sub_comm]

/-! ## Piecewise affine interpolation on `[0, m]` -/

section PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise affine interpolation on `[0,m]` of the values `a 0, …, a m` at the integers: on `[k, k+1]`
(`k < m`) it is `a k + (x − k) • (a (k+1) − a k)`. -/
def plInterp (a : ℕ → E) (m : ℕ) (x : ℝ) : E :=
  a (min ⌊x⌋₊ (m - 1)) + (x - (min ⌊x⌋₊ (m - 1) : ℕ)) • (a (min ⌊x⌋₊ (m - 1) + 1) - a (min ⌊x⌋₊ (m - 1)))

/-- The cell representation of `plInterp` on `[k, k+1]`, `k < m`. -/
theorem plInterp_eq_of_mem (a : ℕ → E) {m k : ℕ} (hk : k < m) {x : ℝ} (hx : x ∈ Icc (k : ℝ) (k + 1)) :
    plInterp a m x = a k + (x - k) • (a (k + 1) - a k) := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
  rcases eq_or_lt_of_le hx.2 with hxe | hxl
  · -- x = k + 1
    by_cases hkm : k + 1 < m
    · have hf : ⌊x⌋₊ = k + 1 := by
        rw [hxe]; exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
      have hmin : min ⌊x⌋₊ (m - 1) = k + 1 := by rw [hf]; omega
      rw [plInterp, hmin, hxe]
      push_cast
      simp
    · have hf : ⌊x⌋₊ = k + 1 := by
        rw [hxe]; exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
      have hmin : min ⌊x⌋₊ (m - 1) = k := by rw [hf]; omega
      rw [plInterp, hmin]
  · have hf : ⌊x⌋₊ = k := (Nat.floor_eq_iff hx0).2 ⟨hx.1, hxl⟩
    have hmin : min ⌊x⌋₊ (m - 1) = k := by rw [hf]; omega
    rw [plInterp, hmin]

/-- Every `x ∈ [0,m]` lies in some cell `[k, k+1]`, `k < m`. -/
theorem exists_cell {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) m) :
    ∃ k < m, x ∈ Icc (k : ℝ) (k + 1) := by
  refine ⟨min ⌊x⌋₊ (m - 1), by omega, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le hx.1)
  · by_cases h : ⌊x⌋₊ ≤ m - 1
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one x).le
    · have hmin : min ⌊x⌋₊ (m - 1) = m - 1 := min_eq_right (by omega)
      rw [hmin]
      have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact hx.2

theorem plInterp_natCast (a : ℕ → E) {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) : plInterp a m k = a k := by
  rcases eq_or_lt_of_le hk with h | h
  · have hc : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have := plInterp_eq_of_mem a (k := m - 1) (m := m) (by omega) (x := m)
      ⟨by rw [← hc]; linarith, hc.symm.le⟩
    rw [h, this, ← hc, Nat.sub_add_cancel (by omega)]
    simp
  · rw [plInterp_eq_of_mem a h ⟨le_rfl, by linarith⟩]
    simp

/-- On a cell the interpolation is a convex combination of the two end values. -/
theorem plInterp_eq_convex (a : ℕ → E) {m k : ℕ} (hk : k < m) {x : ℝ} (hx : x ∈ Icc (k : ℝ) (k + 1)) :
    plInterp a m x = (1 - (x - k)) • a k + (x - k) • a (k + 1) := by
  rw [plInterp_eq_of_mem a hk hx]
  module

/-- Sup bound: `‖plInterp a m x‖ ≤ B` on `[0,m]` if every node value is `≤ B`. -/
theorem norm_plInterp_le (a : ℕ → E) {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : ∀ k ≤ m, ‖a k‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) m) : ‖plInterp a m x‖ ≤ B := by
  obtain ⟨k, hk, hxk⟩ := exists_cell hm hx
  rw [plInterp_eq_convex a hk hxk]
  have hθ0 : 0 ≤ x - k := by linarith [hxk.1]
  have hθ1 : 0 ≤ 1 - (x - k) := by linarith [hxk.2]
  calc ‖(1 - (x - k)) • a k + (x - k) • a (k + 1)‖
      ≤ (1 - (x - k)) * ‖a k‖ + (x - k) * ‖a (k + 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg hθ1]
    _ ≤ (1 - (x - k)) * B + (x - k) * B := by
        gcongr
        · exact hB k hk.le
        · exact hB (k + 1) hk
    _ = B := by ring

/-- On one cell the interpolation is `L`-Lipschitz if the two node values differ by at most `L`. -/
theorem norm_plInterp_sub_le_cell (a : ℕ → E) {m k : ℕ} (hk : k < m) {L : ℝ}
    (hL : ‖a (k + 1) - a k‖ ≤ L) {x y : ℝ} (hx : x ∈ Icc (k : ℝ) (k + 1)) (hy : y ∈ Icc (k : ℝ) (k + 1)) :
    ‖plInterp a m x - plInterp a m y‖ ≤ L * |x - y| := by
  rw [plInterp_eq_of_mem a hk hx, plInterp_eq_of_mem a hk hy]
  have : a k + (x - k) • (a (k + 1) - a k) - (a k + (y - k) • (a (k + 1) - a k)) =
      (x - y) • (a (k + 1) - a k) := by module
  rw [this, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)

/-- **Lipschitz bound**: `plInterp a m` is `L`-Lipschitz on `[0,m]` if adjacent node values differ by at most `L`. -/
theorem norm_plInterp_sub_le (a : ℕ → E) {m : ℕ} {L : ℝ} (hL : ∀ k < m, ‖a (k + 1) - a k‖ ≤ L)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) m) (hy : y ∈ Icc (0 : ℝ) m) :
    ‖plInterp a m x - plInterp a m y‖ ≤ L * |x - y| := by
  -- induction on the number of cells `j ≤ m`
  suffices H : ∀ j : ℕ, 0 < j → j ≤ m → ∀ x y : ℝ, x ∈ Icc (0 : ℝ) j → y ∈ Icc (0 : ℝ) j →
      ‖plInterp a m x - plInterp a m y‖ ≤ L * |x - y| by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
      have hy0 : y = 0 := le_antisymm (by simpa using hy.2) hy.1
      subst hx0; subst hy0; simp
    · exact H m hm le_rfl x y hx hy
  intro j hj
  induction j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ j ih =>
    intro hjm x y hx hy
    have hcell : ∀ x y : ℝ, x ∈ Icc (j : ℝ) (j + 1) → y ∈ Icc (j : ℝ) (j + 1) →
        ‖plInterp a m x - plInterp a m y‖ ≤ L * |x - y| := fun x y hx hy =>
      norm_plInterp_sub_le_cell a (by omega) (hL j (by omega)) hx hy
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      exact hcell x y ⟨by simpa using hx.1, by simpa using hx.2⟩ ⟨by simpa using hy.1, by simpa using hy.2⟩
    have ih' := ih hj0 (by omega)
    push_cast at hx hy
    -- the gluing step through the node `j`
    have glue : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) j → y ∈ Icc (j : ℝ) (j + 1) →
        ‖plInterp a m x - plInterp a m y‖ ≤ L * |x - y| := by
      intro x y hx hy
      have h1 := ih' x j hx ⟨Nat.cast_nonneg j, le_rfl⟩
      have h2 := hcell j y ⟨le_rfl, by linarith⟩ hy
      calc ‖plInterp a m x - plInterp a m y‖
          ≤ ‖plInterp a m x - plInterp a m j‖ + ‖plInterp a m j - plInterp a m y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * |x - j| + L * |(j : ℝ) - y| := add_le_add h1 h2
        _ = L * |x - y| := by
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hy.1]),
            abs_of_nonpos (by linarith [hx.2, hy.1])]
          ring
    by_cases hxj : x ≤ j <;> by_cases hyj : y ≤ j
    · exact ih' x y ⟨hx.1, hxj⟩ ⟨hy.1, hyj⟩
    · exact glue x y ⟨hx.1, hxj⟩ ⟨(not_le.1 hyj).le, hy.2⟩
    · rw [norm_sub_rev, abs_sub_comm]; exact glue y x ⟨hy.1, hyj⟩ ⟨(not_le.1 hxj).le, hx.2⟩
    · exact hcell x y ⟨(not_le.1 hxj).le, hx.2⟩ ⟨(not_le.1 hyj).le, hy.2⟩

/-- **Refinement by one dyadic level**: if `b (2k) = a k` (`k ≤ m`) and every midpoint defect
`‖b (2k+1) − (a k + a (k+1))/2‖` (`k < m`) is at most `w`, then the interpolations differ by at most `w` on `[0,m]`. -/
theorem norm_plInterp_double_sub_le (a b : ℕ → E) {m : ℕ} (hm : 0 < m) (hab : ∀ k ≤ m, b (2 * k) = a k) {w : ℝ}
    (hw : ∀ k < m, ‖b (2 * k + 1) - (1 / 2 : ℝ) • (a k + a (k + 1))‖ ≤ w)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) m) : ‖plInterp b (2 * m) (2 * x) - plInterp a m x‖ ≤ w := by
  obtain ⟨k, hk, hxk⟩ := exists_cell hm hx
  have hW := hw k hk
  have hw0 : 0 ≤ w := (norm_nonneg _).trans hW
  rw [plInterp_eq_of_mem a hk hxk]
  set θ := x - k with hθ
  by_cases hhalf : 2 * x ≤ 2 * k + 1
  · have hcell : 2 * x ∈ Icc ((2 * k : ℕ) : ℝ) ((2 * k : ℕ) + 1) := by
      push_cast; constructor <;> linarith [hxk.1]
    rw [plInterp_eq_of_mem b (by omega) hcell, hab k hk.le]
    have heq : a k + (2 * x - ((2 * k : ℕ) : ℝ)) • (b (2 * k + 1) - a k) - (a k + θ • (a (k + 1) - a k)) =
        (2 * θ) • (b (2 * k + 1) - (1 / 2 : ℝ) • (a k + a (k + 1))) := by
      rw [hθ]; push_cast; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hxk.1])]
    calc 2 * θ * ‖b (2 * k + 1) - (1 / 2 : ℝ) • (a k + a (k + 1))‖ ≤ 1 * w := by
          gcongr
          · rw [hθ]; linarith
      _ = w := one_mul w
  · have hcell : 2 * x ∈ Icc ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 1 : ℕ) + 1) := by
      push_cast; constructor <;> linarith [hxk.2]
    rw [plInterp_eq_of_mem b (by omega) hcell]
    have h2 : b (2 * k + 1 + 1) = a (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]; exact hab (k + 1) hk
    rw [h2]
    have heq : b (2 * k + 1) + (2 * x - ((2 * k + 1 : ℕ) : ℝ)) • (a (k + 1) - b (2 * k + 1)) -
        (a k + θ • (a (k + 1) - a k)) =
        (2 - 2 * θ) • (b (2 * k + 1) - (1 / 2 : ℝ) • (a k + a (k + 1))) := by
      rw [hθ]; push_cast; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by rw [hθ]; linarith [hxk.2])]
    calc (2 - 2 * θ) * ‖b (2 * k + 1) - (1 / 2 : ℝ) • (a k + a (k + 1))‖ ≤ 1 * w := by
          gcongr
          · rw [hθ]; linarith
      _ = w := one_mul w

end PL

/-! ## The dyadic interpolation `V_n` -/

section Dyadic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `V_n`: the piecewise affine interpolation of `v` on the dyadic grid `{k 2⁻ⁿ : 0 ≤ k ≤ 2ⁿ}` of `[0,1]`. -/
def dyInterp (v : ℝ → E) (n : ℕ) (t : ℝ) : E :=
  plInterp (fun k : ℕ => v ((k : ℝ) / 2 ^ n)) (2 ^ n) (2 ^ n * t)

/-- The midpoint defect `W_{s,τ} = ‖v_{s+τ/2} − (v_s + v_{s+τ})/2‖` at `s = k 2⁻ⁿ`, `τ = 2⁻ⁿ`. -/
def midDefect (v : ℝ → E) (n k : ℕ) : ℝ :=
  ‖v (((2 * k + 1 : ℕ) : ℝ) / 2 ^ (n + 1)) - (1 / 2 : ℝ) • (v ((k : ℝ) / 2 ^ n) + v (((k + 1 : ℕ) : ℝ) / 2 ^ n))‖

theorem two_pow_mul_mem_Icc {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (2 : ℝ) ^ n * t ∈ Icc (0 : ℝ) ((2 ^ n : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  push_cast
  exact ⟨mul_nonneg hp.le ht.1, by nlinarith [ht.2]⟩

/-- `V_n` takes the value `v (k 2⁻ⁿ)` at the grid point `k 2⁻ⁿ`. -/
theorem dyInterp_grid (v : ℝ → E) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    dyInterp v n ((k : ℝ) / 2 ^ n) = v ((k : ℝ) / 2 ^ n) := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [dyInterp, mul_div_cancel₀ _ hp]
  exact plInterp_natCast _ hk (by positivity)

/-- `‖V_n‖ ≤ B` on `[0,1]` if `‖v‖ ≤ B` on `[0,1]`. -/
theorem norm_dyInterp_le (v : ℝ → E) (n : ℕ) {B : ℝ} (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖dyInterp v n t‖ ≤ B := by
  refine norm_plInterp_le _ (by positivity) (fun k hk => hB _ ⟨by positivity, ?_⟩) (two_pow_mul_mem_Icc ht)
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

/-- **Lipschitz bound** (G p. 26: "`V_{n₀}/δ` has Lipschitz constant at most `2K2^{n₀}`"): if adjacent grid values
differ by at most `L`, then `‖V_n t − V_n t'‖ ≤ 2ⁿ L |t − t'|` on `[0,1]`. -/
theorem norm_dyInterp_sub_dyInterp_le (v : ℝ → E) (n : ℕ) {L : ℝ}
    (hL : ∀ k < 2 ^ n, ‖v (((k + 1 : ℕ) : ℝ) / 2 ^ n) - v ((k : ℝ) / 2 ^ n)‖ ≤ L)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    ‖dyInterp v n t - dyInterp v n t'‖ ≤ 2 ^ n * L * |t - t'| := by
  have h := norm_plInterp_sub_le (fun k : ℕ => v ((k : ℝ) / 2 ^ n)) (m := 2 ^ n) hL
    (two_pow_mul_mem_Icc ht) (two_pow_mul_mem_Icc ht')
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at h
  unfold dyInterp
  linarith

theorem continuousOn_dyInterp (v : ℝ → E) (n : ℕ) : ContinuousOn (dyInterp v n) (Icc 0 1) := by
  set L : ℝ := ∑ k ∈ Finset.range (2 ^ n), ‖v (((k + 1 : ℕ) : ℝ) / 2 ^ n) - v ((k : ℝ) / 2 ^ n)‖
  have hL : ∀ k < 2 ^ n, ‖v (((k + 1 : ℕ) : ℝ) / 2 ^ n) - v ((k : ℝ) / 2 ^ n)‖ ≤ L := fun k hk =>
    Finset.single_le_sum (f := fun k : ℕ => ‖v (((k + 1 : ℕ) : ℝ) / 2 ^ n) - v ((k : ℝ) / 2 ^ n)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hk)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlip : LipschitzOnWith (Real.toNNReal (2 ^ n * L)) (dyInterp v n) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact norm_dyInterp_sub_dyInterp_le v n hL ht ht'
  exact hlip.continuousOn

/-- **One refinement step** (G p. 26: `‖V_{n+1} − V_n‖_∞ ≤ δ2^{−n/2}` on the event that all level-`n` defects are
`≤ δ2^{−n/2}`): `‖V_{n+1} − V_n‖ ≤ w` on `[0,1]` if every level-`n` midpoint defect is `≤ w`. -/
theorem norm_dyInterp_succ_sub_le (v : ℝ → E) (n : ℕ) {w : ℝ} (hw : ∀ k < 2 ^ n, midDefect v n k ≤ w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖dyInterp v (n + 1) t - dyInterp v n t‖ ≤ w := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  have key := norm_plInterp_double_sub_le (fun k : ℕ => v ((k : ℝ) / 2 ^ n))
    (fun j : ℕ => v ((j : ℝ) / 2 ^ (n + 1))) (m := 2 ^ n) (by positivity)
    (fun k _ => by
      congr 1
      push_cast
      rw [pow_succ]
      field_simp)
    (fun k hk => hw k hk) (two_pow_mul_mem_Icc (n := n) ht)
  have h1 : (2 ^ (n + 1) : ℕ) = 2 * 2 ^ n := by ring
  have h2 : (2 : ℝ) ^ (n + 1) * t = 2 * (2 ^ n * t) := by ring
  unfold dyInterp
  rw [h1, h2]
  exact key

omit [NormedSpace ℝ E] in
/-- Telescoping a geometric bound: if `‖f (n+1) − f n‖ ≤ c rⁿ` for `n₀ ≤ n < N`, then
`‖f N − f n₀‖ ≤ c (r^{n₀} − r^N)/(1 − r)`. -/
theorem norm_sub_le_geom (f : ℕ → E) {n₀ N : ℕ} (hN : n₀ ≤ N) {c r : ℝ} (hr : r < 1)
    (hstep : ∀ n, n₀ ≤ n → n < N → ‖f (n + 1) - f n‖ ≤ c * r ^ n) :
    ‖f N - f n₀‖ ≤ c * (r ^ n₀ - r ^ N) / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have ih' := ih fun n h1 h2 => hstep n h1 (by omega)
    have hs := hstep N hN (by omega)
    calc ‖f (N + 1) - f n₀‖ ≤ ‖f (N + 1) - f N‖ + ‖f N - f n₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ c * r ^ N + c * (r ^ n₀ - r ^ N) / (1 - r) := add_le_add hs ih'
      _ = c * (r ^ n₀ - r ^ (N + 1)) / (1 - r) := by
        field_simp
        ring

/-- **The dyadic chain** (G p. 26: `‖V_N − V_{n₀}‖_∞ ≤ Cδ2^{−n₀/2}`): if every level-`n` midpoint defect is at most
`δ 2^{−n/2} = δ (√2)⁻ⁿ` for `n₀ ≤ n < N`, then `‖V_N − V_{n₀}‖ ≤ (2 + √2) δ 2^{−n₀/2}` on `[0,1]`. -/
theorem norm_dyInterp_sub_le_geom (v : ℝ → E) {n₀ N : ℕ} (hN : n₀ ≤ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ n, n₀ ≤ n → n < N → ∀ k < 2 ^ n, midDefect v n k ≤ δ * (Real.sqrt 2)⁻¹ ^ n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖dyInterp v N t - dyInterp v n₀ t‖ ≤ (2 + Real.sqrt 2) * δ * (Real.sqrt 2)⁻¹ ^ n₀ := by
  have hs2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr_def
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hs2
  have h := norm_sub_le_geom (fun n => dyInterp v n t) hN hr1
    (fun n h1 h2 => norm_dyInterp_succ_sub_le v n (hw n h1 h2) ht)
  refine h.trans ?_
  have hrN : 0 ≤ r ^ N := by positivity
  have h1r : 0 < 1 - r := by linarith
  have hinv : 1 / (1 - r) = 2 + Real.sqrt 2 := by
    rw [div_eq_iff h1r.ne']
    rw [hr_def]
    field_simp
    nlinarith [hsq]
  calc δ * (r ^ n₀ - r ^ N) / (1 - r) ≤ δ * r ^ n₀ / (1 - r) := by
        gcongr
        linarith
    _ = (2 + Real.sqrt 2) * δ * r ^ n₀ := by
        rw [← hinv]; field_simp

end Dyadic

/-! ## `‖P^⊥ − V_N‖_∞ ≤ C(τ_N + Δ)` -/

theorem norm_transv_sub_transv_le (hd : 0 < d) (x y : Rd d) : ‖transv x - transv y‖ ≤ ‖x - y‖ := by
  rw [← HigherDimLFPP.Lower.transv_sub]
  exact HigherDimLFPP.Lower.norm_transv_le hd _

/-- **`‖P^⊥(η t) − V_N(t)‖ ≤ L (2⁻ᴺ + ε) + E`** (G p. 26: `‖P^⊥_ξ − V_N‖_∞ ≤ C(τ_N + Δ)`), for a path with
`η(0)₁ ≤ 0 ≤ 1 ≤ η(1)₁`, the longitudinal bound (8.2) `|⟪η t, e₁⟫ − t| ≤ ε`, and the chord bound
`‖η t − η t'‖ ≤ L |t − t'| + E`; here `V_N = dyInterp (hitVal η) N`. -/
theorem norm_transv_sub_dyInterp_le (hd : 0 < d) (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ ≤ 0)
    (h1 : 1 ≤ ⟪η 1, e₁ d⟫) {ε L E : ℝ} (hL0 : 0 ≤ L)
    (hlong : ∀ t : unitInterval, |⟪η t, e₁ d⟫ - t| ≤ ε)
    (hchord : ∀ s t : unitInterval, ‖η s - η t‖ ≤ L * |(s : ℝ) - t| + E) (N : ℕ) (t : unitInterval) :
    ‖transv (η t) - dyInterp (hitVal η) N t‖ ≤ L * ((2 : ℝ)⁻¹ ^ N + ε) + E := by
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  obtain ⟨k, hk, hxk⟩ := exists_cell (m := 2 ^ N) (by positivity) (two_pow_mul_mem_Icc (n := N) t.2)
  rw [dyInterp, plInterp_eq_convex _ hk hxk]
  set θ : ℝ := 2 ^ N * (t : ℝ) - k with hθ
  have hθ0 : 0 ≤ θ := by linarith [hxk.1]
  have hθ1 : 0 ≤ 1 - θ := by linarith [hxk.2]
  -- each of the two grid values is close to `P^⊥(η t)`
  have hnode : ∀ j : ℕ, j ≤ 2 ^ N → |(t : ℝ) - j / 2 ^ N| ≤ (2 : ℝ)⁻¹ ^ N →
      ‖transv (η t) - hitVal η ((j : ℝ) / 2 ^ N)‖ ≤ L * ((2 : ℝ)⁻¹ ^ N + ε) + E := by
    intro j hj hjt
    have hjI : (j : ℝ) / 2 ^ N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hp]; exact_mod_cast hj⟩
    have hm := firstHit_mem_Icc η h0 h1 ((j : ℝ) / 2 ^ N)
    have hfs := abs_firstHit_sub_le η h0 h1 hlong hjI
    have hc := hchord t ⟨_, hm⟩
    rw [hitVal, pathR_of_mem η hm]
    refine (norm_transv_sub_transv_le hd _ _).trans (hc.trans ?_)
    have : |(t : ℝ) - firstHit η ((j : ℝ) / 2 ^ N)| ≤ (2 : ℝ)⁻¹ ^ N + ε := by
      calc |(t : ℝ) - firstHit η ((j : ℝ) / 2 ^ N)|
          ≤ |(t : ℝ) - j / 2 ^ N| + |firstHit η ((j : ℝ) / 2 ^ N) - j / 2 ^ N| := by
            rw [abs_sub_comm (firstHit η _)]; exact abs_sub_le _ _ _
        _ ≤ _ := add_le_add hjt hfs
    have := mul_le_mul_of_nonneg_left this hL0
    linarith
  have hinv : (2 : ℝ)⁻¹ ^ N = 1 / 2 ^ N := by rw [inv_pow, one_div]
  have habs : ∀ u : ℝ, |u| ≤ 1 → |u / 2 ^ N| ≤ (2 : ℝ)⁻¹ ^ N := by
    intro u hu
    rw [hinv, abs_div, abs_of_pos hp]
    gcongr
  have hA := hnode k hk.le (by
    have : (t : ℝ) - k / 2 ^ N = θ / 2 ^ N := by rw [hθ]; field_simp
    rw [this]
    exact habs θ (by rw [abs_le]; constructor <;> linarith))
  have hB := hnode (k + 1) hk (by
    have : (t : ℝ) - ((k + 1 : ℕ) : ℝ) / 2 ^ N = (θ - 1) / 2 ^ N := by
      rw [hθ]; push_cast; field_simp; ring
    rw [this]
    exact habs (θ - 1) (by rw [abs_le]; constructor <;> linarith))
  have heq : transv (η t) - ((1 - θ) • hitVal η ((k : ℝ) / 2 ^ N) + θ • hitVal η (((k + 1 : ℕ) : ℝ) / 2 ^ N)) =
      (1 - θ) • (transv (η t) - hitVal η ((k : ℝ) / 2 ^ N)) +
        θ • (transv (η t) - hitVal η (((k + 1 : ℕ) : ℝ) / 2 ^ N)) := by module
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg hθ1]
  calc (1 - θ) * ‖transv (η t) - hitVal η ((k : ℝ) / 2 ^ N)‖ +
        θ * ‖transv (η t) - hitVal η (((k + 1 : ℕ) : ℝ) / 2 ^ N)‖
      ≤ (1 - θ) * (L * ((2 : ℝ)⁻¹ ^ N + ε) + E) + θ * (L * ((2 : ℝ)⁻¹ ^ N + ε) + E) := by
        gcongr
    _ = L * ((2 : ℝ)⁻¹ ^ N + ε) + E := by ring

/-! ## Transverse increments and the Euclidean triangle excess (G p. 25) -/

/-- At every `s ∈ [0,1]` the first-hit point lies on `{x₁ = s}`, for a path with `η(0)₁ = 0` and `η(1)₁ = 1`. -/
theorem inner_firstHit_of_mem_Icc (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ = 0)
    (h1 : ⟪η 1, e₁ d⟫ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ⟪pathR η (firstHit η s), e₁ d⟫ = s := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; rw [firstHit_zero, pathR_of_mem η (left_mem_Icc.2 zero_le_one)]; exact h0
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · subst h'; rw [firstHit_one, pathR_of_mem η (right_mem_Icc.2 zero_le_one)]; exact h1
  exact inner_firstHit η h0.le h1.ge ⟨h, h'⟩

/-- **Transverse increments** (G p. 25: `|v_{s+τ} − v_s| ≤ C√(τΔ + Δ²)`, Pythagoras): for `s, s' ∈ [0,1]`,
`‖v_{s'} − v_s‖² ≤ (L (|s' − s| + 2ε) + E)² − (s' − s)²`. With G's `L = 1 + Δ`, `ε = 2Δ`, `E = Δ` the right side is
`O(|s' − s| Δ + Δ²)`. -/
theorem norm_hitVal_sub_sq_le (hd : 0 < d) (η : C(unitInterval, Rd d)) (h0 : ⟪η 0, e₁ d⟫ = 0)
    (h1 : ⟪η 1, e₁ d⟫ = 1) {ε L E : ℝ} (hL0 : 0 ≤ L)
    (hlong : ∀ t : unitInterval, |⟪η t, e₁ d⟫ - t| ≤ ε)
    (hchord : ∀ s t : unitInterval, ‖η s - η t‖ ≤ L * |(s : ℝ) - t| + E)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ‖hitVal η s' - hitVal η s‖ ^ 2 ≤ (L * (|s' - s| + 2 * ε) + E) ^ 2 - (s' - s) ^ 2 := by
  have hm := firstHit_mem_Icc η h0.le h1.ge s
  have hm' := firstHit_mem_Icc η h0.le h1.ge s'
  set x := pathR η (firstHit η s') - pathR η (firstHit η s) with hx
  have hpy := HigherDimLFPP.Lower.norm_sq_eq_horiz_sq_add hd x
  have hhor : horiz x = s' - s := by
    rw [hx, HigherDimLFPP.Lower.horiz_sub]
    simp only [HigherDimLFPP.Lower.horiz]
    rw [real_inner_comm, inner_firstHit_of_mem_Icc η h0 h1 hs', real_inner_comm,
      inner_firstHit_of_mem_Icc η h0 h1 hs]
  have htr : hitVal η s' - hitVal η s = transv x := by
    rw [hx, HigherDimLFPP.Lower.transv_sub]; rfl
  have hc := hchord ⟨_, hm'⟩ ⟨_, hm⟩
  rw [← pathR_of_mem η hm', ← pathR_of_mem η hm] at hc
  have hts : |firstHit η s' - firstHit η s| ≤ |s' - s| + 2 * ε := by
    have e1 := abs_firstHit_sub_le η h0.le h1.ge hlong hs
    have e2 := abs_firstHit_sub_le η h0.le h1.ge hlong hs'
    calc |firstHit η s' - firstHit η s|
        = |(s' - s) + ((firstHit η s' - s') - (firstHit η s - s))| := by ring_nf
      _ ≤ |s' - s| + (|firstHit η s' - s'| + |firstHit η s - s|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ |s' - s| + 2 * ε := by linarith
  have hxle : ‖x‖ ≤ L * (|s' - s| + 2 * ε) + E :=
    hc.trans (by simpa using add_le_add_right (mul_le_mul_of_nonneg_left hts hL0) E)
  have hx2 : ‖x‖ ^ 2 ≤ (L * (|s' - s| + 2 * ε) + E) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hxle 2
  rw [htr]
  rw [hhor] at hpy
  linarith

/-- **Euclidean triangle excess** (G p. 25–26, "uniform convexity of the Euclidean norm with bounded slopes"): in a real
inner product space, for a unit vector `e` and two increments `A`, `B` with `⟪A − B, e⟫ = 0` and `⟪A + B, e⟫ = τ`,
`‖A‖ + ‖B‖ − ‖A + B‖ ≥ τ² ‖A − B‖² / (‖A + B‖² (‖A‖ + ‖B‖ + ‖A + B‖))`. -/
theorem triangleExcess_lower {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e A B : F} {τ : ℝ}
    (he : ‖e‖ = 1) (hD : ⟪A - B, e⟫ = 0) (hS : ⟪A + B, e⟫ = τ) :
    τ ^ 2 * ‖A - B‖ ^ 2 / (‖A + B‖ ^ 2 * (‖A‖ + ‖B‖ + ‖A + B‖)) ≤ ‖A‖ + ‖B‖ - ‖A + B‖ := by
  set a := ‖A‖
  set b := ‖B‖
  set σ := ‖A + B‖
  set δ := ‖A - B‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hσ : 0 ≤ σ := norm_nonneg _
  have hδ : 0 ≤ δ := norm_nonneg _
  have htri : σ ≤ a + b := norm_add_le _ _
  rcases eq_or_lt_of_le hσ with hσ0 | hσ0
  · rw [← hσ0]; simp; linarith
  -- (a + b)² − σ² = δ² − (a − b)²
  have hS2 : σ ^ 2 = a ^ 2 + b ^ 2 + 2 * ⟪A, B⟫ := by
    rw [norm_add_sq_real A B]; ring
  have hD2 : δ ^ 2 = a ^ 2 + b ^ 2 - 2 * ⟪A, B⟫ := by
    rw [norm_sub_sq_real A B]; ring
  -- a² − b² = ⟪A − B, A + B⟫ = ⟪A − B, A + B − τ e⟫
  have hab : a ^ 2 - b ^ 2 = ⟪A - B, A + B - τ • e⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hD, mul_zero, sub_zero]
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm B A]
    ring
  have hperp : ‖A + B - τ • e‖ ^ 2 = σ ^ 2 - τ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hS, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    ring
  have hcs : (a ^ 2 - b ^ 2) ^ 2 ≤ δ ^ 2 * (σ ^ 2 - τ ^ 2) := by
    rw [hab, ← hperp, ← mul_pow]
    have := abs_real_inner_le_norm (A - B) (A + B - τ • e)
    have h2 := sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this)
    exact h2
  -- σ² ((a + b)² − σ²) ≥ τ² δ²
  have hkey : τ ^ 2 * δ ^ 2 ≤ σ ^ 2 * ((a + b) ^ 2 - σ ^ 2) := by
    have h1 : (a - b) ^ 2 * σ ^ 2 ≤ (a - b) ^ 2 * (a + b) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ hσ htri 2
    have h2 : (a - b) ^ 2 * (a + b) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by ring
    have h3 : (a + b) ^ 2 - σ ^ 2 = δ ^ 2 - (a - b) ^ 2 := by rw [hS2, hD2]; ring
    rw [h3]
    nlinarith
  have hpos : 0 < σ ^ 2 * (a + b + σ) := by positivity
  rw [div_le_iff₀ hpos]
  have : (a + b) ^ 2 - σ ^ 2 = (a + b - σ) * (a + b + σ) := by ring
  rw [this] at hkey
  linarith

/-- The triangle excess with bounded increments: if `‖A‖, ‖B‖ ≤ M` then
`‖A‖ + ‖B‖ − ‖A + B‖ ≥ τ² ‖A − B‖² / (16 M³)` (G: with slopes `≤ 2`, `M ≤ C τ`, this is `≥ c W²/τ`,
`W = ‖A − B‖/2` the midpoint defect). -/
theorem triangleExcess_lower_of_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e A B : F}
    {τ M : ℝ} (he : ‖e‖ = 1) (hD : ⟪A - B, e⟫ = 0) (hS : ⟪A + B, e⟫ = τ) (hM : 0 < M) (hA : ‖A‖ ≤ M)
    (hB : ‖B‖ ≤ M) : τ ^ 2 * ‖A - B‖ ^ 2 / (16 * M ^ 3) ≤ ‖A‖ + ‖B‖ - ‖A + B‖ := by
  refine le_trans ?_ (triangleExcess_lower he hD hS)
  have hσ : ‖A + B‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
  have hσ0 : 0 ≤ ‖A + B‖ := norm_nonneg _
  rcases eq_or_lt_of_le hσ0 with h0 | h0
  · -- `A + B = 0` forces `τ = 0`
    have hAB : A + B = 0 := norm_eq_zero.1 h0.symm
    rw [hAB, inner_zero_left] at hS
    rw [← hS]; simp
  have hnum : 0 ≤ τ ^ 2 * ‖A - B‖ ^ 2 := by positivity
  apply div_le_div_of_nonneg_left hnum (by positivity)
  have h1 : ‖A + B‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ hσ0 hσ 2
  have h2 : ‖A‖ + ‖B‖ + ‖A + B‖ ≤ 4 * M := by linarith
  calc ‖A + B‖ ^ 2 * (‖A‖ + ‖B‖ + ‖A + B‖) ≤ (2 * M) ^ 2 * (4 * M) := by
        gcongr
    _ = 16 * M ^ 3 := by ring

end SmallParameterAllDim.G
