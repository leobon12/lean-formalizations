import HigherDimLQGMetric.DGZ.CompareDisc
import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Finite cube-boundary subdivisions (SV-03.12)

The cube-boundary diameter clause of Proposition 3.3, paper text lines 794–847.
A local endpoint-simultaneous bound on the same boundary extends to all boundary pairs,
using finitely many subdivisions of face segments. No limiting distance or measurable
maximizer is used. We use the existing literal maximum-norm sphere `DGZ.lsph`.
-/

set_option autoImplicit false

open Set
open scoped ENNReal
open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph cmp_convex_cbox)

namespace PositiveQMetric

variable {d : ℕ}

private theorem subdivided_segment_bound (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {S : Set (Rd d)} {s : ℝ} {b : ℝ≥0∞} {N : ℕ} (hN : 0 < N)
    (hlocal : ∀ x ∈ S, ∀ y ∈ S, (∀ i, |x i - y i| ≤ s) → D x y ≤ b)
    {x y : Rd d} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ S)
    (hxy : ∀ i, |x i - y i| ≤ (N : ℝ) * s) : D x y ≤ N • b := by
  let p : ℕ → Rd d := fun k => AffineMap.lineMap x y ((k : ℝ) / N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : ∀ k ≤ N, p k ∈ S := by
    intro k hk
    exact hseg _ ⟨div_nonneg (Nat.cast_nonneg _) hNr.le,
      (div_le_one hNr).2 (by exact_mod_cast hk)⟩
  have hstep : ∀ k < N, D (p k) (p (k + 1)) ≤ b := by
    intro k hk
    apply hlocal _ (hp k (by omega)) _ (hp (k + 1) (by omega))
    intro i
    have hid : p k i - p (k + 1) i = (x i - y i) / (N : ℝ) := by
      simp only [p, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hid, abs_div, abs_of_pos hNr]
    exact (div_le_iff₀ hNr).2 (by simpa only [mul_comm] using hxy i)
  have hstart : p 0 = x := by simp only [p, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero]
  have hend : p N = y := by simp only [p, div_self hNr.ne', AffineMap.lineMap_apply_one]
  have hsum : ∀ k ≤ N, D x (p k) ≤ k • b := by
    intro k
    induction k with
    | zero => intro _; simp only [hstart, hzero, zero_nsmul, le_refl]
    | succ k ih =>
      intro hk
      calc D x (p (k + 1)) ≤ D x (p k) + D (p k) (p (k + 1)) := htri _ _ _
        _ ≤ k • b + b := add_le_add (ih (by omega)) (hstep k (by omega))
        _ = (k + 1) • b := (succ_nsmul b k).symm
  simpa only [hend] using hsum N le_rfl

private theorem face_distance_bound (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {c : Rd d} {a s : ℝ} {b : ℝ≥0∞} {N : ℕ} (hN : 0 < N)
    (hsize : 2 * a ≤ (N : ℝ) * s)
    (hlocal : ∀ x ∈ lsph c a, ∀ y ∈ lsph c a,
      (∀ i, |x i - y i| ≤ s) → D x y ≤ b)
    {x y : Rd d} (hx : x ∈ cbox c a) (hy : y ∈ cbox c a)
    (i : Fin d) (hface : |x i - c i| = a) (hfix : y i = x i) : D x y ≤ N • b := by
  apply subdivided_segment_bound D hzero htri hN hlocal
  · intro t ht
    refine ⟨?_, ?_⟩
    · simpa only [AffineMap.lineMap_apply_module] using
        (cmp_convex_cbox c a) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    · intro hinside
      have heq : AffineMap.lineMap x y t i = x i := by
        simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, hfix]
        ring
      have hi := hinside i
      rw [heq, hface] at hi
      exact (lt_irrefl a) hi
  · intro k
    calc |x k - y k| = |(x k - c k) - (y k - c k)| := by congr 1; ring
      _ ≤ |x k - c k| + |y k - c k| := abs_sub _ _
      _ ≤ a + a := add_le_add (hx k) (hy k)
      _ ≤ (N : ℝ) * s := by linarith

private theorem cube_corner_bound (hd : 2 ≤ d) (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {c : Rd d} {a s : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} {N : ℕ} (hN : 0 < N)
    (hsize : 2 * a ≤ (N : ℝ) * s)
    (hlocal : ∀ x ∈ lsph c a, ∀ y ∈ lsph c a,
      (∀ i, |x i - y i| ≤ s) → D x y ≤ b)
    {x : Rd d} (hx : x ∈ lsph c a) :
    let q : Rd d := WithLp.toLp 2 (fun i => c i + a)
    D x q ≤ (2 * N) • b ∧ D q x ≤ (2 * N) • b := by
  dsimp only
  let q : Rd d := WithLp.toLp 2 (fun i => c i + a)
  have hq : q ∈ cbox c a := by
    intro i
    simp only [q, add_sub_cancel_left, abs_of_nonneg ha, le_refl]
  obtain ⟨i, hi⟩ : ∃ i, a ≤ |x i - c i| := by
    have hn : ¬ ∀ i, |x i - c i| < a := hx.2
    simpa only [not_forall, not_lt] using hn
  have hxi : |x i - c i| = a := le_antisymm (hx.1 i) hi
  obtain ⟨j, hji⟩ : ∃ j : Fin d, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp only [hi0] at this; omega⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
  let p : Rd d := WithLp.toLp 2 (Function.update (fun k => c k + a) i (x i))
  have hpi : p i = x i := by simp only [p, Function.update_self]
  have hpj : p j = c j + a := by simp only [p, Function.update_of_ne hji]
  have hp : p ∈ cbox c a := by
    intro k
    by_cases hki : k = i
    · subst k
      rw [hpi]
      exact hx.1 i
    · simp only [p, Function.update_of_ne hki, add_sub_cancel_left,
        abs_of_nonneg ha, le_refl]
  have hxp : D x p ≤ N • b :=
    face_distance_bound D hzero htri hN hsize hlocal hx.1 hp i hxi hpi
  have hpx : D p x ≤ N • b :=
    face_distance_bound D hzero htri hN hsize hlocal hp hx.1 i
      (by rw [hpi]; exact hxi) hpi.symm
  have hpq : D p q ≤ N • b :=
    face_distance_bound D hzero htri hN hsize hlocal hp hq j
      (by rw [hpj, add_sub_cancel_left, abs_of_nonneg ha]) (by rw [hpj])
  have hqp : D q p ≤ N • b :=
    face_distance_bound D hzero htri hN hsize hlocal hq hp j
      (by simp only [q, add_sub_cancel_left, abs_of_nonneg ha])
      (by rw [hpj])
  have hadd : N • b + N • b = (2 * N) • b := by
    rw [← add_nsmul]
    congr 1
    omega
  exact ⟨(htri x p q).trans ((add_le_add hxp hpq).trans_eq hadd),
    (htri q p x).trans ((add_le_add hqp hpx).trans_eq hadd)⟩

/-- SV-03.12: extend one simultaneous local bound on a cube boundary to every pair.
`N` subdivisions per face segment suffice when the cube diameter is at most `N*s`.
The two-face route through the all-positive corner uses at most `4*N ≤ 2*d*N` links. -/
theorem cube_boundary_pair_bound (hd : 2 ≤ d) (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {c : Rd d} {a s : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} {N : ℕ} (hN : 0 < N)
    (hsize : 2 * a ≤ (N : ℝ) * s)
    (hlocal : ∀ x ∈ lsph c a, ∀ y ∈ lsph c a,
      (∀ i, |x i - y i| ≤ s) → D x y ≤ b)
    {x y : Rd d} (hx : x ∈ lsph c a) (hy : y ∈ lsph c a) :
    D x y ≤ (2 * d * N) • b := by
  let q : Rd d := WithLp.toLp 2 (fun i => c i + a)
  have hxq := (cube_corner_bound hd D hzero htri ha hN hsize hlocal hx).1
  have hqy := (cube_corner_bound hd D hzero htri ha hN hsize hlocal hy).2
  calc D x y ≤ D x q + D q y := htri _ _ _
    _ ≤ (2 * N) • b + (2 * N) • b := add_le_add hxq hqy
    _ = (4 * N) • b := by rw [← add_nsmul]; congr 1; omega
    _ ≤ (2 * d * N) • b := nsmul_le_nsmul_left (show (0 : ℝ≥0∞) ≤ b from bot_le)
      (Nat.mul_le_mul_right N (by omega))

/-- SV-03.12, supremum form: the boundary diameter is bounded by the same finite
multiple of the local budget, using the same boundary in every local application. -/
theorem cube_boundary_iSup_bound (hd : 2 ≤ d) (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {c : Rd d} {a s : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} {N : ℕ} (hN : 0 < N)
    (hsize : 2 * a ≤ (N : ℝ) * s)
    (hlocal : ∀ x ∈ lsph c a, ∀ y ∈ lsph c a,
      (∀ i, |x i - y i| ≤ s) → D x y ≤ b) :
    (⨆ x : lsph c a, ⨆ y : lsph c a, D x y) ≤ (2 * d * N) • b := by
  refine iSup_le fun x => iSup_le fun y => ?_
  exact cube_boundary_pair_bound hd D hzero htri ha hN hsize hlocal x.2 y.2

/-- SV-03.12: the source's uniform `2*d*max(1,ceil(C₀))` multiplier, depending only on
dimension and the ratio between the cube diameter and the local scale. -/
theorem cube_boundary_diameter_bound (hd : 2 ≤ d) (D : Rd d → Rd d → ℝ≥0∞)
    (hzero : ∀ x, D x x = 0) (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {c : Rd d} {a s C₀ : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (_hC₀ : 0 < C₀)
    {b : ℝ≥0∞} (hsize : 2 * a ≤ C₀ * s)
    (hlocal : ∀ x ∈ lsph c a, ∀ y ∈ lsph c a,
      (∀ i, |x i - y i| ≤ s) → D x y ≤ b) :
    (⨆ x : lsph c a, ⨆ y : lsph c a, D x y) ≤ (2 * d * max 1 ⌈C₀⌉₊) • b := by
  apply cube_boundary_iSup_bound hd D hzero htri ha (show 0 < max 1 ⌈C₀⌉₊ by omega)
    (b := b) (s := s) (hlocal := hlocal)
  have hCN : C₀ ≤ (max 1 ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (Nat.cast_le.mpr (le_max_right 1 ⌈C₀⌉₊))
  exact hsize.trans (mul_le_mul_of_nonneg_right hCN hs.le)

#print axioms cube_boundary_pair_bound
#print axioms cube_boundary_iSup_bound
#print axioms cube_boundary_diameter_bound

end PositiveQMetric
