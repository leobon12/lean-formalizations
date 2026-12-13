import SmallParameterAllDim.Conformal.Defs
import HigherDimLFPP.Lower.Frames
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# G's endpoint-fixing Möbius bends `ϕ_u` (packet G2-P9a′ of `planning/PLAN-G.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §9, proof of Proposition 9.1, Step 1 (p. 27):
for `u ∈ ℝ^m` (`m = d − 1`, the transverse directions) small, `v = u/|u|`, `θ = 2 arctan(2|u|)`,
`a_θ = (cos θ − 1)e₁ − sin θ v`, `O_θ` the rotation by `θ` in the `(e₁, v)` plane, and
`ϕ_u(x) = O_θ (x + a_θ|x|²)/(1 + 2a_θ·x + |a_θ|²|x|²) = O_θ (S_{a_θ} x)`; `ψ_u = ϕ_u⁻¹`; `ϕ_0 = id`.

Transverse vectors are points `u : Rd d` with `⟪u, e₁⟫ = 0`. Everything is written **algebraically in `u`**, with
`κ_u = 1/(1 + 4|u|²) = cos²(θ/2)` (`bendKappa`):
* `bendA u = −4κ_u (2|u|² e₁ + u)`; `bendA_eq_trig`: this is `a_θ = (cos θ − 1)e₁ − sin θ v` (`bendAngle u = θ`,
  `cos_bendAngle`, `sin_bendAngle`); `bendA 0 = 0`, so no case split at `u = 0`.
* `bendRot u` = the reflection in `(e₁ + 2u)^⊥` after the reflection in `e₁^⊥` (`hypRefl`), a `LinearIsometryEquiv` for
  every `u` (no hypothesis); since the angle between `e₁` and `e₁ + 2u` is `θ/2`, it is the rotation by `θ` in the
  `(e₁, v)` plane, with the orientation **`e₁ ↦ cos θ e₁ + sin θ v`** (`bendRot_e₁`, `bendRot_unit`, `bendRot_of_orth`):
  this is G's `O_θ` with the orientation that G leaves unspecified (flaw F9.4 of `blueprint/G2.md`: the other orientation
  fails `ϕ_u(e₁/2) = (1/2, u)`). Closed forms: `bendRot_apply`, `bendRot_symm_apply`.
* `bendPhi u = O_θ ∘ S_{a_θ}`, `bendPsi u = S_{−a_θ} ∘ O_θ⁻¹` (`Mob.bendS`); inverse to each other off the poles
  (`bendPsi_bendPhi`, `bendPhi_bendPsi`); `bendPhi 0 = bendPsi 0 = id`.
* G's displayed identities (p. 27): `bendPhi_zero`, `bendPhi_e₁` (both maps fix `0` and `e₁`),
  `bendPhi_midpoint` (`ϕ_u(e₁/2) = e₁/2 + u`, i.e. `(1/2, u)`), and the plane identity `inner_bendPhi_e₁`
  (`(ϕ_u x)₁ − 1/2 = (s − 1/2)/(1 + 2a_θ·x + |a_θ|²|x|²)`, so `ϕ_u` preserves `H = {s = 1/2}` and its sides).
* The conformal factors: `σ_ϕ = bendScale u = 1/bendDen a_θ` and `σ_ψ = bendPsiScale u`, with G's formula (p. 28)
  `σ_{ψ_u}(s, y)⁻¹ = 1 + (8u·y + 16|u|²(s² − s + |y|²))/(1 + 4|u|²)` (`bendPsiScale_inv_eq`, `y` = transverse part;
  coordinate-free form `bendDen_neg_bendA_symm`), and `σ_ψ(ϕ x) = 1/σ_ϕ(x)` (`bendDen_neg_bendPhi`).
* The Möbius class: `isMobNbhd_bendPhi`, `isMobNbhd_bendPsi` (from `Mob.isMobNbhd_bend`, `Conformal/Defs.lean`) on any
  bounded open `V` whose closure avoids the pole.

Dimension: only `0 < d` (so `‖e₁‖ = 1`) and `⟪u, e₁⟫ = 0` are used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim.Mob (bendS bendDen)

variable {d : ℕ}

/-! ## 1. Definitions -/

/-- the reflection in the hyperplane `w^⊥`: `x ↦ x − (2⟪w, x⟫/‖w‖²) w` (`hypRefl_apply`) -/
def hypRefl (w : Rd d) : Rd d ≃ₗᵢ[ℝ] Rd d := (ℝ ∙ w)ᗮ.reflection

/-- `κ_u = 1/(1 + 4|u|²)`; with `θ = 2 arctan(2|u|)`, `κ_u = cos²(θ/2)`, `cos θ = (1 − 4|u|²)κ_u`, `sin θ = 4|u|κ_u` -/
def bendKappa (u : Rd d) : ℝ := (1 + 4 * ‖u‖ ^ 2)⁻¹

/-- G's `a_θ = (cos θ − 1)e₁ − sin θ v`, written algebraically: `a = −4κ_u (2|u|² e₁ + u)` (`bendA_eq_trig`) -/
def bendA (u : Rd d) : Rd d := (-4 * bendKappa u) • ((2 * ‖u‖ ^ 2) • e₁ d + u)

/-- G's rotation `O_θ`: reflection in `e₁^⊥`, then in `(e₁ + 2u)^⊥`; the rotation by `θ` in the `(e₁, v)` plane with
`e₁ ↦ cos θ e₁ + sin θ v` (`bendRot_e₁`, `bendRot_unit`, `bendRot_of_orth`) -/
def bendRot (u : Rd d) : Rd d ≃ₗᵢ[ℝ] Rd d := (hypRefl (e₁ d)).trans (hypRefl (e₁ d + (2 : ℝ) • u))

/-- **G's bend** `ϕ_u = O_θ ∘ S_{a_θ}` (G p. 27) -/
def bendPhi (u x : Rd d) : Rd d := bendRot u (bendS (bendA u) x)

/-- **its inverse** `ψ_u = S_{−a_θ} ∘ O_θ⁻¹` (`bendPsi_bendPhi`, `bendPhi_bendPsi`) -/
def bendPsi (u x : Rd d) : Rd d := bendS (-bendA u) ((bendRot u).symm x)

/-- the conformal length scale `σ_{ϕ_u}` of `ϕ_u` -/
def bendScale (u x : Rd d) : ℝ := (bendDen (bendA u) x)⁻¹

/-- the conformal length scale `σ_{ψ_u}` of `ψ_u` (G p. 28) -/
def bendPsiScale (u x : Rd d) : ℝ := (bendDen (-bendA u) ((bendRot u).symm x))⁻¹

/-- the regular set of `ϕ_u` (complement of its pole, where `σ_ϕ > 0`) -/
def bendReg (u : Rd d) : Set (Rd d) := {x | 0 < bendDen (bendA u) x}

/-- the regular set of `ψ_u` -/
def bendPsiReg (u : Rd d) : Set (Rd d) := {x | 0 < bendDen (-bendA u) ((bendRot u).symm x)}

/-- the bend angle `θ = 2 arctan(2|u|)` of G p. 27 -/
def bendAngle (u : Rd d) : ℝ := 2 * Real.arctan (2 * ‖u‖)

/-! ## 2. Closed forms -/

theorem hypRefl_apply (w x : Rd d) : hypRefl w x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
  rw [hypRefl, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id, neg_sub]
  module

theorem one_add_four_pos (u : Rd d) : 0 < 1 + 4 * ‖u‖ ^ 2 := by positivity

theorem bendKappa_pos (u : Rd d) : 0 < bendKappa u := inv_pos.2 (one_add_four_pos u)

theorem bendKappa_le_one (u : Rd d) : bendKappa u ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖u‖])

theorem norm_e₁_add_sq (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) :
    ‖e₁ d + (2 : ℝ) • u‖ ^ 2 = 1 + 4 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, hu, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd]
  norm_num; ring

/-- `O_θ x = x + κ_u (−(8|u|²s + 4⟪x,u⟫) e₁ + (4s − 8⟪x,u⟫) u)`, `s = ⟪x, e₁⟫` -/
theorem bendRot_apply (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    bendRot u x = x + bendKappa u • ((-(8 * ‖u‖ ^ 2 * ⟪x, e₁ d⟫ + 4 * ⟪x, u⟫)) • e₁ d +
      (4 * ⟪x, e₁ d⟫ - 8 * ⟪x, u⟫) • u) := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [bendRot, LinearIsometryEquiv.trans_apply, hypRefl_apply, hypRefl_apply, norm_e₁_add_sq hd hu, he]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hu,
    RCLike.conj_to_real, real_inner_comm x (e₁ d), real_inner_comm x u]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

/-- `O_θ⁻¹ x = x + κ_u ((4⟪x,u⟫ − 8|u|²s) e₁ − (4s + 8⟪x,u⟫) u)` (the rotation by `−θ`) -/
theorem bendRot_symm_apply (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    (bendRot u).symm x = x + bendKappa u • ((4 * ⟪x, u⟫ - 8 * ‖u‖ ^ 2 * ⟪x, e₁ d⟫) • e₁ d -
      (4 * ⟪x, e₁ d⟫ + 8 * ⟪x, u⟫) • u) := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪e₁ d, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  change hypRefl (e₁ d) (hypRefl (e₁ d + (2 : ℝ) • u) x) = _
  rw [hypRefl_apply, hypRefl_apply, norm_e₁_add_sq hd hu, he]
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, hee, hue,
    RCLike.conj_to_real, real_inner_comm x (e₁ d), real_inner_comm x u]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

theorem inner_bendA (u x : Rd d) :
    ⟪bendA u, x⟫ = -4 * bendKappa u * (2 * ‖u‖ ^ 2 * ⟪x, e₁ d⟫ + ⟪x, u⟫) := by
  simp only [bendA, inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_comm x (e₁ d),
    real_inner_comm x u]

/-- `|a_θ|² = 16 κ_u |u|²` (`= 2 − 2 cos θ`) -/
theorem norm_bendA_sq (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) :
    ‖bendA u‖ ^ 2 = 16 * bendKappa u * ‖u‖ ^ 2 := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  rw [← real_inner_self_eq_norm_sq, inner_bendA]
  simp only [bendA, inner_smul_left, inner_add_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, hu, real_inner_comm u (e₁ d)]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  field_simp; ring

theorem norm_bendA_le (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) : ‖bendA u‖ ≤ 4 * ‖u‖ := by
  have h := norm_bendA_sq hd hu
  have hk := bendKappa_le_one u
  have hk0 := (bendKappa_pos u).le
  have h1 : ‖bendA u‖ ^ 2 ≤ (4 * ‖u‖) ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖u‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- the denominator of `ϕ_u`: `1 + 2a_θ·x + |a_θ|²|x|² = 1 + κ_u (16|u|²(|x|² − s) − 8⟪x,u⟫)` -/
theorem bendDen_bendA (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    bendDen (bendA u) x = 1 + bendKappa u * (16 * ‖u‖ ^ 2 * (‖x‖ ^ 2 - ⟪x, e₁ d⟫) - 8 * ⟪x, u⟫) := by
  rw [bendDen, inner_bendA, norm_bendA_sq hd hu]; ring

/-- the denominator of `ψ_u` at `x`, i.e. `σ_{ψ_u}(x)⁻¹ = 1 + κ_u (8⟪x,u⟫ + 16|u|²(|x|² − s))` (G p. 28) -/
theorem bendDen_neg_bendA_symm (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    bendDen (-bendA u) ((bendRot u).symm x) =
      1 + bendKappa u * (8 * ⟪x, u⟫ + 16 * ‖u‖ ^ 2 * (‖x‖ ^ 2 - ⟪x, e₁ d⟫)) := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪e₁ d, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [bendDen, norm_neg, norm_bendA_sq hd hu, LinearIsometryEquiv.norm_map, inner_neg_left,
    inner_bendA, bendRot_symm_apply hd hu]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee, hu,
    real_inner_self_eq_norm_sq, hue]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  field_simp; ring

/-- **G's σ formula** (p. 28), in the coordinates `x = (s, y)`, `s = horiz x`, `y = transv x`:
`σ_{ψ_u}(s, y)⁻¹ = 1 + (8u·y + 16|u|²(s² − s + |y|²))/(1 + 4|u|²)`. -/
theorem bendPsiScale_inv_eq (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    (bendPsiScale u x)⁻¹ = 1 + (8 * ⟪u, HigherDimLFPP.Lower.transv x⟫ + 16 * ‖u‖ ^ 2 *
      (HigherDimLFPP.Lower.horiz x ^ 2 - HigherDimLFPP.Lower.horiz x +
        ‖HigherDimLFPP.Lower.transv x‖ ^ 2)) / (1 + 4 * ‖u‖ ^ 2) := by
  rw [bendPsiScale, inv_inv, bendDen_neg_bendA_symm hd hu,
    HigherDimLFPP.Lower.norm_sq_eq_horiz_sq_add hd x]
  have hx : ⟪x, u⟫ = ⟪u, HigherDimLFPP.Lower.transv x⟫ := by
    rw [HigherDimLFPP.Lower.transv, inner_sub_right, inner_smul_right, hu, mul_zero, sub_zero,
      real_inner_comm]
  rw [hx, HigherDimLFPP.Lower.horiz, real_inner_comm (e₁ d) x, bendKappa]
  ring

theorem inner_bendRot_e₁ (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (y : Rd d) :
    ⟪bendRot u y, e₁ d⟫ = (1 - 8 * ‖u‖ ^ 2 * bendKappa u) * ⟪y, e₁ d⟫ - 4 * bendKappa u * ⟪y, u⟫ := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [bendRot_apply hd hu]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, hu]
  ring

theorem inner_bendS_e₁ (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    ⟪bendS (bendA u) x, e₁ d⟫ =
      (bendDen (bendA u) x)⁻¹ * (⟪x, e₁ d⟫ - 8 * bendKappa u * ‖u‖ ^ 2 * ‖x‖ ^ 2) := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪e₁ d, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [bendS, inner_smul_left, inner_add_left, inner_smul_left, inner_bendA, hee, hue]
  simp only [RCLike.conj_to_real]; ring

theorem inner_bendS_u {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    ⟪bendS (bendA u) x, u⟫ =
      (bendDen (bendA u) x)⁻¹ * (⟪x, u⟫ - 4 * bendKappa u * ‖u‖ ^ 2 * ‖x‖ ^ 2) := by
  rw [bendS, inner_smul_left, inner_add_left, inner_smul_left, inner_bendA, hu,
    real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]; ring

/-! ## 3. G's identities of Step 1 (p. 27) -/

/-- **The plane-`H` identity** (G p. 27): `(ϕ_u x)₁ − 1/2 = (s − 1/2)/(1 + 2a_θ·x + |a_θ|²|x|²)`. Hence `ϕ_u`
preserves `H = {s = 1/2}` and the two sides of `H` on its regular set. -/
theorem inner_bendPhi_e₁ (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) {x : Rd d}
    (hx : bendDen (bendA u) x ≠ 0) :
    ⟪bendPhi u x, e₁ d⟫ - 1 / 2 = (⟪x, e₁ d⟫ - 1 / 2) / bendDen (bendA u) x := by
  rw [bendPhi, inner_bendRot_e₁ hd hu, inner_bendS_e₁ hd hu, inner_bendS_u hu]
  have hD := bendDen_bendA hd hu x
  set D := bendDen (bendA u) x
  have h4 := (one_add_four_pos u).ne'
  rw [eq_div_iff hx]
  field_simp
  rw [hD]
  unfold bendKappa
  field_simp
  ring

/-- `ϕ_u` fixes `0` -/
theorem bendPhi_zero (u : Rd d) : bendPhi u 0 = 0 := by
  simp [bendPhi, bendS]

theorem bendDen_bendA_e₁ (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) :
    bendDen (bendA u) (e₁ d) = 1 := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [bendDen_bendA hd hu, he, hee, real_inner_comm, hu]; ring

/-- `ϕ_u` fixes `e₁` -/
theorem bendPhi_e₁ (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) : bendPhi u (e₁ d) = e₁ d := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪e₁ d, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [bendPhi, bendRot_apply hd hu, inner_bendS_e₁ hd hu, inner_bendS_u hu, bendS, bendDen_bendA_e₁ hd hu,
    he, hue]
  simp only [bendA, hee]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

theorem bendDen_bendA_half (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) :
    bendDen (bendA u) ((1 / 2 : ℝ) • e₁ d) = bendKappa u := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [bendDen_bendA hd hu, norm_smul, he, inner_smul_left, inner_smul_left, hee, real_inner_comm, hu]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  simp only [RCLike.conj_to_real, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  field_simp; ring

/-- **The midpoint identity** (G p. 27): `ϕ_u(e₁/2) = (1/2, u) = e₁/2 + u`. -/
theorem bendPhi_midpoint (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) :
    bendPhi u ((1 / 2 : ℝ) • e₁ d) = (1 / 2 : ℝ) • e₁ d + u := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪e₁ d, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [bendPhi, bendRot_apply hd hu, inner_bendS_e₁ hd hu, inner_bendS_u hu, bendS, bendDen_bendA_half hd hu]
  simp only [bendA, norm_smul, he, inner_smul_left, hee, hue, RCLike.conj_to_real, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

/-! ## 4. Inverses, the trivial bend, the conformal factors -/

theorem bendPsi_bendPhi (u : Rd d) {x : Rd d} (hx : bendDen (bendA u) x ≠ 0) :
    bendPsi u (bendPhi u x) = x := by
  rw [bendPsi, bendPhi, LinearIsometryEquiv.symm_apply_apply, Mob.bendS_neg_bendS _ _ hx]

theorem bendPhi_bendPsi (u : Rd d) {x : Rd d} (hx : bendDen (-bendA u) ((bendRot u).symm x) ≠ 0) :
    bendPhi u (bendPsi u x) = x := by
  have h := Mob.bendS_neg_bendS (-bendA u) _ hx
  rw [neg_neg] at h
  rw [bendPsi, bendPhi, h, LinearIsometryEquiv.apply_symm_apply]

/-- `σ_ψ(ϕ x) = 1/σ_ϕ(x)`: the denominator of `ψ_u` at `ϕ_u x` is the inverse of that of `ϕ_u` at `x` -/
theorem bendDen_neg_bendPhi (u : Rd d) {x : Rd d} (hx : bendDen (bendA u) x ≠ 0) :
    bendDen (-bendA u) ((bendRot u).symm (bendPhi u x)) = (bendDen (bendA u) x)⁻¹ := by
  rw [bendPhi, LinearIsometryEquiv.symm_apply_apply, Mob.bendDen_neg_bendS _ _ hx]

/-- `σ_ϕ(ψ x) = 1/σ_ψ(x)` -/
theorem bendDen_bendPsi (u : Rd d) {x : Rd d} (hx : bendDen (-bendA u) ((bendRot u).symm x) ≠ 0) :
    bendDen (bendA u) (bendPsi u x) = (bendDen (-bendA u) ((bendRot u).symm x))⁻¹ := by
  have h := Mob.bendDen_neg_bendS (-bendA u) _ hx
  rw [neg_neg] at h
  rw [bendPsi, h]

theorem bendA_zero : bendA (0 : Rd d) = 0 := by simp [bendA]

/-- `ϕ_0 = id` (G: "For u = 0 use the identity") -/
theorem bendPhi_zero_left (x : Rd d) : bendPhi 0 x = x := by
  simp [bendPhi, bendS, bendDen, bendA_zero, bendRot, hypRefl]

/-- `ψ_0 = id` -/
theorem bendPsi_zero_left (x : Rd d) : bendPsi 0 x = x := by
  have h : (bendRot (0 : Rd d)).symm x = x := by
    change hypRefl (e₁ d) (hypRefl (e₁ d + (2 : ℝ) • (0 : Rd d)) x) = x
    simp [hypRefl]
  simp [bendPsi, bendS, bendDen, bendA_zero, h]

/-! ## 5. The trigonometric form (G p. 27, flaw F9.4) -/

theorem cos_bendAngle (u : Rd d) : Real.cos (bendAngle u) = (1 - 4 * ‖u‖ ^ 2) * bendKappa u := by
  have h1 : (0 : ℝ) ≤ 1 + (2 * ‖u‖) ^ 2 := by positivity
  have h2 := Real.sq_sqrt h1
  have h3 : √(1 + (2 * ‖u‖) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [bendAngle, Real.cos_two_mul, Real.cos_arctan, div_pow, h2]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  field_simp; ring

theorem sin_bendAngle (u : Rd d) : Real.sin (bendAngle u) = 4 * ‖u‖ * bendKappa u := by
  have h1 : (0 : ℝ) ≤ 1 + (2 * ‖u‖) ^ 2 := by positivity
  have h2 := Real.mul_self_sqrt h1
  rw [bendAngle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have e : 2 * (2 * ‖u‖ / √(1 + (2 * ‖u‖) ^ 2)) * (1 / √(1 + (2 * ‖u‖) ^ 2)) =
      2 * (2 * ‖u‖) / (√(1 + (2 * ‖u‖) ^ 2) * √(1 + (2 * ‖u‖) ^ 2)) := by ring
  rw [e, h2]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  field_simp; ring

/-- `bendA u` is G's `a_θ = (cos θ − 1)e₁ − sin θ v`, `θ = 2 arctan(2|u|)`, `v = u/|u|` (G p. 27) -/
theorem bendA_eq_trig {u : Rd d} (hu0 : u ≠ 0) :
    bendA u = (Real.cos (bendAngle u) - 1) • e₁ d - Real.sin (bendAngle u) • (‖u‖⁻¹ • u) := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  rw [cos_bendAngle, sin_bendAngle, bendA]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

/-- the orientation of `O_θ` (flaw F9.4): `e₁ ↦ cos θ e₁ + sin θ v` -/
theorem bendRot_e₁ (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu0 : u ≠ 0) :
    bendRot u (e₁ d) = Real.cos (bendAngle u) • e₁ d + Real.sin (bendAngle u) • (‖u‖⁻¹ • u) := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have hee : ⟪e₁ d, e₁ d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hue : ⟪e₁ d, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  rw [bendRot_apply hd hu, cos_bendAngle, sin_bendAngle, hee, hue]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

/-- `O_θ v = −sin θ e₁ + cos θ v` -/
theorem bendRot_unit (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu0 : u ≠ 0) :
    bendRot u (‖u‖⁻¹ • u) =
      -Real.sin (bendAngle u) • e₁ d + Real.cos (bendAngle u) • (‖u‖⁻¹ • u) := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  rw [bendRot_apply hd hu, cos_bendAngle, sin_bendAngle]
  simp only [inner_smul_left, hu, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  unfold bendKappa
  have h4 := (one_add_four_pos u).ne'
  match_scalars <;> field_simp <;> ring

/-- `O_θ` fixes the orthogonal complement of the `(e₁, v)` plane -/
theorem bendRot_of_orth (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) {x : Rd d} (hxe : ⟪x, e₁ d⟫ = 0)
    (hxu : ⟪x, u⟫ = 0) : bendRot u x = x := by
  rw [bendRot_apply hd hu, hxe, hxu]; simp

/-! ## 6. The Möbius class (`Conformal/Defs.lean`) -/

/-- `ϕ_u` is in the Möbius class `IsMobNbhd` with scale `σ_ϕ` on its regular set, for every bounded open `V` whose
closure avoids the pole (from `Mob.isMobNbhd_bend` with `O₁ = id`, `O₂ = O_θ`, `a = a_θ`) -/
theorem isMobNbhd_bendPhi (u : Rd d) {V : Set (Rd d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVW : closure V ⊆ bendReg u) : Mob.IsMobNbhd (bendPhi u) (bendScale u) (bendReg u) V :=
  Mob.isMobNbhd_bend (bendA u) (LinearIsometryEquiv.refl ℝ (Rd d)) (bendRot u) hV hVb hVW

/-- `ψ_u` is in the Möbius class (`O₁ = O_θ⁻¹`, `O₂ = id`, `a = −a_θ`) -/
theorem isMobNbhd_bendPsi (u : Rd d) {V : Set (Rd d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVW : closure V ⊆ bendPsiReg u) : Mob.IsMobNbhd (bendPsi u) (bendPsiScale u) (bendPsiReg u) V :=
  Mob.isMobNbhd_bend (-bendA u) (bendRot u).symm (LinearIsometryEquiv.refl ℝ (Rd d)) hV hVb hVW

end SmallParameterAllDim.G
