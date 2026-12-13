import SmallParameterAllDim.G.Lower.Bend
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Segment

/-!
# The bent tubes of G §9 and the inclusions (9.3) (packet G2-P9b of `planning/PLAN-G.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §9, proof of Proposition 9.1, Step 1 (p. 27):
`T_r = {x : dist(x, [0, e₁]) ≤ r}`, `U_R = {−1/4 < s < 5/4, |y| < K_d R}`, `H = {s = 1/2}`, and (9.3): there are fixed
`K_d, R_d > 0` such that for `0 < R ≤ R_d`, `|u| ≤ R`, `0 < r ≤ R/100`,
`ϕ_u(T_r) ⊂ U_R` and `ϕ_u(T_r) ∩ H ⊂ B_H((1/2, u), 2r)`.

Here (coordinates `s = horiz x = ⟪e₁, x⟫`, `y = transv x = x − s e₁`, from `HigherDimLFPP.Lower.Frames`):
* `tubeRd d r`, `slabU d K R`, `midH d` — `T_r`, `U_R`, `H`.
* `bend_tube_subset` — **(9.3)** with `K_d = 200`, `R_d = 1/1000` (independent of `d`), for every `r ≤ R`
  (G's `r ≤ R/100` is not needed).
* G's justification ("the maps and their inverses are uniformly close to the identity on the relevant fixed ball, and
  their Lipschitz constants on these tubes are at most two"), made quantitative: `norm_bendPhi_sub_le`,
  `norm_bendPsi_sub_le` (`|ϕ_u x − x|, |ψ_u x − x| ≤ 150|u|` on `B̄(0, 3)`), `norm_bendPhi_sub_mid_le`
  (`|ϕ_u x − (1/2, u)| ≤ (6/5)|x − e₁/2|` on `B̄(0, 3)`, from the Möbius distance identity `norm_bendPhi_sub_sq`), from the
  generic `sq_one_sub_le_bendDen`, `norm_bendS_sub_le`, `norm_bendRot_sub_le`.
* For the window events (G2-P9c) and the conformal input (G2-P9k/P9l): the bent domain `bendDom u K R = ψ_u(U_R)`
  (`= {x : |x| < 3, ϕ_u x ∈ U_R}`), open, bounded, with closure in the regular set of `ϕ_u` (`isMobNbhd_bendDom`: `ϕ_u`
  is in the Möbius class `Mob.IsMobNbhd` on it), `ϕ_u(V_u) = U_R` (`bendPhi_image_bendDom`), `T_r ⊂ V_u`
  (`tubeRd_subset_bendDom`), and the midline preimages `bendPsi_midline`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)
open SmallParameterAllDim.Mob (bendS bendDen)

variable {d : ℕ}

/-! ## 1. Generic estimates for `S_b` and `O_θ` -/

/-- `1 + 2⟪b, y⟫ + |b|²|y|² ≥ (1 − |b||y|)²` -/
theorem sq_one_sub_le_bendDen (b y : Rd d) : (1 - ‖b‖ * ‖y‖) ^ 2 ≤ bendDen b y := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm b y)
  rw [bendDen]; nlinarith

theorem bendS_sub_self (b y : Rd d) (h : bendDen b y ≠ 0) :
    bendS b y - y = (bendDen b y)⁻¹ • (‖y‖ ^ 2 • b - (2 * ⟪b, y⟫ + ‖b‖ ^ 2 * ‖y‖ ^ 2) • y) := by
  have h' : 1 + 2 * ⟪b, y⟫ + ‖b‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 := h
  simp only [bendS, bendDen]
  match_scalars
  · field_simp; ring
  · field_simp

/-- `|S_b y − y| ≤ (16/5)|b||y|²` when `|b||y| ≤ 1/50` -/
theorem norm_bendS_sub_le (b y : Rd d) (h : ‖b‖ * ‖y‖ ≤ 1 / 50) :
    ‖bendS b y - y‖ ≤ 16 / 5 * ‖b‖ * ‖y‖ ^ 2 := by
  have hb := norm_nonneg b
  have hy := norm_nonneg y
  have ht : 0 ≤ ‖b‖ * ‖y‖ := mul_nonneg hb hy
  have hD := sq_one_sub_le_bendDen b y
  have hD1 : (49 / 50 : ℝ) ^ 2 ≤ bendDen b y := le_trans (by nlinarith) hD
  have hD0 : 0 < bendDen b y := lt_of_lt_of_le (by norm_num) hD1
  rw [bendS_sub_self b y hD0.ne', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD0]
  have hi := abs_real_inner_le_norm b y
  have hw : ‖‖y‖ ^ 2 • b - (2 * ⟪b, y⟫ + ‖b‖ ^ 2 * ‖y‖ ^ 2) • y‖ ≤
      ‖b‖ * ‖y‖ ^ 2 * (3 + ‖b‖ * ‖y‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : |2 * ⟪b, y⟫ + ‖b‖ ^ 2 * ‖y‖ ^ 2| ≤ 2 * (‖b‖ * ‖y‖) + ‖b‖ ^ 2 * ‖y‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖b‖ ^ 2 * ‖y‖ ^ 2)]
      norm_num; linarith
    nlinarith [mul_le_mul_of_nonneg_right this hy]
  rw [inv_mul_le_iff₀ hD0]
  refine hw.trans ?_
  have : 0 ≤ ‖b‖ * ‖y‖ ^ 2 := by positivity
  nlinarith

/-- `|O_θ x − x| ≤ (8|u| + 16|u|²)|x|` -/
theorem norm_bendRot_sub_le (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    ‖bendRot u x - x‖ ≤ (8 * ‖u‖ + 16 * ‖u‖ ^ 2) * ‖x‖ := by
  have he : ‖e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
  have h1 : |⟪x, e₁ d⟫| ≤ ‖x‖ := by simpa [he] using abs_real_inner_le_norm x (e₁ d)
  have h2 : |⟪x, u⟫| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
  have hk := bendKappa_le_one u
  have hk0 := (bendKappa_pos u).le
  rw [bendRot_apply hd hu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
  have hn := norm_nonneg u
  have hx := norm_nonneg x
  have hv : ‖(-(8 * ‖u‖ ^ 2 * ⟪x, e₁ d⟫ + 4 * ⟪x, u⟫)) • e₁ d + (4 * ⟪x, e₁ d⟫ - 8 * ⟪x, u⟫) • u‖ ≤
      (8 * ‖u‖ + 16 * ‖u‖ ^ 2) * ‖x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    have a1 : |-(8 * ‖u‖ ^ 2 * ⟪x, e₁ d⟫ + 4 * ⟪x, u⟫)| ≤ 8 * ‖u‖ ^ 2 * ‖x‖ + 4 * (‖x‖ * ‖u‖) := by
      rw [abs_neg]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖u‖ ^ 2)]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ ‖u‖ ^ 2)]
    have a2 : |4 * ⟪x, e₁ d⟫ - 8 * ⟪x, u⟫| ≤ 4 * ‖x‖ + 8 * (‖x‖ * ‖u‖) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]; norm_num
      linarith
    nlinarith [mul_le_mul_of_nonneg_right a2 hn]
  calc bendKappa u * _ ≤ 1 * ((8 * ‖u‖ + 16 * ‖u‖ ^ 2) * ‖x‖) :=
        mul_le_mul hk hv (norm_nonneg _) zero_le_one
    _ = _ := one_mul _


/-! ## 2. The bends on `B̄(0, 3)`, `|u| ≤ 1/1000` -/

theorem norm_bendRot_symm_sub_le (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (x : Rd d) :
    ‖(bendRot u).symm x - x‖ ≤ (8 * ‖u‖ + 16 * ‖u‖ ^ 2) * ‖x‖ := by
  have h := norm_bendRot_sub_le hd hu ((bendRot u).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, norm_sub_rev] at h
  exact h

theorem bendDen_bendA_pos (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {x : Rd d} (hx : ‖x‖ ≤ 3) : (49 / 50 : ℝ) ^ 2 ≤ bendDen (bendA u) x := by
  have ha := norm_bendA_le hd hu
  have h0 : ‖bendA u‖ * ‖x‖ ≤ 12 / 1000 := by nlinarith [norm_nonneg x, norm_nonneg (bendA u)]
  have h1 : 0 ≤ ‖bendA u‖ * ‖x‖ := by positivity
  exact le_trans (by nlinarith) (sq_one_sub_le_bendDen _ _)

theorem bendDen_neg_bendA_pos (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {x : Rd d} (hx : ‖x‖ ≤ 3) : (49 / 50 : ℝ) ^ 2 ≤ bendDen (-bendA u) ((bendRot u).symm x) := by
  have ha := norm_bendA_le hd hu
  have h0 : ‖-bendA u‖ * ‖(bendRot u).symm x‖ ≤ 12 / 1000 := by
    rw [norm_neg, LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg x, norm_nonneg (bendA u)]
  have h1 : 0 ≤ ‖-bendA u‖ * ‖(bendRot u).symm x‖ := by positivity
  exact le_trans (by nlinarith) (sq_one_sub_le_bendDen _ _)

/-- `ϕ_u` is uniformly close to the identity on `B̄(0, 3)`: `|ϕ_u x − x| ≤ 150|u|` -/
theorem norm_bendPhi_sub_le (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {x : Rd d} (hx : ‖x‖ ≤ 3) : ‖bendPhi u x - x‖ ≤ 150 * ‖u‖ := by
  have ha := norm_bendA_le hd hu
  have hn := norm_nonneg u
  have hxn := norm_nonneg x
  have h0 : ‖bendA u‖ * ‖x‖ ≤ 1 / 50 := by nlinarith [norm_nonneg (bendA u)]
  have hS := norm_bendS_sub_le (bendA u) x h0
  set y := bendS (bendA u) x
  have hS' : ‖y - x‖ ≤ 116 * ‖u‖ := by
    refine hS.trans ?_
    have : ‖x‖ ^ 2 ≤ 9 := by nlinarith
    nlinarith [norm_nonneg (bendA u), mul_le_mul_of_nonneg_left this (norm_nonneg (bendA u))]
  have hy : ‖y‖ ≤ 3 + 116 / 1000 := by
    have := norm_le_norm_add_norm_sub' y x
    have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
      have h := norm_add_le x (y - x); rwa [add_sub_cancel] at h
    nlinarith
  have hO := norm_bendRot_sub_le hd hu y
  have hO' : ‖bendRot u y - y‖ ≤ 34 * ‖u‖ := by
    refine hO.trans ?_
    have h8 : 8 * ‖u‖ + 16 * ‖u‖ ^ 2 ≤ 81 / 10 * ‖u‖ := by nlinarith
    nlinarith [norm_nonneg y]
  have : bendPhi u x - x = (bendRot u y - y) + (y - x) := by rw [bendPhi]; abel
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)

/-- `ψ_u` is uniformly close to the identity on `B̄(0, 3)`: `|ψ_u z − z| ≤ 150|u|` -/
theorem norm_bendPsi_sub_le (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {z : Rd d} (hz : ‖z‖ ≤ 3) : ‖bendPsi u z - z‖ ≤ 150 * ‖u‖ := by
  have ha := norm_bendA_le hd hu
  have hn := norm_nonneg u
  set w := (bendRot u).symm z
  have hw : ‖w‖ = ‖z‖ := LinearIsometryEquiv.norm_map _ _
  have h0 : ‖-bendA u‖ * ‖w‖ ≤ 1 / 50 := by
    rw [norm_neg, hw]; nlinarith [norm_nonneg (bendA u), norm_nonneg z]
  have hS := norm_bendS_sub_le (-bendA u) w h0
  rw [norm_neg, hw] at hS
  have hS' : ‖bendS (-bendA u) w - w‖ ≤ 116 * ‖u‖ := by
    refine hS.trans ?_
    have : ‖z‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (bendA u), mul_le_mul_of_nonneg_left this (norm_nonneg (bendA u))]
  have hO := norm_bendRot_symm_sub_le hd hu z
  have hO' : ‖w - z‖ ≤ 34 * ‖u‖ := by
    refine hO.trans ?_
    have h8 : 8 * ‖u‖ + 16 * ‖u‖ ^ 2 ≤ 81 / 10 * ‖u‖ := by nlinarith
    nlinarith [norm_nonneg z]
  have : bendPsi u z - z = (bendS (-bendA u) w - w) + (w - z) := by rw [bendPsi]; abel
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)

/-- the Möbius distance identity for `ϕ_u` -/
theorem norm_bendPhi_sub_sq (u : Rd d) {x y : Rd d} (hx : bendDen (bendA u) x ≠ 0)
    (hy : bendDen (bendA u) y ≠ 0) :
    ‖bendPhi u x - bendPhi u y‖ ^ 2 = (bendDen (bendA u) x)⁻¹ * (bendDen (bendA u) y)⁻¹ * ‖x - y‖ ^ 2 := by
  rw [bendPhi, bendPhi, ← map_sub, LinearIsometryEquiv.norm_map, Mob.bendS_dist_sq _ hx hy]

/-- **Lipschitz bound at the midpoint**: `|ϕ_u x − (e₁/2 + u)| ≤ (6/5)|x − e₁/2|` on `B̄(0, 3)` -/
theorem norm_bendPhi_sub_mid_le (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {x : Rd d} (hx : ‖x‖ ≤ 3) :
    ‖bendPhi u x - ((1 / 2 : ℝ) • e₁ d + u)‖ ≤ 6 / 5 * ‖x - (1 / 2 : ℝ) • e₁ d‖ := by
  have hD := bendDen_bendA_pos hd hu hu1 hx
  have hD0 : 0 < bendDen (bendA u) x := lt_of_lt_of_le (by norm_num) hD
  have hm := bendDen_bendA_half hd hu
  have hk := bendKappa_pos u
  rw [← bendPhi_midpoint hd hu]
  have hsq := norm_bendPhi_sub_sq u hD0.ne' (y := (1 / 2 : ℝ) • e₁ d) (by rw [hm]; exact hk.ne')
  rw [hm] at hsq
  have hk' : (bendKappa u)⁻¹ ≤ 1 + 4 / 1000 ^ 2 := by
    rw [bendKappa, inv_inv]; nlinarith [norm_nonneg u]
  have hfac : (bendDen (bendA u) x)⁻¹ * (bendKappa u)⁻¹ ≤ (6 / 5) ^ 2 := by
    have h1 : (bendDen (bendA u) x)⁻¹ ≤ ((49 / 50 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) hD
    have h2 : 0 ≤ (bendKappa u)⁻¹ := (inv_pos.2 hk).le
    calc (bendDen (bendA u) x)⁻¹ * (bendKappa u)⁻¹ ≤ ((49 / 50 : ℝ) ^ 2)⁻¹ * (1 + 4 / 1000 ^ 2) :=
          mul_le_mul h1 hk' h2 (by norm_num)
      _ ≤ (6 / 5) ^ 2 := by norm_num
  have h2 : ‖bendPhi u x - bendPhi u ((1 / 2 : ℝ) • e₁ d)‖ ^ 2 ≤ (6 / 5 * ‖x - (1 / 2 : ℝ) • e₁ d‖) ^ 2 := by
    rw [hsq, mul_pow]
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2


/-! ## 3. Tubes, the slab `U_R`, the plane `H` -/

/-- G's tube `T_r = {x : dist(x, [0, e₁]) ≤ r}` (p. 27) -/
def tubeRd (d : ℕ) (r : ℝ) : Set (Rd d) := {x | Metric.infDist x (segment ℝ (0 : Rd d) (e₁ d)) ≤ r}

/-- G's domain `U_R = {−1/4 < s < 5/4, |y| < K R}` (p. 27) -/
def slabU (d : ℕ) (K R : ℝ) : Set (Rd d) := {x | -1 / 4 < horiz x ∧ horiz x < 5 / 4 ∧ ‖transv x‖ < K * R}

/-- G's plane `H = {s = 1/2}` -/
def midH (d : ℕ) : Set (Rd d) := {x | horiz x = 1 / 2}

theorem horiz_eq_inner (x : Rd d) : horiz x = ⟪x, e₁ d⟫ := real_inner_comm x (e₁ d)

theorem segment_e₁_eq (d : ℕ) : segment ℝ (0 : Rd d) (e₁ d) = (fun t : ℝ => t • e₁ d) '' Icc 0 1 := by
  rw [segment_eq_image']; simp

theorem isCompact_segment_e₁ (d : ℕ) : IsCompact (segment ℝ (0 : Rd d) (e₁ d)) := by
  rw [segment_e₁_eq]; exact isCompact_Icc.image (by fun_prop)

theorem exists_near_of_mem_tubeRd {r : ℝ} {x : Rd d} (hx : x ∈ tubeRd d r) :
    ∃ t ∈ Icc (0 : ℝ) 1, ‖x - t • e₁ d‖ ≤ r := by
  obtain ⟨y, hy, hxy⟩ := (isCompact_segment_e₁ d).exists_infDist_eq_dist
    ⟨0, left_mem_segment ℝ _ _⟩ x
  rw [segment_e₁_eq] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, ht, by rw [← dist_eq_norm, ← hxy]; exact hx⟩

theorem norm_transv_le_infDist (hd : 0 < d) (x : Rd d) :
    ‖transv x‖ ≤ Metric.infDist x (segment ℝ (0 : Rd d) (e₁ d)) := by
  refine (Metric.le_infDist ⟨0, left_mem_segment ℝ _ _⟩).2 fun y hy => ?_
  rw [segment_e₁_eq] at hy
  obtain ⟨t, -, rfl⟩ := hy
  have h := HigherDimLFPP.Lower.norm_transv_le hd (x - t • e₁ d)
  rwa [HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul_e₁ hd, sub_zero,
    ← dist_eq_norm] at h

theorem norm_le_of_mem_tubeRd (hd : 0 < d) {r : ℝ} {x : Rd d} (hx : x ∈ tubeRd d r) : ‖x‖ ≤ 1 + r := by
  obtain ⟨t, ht, h⟩ := exists_near_of_mem_tubeRd hx
  have : ‖t • e₁ d‖ ≤ 1 := by
    rw [norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_one]; exact ht.2
  have h2 := norm_add_le (x - t • e₁ d) (t • e₁ d)
  rw [sub_add_cancel] at h2
  linarith

theorem horiz_mem_of_mem_tubeRd (hd : 0 < d) {r : ℝ} {x : Rd d} (hx : x ∈ tubeRd d r) :
    -r ≤ horiz x ∧ horiz x ≤ 1 + r := by
  obtain ⟨t, ht, h⟩ := exists_near_of_mem_tubeRd hx
  have h1 := HigherDimLFPP.Lower.abs_horiz_le (x - t • e₁ d) hd
  rw [HigherDimLFPP.Lower.horiz_sub, HigherDimLFPP.Lower.horiz_smul_e₁ hd] at h1
  have := abs_le.1 (h1.trans h)
  constructor <;> linarith [ht.1, ht.2]

theorem norm_transv_le_of_mem_tubeRd (hd : 0 < d) {r : ℝ} {x : Rd d} (hx : x ∈ tubeRd d r) :
    ‖transv x‖ ≤ r :=
  (norm_transv_le_infDist hd x).trans hx

/-- on `H`, `x − e₁/2` is the transverse part of `x` -/
theorem sub_half_eq_transv {x : Rd d} (hx : x ∈ midH d) : x - (1 / 2 : ℝ) • e₁ d = transv x := by
  rw [HigherDimLFPP.Lower.transv, show horiz x = 1 / 2 from hx]

theorem norm_le_of_mem_slabU (hd : 0 < d) {K R : ℝ} {x : Rd d} (hx : x ∈ slabU d K R) :
    ‖x‖ < 5 / 4 + K * R := by
  have h := norm_add_le (horiz x • e₁ d) (transv x)
  rw [HigherDimLFPP.Lower.horiz_add_transv, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd, mul_one,
    Real.norm_eq_abs] at h
  have : |horiz x| < 5 / 4 := abs_lt.2 ⟨by linarith [hx.1], hx.2.1⟩
  linarith [hx.2.2]

theorem abs_horiz_sub_le (hd : 0 < d) (x y : Rd d) : |horiz y - horiz x| ≤ ‖y - x‖ := by
  rw [← HigherDimLFPP.Lower.horiz_sub]; exact HigherDimLFPP.Lower.abs_horiz_le _ hd

theorem norm_transv_le_add (hd : 0 < d) (x y : Rd d) : ‖transv y‖ ≤ ‖transv x‖ + ‖y - x‖ := by
  have h := norm_add_le (transv x) (transv (y - x))
  rw [← HigherDimLFPP.Lower.transv_add, add_sub_cancel] at h
  exact h.trans (by linarith [HigherDimLFPP.Lower.norm_transv_le hd (y - x)])

theorem isOpen_slabU (d : ℕ) (K R : ℝ) : IsOpen (slabU d K R) := by
  have hh : Continuous (horiz (d := d)) := continuous_const.inner continuous_id
  have ht : Continuous (transv (d := d)) := continuous_id.sub (hh.smul continuous_const)
  exact (isOpen_lt continuous_const hh).inter ((isOpen_lt hh continuous_const).inter
    (isOpen_lt ht.norm continuous_const))

/-- **(9.3)** (G p. 27): for `0 < R ≤ 1/1000`, `|u| ≤ R` and `r ≤ R`, with `K_d = 200`:
`ϕ_u(T_r) ⊂ U_R` and `ϕ_u(T_r) ∩ H ⊂ B_H((1/2, u), 2r)`. (G assumes `r ≤ R/100`; `r ≤ R` suffices.) -/
theorem bend_tube_subset (hd : 0 < d) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000) {u : Rd d}
    (hu : ⟪u, e₁ d⟫ = 0) (huR : ‖u‖ ≤ R) {r : ℝ} (hrR : r ≤ R) :
    bendPhi u '' tubeRd d r ⊆ slabU d 200 R ∧
      bendPhi u '' tubeRd d r ∩ midH d ⊆ Metric.closedBall ((1 / 2 : ℝ) • e₁ d + u) (2 * r) := by
  have hu1 : ‖u‖ ≤ 1 / 1000 := huR.trans hR
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have hxn : ‖x‖ ≤ 3 := (norm_le_of_mem_tubeRd hd hx).trans (by linarith)
    have hdisp := norm_bendPhi_sub_le hd hu hu1 hxn
    have hh := horiz_mem_of_mem_tubeRd hd hx
    have hhd := abs_le.1 ((abs_horiz_sub_le hd x (bendPhi u x)).trans hdisp)
    have ht := (norm_transv_le_add hd x (bendPhi u x)).trans
      (add_le_add (norm_transv_le_of_mem_tubeRd hd hx) hdisp)
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hH⟩
    have hxn : ‖x‖ ≤ 3 := (norm_le_of_mem_tubeRd hd hx).trans (by linarith)
    have hD := bendDen_bendA_pos hd hu hu1 hxn
    have hD0 : 0 < bendDen (bendA u) x := lt_of_lt_of_le (by norm_num) hD
    have hpl := inner_bendPhi_e₁ hd hu hD0.ne'
    rw [← horiz_eq_inner, show horiz (bendPhi u x) = 1 / 2 from hH, sub_self, eq_comm,
      div_eq_zero_iff, or_iff_left hD0.ne', sub_eq_zero, ← horiz_eq_inner] at hpl
    have hxH : x ∈ midH d := hpl
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (norm_bendPhi_sub_mid_le hd hu hu1 hxn).trans ?_
    rw [sub_half_eq_transv hxH]
    have := norm_transv_le_of_mem_tubeRd hd hx
    have h0 : 0 ≤ ‖transv x‖ := norm_nonneg _
    linarith


/-! ## 4. The bent domain `V_u = ψ_u(U_R)` -/

/-- the bent domain `V_u = ψ_u(U_R)`, written `{x : |x| < 3, ϕ_u x ∈ U_R}` (`bendPhi_image_bendDom`,
`bendPsi_mem_bendDom`): the domain `V` of the conformal identity (1.3) for `ϕ_u` in G §9 -/
def bendDom (u : Rd d) (K R : ℝ) : Set (Rd d) := {x | ‖x‖ < 3 ∧ bendPhi u x ∈ slabU d K R}

theorem continuousOn_bendPhi (u : Rd d) : ContinuousOn (bendPhi u) (bendReg u) := by
  have hc : ContinuousOn (bendS (bendA u)) (bendReg u) :=
    ContinuousOn.smul (((Mob.contDiff_bendDen (bendA u)).continuous.continuousOn).inv₀
      fun x hx => ne_of_gt hx) (by fun_prop)
  exact (bendRot u).continuous.comp_continuousOn hc

theorem closedBall_subset_bendReg (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000) :
    Metric.closedBall (0 : Rd d) 3 ⊆ bendReg u := fun x hx =>
  lt_of_lt_of_le (by norm_num) (bendDen_bendA_pos hd hu hu1 (by simpa using hx))

theorem bendDom_eq (u : Rd d) (K R : ℝ) :
    bendDom u K R = Metric.ball (0 : Rd d) 3 ∩ bendPhi u ⁻¹' slabU d K R := by
  ext x; simp [bendDom]

theorem isOpen_bendDom (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000) (K R : ℝ) :
    IsOpen (bendDom u K R) := by
  rw [bendDom_eq]
  exact ((continuousOn_bendPhi u).mono (Metric.ball_subset_closedBall.trans
    (closedBall_subset_bendReg hd hu hu1))).isOpen_inter_preimage Metric.isOpen_ball (isOpen_slabU d K R)

theorem isBounded_bendDom (u : Rd d) (K R : ℝ) : Bornology.IsBounded (bendDom u K R) := by
  rw [bendDom_eq]; exact Metric.isBounded_ball.subset inter_subset_left

theorem closure_bendDom_subset (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    (K R : ℝ) : closure (bendDom u K R) ⊆ bendReg u := by
  rw [bendDom_eq]
  exact (closure_mono inter_subset_left).trans (Metric.closure_ball_subset_closedBall.trans
    (closedBall_subset_bendReg hd hu hu1))

/-- `ϕ_u` is in the Möbius class on `V_u` (input of `Mob.MobCovRd` for G §9) -/
theorem isMobNbhd_bendDom (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000) (K R : ℝ) :
    Mob.IsMobNbhd (bendPhi u) (bendScale u) (bendReg u) (bendDom u K R) :=
  isMobNbhd_bendPhi u (isOpen_bendDom hd hu hu1 K R) (isBounded_bendDom u K R)
    (closure_bendDom_subset hd hu hu1 K R)

/-- points of `U_R` are pulled back into `V_u`, and `ϕ_u ∘ ψ_u = id` on `U_R` (`K R ≤ 1/4`) -/
theorem bendPsi_mem_bendDom (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {K R : ℝ} (hKR : K * R ≤ 1 / 4) {z : Rd d} (hz : z ∈ slabU d K R) :
    bendPsi u z ∈ bendDom u K R ∧ bendPhi u (bendPsi u z) = z ∧ ‖bendPsi u z - z‖ ≤ 150 * ‖u‖ := by
  have hzn := norm_le_of_mem_slabU hd hz
  have hz3 : ‖z‖ ≤ 3 := by linarith
  have hD := bendDen_neg_bendA_pos hd hu hu1 hz3
  have hinv := bendPhi_bendPsi u (lt_of_lt_of_le (by norm_num) hD).ne'
  have hdisp := norm_bendPsi_sub_le hd hu hu1 hz3
  have hn : ‖bendPsi u z‖ < 3 := by
    have h := norm_add_le z (bendPsi u z - z)
    rw [add_sub_cancel] at h
    linarith
  exact ⟨⟨hn, by rw [hinv]; exact hz⟩, hinv, hdisp⟩

/-- `ϕ_u(V_u) = U_R` -/
theorem bendPhi_image_bendDom (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {K R : ℝ} (hKR : K * R ≤ 1 / 4) : bendPhi u '' bendDom u K R = slabU d K R := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) fun z hz => ?_
  obtain ⟨h1, h2, -⟩ := bendPsi_mem_bendDom hd hu hu1 hKR hz
  exact ⟨_, h1, h2⟩

/-- `T_r ⊂ V_u = ψ_u(U_R)` -/
theorem tubeRd_subset_bendDom (hd : 0 < d) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 1000) {u : Rd d}
    (hu : ⟪u, e₁ d⟫ = 0) (huR : ‖u‖ ≤ R) {r : ℝ} (hrR : r ≤ R) : tubeRd d r ⊆ bendDom u 200 R :=
  fun x hx => ⟨by linarith [norm_le_of_mem_tubeRd hd hx],
    (bend_tube_subset hd hR0 hR hu huR hrR).1 ⟨x, hx, rfl⟩⟩

/-- **Midline preimages** (G p. 27, "Preservation of `H`"): for `z ∈ U_R ∩ H` (`K R ≤ 1/4`), `ψ_u z ∈ H`,
`|y(ψ_u z)| ≤ 1`, and `(5/6)|z − (1/2, u)| ≤ |y(ψ_u z)|`. In particular a point of `U_R ∩ H` outside
`B_H((1/2, u), 2r)` is pulled back to a point of `H` at transverse distance `> 5r/3 > r` from `[0, e₁]`. -/
theorem bendPsi_midline (hd : 0 < d) {u : Rd d} (hu : ⟪u, e₁ d⟫ = 0) (hu1 : ‖u‖ ≤ 1 / 1000)
    {K R : ℝ} (hKR : K * R ≤ 1 / 4) {z : Rd d} (hz : z ∈ slabU d K R ∩ midH d) :
    bendPsi u z ∈ midH d ∧ ‖transv (bendPsi u z)‖ ≤ 1 ∧
      5 / 6 * ‖z - ((1 / 2 : ℝ) • e₁ d + u)‖ ≤ ‖transv (bendPsi u z)‖ := by
  obtain ⟨⟨hxn, -⟩, hinv, hdisp⟩ := bendPsi_mem_bendDom hd hu hu1 hKR hz.1
  set x := bendPsi u z
  have hx3 : ‖x‖ ≤ 3 := hxn.le
  have hD0 : 0 < bendDen (bendA u) x := lt_of_lt_of_le (by norm_num) (bendDen_bendA_pos hd hu hu1 hx3)
  have hpl := inner_bendPhi_e₁ hd hu hD0.ne'
  rw [hinv, ← horiz_eq_inner, show horiz z = 1 / 2 from hz.2, sub_self, eq_comm,
    div_eq_zero_iff, or_iff_left hD0.ne', sub_eq_zero, ← horiz_eq_inner] at hpl
  have hxH : x ∈ midH d := hpl
  refine ⟨hxH, ?_, ?_⟩
  · have h1 := norm_transv_le_add hd z x
    have h2 : ‖transv z‖ < 1 / 4 := lt_of_lt_of_le hz.1.2.2 hKR
    linarith
  · have h := norm_bendPhi_sub_mid_le hd hu hu1 hx3
    rw [hinv, sub_half_eq_transv hxH] at h
    linarith

end SmallParameterAllDim.G
