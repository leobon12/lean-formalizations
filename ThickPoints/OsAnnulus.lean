import ThickPoints.SkelRT5
import ThickPoints.LhMain
import ThickPoints.StatementCheckHeight
import ThickPoints.StatementCheckBall
import ThickPoints.StatementBCheckNoise
import ThickPoints.PhBox

/-!
# D18a: the annulus between the endpoints

Every curve from `x` to `y` crosses a rational cube shell which separates `x` from `y`. On the shell the two potentials are bounded in `j` (L4), so the height of the inserted field on the curve is at most the annular height of `H_j` in this shell, plus a constant.

`crossing_of_curve` is the geometric part: the part of a curve in the shell, moved to the standard shell, is in `𝒜`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open PositiveQMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped unitInterval

namespace ThickPoints.Os

variable {d : ℕ}

/-- The part of a curve which crosses the shell `{s ≤ |z - c|_∞ ≤ 2s}`, moved by `z ↦ (z - c)/s`, is a crossing of the standard shell. -/
theorem crossing_of_curve {c : Space d} {s : ℝ} (hs : 0 < s) (γ : Curve d) (h0 : Lh.supDist c (γ 0) ≤ s) (h1 : 2 * s ≤ Lh.supDist c (γ 1)) :
    ∃ P ∈ crossings d, ∀ u : I, (∃ t : I, γ t = c + s • P u) ∧ s ≤ Lh.supDist c (c + s • P u) := by
  let g : ℝ → ℝ := fun r => Lh.supDist c (γ (projIcc 0 1 zero_le_one r))
  have hg : Continuous g := (Lh.continuous_supDist c).comp (γ.continuous.comp continuous_projIcc)
  obtain ⟨u, v, hu0, huv, hv1, hgu, hgv, hmid⟩ := Lh.exists_crossing hg (show s < 2 * s by linarith) (by simpa [g] using h0) (by simpa [g] using h1)
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := Ph.exists_timeChange (t₀ := ⟨u, hu0, huv.trans hv1⟩) (t₁ := ⟨v, hu0.trans huv, hv1⟩) huv
  have hgI : ∀ t : I, g t = Lh.supDist c (γ t) := fun t => by simp only [g, projIcc_val]
  let P : Curve d := ⟨fun t => s⁻¹ • (γ (φ t) - c), by fun_prop⟩
  have hP : ∀ t, c + s • P t = γ (φ t) := fun t => by
    change c + s • (s⁻¹ • (γ (φ t) - c)) = _
    rw [smul_inv_smul₀ hs.ne', add_sub_cancel]
  have hPi : ∀ t i, P t i = s⁻¹ * (γ (φ t) i - c i) := fun t i => rfl
  have hcube : ∀ (t : I) (r : ℝ), 0 ≤ r → Lh.supDist c (γ (φ t)) ≤ r * s → ∀ i, |P t i| ≤ r := fun t r hr h i => by
    rw [Lh.supDist_le_iff (by positivity)] at h
    rw [hPi, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs, mul_comm]
    exact h i
  have hb : ∀ t, s ≤ Lh.supDist c (γ (φ t)) ∧ Lh.supDist c (γ (φ t)) ≤ 2 * s := fun t => by
    rw [← hgI]; exact hmid _ (hφ t)
  refine ⟨P, ⟨fun t => hcube t 2 zero_le_two (hb t).2, hcube 0 1 zero_le_one ?_, (ST.mem_frontier_cube two_pos).2 ⟨hcube 1 2 zero_le_two (hb 1).2, ?_⟩⟩, fun t => ⟨⟨φ t, (hP t).symm⟩, ?_⟩⟩
  · rw [hφ0, one_mul, ← hgI]; exact hgu.le
  · by_contra hne
    push Not at hne
    have hlt : ∀ i, |P 1 i| < 2 := fun i => (hcube 1 2 zero_le_two (hb 1).2 i).lt_of_ne (hne i)
    have h2 : Lh.supDist c (γ (φ 1)) < 2 * s := by
      rw [Lh.supDist_lt_iff (by positivity)]
      intro i
      have := hlt i
      rw [hPi, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs, mul_comm] at this
      exact this
    rw [hφ1, ← hgI] at h2
    exact h2.ne hgv
  · rw [hP]; exact (hb t).1

theorem supDist_comm (x y : Space d) : Lh.supDist x y = Lh.supDist y x := norm_sub_rev _ _

theorem supDist_triangle (x y z : Space d) : Lh.supDist x z ≤ Lh.supDist x y + Lh.supDist y z :=
  (norm_sub_le_norm_sub_add_norm_sub (WithLp.ofLp z) (WithLp.ofLp y) (WithLp.ofLp x)).trans_eq (add_comm _ _)

theorem supDist_pos {x y : Space d} (h : x ≠ y) : 0 < Lh.supDist x y :=
  norm_pos_iff.2 (sub_ne_zero.2 fun e => h (WithLp.ofLp_injective 2 e.symm))

/-- A rational cube around `x`, of rational size, such that `y` is outside of the cube of twice the size. -/
theorem exists_rational_cube {x y : Space d} (hxy : x ≠ y) :
    ∃ (c : Fin d → ℚ) (s : ℚ), 0 < s ∧ Lh.supDist (WithLp.toLp 2 fun i => (c i : ℝ)) x < s ∧ 3 * (s : ℝ) < Lh.supDist (WithLp.toLp 2 fun i => (c i : ℝ)) y := by
  obtain ⟨s, hs0, hs⟩ := exists_rat_btwn (show (0 : ℝ) < Lh.supDist x y / 4 by have := supDist_pos hxy; positivity)
  choose c hc using fun i => exists_rat_btwn (show x i - s < x i + s by linarith)
  have hcx : Lh.supDist (WithLp.toLp 2 fun i => (c i : ℝ)) x < s := by
    rw [Lh.supDist_lt_iff hs0]
    intro i
    change |x i - c i| < s
    exact abs_lt.2 ⟨by linarith [(hc i).2], by linarith [(hc i).1]⟩
  refine ⟨c, s, by exact_mod_cast hs0, hcx, ?_⟩
  have := supDist_triangle x (WithLp.toLp 2 fun i => (c i : ℝ)) y
  rw [supDist_comm x (WithLp.toLp 2 fun i => (c i : ℝ))] at this
  linarith

/-- Away from `x` the potential is bounded in `n`. -/
theorem bandCov_le_of_supDist {δ : ℝ} (hδ : 0 < δ) {x z : Space d} (h : δ ≤ Lh.supDist x z) (n : ℕ) :
    bandCov (ballKernel d) 0 n z x ≤ max 0 (Real.log (1 / δ)) + Real.log 2 := by
  have h1 : δ ≤ ‖z - x‖ := h.trans (Lh.supDist_le_norm x z)
  have h0 : 0 < ‖z - x‖ := hδ.trans_le h1
  refine (Lh.bandCov_le_log ST.isBandKernel_ballKernel n (sub_ne_zero.1 (norm_pos_iff.1 h0))).trans ?_
  gcongr

/-- **D18a**, with the shell which works: it depends on `x`, `y` only, and the bound is on the `j`th field alone. -/
theorem height_le_annularHeight {x y : Space d} (hxy : x ≠ y) : ∃ (c : Fin d → ℚ) (s : ℚ) (C : ℝ), 0 < s ∧ ∀ f : Space d → ℝ, Continuous f → ∀ β : ℝ, 0 ≤ β →
    ∀ (j : ℕ) (U : Set (Space d)), ∀ γ ∈ pathsBetween {x} {y} U,
      height (fun z => f z + β * insertion j x y z) γ ≤ annularHeight (fun z => f ((WithLp.toLp 2 fun i => (c i : ℝ)) + (s : ℝ) • z)) + β * C := by
  obtain ⟨c, s, hs, hx, hy⟩ := exists_rational_cube hxy
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set c' : Space d := WithLp.toLp 2 fun i => (c i : ℝ)
  set δ : ℝ := s - Lh.supDist c' x with hδ
  have hδ0 : 0 < δ := sub_pos.2 hx
  refine ⟨c, s, max 0 (Real.log (1 / δ)) + Real.log 2 + (max 0 (Real.log (1 / (s : ℝ))) + Real.log 2), hs, fun f hf β hβ j U γ hγ => ?_⟩
  have hγ0 : γ 0 = x := hγ.1
  have hγ1 : γ 1 = y := hγ.2.1
  obtain ⟨P, hP, hP'⟩ := crossing_of_curve hs' γ (by rw [hγ0]; exact hx.le) (by rw [hγ1]; linarith)
  have hF : Continuous fun z : Space d => f (c' + (s : ℝ) • z) := by fun_prop
  obtain ⟨u, hu⟩ := ST.exists_height_eq hF P
  obtain ⟨⟨t, ht⟩, hsh⟩ := hP' u
  have hle := ST.le_annularHeight hF hP
  rw [hu, ← ht] at hle
  rw [← ht] at hsh
  have h2 : Lh.supDist c' (γ t) ≤ 2 * s := by
    rw [ht, Lh.supDist_le_iff (by positivity)]
    intro i
    have h3 : |P u i| ≤ 2 := hP.1 u i
    change |c' i + s * P u i - c' i| ≤ 2 * s
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hs', mul_comm]
    exact mul_le_mul_of_nonneg_right h3 hs'.le
  have hxz : δ ≤ Lh.supDist x (γ t) := by have := supDist_triangle c' x (γ t); linarith
  have hyz : (s : ℝ) ≤ Lh.supDist y (γ t) := by have := supDist_triangle c' (γ t) y; rw [supDist_comm (γ t) y] at this; linarith
  have hV : insertion j x y (γ t) ≤ max 0 (Real.log (1 / δ)) + Real.log 2 + (max 0 (Real.log (1 / (s : ℝ))) + Real.log 2) :=
    add_le_add (bandCov_le_of_supDist hδ0 hxz j) (bandCov_le_of_supDist hs' hyz j)
  have hc : Continuous fun z => f z + β * insertion j x y z := hf.add (continuous_const.mul (ST2.continuous_insertion j x y))
  exact (ST.height_le hc γ t).trans (add_le_add hle (mul_le_mul_of_nonneg_left hV hβ))

theorem main_D18a : RT5.StD18a := by
  intro d _ H a hH hslope U x y hxy β hβ η hη
  obtain ⟨c, s, C, hs, hb⟩ := height_le_annularHeight hxy
  have ht := Lh.tendsto_bandTime.eventually_ge_atTop (β * C / (η / 2))
  filter_upwards [hslope c s hs (η / 2) (half_pos hη), ht] with j h1 h2 γ hγ
  refine (hb (H j) (hH j) β hβ j U γ hγ).trans ((add_le_add_left h1 _).trans ?_)
  rw [div_le_iff₀ (half_pos hη)] at h2
  linarith

end ThickPoints.Os
