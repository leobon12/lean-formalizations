import LBMHigherDim.GMC.Moments.ClockSmoothing

/-!
# A piece of the path in an annulus (blueprint L1B, Lemma L1B.9 (a): geometry and law)

For `ρ = 2^{−n}`: `T = τ_{3ρ/4}`, `z = B_T`, the Kahane radius `r = ρ/4 = 2^{−(n+2)}`, the rescaled piece
`S = S_{z,r} θ_T B` and the piece length `ℓ = r² τ_{1/2}(S)`, i.e. `θ_T B` until its exit from `B(z, ρ/8)`. On the
piece `5ρ/8 ≤ |B| ≤ 7ρ/8` (`annulus_norm_le`, `le_annulus_norm`), and `T + ℓ ≤ τ_ρ`. Under `P_0`, `S` is a Brownian motion
from `0` (`lintegral_annS`, the strong Markov property at `T` and Brownian scaling).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The Kahane radius `r = ρ/4 = 2^{−(n+2)}`. -/
noncomputable def annR (n : ℕ) : ℝ≥0 := (1 / 2) ^ (n + 2)

/-- The stopping time `T = τ_{3ρ/4}`. -/
noncomputable def annTime (n : ℕ) : BrownianPath d → ℝ≥0∞ := exitBall (3 / 4 * (1 / 2) ^ n)

noncomputable def annT (n : ℕ) (b : BrownianPath d) : ℝ≥0 := (annTime n b).toNNReal

noncomputable def annZ (n : ℕ) (b : BrownianPath d) : Euc d := b (annT n b)

noncomputable def annW (n : ℕ) (b : BrownianPath d) : BrownianPath d := shiftPath (annT n b) b

/-- The rescaled piece `S_{z,r} θ_T b`. -/
noncomputable def annS (n : ℕ) (b : BrownianPath d) : BrownianPath d :=
  GMCTilings.scalePath (annZ n b) (annR n) (annW n b)

/-- The piece length `ℓ = r² τ_{1/2}(S)`. -/
noncomputable def annL (n : ℕ) (b : BrownianPath d) : ℝ≥0 := annR n ^ 2 * (exitBall (1 / 2) (annS n b)).toNNReal

/-- The good paths at scale `n`: `b_0 = 0` and `τ_ρ < ∞`. -/
def GoodAnn (n : ℕ) (b : BrownianPath d) : Prop := b 0 = 0 ∧ exitBall ((1 / 2) ^ n) b ≠ ⊤

theorem annR_pos (n : ℕ) : 0 < annR n := by unfold annR; positivity

theorem coe_annR (n : ℕ) : ((annR n : ℝ≥0) : ℝ) = (1 / 4) * (1 / 2) ^ n := by
  unfold annR; push_cast; ring

theorem rho_pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity

theorem annW_zero (n : ℕ) (b : BrownianPath d) : annW n b 0 = annZ n b := shiftPath_apply_zero' _ _

section Geometry

variable {n : ℕ} {b : BrownianPath d} (hb : GoodAnn n b)
include hb

theorem GoodAnn.annTime_ne_top : annTime n b ≠ ⊤ :=
  ne_top_of_le_ne_top hb.2 (exitBall_mono (by have := rho_pos n; linarith) b)

theorem GoodAnn.coe_annT : (annT n b : ℝ≥0∞) = annTime n b := ENNReal.coe_toNNReal hb.annTime_ne_top

theorem GoodAnn.norm_annZ_le : ‖annZ n b‖ ≤ 3 / 4 * (1 / 2) ^ n :=
  norm_le_of_le_exitBall (by rw [hb.1, norm_zero]; have := rho_pos n; positivity) hb.coe_annT.le

theorem GoodAnn.le_norm_annZ : 3 / 4 * (1 / 2) ^ n ≤ ‖annZ n b‖ := by
  have h := PCAF.exitBall_not_mem hb.annTime_ne_top
  simpa [annZ, annT, annTime, mem_ball_zero_iff] using h

theorem GoodAnn.le_norm_exit : (1 / 2) ^ n ≤ ‖b (exitBall ((1 / 2) ^ n) b).toNNReal‖ := by
  have h := PCAF.exitBall_not_mem hb.2
  simpa [mem_ball_zero_iff] using h

theorem GoodAnn.annT_le : annT n b ≤ (exitBall ((1 / 2) ^ n) b).toNNReal :=
  ENNReal.toNNReal_mono hb.2 (exitBall_mono (by have := rho_pos n; linarith) b)

theorem GoodAnn.exitBall_annS_ne_top : exitBall (1 / 2) (annS n b) ≠ ⊤ := by
  set τ := (exitBall ((1 / 2) ^ n) b).toNNReal
  have hr := annR_pos n
  have hr2 : (0 : ℝ≥0) < annR n ^ 2 := by positivity
  refine ne_top_of_le_ne_top ENNReal.coe_ne_top
    (PCAF.exitBall_le_of_not_mem (s := (τ - annT n b) / annR n ^ 2) ?_)
  rw [mem_ball_zero_iff, not_lt, annS, GMCTilings.scalePath_apply, mul_div_cancel₀ _ hr2.ne', annW,
    shiftPath_apply_eq, add_tsub_cancel_of_le hb.annT_le, norm_smul, norm_inv, coe_annR]
  have h1 := hb.le_norm_exit
  have h2 := hb.norm_annZ_le
  have h3 : ‖b τ‖ - ‖annZ n b‖ ≤ ‖b τ - annZ n b‖ := norm_sub_norm_le _ _
  have hρ := rho_pos n
  rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- The piece lies in `B̄(z, r/2)`. -/
theorem GoodAnn.norm_le_of_le_annL {s : ℝ≥0} (hs : s ≤ annL n b) :
    ‖annW n b s - annZ n b‖ ≤ ((annR n : ℝ≥0) : ℝ) / 2 := by
  have h := norm_sub_le_of_le_scale (R := 1 / 2) (by norm_num) (annR_pos n) (annW_zero n b) hs
    hb.exitBall_annS_ne_top
  linarith

/-- On the piece, `|B| ≤ 7ρ/8`. -/
theorem GoodAnn.annulus_norm_le {s : ℝ≥0} (hs : s ≤ annL n b) : ‖annW n b s‖ ≤ 7 / 8 * (1 / 2) ^ n := by
  have h1 := hb.norm_le_of_le_annL hs
  have h2 := hb.norm_annZ_le
  have h3 : ‖annW n b s‖ ≤ ‖annW n b s - annZ n b‖ + ‖annZ n b‖ := norm_le_norm_sub_add _ _
  rw [coe_annR] at h1
  linarith

/-- On the piece, `|B| ≥ 5ρ/8`. -/
theorem GoodAnn.le_annulus_norm {s : ℝ≥0} (hs : s ≤ annL n b) : 5 / 8 * (1 / 2) ^ n ≤ ‖annW n b s‖ := by
  have h1 := hb.norm_le_of_le_annL hs
  have h2 := hb.le_norm_annZ
  have h3 : ‖annZ n b‖ - ‖annW n b s‖ ≤ ‖annW n b s - annZ n b‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  rw [coe_annR] at h1
  linarith

/-- `T + ℓ ≤ τ_ρ`. -/
theorem GoodAnn.annT_add_annL_le : annT n b + annL n b ≤ (exitBall ((1 / 2) ^ n) b).toNNReal := by
  have h : ((annT n b + annL n b : ℝ≥0) : ℝ≥0∞) ≤ exitBall ((1 / 2) ^ n) b := by
    refine PCAF.le_exitBall_of_forall fun s hs => ?_
    rw [mem_ball_zero_iff]
    have hρ := rho_pos n
    rcases lt_or_ge s (annT n b) with hsT | hsT
    · have h1 : (s : ℝ≥0∞) < annTime n b := by rw [← hb.coe_annT]; exact_mod_cast hsT
      have h2 := mem_ball_zero_iff.1 (PCAF.mem_ball_of_lt_exitBall h1)
      linarith
    · have hu : s - annT n b ≤ annL n b := by
        have : s < annT n b + annL n b := by exact_mod_cast hs
        exact (tsub_le_iff_left.2 this.le)
      have h1 := hb.annulus_norm_le hu
      rw [annW, shiftPath_apply_eq, add_tsub_cancel_of_le hsT] at h1
      linarith
  have h' := ENNReal.toNNReal_mono hb.2 h
  rwa [ENNReal.toNNReal_coe] at h'

end Geometry

/-- `P_0`-a.s. the path is good at every scale. -/
theorem ae_goodAnn (hd : 2 ≤ d) : ∀ᵐ b ∂(bm (0 : Euc d)), ∀ n, GoodAnn n b := by
  rw [ae_all_iff]
  intro n
  have hρ := rho_pos n
  filter_upwards [ae_bm_eval_zero (0 : Euc d), PCAF.ae_exitBall_ne_top hd (bmOccupation hd) (greenBallFacts hd)
    hρ (by simpa using hρ : (0 : Euc d) ∈ ball (0 : Euc d) ((1 / 2) ^ n))] with b h1 h2 using ⟨h1, h2⟩

theorem measurable_annS (n : ℕ) : Measurable (annS (d := d) n) := by
  have hT := (isStoppingTime_exitBall (d := d) (3 / 4 * (1 / 2) ^ n)).measurable'
  have h1 : Measurable fun b : BrownianPath d =>
      ((b (annTime n b).toNNReal, shiftPath (annTime n b).toNNReal b) : Euc d × BrownianPath d) :=
    (measurable_eval_toNNReal hT).prodMk (measurable_shiftPath_toNNReal hT)
  have e : annS (d := d) n = (fun p : Euc d × BrownianPath d => GMCTilings.scalePath p.1 (annR n) p.2) ∘
      (fun b : BrownianPath d => ((b (annTime n b).toNNReal, shiftPath (annTime n b).toNNReal b) :
        Euc d × BrownianPath d)) := rfl
  rw [e]
  exact (measurable_scalePath_uncurry (annR n)).comp h1

/-- **Under `P_0` the rescaled piece is a Brownian motion from `0`** (strong Markov at `T`, Brownian scaling). -/
theorem lintegral_annS (hd : 2 ≤ d) (n : ℕ) {f : BrownianPath d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f (annS n b) ∂(bm 0) = ∫⁻ ω, f ω ∂(bm 0) := by
  have hfin : ∀ᵐ b ∂(bm (0 : Euc d)), annTime n b ≠ ⊤ :=
    (ae_goodAnn hd).mono fun b hb => (hb n).annTime_ne_top
  have h := lintegral_stopped_mul_scale_shift (0 : Euc d) (isStoppingTime_exitBall (3 / 4 * (1 / 2) ^ n)) hfin
    (F := fun _ => 1) measurable_const hf (annR_pos n)
  simp only [one_mul, lintegral_const, measure_univ] at h
  exact h

end LBMHigherDim
