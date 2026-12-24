import AlmostSureLFPP.ShjCore
import AlmostSureLFPP.ShjMol
import AlmostSureLFPP.SkelJ2

/-!
# J14: `Skel.StJ14`

Sharp cutoff: `hcut ε - hcut ε' = H_t - H_{t'}`, `core` with `x' = x`. Mollified sharp cutoff: `abs_mollify_sub_le` compares the fields at `x - εw` and `x - ε'w`, whose distance is at most `ρ α n^{-α-1}`; `core` is used for the sharp part and uniform continuity on a ball for the part `G`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric (ofCont)
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Shj
variable {d : ℕ}

theorem exists_norm_le_cbox (R : ℝ) : ∃ r : ℝ, ∀ x ∈ cbox (0 : Space d) R, ‖x‖ ≤ r := by
  refine ⟨√(∑ _i : Fin d, R ^ 2), fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h : |x i| ≤ R := by simpa using hx i
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem tendsto_lam {α : ℝ} (hα : 0 < α) : Tendsto (lam α) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < α + 1 by linarith)).comp tendsto_natCast_atTop_atTop

/-- **J14**: `Skel.StJ14` in every dimension. -/
theorem main (d : ℕ) [NeZero d] : Skel.StJ14 d := by
  intro hd K Ω _ P S hS o α hα
  have hcore : ∀ᵐ ω ∂P, ∀ M R k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t t' : ℝ≥0, (t : ℝ) ∈ Icc (tn α n) (tn α (n + 1)) → (t' : ℝ) ∈ Icc (tn α n) (tn α (n + 1)) → ∀ x x' : Space d, (∀ i, |x i| ≤ R) →
      (∀ i, |x i - x' i| ≤ M * lam α n) → |S.sharp t ω x - S.sharp t' ω x'| ≤ 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun M => ae_all_iff.2 fun R => ae_all_iff.2 fun k => core S hS hα M R (by positivity)
  unfold Skel.GridOsc
  filter_upwards [hcore] with ω hω R η hη
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hη)
  have hcut : ∀ (ε : Scale) (y : Space d), S.hcut .sphere ε.1 ω y = S.sharp (cutT ε.1) ω y + S.Gp .sphere ω y := fun _ _ => rfl
  cases o with
  | none =>
    obtain ⟨R', hR'⟩ := exists_nat_ge R
    filter_upwards [hω 0 R' k, eventually_ge_atTop 1] with n h hn ε ε' hε hε' x hx
    have h1 := h (cutT ε.1) (cutT ε'.1) (cutT_mem hn hα ε hε) (cutT_mem hn hα ε' hε') x x (fun i => by have := hx i; simp only [PiLp.zero_apply, sub_zero] at this; exact this.trans hR') fun i => by simp
    change |S.hcut .sphere ε.1 ω x - S.hcut .sphere ε'.1 ω x| ≤ η
    rw [hcut, hcut, add_sub_add_right_eq_sub]
    linarith
  | some κ =>
    obtain ⟨ρ, hρ, hκ⟩ := κ.1.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
    obtain ⟨R', hR'⟩ := exists_nat_ge (R + ρ)
    obtain ⟨M, hM⟩ := exists_nat_ge (ρ * α)
    obtain ⟨r, hr⟩ := exists_norm_le_cbox (d := d) R
    obtain ⟨δ, hδ, hG⟩ := exists_unif (S.Gp .sphere ω) (r + ρ) (half_pos hη)
    have hsmall : ∀ᶠ n : ℕ in atTop, ρ * α * lam α n < δ := by
      have h := (tendsto_lam hα).const_mul (ρ * α)
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hδ)
    filter_upwards [hω M R' k, eventually_ge_atTop 1, hsmall] with n h hn hs ε ε' hε hε' x hx
    change |mollify κ ε (ofCont (S.hcut .sphere ε.1 ω)) x - mollify κ ε' (ofCont (S.hcut .sphere ε'.1 ω)) x| ≤ η
    have hle1 : ∀ e : Scale, e.1 ∈ Icc ((n + 1 : ℝ) ^ (-α)) ((n : ℝ) ^ (-α)) → e.1 ≤ 1 := fun e he =>
      he.2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith))
    have hdiff : |ε.1 - ε'.1| ≤ α * lam α n := by
      have := rpow_sub_le hα hn
      rw [abs_le]; unfold lam; constructor <;> linarith [hε.1, hε.2, hε'.1, hε'.2]
    refine abs_mollify_sub_le κ ε ε' _ _ x fun w hw => ?_
    have hw1 := hκ w hw
    have hwi : ∀ i, |w i| ≤ ρ := fun i => (PiLp.norm_apply_le w i).trans hw1
    have hnear : ‖ε.1 • w - ε'.1 • w‖ ≤ ρ * α * lam α n := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      calc _ ≤ α * lam α n * ρ := mul_le_mul hdiff hw1 (norm_nonneg _) (mul_nonneg hα.le (lam_pos hn).le)
        _ = _ := by ring
    have hball : ∀ e : Scale, e.1 ≤ 1 → ‖e.1 • w‖ ≤ ρ := fun e he => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos e.2]
      exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hw1
    have h1 := h (cutT ε.1) (cutT ε'.1) (cutT_mem hn hα ε hε) (cutT_mem hn hα ε' hε') (x - ε.1 • w) (x - ε'.1 • w)
      (fun i => by
        have h2 := hx i
        simp only [PiLp.zero_apply, sub_zero] at h2
        have h3 : |(ε.1 • w) i| ≤ ρ := (PiLp.norm_apply_le (ε.1 • w) i).trans (hball ε (hle1 ε hε))
        rw [PiLp.sub_apply]
        exact (abs_sub _ _).trans (by linarith))
      (fun i => by
        have e : (x - ε.1 • w) i - (x - ε'.1 • w) i = -((ε.1 • w - ε'.1 • w) i) := by simp only [PiLp.sub_apply]; ring
        rw [e, abs_neg]
        exact ((PiLp.norm_apply_le (ε.1 • w - ε'.1 • w) i).trans hnear).trans (mul_le_mul_of_nonneg_right hM (lam_pos hn).le))
    have h2 := hG (x - ε.1 • w) (x - ε'.1 • w) ((norm_sub_le _ _).trans (add_le_add (hr x hx) (hball ε (hle1 ε hε)))) ((norm_sub_le _ _).trans (add_le_add (hr x hx) (hball ε' (hle1 ε' hε'))))
      (by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact hnear.trans hs.le)
    rw [hcut, hcut, add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)

end AlmostSureLFPP.Shj
