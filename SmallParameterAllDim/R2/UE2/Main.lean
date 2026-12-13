import SmallParameterAllDim.R2.UE2.Lemma21
import SmallParameterAllDim.R2.UE2.CrossAll
import SmallParameterAllDim.R2.Continuum.Fatou
import SmallParameterAllDim.R2.Win.Defs
import SmallParameterAllDim.R2.Escape2.Escape

/-!
# The planar small-window uniform estimates (packet RB-UE2, route R2): `uniformEstimatesSmall_two`

`winHyp_two`: the window inputs `WinHyp 2 1 (1/2) (· ∈ (0, ξ₀])` of the forked HDLC Lemma 2.1 chain (`R2/UE2/Hyp.lean`)
hold for `ξ₀ = min(ξ_F, ξ_I, 1/8)`, where

* `ξ_F` is the window of RB-FAT2's `fatou_two` at the **single** pair `(σ, p) = (1/2, 1/16)`: every pair the chain may
  request (`σ < μ = 1/2`, `32 p · 1 ≤ √4`, i.e. `p ≤ 1/16`) follows by `s^{1/2} ≤ s^σ` (`s ≤ 1`) and `H^p ≤ H^{1/16}`
  (`H ≥ 1`);
* `ξ_I` is the window of `invCrossAll_two` (every annulus, every order, one window; `CrossAll.lean`);
* `1/8` gives the gap `ξ (Q(ξ) - 2) ≥ 1 - 4ξ ≥ 1/2` (`Continuum.phiXi_two_bounds`) and subcriticality `Q(ξ) > 2`.

`uniformEstimatesSmall_two`: `lemma21_of_win` (the forked chain) for (E0)–(E4), (E6), and RB-ESC2's `escape_two` for
(E5), on the smaller window. `uniformEstimatesSmall_two_fork`: the same statement with (E5) from the fork as well.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.UE2

open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The window inputs at `d = 2`.** -/
theorem winHyp_two : ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ WinHyp 2 1 (1 / 2) (· ∈ Ioc (0 : ℝ) ξ₀) := by
  obtain ⟨ξF, hξF, CF, AF, HF⟩ := Continuum.fatou_two (1 / 2) (1 / 16) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨ξI, hξI, -, HI⟩ := invCrossAll_two
  set ξ₀ : ℝ := min (min ξF ξI) (1 / 8)
  have hF : ∀ {ξ : ℝ}, ξ ∈ Ioc (0 : ℝ) ξ₀ → ξ ∈ Ioc (0 : ℝ) ξF := fun h =>
    ⟨h.1, h.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hI : ∀ {ξ : ℝ}, ξ ∈ Ioc (0 : ℝ) ξ₀ → ξ ∈ Ioc (0 : ℝ) ξI := fun h =>
    ⟨h.1, h.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have h8 : ∀ {ξ : ℝ}, ξ ∈ Ioc (0 : ℝ) ξ₀ → ξ ≤ 1 / 8 := fun h => h.2.trans (min_le_right _ _)
  have hgap : ∀ {ξ : ℝ}, ξ ∈ Ioc (0 : ℝ) ξ₀ →
      (1 / 2 : ℝ) ≤ ξ * (distExp 2 ξ - Real.sqrt (2 * ((2 : ℕ) : ℝ))) := by
    intro ξ h
    rw [SmallParameterAllDim.sqrt_two_mul_two]
    have := (Continuum.phiXi_two_bounds h.1).1
    have := h8 h
    nlinarith
  refine ⟨ξ₀, lt_min (lt_min hξF hξI) (by norm_num), ?_⟩
  refine
    { pos := fun h => h.1
      le_b := fun h => (h8 h).trans (by norm_num)
      gap := hgap
      sub := fun {ξ} h => ?_
      fatou := ?_
      invCross := ?_ }
  · have h1 : 0 < ξ * (distExp 2 ξ - Real.sqrt (2 * ((2 : ℕ) : ℝ))) :=
      lt_of_lt_of_le (by norm_num) (hgap h)
    have h2 := (pos_iff_pos_of_mul_pos h1).1 h.1
    exact sub_pos.1 h2
  · intro σ p hσ hσμ hp hpb
    rw [SmallParameterAllDim.sqrt_two_mul_two] at hpb
    have hp16 : p ≤ 1 / 16 := by linarith
    refine ⟨CF, AF, fun ξ hξ D hD => ?_⟩
    obtain ⟨hlog, hR⟩ := HF ξ (hF hξ) D hD
    refine ⟨hlog, fun R hR1 => ?_⟩
    obtain ⟨H, hHm, hH1, hHint, hHenv⟩ := hR R hR1
    refine ⟨H, hHm, hH1, ?_, ?_⟩
    · refine le_trans (lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_) hHint
      exact Real.rpow_le_rpow_of_exponent_le (hH1 g) hp16
    · filter_upwards [hHenv] with g hg z hz s hs
      refine (hg z hz s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hH1 g))
      exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hσμ.le
  · intro z a c q ha hac hq
    obtain ⟨C, hC⟩ := HI z a c q ha hac hq
    exact ⟨C, fun ξ hξ D hD => hC ξ (hI hξ) D hD⟩

/-- **The fork alone** (cross-check): every clause (E0)–(E6), including (E5), from the forked HDLC chain
(`lemma21_of_win`), on the window of `winHyp_two`. -/
theorem uniformEstimatesSmall_two_fork :
    ∃ ξ₀ > 0, ∀ s ∈ Icc (1 : ℝ) 10, Win.UniformEstimatesSmall 2 ξ₀ s := by
  obtain ⟨ξ₀, hξ₀, hW⟩ := winHyp_two
  refine ⟨ξ₀, hξ₀, fun s hs ξbar _ hξbar => ?_⟩
  exact lemma21_of_win le_rfl one_pos (by norm_num) (by norm_num) hW
    (fun ξ hξ => ⟨hξ.1, hξ.2.trans hξbar⟩) (by linarith [hs.1])

/-- **RB-UE2: the planar small-window uniform estimates.** There is `ξ₀ > 0` such that HDLC's Lemma 2.1 package
`UniformEstimates 2 ξ̄ s` (clauses (E0)–(E6)) holds for every `ξ̄ ≤ ξ₀` and every pin radius `s ∈ [1, 10]`.
Clauses (E0)–(E4), (E6) come from the forked chain (`lemma21_of_win` on `winHyp_two`); clause (E5) `escape` is
RB-ESC2's `Escape2.escape_two` (the fork's own (E5), `uniformEstimatesSmall_two_fork`, is a cross-check).
The window is the smaller of the two. -/
theorem uniformEstimatesSmall_two :
    ∃ ξ₀ > 0, ∀ s ∈ Icc (1 : ℝ) 10, Win.UniformEstimatesSmall 2 ξ₀ s := by
  obtain ⟨ξW, hξW, hW⟩ := winHyp_two
  obtain ⟨ξE, hξE, HE⟩ := Escape2.escape_two
  refine ⟨min ξW ξE, lt_min hξW hξE, fun s hs ξbar hξsub hξbar => ?_⟩
  have hs0 : 0 < s := by linarith [hs.1]
  have hU : UniformEstimates 2 ξbar s := lemma21_of_win le_rfl one_pos (by norm_num) (by norm_num) hW
    (fun ξ hξ => ⟨hξ.1, hξ.2.trans (hξbar.trans (min_le_left _ _))⟩) hs0
  exact { hU with escape := HE s hs ξbar hξsub (hξbar.trans (min_le_right _ _)) }

end SmallParameterAllDim.R2.UE2
