import ConformalDimension.Radial.AnchorsMain

/-!
# The clock as a stopping time of the forward filtration (interface for Lemma B7.1)

Blueprint B8.1 (proof, Step 5) uses that `t(u)`, `u ≥ 0`, are stopping times of the forward filtration
`𝔊_t = σ(𝔉₀, w|_{[0,t]})`. The environment clock `tClock` itself is not exactly one (its junk value off `Ω_good` depends on
the whole path), but it is `P_*`-a.s. equal to the fresh-start hitting time

  `clockStop ξ ℓ ω = τ_ℓ(Y₀, w⁺)` (`∞` if the level is never reached),

which is a `𝔊`-stopping time (`isStoppingTime_clockStop`) and equals `t(ℓ)` on `Ω_good` (`clockStop_eq_ofReal_tClock`).
Lemma B7.1 (`anchors_exp_moment`) accepts such a.s. finite stopping times.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS HigherDimLQGMetric GMCTilings

variable {d : ℕ} {a ξ : ℝ}

/-- `Y₀` read off the past data, made positive (junk value `1`). -/
noncomputable def yPast (ξ : ℝ) (η : envSpace d) : ℝ :=
  if 0 < qProc ξ η 0 / ξ ^ 2 then qProc ξ η 0 / ξ ^ 2 else 1

theorem yPast_pos (ξ : ℝ) (η : envSpace d) : 0 < yPast ξ η := by
  unfold yPast; split_ifs with h
  · exact h
  · exact one_pos

theorem measurable_yPast (ξ : ℝ) : Measurable (yPast (d := d) ξ) := by
  have hq : Measurable fun η : envSpace d => qProc ξ η 0 / ξ ^ 2 := (measurable_qProc ξ 0).div_const _
  exact Measurable.ite (measurableSet_lt measurable_const hq) hq measurable_const

/-- **The clock `t(ℓ)` as a stopping time of the forward filtration**: the fresh-start hitting time of level `ℓ`
from `Y₀` along the forward path (`∞` if the level is never reached). -/
noncomputable def clockStop (ξ ℓ : ℝ) (ω : envSpace d) : ℝ≥0∞ :=
  fwdTauE ξ (yPast ξ (pastMap ω)) ℓ (fwdPath ω.1)

theorem isStoppingTime_clockStop (hξ : 0 < ξ) (ℓ : ℝ) : IsStoppingTime (fwdFilt d) (clockStop ξ ℓ) := by
  intro t
  have e : {ω : envSpace d | clockStop ξ ℓ ω ≤ t} =
      {ω | Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * yPast ξ (pastMap ω) * fwdA ξ (stopAt t (fwdPath ω.1)) t} := by
    ext ω
    simp only [mem_ofPred_eq, clockStop]
    rw [fwdTauE_le_iff hξ (yPast_pos ξ _), fwdA_stopAt]
  change MeasurableSet[fwdFilt d t] {ω : envSpace d | clockStop ξ ℓ ω ≤ t}
  rw [e]
  have h1 : Measurable[fwdFilt d t] fun ω : envSpace d => yPast ξ (pastMap ω) :=
    (measurable_yPast ξ).comp (measurable_pastMap_fwdFilt t)
  have h2 : Measurable[fwdFilt d t] fun ω : envSpace d => fwdA ξ (stopAt t (fwdPath ω.1)) t :=
    (continuous_fwdA_uncurry ξ).measurable.comp
      (f := fun ω : envSpace d => ((stopAt t (fwdPath ω.1), (t : ℝ)) : C(ℝ≥0, ℝ) × ℝ))
      ((measurable_stopAt_fwdFilt t).prodMk measurable_const)
  exact measurableSet_le measurable_const ((measurable_const.mul h1).mul h2)

/-- On `Ω_good`, for `ℓ ≥ 0`: `clockStop ξ ℓ = t(ℓ)`. -/
theorem clockStop_eq_ofReal_tClock (hξ : 0 < ξ) (ha : 0 < a) {ω : envSpace d} (hω : ω ∈ goodSet d a) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) : clockStop ξ ℓ ω = ENNReal.ofReal (tClock ξ a ω ℓ) := by
  have hY : yPast ξ (pastMap ω) = yProc ξ a ω 0 := by
    have h1 := yProc_zero_eq_pastMap hξ ha ω
    have h2 := yProc_pos hξ ha hω 0
    rw [yPast, ← h1]
    simp only [h2, ↓reduceIte]
  have hhit : HitsLevel ξ (yProc ξ a ω 0) (fwdPath ω.1) ℓ := by
    refine ⟨tClock ξ a ω ℓ, tClock_nonneg hξ ha ω hℓ, le_of_eq ?_⟩
    have h1 := jInt_tClock hξ ha hω ℓ
    have h2 := jInt_eq_forward hξ ha hω (tClock ξ a ω ℓ)
    have h3 := sq_mul_yProc_zero hξ ha ω
    have hJ := jInt_pos hξ ha hω 0
    rw [← aInt_eq_fwdA ξ ω (tClock_nonneg hξ ha ω hℓ), h3]
    have : jInt ξ ω 0 * (1 + qProc ξ ω 0 * aInt ξ ω (tClock ξ a ω ℓ)) = Real.exp (ξ * ℓ) * jInt ξ ω 0 := by
      rw [← h2, h1]
    have h4 : 1 + qProc ξ ω 0 * aInt ξ ω (tClock ξ a ω ℓ) = Real.exp (ξ * ℓ) := by
      have := mul_left_cancel₀ hJ.ne' (this.trans (mul_comm _ _))
      exact this
    linarith
  rw [clockStop, hY, fwdTauE_of_hits hhit, ← tClock_eq_fwdTau hξ ha hω hℓ]

/-- `clockStop ξ ℓ` is `P_*`-a.s. finite (`ℓ ≥ 0`). -/
theorem ae_clockStop_ne_top (hξ : 0 < ξ) (ha : 0 < a) {μG : Measure (DistRd d)} [IsProbabilityMeasure μG]
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∀ᵐ ω ∂(palmLaw d a ξ μG), clockStop ξ ℓ ω ≠ ⊤ := by
  filter_upwards [ae_goodSet_palmLaw] with ω hω
  rw [clockStop_eq_ofReal_tClock hξ ha hω hℓ]
  exact ENNReal.ofReal_ne_top

end ConformalDimension.Radial
