import SmallParameterAllDim.R2.Win.Version
import SmallParameterAllDim.R2.UE2.Main
import HigherDimLQGContinuity.Discharge.Estimates

/-!
# The every-`d` window dispatch of F's almost-sure part (packet DISP of PLAN-F)

F §7 (and every almost-sure target: Theorem 1.1 (1.9), Theorem 1.2's a.s. part, Corollary 8.2's a.s. part) needs, on one
small parameter window `(0, ξ₀)`:

* Proposition 3.7 on the window — `R2.Win.Prop37ShapeSmall d ξ₀` (PLAN-F's `Prop37ShapeOn`);
* a jointly measurable version of `ρ^ξ`, a.s. continuous in `ξ` on the window — `R2.Win.PosVersionStmtSmall d ξ₀ X`
  (PLAN-F's `PosVersionOn`); since `ξ₀ < ξ_c`, its window `winSet d ξ₀` is exactly `Ioo 0 ξ₀` (`winSet_of_lt_xiCrit`);
* log-integrability of the unit distance `D(0, e₁)` of every strong metric with parameter in the window (HDLC's (E0)).

Dispatch:

* `d ≥ 3` (`exists_window_inputs_three`, outright): HDLC's Proposition 3.7 / version (`R2.Win.smallWindow_of_three`) and
  HDLC's Lemma 2.1 (`HigherDimLQGContinuity.uniformEstimates_holds`, clause `logIntegrable`), on `ξ₀ = ξ_c / 2`.
* `d = 2` (`exists_window_inputs_two`, from `hlead : LeadsInput 2`): RB-UE2's `R2.UE2.uniformEstimatesSmall_two`
  (the small-window Lemma 2.1, every pin radius `s ∈ [1, 10]`) and RB-WIN's `R2.Win.prop37ShapeSmall_of_inputs`,
  `posVersionSmall_of_inputs`, on `min ξ_UE (ξ_c / 2)`.
* every `d ≥ 2` (`exists_window_inputs`, the planned statement with the one missing planar input `LeadsInput 2` as an
  explicit hypothesis; it is used only at `d = 2`). `exists_window_inputs_of_leads` is the general form: any `d ≥ 2`, from
  `LeadsInput d` and small-window uniform estimates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Set
open HigherDimLQGContinuity HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim.R2.Win (Prop37ShapeSmall PosVersionStmtSmall UniformEstimatesSmall winSet)
open SmallParameterAllDim.R2.Gen (LeadsInput leadsInput_of_three)

/-- The conclusion of DISP at a window end `ξ₀` (PLAN-F §3, with the landed names `Prop37ShapeSmall`,
`PosVersionStmtSmall` in place of the planned `Prop37ShapeOn`, `PosVersionOn`). -/
def WindowInputs (d : ℕ) (ξ₀ : ℝ) : Prop :=
  0 < ξ₀ ∧ ξ₀ < xiCrit d ∧ Prop37ShapeSmall d ξ₀ ∧ (∃ X, PosVersionStmtSmall d ξ₀ X) ∧
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d)

/-- Below the critical parameter the window of `PosVersionStmtSmall` is the whole interval `(0, ξ₀)`. -/
theorem winSet_of_lt_xiCrit {d : ℕ} (hd : 2 ≤ d) {ξ₀ : ℝ} (hc : ξ₀ < xiCrit d) : winSet d ξ₀ = Ioo 0 ξ₀ := by
  rw [R2.Win.winSet_eq_Ioo hd, min_eq_left hc.le]

/-- **DISP, general form.** For every `d ≥ 2`: the two-leads input `LeadsInput d` and Lemma 2.1 on some small window
(every pin radius `s ∈ [1, 10]`) give a window `ξ₀ ∈ (0, ξ_c)` carrying Proposition 3.7, a continuous version and the
log-integrability of the unit distance. -/
theorem exists_window_inputs_of_leads {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput d)
    (hU : ∃ ξ₀ > 0, ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimatesSmall d ξ₀ s) :
    ∃ ξ₀ : ℝ, WindowInputs d ξ₀ := by
  obtain ⟨ξU, hξU, hU⟩ := hU
  have hc0 : 0 < xiCrit d := xiCrit_pos hd
  set ξ₀ := min ξU (xiCrit d / 2) with hξ₀def
  have h0 : 0 < ξ₀ := lt_min hξU (half_pos hc0)
  have hc : ξ₀ < xiCrit d := (min_le_right _ _).trans_lt (half_lt_self hc0)
  have hU₀ : ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimatesSmall d ξ₀ s :=
    fun s hs => R2.Win.uniformEstimatesSmall_mono (min_le_left _ _) (hU s hs)
  have hsub : ξ₀ ∈ subcritSet d := by
    rw [subcritSet_eq_Ioo hd]
    exact ⟨h0, hc⟩
  refine ⟨ξ₀, h0, hc, R2.Win.prop37ShapeSmall_of_inputs hd hlead hU₀,
    R2.Win.posVersionSmall_of_inputs hd hlead h0 hU₀, fun ξ hξ D hD => ?_⟩
  exact (hU₀ 1 ⟨le_rfl, by norm_num⟩ ξ₀ hsub le_rfl).logIntegrable ξ ⟨hξ.1, hξ.2.le⟩ D hD

/-- **DISP, `d ≥ 3`** (outright): HDLC's Proposition 3.7, continuous version and Lemma 2.1, on `ξ₀ = ξ_c / 2`. -/
theorem exists_window_inputs_three {d : ℕ} (hd : 3 ≤ d) : ∃ ξ₀ : ℝ, WindowInputs d ξ₀ := by
  have hd2 : 2 ≤ d := by omega
  have hc0 : 0 < xiCrit d := xiCrit_pos hd2
  have h0 : 0 < xiCrit d / 2 := half_pos hc0
  have hc : xiCrit d / 2 < xiCrit d := half_lt_self hc0
  have hsub : xiCrit d / 2 ∈ subcritSet d := by
    rw [subcritSet_eq_Ioo hd2]
    exact ⟨h0, hc⟩
  obtain ⟨hP, hX⟩ := R2.Win.smallWindow_of_three hd (xiCrit d / 2)
  refine ⟨xiCrit d / 2, h0, hc, hP, hX, fun ξ hξ D hD => ?_⟩
  exact (uniformEstimates_holds hd hsub le_rfl (by norm_num)).logIntegrable ξ ⟨hξ.1, hξ.2.le⟩ D hD

/-- **DISP, `d = 2`**, from the one missing planar input `LeadsInput 2` (RB-LEAD2 / RB-LEAD2B): RB-UE2's small-window
Lemma 2.1 (`uniformEstimatesSmall_two`) and RB-WIN. -/
theorem exists_window_inputs_two (hlead : LeadsInput 2) : ∃ ξ₀ : ℝ, WindowInputs 2 ξ₀ :=
  exists_window_inputs_of_leads le_rfl hlead R2.UE2.uniformEstimatesSmall_two

/-- **DISP (PLAN-F §3, `exists_window_inputs`)**, every `d ≥ 2`: there is a window `ξ₀ ∈ (0, ξ_c)` carrying
Proposition 3.7 (`Prop37ShapeSmall`), a jointly measurable version of `ρ^ξ` continuous on `(0, ξ₀)`
(`PosVersionStmtSmall`), and the log-integrability of `D(0, e₁)` for every strong metric with parameter in `(0, ξ₀)`.
The hypothesis `hlead : LeadsInput 2` is the one planar input not yet proved; it is used only at `d = 2`
(for `d ≥ 3` see `exists_window_inputs_three`, which needs nothing). -/
theorem exists_window_inputs {d : ℕ} (hd : 2 ≤ d) (hlead : LeadsInput 2) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ < xiCrit d ∧ Prop37ShapeSmall d ξ₀ ∧ (∃ X, PosVersionStmtSmall d ξ₀ X) ∧
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d) := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    exact exists_window_inputs_two hlead
  · exact exists_window_inputs_three h

/-- **DISP, dimension-indexed hypothesis form**: the same conclusion from `LeadsInput d` at `d = 2` only
(`hlead : d = 2 → LeadsInput d`), so that it is unconditional for `d ≥ 3` (the hypothesis is vacuous there). -/
theorem exists_window_inputs' {d : ℕ} (hd : 2 ≤ d) (hlead : d = 2 → LeadsInput d) :
    ∃ ξ₀ : ℝ, WindowInputs d ξ₀ := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    exact exists_window_inputs_two (hlead rfl)
  · exact exists_window_inputs_three h

end SmallParameterAllDim.F
