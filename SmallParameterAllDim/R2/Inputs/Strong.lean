import SmallParameterAllDim.Bridge.DistExpTwo
import HigherDimLQGContinuity.Grid.Profile
import HigherDimLQGContinuity.Param.Interval

/-!
# Existence of strong metrics at `d = 2` in the shape of HDLC's `strongAt` (packet RB-EX, route R2; `blueprint/RB.md` §2
item 1, §6 row RB-EX)

HigherDimLQGContinuity (HDLC) picks one strong assignment per subcritical parameter by
`HigherDimLQGContinuity.strongAt d ξ` (`Grid/Profile.lean:26`), with `strongAt_spec (hd : 3 ≤ d)` (l. 33), through
HDLM's `theorem12` (existence half). At `d = 2` the existence half is `SmallParameterAllDim.exists_strong_two`
(`Bridge/DistExpTwo.lean:94`, from ConformalDimension's `strong_nonempty_two` and `exists_xiGamma_eq`).

* `strongAt_two`: every `ξ ∈ (0, ξ₀]` with `ξ₀ < ξ_c(2)` carries a strong metric `IsStrongExpMetric 2 ξ (distExp 2 ξ)`.
* `strongAt_two_subcrit`: the same at every subcritical `ξ` (HDLC's `subcritSet 2`), the hypothesis form of
  `strongAt_spec`.
* `strongAtAll d ξ`, `strongAtAll_spec (hd : 2 ≤ d)`: a choice function in every `d ≥ 2`, equal to HDLC's `strongAt`
  for `d ≥ 3` (`strongAtAll_of_three`), a drop-in for `strongAt`/`strongAt_spec` in a `2 ≤ d` fork.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace SmallParameterAllDim.R2.Inputs

open HigherDimLQGMetric HigherDimLQGContinuity

/-- At `d = 2` a subcritical parameter (HDLC's `subcritSet 2`, i.e. `0 < ξ` and `2 < Q(ξ)`) carries a strong metric. -/
theorem strongAt_two_subcrit {ξ : ℝ} (hξ : ξ ∈ subcritSet 2) :
    ∃ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D := by
  rw [subcritSet_eq_Ioo le_rfl] at hξ
  exact SmallParameterAllDim.exists_strong_two hξ

/-- **RB-EX.** For `ξ₀ < ξ_c(2)`, every `ξ ∈ (0, ξ₀]` carries a strong metric at `(ξ, Q(ξ))` in the plane. -/
theorem strongAt_two {ξ₀ : ℝ} (hξ₀ : ξ₀ < xiCrit 2) :
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, ∃ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D :=
  fun _ hξ => SmallParameterAllDim.exists_strong_two ⟨hξ.1, hξ.2.trans_lt hξ₀⟩

/-- RB-EX with the window chosen: there is `ξ₀ > 0` (any `ξ₀ < ξ_c(2)` works) with a strong metric at every
`ξ ∈ (0, ξ₀]`. -/
theorem exists_strongAt_two :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₀,
      ∃ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D := by
  have h := xiCrit_pos (d := 2) le_rfl
  exact ⟨xiCrit 2 / 2, by positivity, strongAt_two (by linarith)⟩

/-- Every-dimension window form: for `2 ≤ d` and `ξ₀ < ξ_c(d)`, every `ξ ∈ (0, ξ₀]` carries a strong metric
(`d = 2`: `strongAt_two`; `d ≥ 3`: HDLC's `strongAt_spec`). -/
theorem strongAt_window {d : ℕ} (hd : 2 ≤ d) {ξ₀ : ℝ} (hξ₀ : ξ₀ < xiCrit d) :
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, ∃ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D := by
  intro ξ hξ
  have hsub : ξ ∈ subcritSet d := by
    rw [subcritSet_eq_Ioo hd]; exact ⟨hξ.1, hξ.2.trans_lt hξ₀⟩
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · exact strongAt_two_subcrit hsub
  · exact ⟨strongAt d ξ, strongAt_spec h3 hsub⟩

/-- A strong assignment at each subcritical parameter, in every `d ≥ 2` (junk otherwise). For `d ≥ 3` it is HDLC's
`strongAt d ξ`; at `d = 2` it is a choice from `strongAt_two_subcrit`. -/
def strongAtAll (d : ℕ) (ξ : ℝ) : DistRd d → ContMetric d := by
  classical
  exact if h3 : 3 ≤ d then strongAt d ξ
    else if h : d = 2 ∧ ξ ∈ subcritSet d then
      h.1 ▸ Classical.choose (strongAt_two_subcrit (h.1 ▸ h.2))
    else fun _ => HigherDimLQGMetric.fieldLfppMetric 0 0

theorem strongAtAll_of_three {d : ℕ} (hd : 3 ≤ d) (ξ : ℝ) : strongAtAll d ξ = strongAt d ξ := by
  unfold strongAtAll
  exact dite_eq_left_iff.2 fun h => (h hd).elim

/-- `strongAt_spec` in every `d ≥ 2`. -/
theorem strongAtAll_spec {d : ℕ} (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) :
    IsStrongExpMetric d ξ (distExp d ξ) (strongAtAll d ξ) := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · unfold strongAtAll
    split_ifs with h3 h
    · omega
    · exact Classical.choose_spec (strongAt_two_subcrit hξ)
    · exact (h ⟨rfl, hξ⟩).elim
  · rw [strongAtAll_of_three h3]
    exact strongAt_spec h3 hξ

end SmallParameterAllDim.R2.Inputs

