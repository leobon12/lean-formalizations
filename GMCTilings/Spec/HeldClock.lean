import GMCTilings.Spec.TargetPath
import GMCTilings.Clock.Exists

/-!
# Items 15 and 16 from GST-W9's `Clock/Exists`, not yet committed (worker GST-SPEC) — HELD

**This module imports `Clock/Exists` (GST-W9, block E), which is not committed.** It is not in the root `GMCTilings.lean` until it lands.
GST-W9 is writing its own `lbmClock_spec_proof`, `ae_measurePCAF_eq_pwClock_all`, `ae_targetPath_eq_stopped_lbmPath_proof`
(`Clock/Anchors.lean`, in progress at 16:53); to avoid a clash, the versions here live in the namespace `GMCTilings.Spec`. They are
independent cross-checks: item 16 here needs only `StrictMono` and divergence of the clock (no continuity), through the path-by-path
identity `Spec.targetPath_eq_stopped_lbmPath_of` of `Spec/TargetPath.lean` (committed dependencies only).

* 15 `ae_measurePCAF_eq_pwClock`: GST-W9's `ae_measurePCAF_eq_pwClock'`, which assumes `0 < δ` and `IsLocallyFiniteMeasure ν`; both are
  removed (`IsLocallyDecaying δ ν` gives local finiteness, and the decay exponent may be raised to `(δ + 1)/2 ∈ (0, 1)`).
* 16 `ae_targetPath_eq_stopped_lbmPath`: item 15 at `x = 0` with `Spec.targetPath_eq_stopped_lbmPath_of`; `U ⊆ D` from `closure U ⊆ D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

namespace Spec

/-- The decay exponent of `IsLocallyDecaying` lies in `[0, 1)`. -/
theorem IsLocallyDecaying.mem_Ico {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) : 0 ≤ δ ∧ δ < 1 := by
  obtain ⟨C, hC⟩ := hν 0
  exact ⟨hC.1, hC.2.1⟩

/-- The decay exponent may be raised within `[0, 1)`. -/
theorem IsLocallyDecaying.mono (hd : 1 ≤ d) {δ δ' : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) (hδδ' : δ ≤ δ')
    (hδ' : δ' < 1) : IsLocallyDecaying δ' ν := by
  intro R
  obtain ⟨C, h0, -, hC, hb⟩ := hν R
  refine ⟨C, h0.trans hδδ', hδ', hC, fun z hz r hr0 hr1 => (hb z hz r hr0 hr1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hr0 hr1.le (by linarith) (by linarith)) hC.le

/-- `IsLocallyDecaying` gives a locally finite measure. -/
theorem IsLocallyDecaying.isLocallyFiniteMeasure {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) :
    IsLocallyFiniteMeasure ν := by
  refine ⟨fun x => ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩⟩
  obtain ⟨C, -, -, -, hb⟩ := hν (‖x‖ + 1)
  have hx : x ∈ Metric.ball (0 : Euc d) (‖x‖ + 1) := by simp
  exact (hb x hx (1 / 2) (by norm_num) (by norm_num)).trans_lt ENNReal.ofReal_lt_top

end Spec

/-- Item 15 (`ae_measurePCAF_eq_pwClock`, bridge 3, first half). Provider: GST-W9's `ae_measurePCAF_eq_pwClock'` (`Clock/Exists.lean`),
at the decay exponent `(δ + 1)/2 > 0`, with the local finiteness of `ν` from `IsLocallyDecaying`. -/
theorem Spec.ae_measurePCAF_eq_pwClock_proof (hd : 3 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {ν : Measure (Euc d)} {δ : ℝ} (hν : IsLocallyDecaying δ ν) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s, measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D (startAt x ω) s = pwClock ν D (startAt x ω) s := by
  have := Spec.IsLocallyDecaying.isLocallyFiniteMeasure hν
  obtain ⟨h0, h1⟩ := Spec.IsLocallyDecaying.mem_Ico hν
  have hν' : IsLocallyDecaying ((δ + 1) / 2) ν := Spec.IsLocallyDecaying.mono (by omega) hν (by linarith) (by linarith)
  exact ae_measurePCAF_eq_pwClock' (by omega) (by linarith) hν' hD hDb hx

/-- Item 16 (`ae_targetPath_eq_stopped_lbmPath`, bridge 3, second half). Item 15 at `x = 0` with the path-by-path identity
`Spec.targetPath_eq_stopped_lbmPath_of` (`Spec/TargetPath.lean`); `U ⊆ D` from `closure U ⊆ D`. The full-support hypothesis is not
needed. -/
theorem Spec.ae_targetPath_eq_stopped_lbmPath_proof (hd : 3 ≤ d) {U D : Set (Euc d)} (hUD : StandingDomains d U D)
    (h0 : (0 : Euc d) ∈ D) {ν : Measure (Euc d)} {δ : ℝ} (hν : IsLocallyDecaying δ ν)
    (_hfull : HasFullSupport D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D))
    (hcons : ∀ᵐ ω ∂euclideanWienerLaw d, StrictMono (clock ν ω) ∧ Tendsto (clock ν ω) atTop atTop) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      targetPath U D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) 0 ω = stoppedPath U (lbmPath ν ω).path := by
  filter_upwards [Spec.ae_measurePCAF_eq_pwClock_proof hd hUD.isOpen_D hUD.bounded_D hν h0, hcons] with ω hA hω
  exact Spec.targetPath_eq_stopped_lbmPath_of (subset_closure.trans hUD.closure_subset) hUD.isOpen_D hA hω.1 hω.2

end GMCTilings
