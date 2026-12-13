import ConformalDimension.Inputs.Proper
import HigherDimLQGContinuity.Continuum.Proper
import HigherDimLQGContinuity.Norm.Pin
import HigherDimLQGContinuity.Param.Interval
import HigherDimLQGMetric.Sec8.Geod
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# Properness and constant-speed geodesics at `d = 2` in the shape of HDLC's E6 (packet RB-PROP, route R2;
`blueprint/RB.md` §2 item 4, §6 row RB-PROP)

HigherDimLQGContinuity (HDLC) gets properness and geodesics of strong metrics from HDLM's `lemma27_proper`,
`lemma27_geodesic` (statements `3 ≤ d`) in
* `continuum_proper`, `continuum_geodesic` (`Continuum/Proper.lean:29, 42`; under `normLGFLaw d`, `IsGeodesicCurve`);
* `l4_pinned_proper` (`Lemma21/Unit.lean:213`; under every `pinLaw d s`, for `rho D`, with constant-speed geodesics
  `IsConstSpeedGeod` on `unitInterval`), which is clause (E6) `UniformEstimates.proper` (`Core/Interfaces.lean:207`).

At `d = 2` the inputs are ConformalDimension's `strong_proper`, `strong_geodesic` (`Inputs/Proper.lean:31, 42`, every
`d ≥ 2`, any probability space carrying a whole-space LGF). The geodesic reparametrization `IsGeodesicCurve` →
`IsConstSpeedGeod` is HDLM's `sec8_exists_constSpeedGeod` (`Sec8/Geod.lean:27`, dimension-free: a length metric whose
space is proper has a constant-speed geodesic between any two points), applied to `rho D g = e^{-logMean D} D g`, whose
properness follows from that of `D g` by `sec8_proper_of_metric_lower` (l. 77) and whose length property from
`ContMetric.isLength_smul` (`Sharp/ScaledMetric.lean:26`). This is the proof of `l4_pinned_proper` with
`lemma27_proper` replaced by `strong_proper`.

* `continuum_proper_two`, `continuum_geodesic_two`, `l4_pinned_proper_two`: the HDLC statements at `d = 2`.
* `continuum_proper_geodesic_two`: clause (E6) at `d = 2` on any window `(0, ξ₀]` with `ξ₀ < ξ_c(2)`, every pin `s > 0`.
* `…_all`: the same with `3 ≤ d` replaced by `2 ≤ d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory Set

namespace SmallParameterAllDim.R2.Inputs

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

/-- `continuum_proper` in every `d ≥ 2`. -/
theorem continuum_proper_all {d : ℕ} (hd : 2 ≤ d) {κ : Rd d → ℝ}
    {b μ ξ : ℝ} (hξ : UHyp d κ b μ ξ)
    {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ g ∂(normLGFLaw d), ProperSpace (D g).Space := by
  haveI := l9b_normLGFLaw_prob hd
  have hsub := fatou_subcritical hξ
  simpa only [id_eq] using ConformalDimension.strong_proper hd hsub.1 hsub.2 hD
    (normLGFLaw d) id (l9b_normLGFLaw_normalized hd).1

/-- `continuum_geodesic` in every `d ≥ 2`. -/
theorem continuum_geodesic_all {d : ℕ} (hd : 2 ≤ d) {κ : Rd d → ℝ}
    {b μ ξ : ℝ} (hξ : UHyp d κ b μ ξ)
    {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ x y : Rd d,
      ∃ (γ : ℝ → Rd d) (T : ℝ),
        γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D g).pt ∘ γ) 0 T := by
  haveI := l9b_normLGFLaw_prob hd
  have hsub := fatou_subcritical hξ
  simpa only [id_eq] using ConformalDimension.strong_geodesic hd hsub.1 hsub.2 hD
    (normLGFLaw d) id (l9b_normLGFLaw_normalized hd).1

/-- `continuum_proper` at `d = 2`. -/
theorem continuum_proper_two {κ : Rd 2 → ℝ} {b μ ξ : ℝ} (hξ : UHyp 2 κ b μ ξ)
    {D : DistRd 2 → ContMetric 2} (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D) :
    ∀ᵐ g ∂(normLGFLaw 2), ProperSpace (D g).Space :=
  continuum_proper_all le_rfl hξ hD

/-- `continuum_geodesic` at `d = 2`. -/
theorem continuum_geodesic_two {κ : Rd 2 → ℝ} {b μ ξ : ℝ} (hξ : UHyp 2 κ b μ ξ)
    {D : DistRd 2 → ContMetric 2} (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D) :
    ∀ᵐ g ∂(normLGFLaw 2), ∀ x y : Rd 2,
      ∃ (γ : ℝ → Rd 2) (T : ℝ),
        γ 0 = x ∧ γ T = y ∧ IsGeodesicCurve ((D g).pt ∘ γ) 0 T :=
  continuum_geodesic_all le_rfl hξ hD

/-- Properness and constant-speed geodesics of `rho D` under every positive pin, for a strong metric at a subcritical
`(ξ, Q(ξ))`, in every `d ≥ 2` (the core of `l4_pinned_proper`, with the subcriticality stated directly). -/
theorem pinned_proper_of_subcrit {d : ℕ} (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hQ : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ g ∂(pinLaw d s), ProperSpace (rho D g).Space ∧
      ∀ x y : Rd d, ∃ γ : C(unitInterval, Rd d),
        IsConstSpeedGeod (rho D g) x y γ := by
  haveI : IsProbabilityMeasure (pinLaw d s) := isProbabilityMeasure_pinLaw hd s
  have hlgf := (isWholeSpaceLGF_pinLaw hd hs).1
  have hp := ConformalDimension.strong_proper hd hξ hQ hD (pinLaw d s) id hlgf
  have hl := hD.length (pinLaw d s) id hlgf.isLGFPlusCont
  filter_upwards [hp, hl] with g hg hlen
  have hlenρ : (rho D g).IsLength :=
    ContMetric.isLength_smul (Real.exp_pos _) hlen
  letI : ProperSpace (D g).Space := hg
  have hproperρ : ProperSpace (rho D g).Space := by
    apply sec8_proper_of_metric_lower (D g) (rho D g) (Real.exp_pos _)
    intro u v
    change Real.exp (-logMean D) * (D g).1 (u, v) ≤
      Real.exp (-logMean D) * (D g).1 (u, v)
    exact le_rfl
  exact ⟨hproperρ, fun x y => @sec8_exists_constSpeedGeod d (rho D g)
    hlenρ hproperρ x y⟩

/-- `l4_pinned_proper` in every `d ≥ 2`. -/
theorem l4_pinned_proper_all {d : ℕ} (hd : 2 ≤ d) {κ : Rd d → ℝ}
    {b μ ξ : ℝ} (hξ : UHyp d κ b μ ξ)
    {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ g ∂(pinLaw d s), ProperSpace (rho D g).Space ∧
      ∀ x y : Rd d, ∃ γ : C(unitInterval, Rd d),
        IsConstSpeedGeod (rho D g) x y γ :=
  have hsub := fatou_subcritical hξ
  pinned_proper_of_subcrit hd hsub.1 hsub.2 hD hs

/-- `l4_pinned_proper` at `d = 2`. -/
theorem l4_pinned_proper_two {κ : Rd 2 → ℝ} {b μ ξ : ℝ} (hξ : UHyp 2 κ b μ ξ)
    {D : DistRd 2 → ContMetric 2} (hD : IsStrongExpMetric 2 ξ (distExp 2 ξ) D)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ g ∂(pinLaw 2 s), ProperSpace (rho D g).Space ∧
      ∀ x y : Rd 2, ∃ γ : C(unitInterval, Rd 2),
        IsConstSpeedGeod (rho D g) x y γ :=
  l4_pinned_proper_all le_rfl hξ hD hs

/-- **RB-PROP.** Clause (E6) of `UniformEstimates` (`UniformEstimates.proper`) at `d = 2`: for `ξ₀ < ξ_c(2)` and
every pin radius `s > 0`, every strong metric at `(ξ, Q(ξ))` with `ξ ∈ (0, ξ₀]` has, `pinLaw 2 s`-a.s., a proper
normalized metric `rho D g` in which any two points are joined by a constant-speed geodesic. -/
theorem continuum_proper_geodesic_two {ξ₀ s : ℝ} (hξ₀ : ξ₀ < xiCrit 2) (hs : 0 < s) :
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, ∀ D : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        ∀ᵐ g ∂(pinLaw 2 s), ProperSpace (rho D g).Space ∧
          ∀ x y : Rd 2, ∃ γ : C(unitInterval, Rd 2), IsConstSpeedGeod (rho D g) x y γ := by
  intro ξ hξ D hD
  have hsub : ξ ∈ subcritSet 2 := by
    rw [subcritSet_eq_Ioo le_rfl]; exact ⟨hξ.1, hξ.2.trans_lt hξ₀⟩
  exact pinned_proper_of_subcrit le_rfl hsub.1 hsub.2 hD hs

/-- Clause (E6) in every `d ≥ 2` on any window `(0, ξ₀]` with `ξ₀ < ξ_c(d)`. -/
theorem continuum_proper_geodesic_all {d : ℕ} (hd : 2 ≤ d) {ξ₀ s : ℝ} (hξ₀ : ξ₀ < xiCrit d) (hs : 0 < s) :
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₀, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
        ∀ᵐ g ∂(pinLaw d s), ProperSpace (rho D g).Space ∧
          ∀ x y : Rd d, ∃ γ : C(unitInterval, Rd d), IsConstSpeedGeod (rho D g) x y γ := by
  intro ξ hξ D hD
  have hsub : ξ ∈ subcritSet d := by
    rw [subcritSet_eq_Ioo hd]; exact ⟨hξ.1, hξ.2.trans_lt hξ₀⟩
  exact pinned_proper_of_subcrit hd hsub.1 hsub.2 hD hs

end SmallParameterAllDim.R2.Inputs
