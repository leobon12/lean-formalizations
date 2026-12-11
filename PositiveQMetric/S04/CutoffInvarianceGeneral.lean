import PositiveQMetric.S04.CompactSets
import PositiveQMetric.S04.CutoffInvariance

/-!
# SV-04.11 (cutoff invariance, every annulus)

Proposition 4.4, paper p. 21, source text lines 1104–1112. Every fixed cube
annulus `B̄_R(z) \ B_r(z)` has, in the stationary convolution model, the annular
exponent `Q_a` of the sharp model at every fixed level. Lemma 2.6 (named input
`E21RegularizationCouplingInput`) is used only on the bounded outer cube
`B̄_R(z)`, where the crossing is `|ξ|`-log-Lipschitz; the sharp limit is
`generalAnnulusQuantile_annularQ_limit`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

/-- Lower quantile of the crossing of `B̄_R(z) \ B_r(z)` by the stationary field. -/
def stationaryGeneralAnnulusQuantile {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (ρ : Mollifier d) (Hfine : Ω → Distribution d) (z : Space d)
    (r R u : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile
    (P.map fun ω => acrossDist ξ (stationaryField ρ (n : ℝ≥0) (Hfine ω)) z R r)
    (ENNReal.ofReal u)

/-- SV-04.11, cutoff invariance for every cube annulus and every level. -/
theorem stationaryGeneralAnnulusQuantile_annularQ_limit {d : ℕ} (hd : 3 ≤ d)
    (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (ρ : Mollifier d) (z : Space d) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {Hfine : Ω → Distribution d} (hmFine : Measurable Hfine)
    (hcouple : haveI : NeZero d := ⟨by omega⟩; E21RegularizationCouplingInput P ρ Hfine Y) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun n : ℕ => Real.log (stationaryGeneralAnnulusQuantile P ξ ρ Hfine z r R u n) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hW := hY.whiteNoise
  have hsharp := isSharpVersion_of_dyadicRealization hY
  let V : Set (Space d) := cbox z R
  have hVc : IsCompact V := isCompact_cbox z R
  obtain ⟨R', hR', hbound⟩ := hVc.isBounded.exists_pos_norm_le
  have hVR : V ⊆ Osc.box (0 : Space d) R' := fun x hx i => by
    simpa using (HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans (hbound x hx)
  have happ := stationary_bounded_shift_approximation hW K ρ hsharp hcouple hR'.le
  have hc : ∀ (v : Icc (0 : ℝ≥0) 1) (n : ℕ) ω,
      Continuous fun x => stationaryField ρ ((n : ℝ≥0) + v) (Hfine ω) x :=
    fun v n ω => continuous_stationaryField ρ _ _
  have hm : ∀ (v : Icc (0 : ℝ≥0) 1) (n : ℕ) x,
      Measurable fun ω => stationaryField ρ ((n : ℝ≥0) + v) (Hfine ω) x :=
    fun v n x => (measurable_stationaryField ρ _).comp (hmFine.prodMk measurable_const)
  have hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < acrossDist ξ φ z R r :=
    fun φ hφ => acrossDist_pos (by omega) hφ hr.le hrR
  obtain ⟨C, hC, hcmp⟩ := approximated_functional_quantile_comparison hW K hsharp _ hc hm happ
    hVc hVR hξ (fun φ => acrossDist ξ φ z R r) (isSupLipschitzOn_log_acrossDist ξ z hrR)
    hpos hu0 hu1
  let u₀ : Icc (0 : ℝ≥0) 1 := ⟨0, by simp⟩
  have hsh := generalAnnulusQuantile_annularQ_limit hd K hξ z hr hrR hu0 hu1 hY
  have hsh1 : Tendsto (fun n : ℕ => Real.log (generalAnnulusQuantile P ξ Y z r R u (n + 1)) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
    have h := hsh.comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ => (Real.log (generalAnnulusQuantile P ξ Y z r R u (n + 1)) /
        Real.log 2) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := h
    exact tendsto_div_of_tendsto_succ
      (f := fun n => Real.log (generalAnnulusQuantile P ξ Y z r R u n) / Real.log 2) h'
  refine normalized_limit_of_sqrt_log_error
    (a := fun n => Real.log (generalAnnulusQuantile P ξ Y z r R u (n + 1))) (C := C)
    (fun n => ?_) hsh1
  have h := hcmp u₀ n
  simp only [u₀, add_zero] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.stationaryGeneralAnnulusQuantile_annularQ_limit
