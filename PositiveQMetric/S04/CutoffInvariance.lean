import PositiveQMetric.S04.Similarity
import PositiveQMetric.S04.StationaryQuantiles

/-!
# SV-04.11 (cutoff invariance part): the convolution model has the same `Q_a`

Proposition 4.4, cutoff-convention independence, paper p. 21, source text
lines 1104–1112. Lemma 2.6 (named input `E21RegularizationCouplingInput`,
producing step SV-02.9) is applied only on the bounded closed outer cube of
each `(1,2)` annulus, never to an unrestricted metric: the crossing functional
is `|ξ|`-log-Lipschitz for the supremum norm on that cube
(`isSupLipschitzOn_log_acrossDist`), so the proved quantile transfer
`approximated_functional_quantile_comparison` gives
`|log q_u(T_n^{conv}) - log q_u(T_{n+1}^{sh})| ≤ C√(n+1)`, and the shift by
one cutoff is invisible after division by `n`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric

/-- Lower quantile of the crossing of `B̄_{2r}(x₀) \ B_r(x₀)` by the stationary
convolution field `X_t = H_{0,∞} * ρ_{2⁻ᵗ}` at integer cutoff `n`. -/
def stationaryAnnulusQuantile {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (ρ : Mollifier d) (Hfine : Ω → Distribution d) (x₀ : Space d)
    (r q : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile
    (P.map fun ω => acrossDist ξ (stationaryField ρ (n : ℝ≥0) (Hfine ω)) x₀ (2 * r) r)
    (ENNReal.ofReal q)

/-- Index shift by one is invisible in normalized limits. -/
theorem tendsto_div_of_tendsto_succ {f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => f (n + 1) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
  have hm := h.mul hratio
  rw [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- SV-04.11, cutoff invariance: every `(1,2)` cube annulus has, in the
stationary convolution model, the same annular exponent `Q_a` as in the sharp
model, at every fixed level. Conditional on §2 Lemma 2.6. -/
theorem stationaryAnnulusQuantile_annularQ_limit {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) (ρ : Mollifier d) {r : ℝ} (hr : 0 < r) (x₀ : Space d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {Hfine : Ω → Distribution d} (hmFine : Measurable Hfine)
    (hcouple : haveI : NeZero d := ⟨by omega⟩; E21RegularizationCouplingInput P ρ Hfine Y) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun n : ℕ => Real.log (stationaryAnnulusQuantile P ξ ρ Hfine x₀ r q n) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hW := hY.whiteNoise
  have hsharp := isSharpVersion_of_dyadicRealization hY
  -- the bounded outer cube
  let V : Set (Space d) := cbox x₀ (2 * r)
  have hVc : IsCompact V := isCompact_cbox x₀ (2 * r)
  obtain ⟨R, hR, hbound⟩ := hVc.isBounded.exists_pos_norm_le
  have hVR : V ⊆ Osc.box (0 : Space d) R := fun z hz i => by
    simpa using (HigherDimLFPP.DGZ.abs_apply_le_norm z i).trans (hbound z hz)
  have happ := stationary_bounded_shift_approximation hW K ρ hsharp hcouple hR.le
  have hc : ∀ (u : Icc (0 : ℝ≥0) 1) (n : ℕ) ω,
      Continuous fun z => stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z :=
    fun u n ω => continuous_stationaryField ρ _ _
  have hm : ∀ (u : Icc (0 : ℝ≥0) 1) (n : ℕ) z,
      Measurable fun ω => stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z :=
    fun u n z => (measurable_stationaryField ρ _).comp (hmFine.prodMk measurable_const)
  have hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < acrossDist ξ φ x₀ (2 * r) r :=
    fun φ hφ => acrossDist_pos (by omega) hφ hr.le (by linarith)
  obtain ⟨C, hC, hcmp⟩ := approximated_functional_quantile_comparison hW K hsharp _ hc hm happ
    hVc hVR hξ (fun φ => acrossDist ξ φ x₀ (2 * r) r)
    (isSupLipschitzOn_log_acrossDist ξ x₀ (by linarith : r < 2 * r)) hpos hq0 hq1
  let u₀ : Icc (0 : ℝ≥0) 1 := ⟨0, by simp⟩
  -- sharp annulus at cutoff `n+1`
  have hsh := annulusQuantile_annularQ_limit hd K hξ hr x₀ hq0 hq1 hY
  have hsh1 : Tendsto (fun n : ℕ => Real.log (annulusQuantile P ξ Y x₀ r q (n + 1)) /
      Real.log 2 / n) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
    have h := hsh.comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ => (Real.log (annulusQuantile P ξ Y x₀ r q (n + 1)) /
        Real.log 2) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := h
    exact tendsto_div_of_tendsto_succ (f := fun n => Real.log (annulusQuantile P ξ Y x₀ r q n) /
      Real.log 2) h'
  refine normalized_limit_of_sqrt_log_error
    (a := fun n => Real.log (annulusQuantile P ξ Y x₀ r q (n + 1))) (C := C) (fun n => ?_) hsh1
  have h := hcmp u₀ n
  simp only [u₀, add_zero] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.stationaryAnnulusQuantile_annularQ_limit
