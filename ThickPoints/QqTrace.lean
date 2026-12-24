import ThickPoints.SkelRT8
import ThickPoints.OeMain
import ThickPoints.OjFinal
import ThickPoints.NkPlane
import ThickPoints.NiMain

/-!
# M19: the trace of the bands on a hyperplane has the slope `α_c(m)`

* `alphaC_eq_slope`, `bandSlope_alphaC`: for every `d ≥ 2` the slope of the annular heights is `α_c(d)`, for every band kernel. This needs no positivity of the slope (P17, S5), so not G10.
* `trace_tendsto`: the annular heights of `v ↦ H_n(v,0)` divided by `n log 2` tend almost surely to the slope of dimension `m`: F9b gives a log field on `ℝ^m` close to the trace, and the law of the smoothed field decides.
* `main_M19`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw)
open scoped ENNReal

namespace ThickPoints.Qq

variable {d m : ℕ}

/-! ### The slope is `α_c(d)` for `d ≥ 2` -/

theorem alphaC_eq_slope (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) : alphaC d = a := by
  obtain ⟨ρ₀⟩ := ST.nonempty_smoothDensity (d := d) (by omega)
  have hb : RT4.BandSlope d (ballKernel d) a := Oe.main_P15 Nf.main_F9b K _ a hd hK (ST.isBandKernel_ballKernel) ha
  exact Oj.alphaC_eq_of_open hd (Nk.main_P17 Nk.main_S1 a hd hb) ρ₀ fun α hα =>
    ((Oj.stS5 Nc.main_F8as Nf.main_F9b K a hd hK ha).2 ρ₀).mono fun _ hg => isTotallyDisconnected_of_coveringDim_le_zero (hg α hα)

/-- For every `d ≥ 2` every band kernel has the slope `α_c(d)`. -/
theorem bandSlope_alphaC (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) : RT4.BandSlope d K (alphaC d) := by
  obtain ⟨a, ha, -⟩ := Nk.main_S1 hd K hK
  rwa [alphaC_eq_slope hd hK ha]

theorem alphaC_nonneg (hd : 2 ≤ d) : 0 ≤ alphaC d :=
  Ni.main_S3 (ballKernel d) _ hd ST.isBandKernel_ballKernel (bandSlope_alphaC hd ST.isBandKernel_ballKernel)

/-! ### Traces -/

/-- F9b with the error `o(n)` for the trace along an affine isometry. -/
theorem exists_trace_close (hm : 1 ≤ m) {K : Space d → ℝ} (hK : IsBandKernel K) (ι : Space m →ᵃⁱ[ℝ] Space d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∃ h : Ω → Distribution m, IsLogField h P ∧ ∀ ρ : SmoothDensity m, ∀ᵐ ω ∂P, Oe.Close (fun n v => H n (ι v) ω) (fun n => Oe.inc ρ (h ω) n) := by
  obtain ⟨h, hh, h1⟩ := Nf.main_F9b K ι hK hm P W H ⟨hW, hH⟩
  refine ⟨h, hh, fun ρ => (h1 ρ).mono fun ω hω R δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := hω R
  filter_upwards [Oe.eventually_sqrt_le C |smoothed ρ (RT6.rad 0) (h ω) 0| hδ, eventually_ge_atTop 1] with n h2 h3 z hz
  have h4 := hC n h3 (RT6.rad n) (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) le_rfl z hz
  refine le_trans ?_ h2
  change |H n (ι z) ω - (smoothed ρ (RT6.rad n) (h ω) z - smoothed ρ (RT6.rad 0) (h ω) 0)| ≤ _
  calc _ = |smoothed ρ (RT6.rad 0) (h ω) 0 - (smoothed ρ (RT6.rad n) (h ω) z - H n (ι z) ω)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- The annular heights of the trace on any affine `m`-plane, divided by `n log 2`, tend almost surely to `α_c(m)`; `m ≥ 2`. -/
theorem trace_tendsto (hm : 2 ≤ m) {K : Space d → ℝ} (hK : IsBandKernel K) (ι : Space m →ᵃⁱ[ℝ] Space d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun v => H n (ι v) ω) / (n * Real.log 2)) atTop (𝓝 (alphaC m)) := by
  have hm0 : 0 < m := by omega
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨ρ⟩ := ST.nonempty_smoothDensity (d := m) hm0
  have hB := ST.isBandKernel_ballKernel (d := m)
  -- the law of the smoothed field, from one model of the bands in dimension `m`
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise m
  obtain ⟨H₀, hH₀⟩ := ST.exists_isBandSequence hB hW₀
  have h1 := (Oe.ae_bands_iff_law Nf.main_F9b hm hB ρ (Oe.measurableSet_slopeSet hm0 (alphaC m)) (Oe.stable_slopeSet hm0 _) hW₀ hH₀).1
    ((bandSlope_alphaC hm hB _ W₀ H₀ hW₀ hH₀).mono fun ω hω => ⟨fun n => ⟨fun z => H₀ n z ω, (hH₀ n).continuous ω⟩, hω, fun n z => rfl⟩)
  obtain ⟨h, hh, h2⟩ := exists_trace_close (by omega) hK ι hW hH
  have h3 := (Oe.ae_inc_iff hm ρ (Oe.measurableSet_slopeSet hm0 (alphaC m)) hh).2 h1
  filter_upwards [h2 ρ, h3] with ω h4 h5
  exact Oe.stable_slopeSet hm0 (alphaC m) _ h5 (fun n => ⟨fun v => H n (ι v) ω, ((hH n).continuous ω).comp ι.continuous⟩) h4.symm

/-! ### The hyperplane `t = 0` -/

/-- `u ↦ (u,0)` as an affine isometry. -/
def inclIso (m : ℕ) : Space m →ᵃⁱ[ℝ] Space (m + 1) :=
  LinearIsometry.toAffineIsometry ⟨(RT8.incl m).toLinearMap, fun u => by
    change ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => u i) 0) : Space (m + 1))‖ = ‖u‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp⟩

theorem inclIso_apply (v : Space m) : inclIso m v = RT8.pt v 0 := by
  change RT8.incl m v = RT8.incl m v + (0 : ℝ) • RT8.eT m
  rw [zero_smul, add_zero]

/-- M19 for every `m ≥ 2`, and the trace has no larger slope: see `trace_tendsto`. -/
theorem traceSlope_alphaC (hm : 2 ≤ m) {K : Space (m + 1) → ℝ} (hK : IsBandKernel K) : RT8.TraceSlope m K (alphaC m) := by
  intro Ω _ P W H hW hH ζ hζ
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := trace_tendsto hm hK (inclIso m) hW hH
  simp only [inclIso_apply] at h1
  have hme : ∀ n : ℕ, Measurable fun ω => annularHeight fun v : Space m => H n (RT8.pt v 0) ω := fun n =>
    ST.measurable_annularHeight (H := fun v ω => H n (RT8.pt v 0) ω) (by omega)
      (fun ω => ((hH n).continuous ω).comp (by simpa only [← inclIso_apply] using (inclIso m).continuous)) fun v => (hH n).measurable _
  have h2 : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∈ {ω | (alphaC m - ζ) * (n * Real.log 2) ≤ annularHeight fun v : Space m => H n (RT8.pt v 0) ω} := by
    filter_upwards [h1] with ω hω
    filter_upwards [hω.eventually_const_le (show alphaC m - ζ < alphaC m by linarith), eventually_ge_atTop 1] with n h3 h4
    exact (le_div_iff₀ (mul_pos (by exact_mod_cast h4) hl)).1 h3
  have h3 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (A := univ) atTop MeasurableSet.univ
    (fun n : ℕ => measurableSet_le measurable_const (hme n)) (h2.mono fun ω hω => hω.mono fun n hn => ⟨fun _ => mem_univ _, fun _ => hn⟩)
  rwa [measure_univ] at h3

/-- **M19.** -/
theorem main_M19 : RT8.StM19 := fun _ _ hm hK => traceSlope_alphaC (by omega) hK

end ThickPoints.Qq
