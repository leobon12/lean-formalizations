import ThickPoints.OeDefs
import ThickPoints.SkelRT4

/-!
# L6: the change of the kernel, and P15: the slope does not depend on the kernel

Both from F9b (Lemma 2.2: a log field `h` with `h ∗ ρ_{r_n} - H_n = O(√n)` on compact sets, for every band kernel).

* `exists_field_close`: the bands and `inc ρ h` differ by `o(n)` on compact sets.
* `ae_bands_iff_law`: a stable measurable property holds almost surely for the bands of a model if and only if it holds for the smoothed field under `normLGFLaw d`.
* `main_L6`, `main_P15`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst sphereAvg)

namespace ThickPoints.Oe

variable {d : ℕ}

/-- The sequences `f`, `g` differ by `o(n)`, uniformly on compact sets. -/
def Close (f g : ℕ → Space d → ℝ) : Prop := ∀ R δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z, ‖z‖ ≤ R → |f n z - g n z| ≤ δ * n

theorem Close.symm {f g : ℕ → Space d → ℝ} (h : Close f g) : Close g f := fun R δ hδ => (h R δ hδ).mono fun n hn z hz => by rw [abs_sub_comm]; exact hn z hz

/-- `𝒢` is stable under errors `o(n)` on compact sets. -/
def Stable (𝒢 : Set (ℕ → C(Space d, ℝ))) : Prop := ∀ f ∈ 𝒢, ∀ g : ℕ → C(Space d, ℝ), Close (fun n => f n) (fun n => g n) → g ∈ 𝒢

theorem eventually_sqrt_le (C c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, C * √n + c ≤ δ * n := by
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (2 * C / δ), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * c / δ)] with n h2 h3
  rw [div_le_iff₀ hδ] at h2 h3
  have h4 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt n.cast_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (n : ℝ))]

/-- Lemma 2.2 with the error `o(n)`: one log field on the space of the noise, for all densities. -/
theorem exists_field_close (h9 : RT1.StF9b) (hd : 1 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, Close (fun n z => H n z ω) (fun n => inc ρ (h ω) n) := by
  obtain ⟨h, hh, h1⟩ := h9 K (AffineIsometry.id : Space d →ᵃⁱ[ℝ] Space d) hK hd P W H ⟨hW, hH⟩
  refine ⟨h, hh, fun ρ => (h1 ρ).mono fun ω hω R δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := hω R
  filter_upwards [eventually_sqrt_le C |smoothed ρ (RT6.rad 0) (h ω) 0| hδ, eventually_ge_atTop 1] with n h2 h3 z hz
  have h4 := hC n h3 (RT6.rad n) (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) le_rfl z hz
  rw [AffineIsometry.id_apply] at h4
  refine le_trans ?_ h2
  change |H n z ω - (smoothed ρ (RT6.rad n) (h ω) z - smoothed ρ (RT6.rad 0) (h ω) 0)| ≤ _
  calc _ = |smoothed ρ (RT6.rad 0) (h ω) 0 - (smoothed ρ (RT6.rad n) (h ω) z - H n z ω)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- **The bands and the field have the same stable measurable almost sure properties**: one model (`Ω : Type`), any density. -/
theorem ae_bands_iff_law (h9 : RT1.StF9b) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) (ρ : SmoothDensity d) {𝒢 : Set (ℕ → C(Space d, ℝ))} (hm : MeasurableSet 𝒢) (hs : Stable 𝒢)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    (∀ᵐ ω ∂P, ∃ f ∈ 𝒢, ∀ n z, f n z = H n z ω) ↔ ∀ᵐ g ∂normLGFLaw d, inc ρ g ∈ 𝒢 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨h, hh, h1⟩ := exists_field_close h9 (by omega) hK hW hH
  rw [← ae_inc_iff hd ρ hm hh]
  constructor
  · intro h2
    filter_upwards [h1 ρ, h2] with ω h3 ⟨f, hf, h4⟩
    refine hs f hf _ ?_
    have e : (fun n z => H n z ω) = fun n => ⇑(f n) := funext fun n => funext fun z => (h4 n z).symm
    rwa [e] at h3
  · intro h2
    filter_upwards [h1 ρ, h2] with ω h3 h4
    exact ⟨fun n => ⟨fun z => H n z ω, (hH n).continuous ω⟩, hs _ h4 _ h3.symm, fun n z => rfl⟩

/-- **L6 in a stronger form**: it is enough to know the property for ONE model of the bands of `K`; then it holds for all models of the bands of `K'`, in every universe. -/
theorem change_kernel (h9 : RT1.StF9b) (hd : 2 ≤ d) {K K' : Space d → ℝ} (hK : IsBandKernel K) (hK' : IsBandKernel K') {𝒢 : Set (ℕ → C(Space d, ℝ))} (hm : MeasurableSet 𝒢) (hs : Stable 𝒢)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W₀ : WhiteNoiseIndex d → Ω₀ → ℝ} {H₀ : ℕ → Space d → Ω₀ → ℝ} (hW₀ : IsWhiteNoise P₀ W₀) (hH₀ : IsBandSequence P₀ W₀ K H₀)
    (h0 : ∀ᵐ ω ∂P₀, ∃ f ∈ 𝒢, ∀ n z, f n z = H₀ n z ω)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K' H) :
    ∀ᵐ ω ∂P, ∃ f ∈ 𝒢, ∀ n z, f n z = H n z ω := by
  obtain ⟨ρ⟩ := ST.nonempty_smoothDensity (d := d) (by omega)
  have h1 := (ae_bands_iff_law h9 hd hK ρ hm hs hW₀ hH₀).1 h0
  exact ae_bands_univ (Q := fun F => ∃ f ∈ 𝒢, ∀ n z, f n z = F n z) hK' (fun P W H hW hH => (ae_bands_iff_law h9 hd hK' ρ hm hs hW hH).2 h1) hW hH

/-- **L6**, from F9b. -/
theorem main_L6 (h9 : RT1.StF9b) : RT6.StL6 := by
  intro d K K' hd hK hK' 𝒢 hm hs h0 Ω _ P W H hW hH
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H₀, hH₀⟩ := ST.exists_isBandSequence hK hW₀
  exact change_kernel h9 hd hK hK' hm hs hW₀ hH₀ (h0 _ W₀ H₀ hW₀ hH₀) hW hH

/-! ### The slope -/

/-- The sequences with slope `a`. -/
def slopeSet (d : ℕ) (a : ℝ) : Set (ℕ → C(Space d, ℝ)) := {f | Tendsto (fun n : ℕ => annularHeight (f n) / (n * Real.log 2)) atTop (𝓝 a)}

theorem measurableSet_slopeSet (hd : 0 < d) (a : ℝ) : MeasurableSet (slopeSet d a) :=
  measurableSet_tendsto (𝓝 a) fun n => ((ST.measurable_annular hd).comp (measurable_pi_apply n)).div_const _

theorem stable_slopeSet (hd : 0 < d) (a : ℝ) : Stable (slopeSet d a) := by
  intro f hf g hfg
  obtain ⟨R, hR⟩ := (ST.isCompact_cube (d := d) 2).isBounded.exists_norm_le
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Tendsto (fun n : ℕ => annularHeight (g n) / (n * Real.log 2) - annularHeight (f n) / (n * Real.log 2)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hfg R (ε / 2 * Real.log 2) (by positivity), eventually_ge_atTop 1] with n h2 h3
    have hn : (0 : ℝ) < n * Real.log 2 := mul_pos (by exact_mod_cast h3) hl
    have h4 := ST.abs_annularHeight_sub_le hd (f n).continuous (g n).continuous fun x hx => h2 x (hR x hx)
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hn, div_lt_iff₀ hn, abs_sub_comm]
    nlinarith [mul_pos hε hn]
  have h5 := h1.add (show Tendsto _ _ _ from hf)
  simp only [sub_add_cancel, zero_add] at h5
  exact h5

/-- One model with slope `a` for one kernel gives the slope `a` for every kernel in every model, in every universe. -/
theorem slope_of_model (h9 : RT1.StF9b) (hd : 2 ≤ d) {K K' : Space d → ℝ} (hK : IsBandKernel K) (hK' : IsBandKernel K') {a : ℝ}
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W₀ : WhiteNoiseIndex d → Ω₀ → ℝ} {H₀ : ℕ → Space d → Ω₀ → ℝ} (hW₀ : IsWhiteNoise P₀ W₀) (hH₀ : IsBandSequence P₀ W₀ K H₀)
    (h0 : ∀ᵐ ω ∂P₀, Tendsto (fun n : ℕ => annularHeight (fun x => H₀ n x ω) / (n * Real.log 2)) atTop (𝓝 a))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K' H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / (n * Real.log 2)) atTop (𝓝 a) := by
  have hd0 : 0 < d := by omega
  have h1 := change_kernel h9 hd hK hK' (measurableSet_slopeSet hd0 a) (stable_slopeSet hd0 a) hW₀ hH₀
    (h0.mono fun ω hω => ⟨fun n => ⟨fun z => H₀ n z ω, (hH₀ n).continuous ω⟩, hω, fun n z => rfl⟩) hW hH
  refine h1.mono fun ω ⟨f, hf, h2⟩ => ?_
  have e : ∀ n, (fun x => H n x ω) = ⇑(f n) := fun n => funext fun z => (h2 n z).symm
  simp only [e]; exact hf

/-- **P15**, from F9b. -/
theorem main_P15 (h9 : RT1.StF9b) : RT4.StP15 := by
  intro d K K' a hd hK hK' h0 Ω _ P W H hW hH
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H₀, hH₀⟩ := ST.exists_isBandSequence hK hW₀
  exact slope_of_model h9 hd hK hK' hW₀ hH₀ (h0 _ W₀ H₀ hW₀ hH₀) hW hH

end ThickPoints.Oe
