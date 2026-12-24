import ThickPoints.SkelRT1
import ThickPoints.OsStable
import ThickPoints.PiMain
import ThickPoints.StatementCheckField
import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckCont
import ConformalDimension.Field.Kernel

/-!
# `GoodBands` does not depend on the kernel

The bands of two kernels over the same white noise differ by order `n`. Each of them is `o(n)`-close to the smoothings of a log field (F9b), and the laws of the two fields agree. So an almost sure property of the bands of one kernel which is stable under errors `o(n)` holds for the bands of the other kernel
(`ae_goodBands_transfer`).

`isBandKernel_kappa0`: the smooth kernel of the libraries is a kernel of Section 2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst)
open ThickPoints.RT4 (GoodBands)

namespace ThickPoints.Os

variable {d : ℕ}

/-- Almost surely the bands of the kernel `K` are good with slope `a`, for every white noise. -/
def AEGood (d : ℕ) (K : Space d → ℝ) (a : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
    ∀ᵐ ω ∂P, GoodBands (fun n x => H n x ω) a

/-- The smoothings of a distribution at the dyadic scales. -/
def dyadicField (ρ : SmoothDensity d) (h : Distribution d) (n : ℕ) (x : Space d) : ℝ := smoothed ρ (Pi.dyadic n) h x

theorem continuous_dyadicField (ρ : SmoothDensity d) (h : Distribution d) (n : ℕ) : Continuous (dyadicField ρ h n) :=
  (ST.continuous_smoothed ρ h).comp (continuous_const.prodMk continuous_id)

/-- The bands and the smoothings of the field of F9b are close. -/
theorem exists_field (hF : RT1.StF9b) (hd : 1 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) (ρ : SmoothDensity d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ᵐ ω ∂P, CloseTo (dyadicField ρ (h ω)) fun n x => H n x ω := by
  obtain ⟨h, hh, h1⟩ := hF K AffineIsometry.id hK hd P W H ⟨hW, hH⟩
  refine ⟨h, hh, (h1 ρ).mono fun ω hω R => ?_⟩
  obtain ⟨C, hC⟩ := hω R
  refine ⟨fun n => C * √n, Pa.small_const_mul C ?_, ?_⟩
  · have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h2.congr fun n => ?_
    rw [Real.sqrt_div_self']; exact (one_div _).symm
  · filter_upwards [eventually_ge_atTop 1] with n hn x hx
    exact hC n hn (Pi.dyadic n) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) le_rfl x hx

theorem goodBands_dyadicField_addConst {ρ : SmoothDensity d} {g : Distribution d} {c a : ℝ} (h : GoodBands (dyadicField ρ (addConst g c)) a) : GoodBands (dyadicField ρ g) a := by
  refine goodBands_of_close h (continuous_dyadicField ρ g) (CloseTo.symm ?_)
  have e : dyadicField ρ (addConst g c) = fun n x => dyadicField ρ g n x + c := by
    funext n x; exact ST.smoothed_addConst ρ _ g c x
  rw [e]
  exact CloseTo.add_const (fun R => ⟨fun _ => 0, Pa.small_const 0, Eventually.of_forall fun n x _ => by rw [sub_self, abs_zero]⟩) c

/-- From the bands of one kernel to the pinned field. -/
theorem ae_goodBands_field (hF : RT1.StF9b) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (h : AEGood d K a) (ρ : SmoothDensity d) :
    ∀ᵐ g ∂normLGFLaw d, GoodBands (dyadicField ρ g) a := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  obtain ⟨X, hX, hc⟩ := exists_field hF (by omega) hK ρ hW hH
  have := hW.isProbabilityMeasure
  have hn := (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hX).1
  have h1 : ∀ᵐ ω ∂LQGDimension.ExistAsm.stdP, GoodBands (dyadicField ρ (addConst (X ω) (-HigherDimLQGMetric.sphereAvg (X ω) 1 0))) a := by
    filter_upwards [h _ W H hW hH, hc] with ω h2 h3
    have h4 : GoodBands (dyadicField ρ (X ω)) a := goodBands_of_close h2 (continuous_dyadicField ρ _) h3
    refine goodBands_dyadicField_addConst (c := HigherDimLQGMetric.sphereAvg (X ω) 1 0) ?_
    have := HigherDimLQGMetric.addConst_neg (X ω) (-HigherDimLQGMetric.sphereAvg (X ω) 1 0)
    rw [neg_neg] at this
    rwa [this]
  exact Pi.ae_transfer (X₂ := id) (q := fun g => GoodBands (dyadicField ρ g) a) hn.1.measurable.aemeasurable aemeasurable_id
    (by rw [Measure.map_id, AlmostSureLFPP.ST.map_eq_normLGFLaw hd hn]) h1

/-- **`GoodBands` for one kernel gives `GoodBands` for every kernel.** -/
theorem ae_goodBands_transfer (hF : RT1.StF9b) (hd : 2 ≤ d) {K K' : Space d → ℝ} (hK : IsBandKernel K) (hK' : IsBandKernel K') {a : ℝ} (h : AEGood d K a) : AEGood d K' a := by
  intro Ω _ P W H hW hH
  obtain ⟨ρ⟩ := ST.nonempty_smoothDensity (d := d) (by omega)
  obtain ⟨X, hX, hc⟩ := exists_field hF (by omega) hK' ρ hW hH
  have := hW.isProbabilityMeasure
  filter_upwards [ST.ae_field hd (fun g c => goodBands_dyadicField_addConst) (ae_goodBands_field hF hd hK h ρ) hX, hc] with ω h1 h2
  exact goodBands_of_close h1 (fun n => (hH n).continuous ω) h2.symm

/-! ### A smooth kernel -/

/-- A smooth kernel of the libraries which is supported in the unit ball is a kernel of Section 2. -/
theorem isBandKernel_of_smooth {K : Space d → ℝ} (hK : HigherDimLFPP.IsLFPPKernel K) (h1 : ∀ x, 1 < ‖x‖ → K x = 0) : IsBandKernel K where
  measurable := hK.continuous.measurable
  radial x y h := hK.radial x y h
  nonneg := hK.nonneg
  support := h1
  norm_sq := hK.integral_sq
  modulus := by
    obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le hK
    refine ⟨1, 2 * (L + 1), one_pos, le_rfl, fun z => ?_⟩
    have h2 := HigherDimLFPP.one_sub_autoCorr_eq hK z
    have h3 := (hL z).2
    have h4 := HigherDimLFPP.autoCorr_nonneg hK z
    have h5 : ‖z‖ ^ (2 * (1 : ℝ)) = ‖z‖ ^ 2 := by rw [mul_one, Real.rpow_two]
    rw [h5]
    have h6 := sq_nonneg ‖z‖
    rcases min_cases (1 : ℝ) (‖z‖ ^ 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

theorem isBandKernel_kappa0 : IsBandKernel (HigherDimLQGMetric.kappa0 d) :=
  isBandKernel_of_smooth ConformalDimension.Field.isLFPPKernel_kappa0 fun _ h => ConformalDimension.Field.kappa0_eq_zero h.le

end ThickPoints.Os
