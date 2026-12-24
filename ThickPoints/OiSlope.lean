import ThickPoints.OiKernel
import ThickPoints.SkelX
import ThickPoints.SkelRT3
import ThickPoints.LaBand
import ThickPoints.StatementCheckKernel
import AlmostSureLFPP.StatementCheckField

/-! The slope and the charges, in the form which `RT3.StE6b` needs.

* `P15_of_S1`: the slope does not depend on the kernel (`RT4.StP15`), from `X.StS1`.
* `charge_eq`: the charge of the library for a smooth kernel is the number `RT6.IsCharge` (from `RT6.StL8a` and the exponents `La.band_shell`).
* `slopeBelow`: `RT3.SlopeBelow K a` for a smooth kernel with positive slope `a` (E0a and E0b for kernels with support in the unit ball). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

namespace ThickPoints.Oi

variable {d : ℕ}

/-- Every kernel has a model on the standard Borel space `ℕ → ℝ`. -/
theorem exists_model {K : Space d → ℝ} (hK : IsBandKernel K) :
    ∃ (W : WhiteNoiseIndex d → (ℕ → ℝ) → ℝ) (H : ℕ → Space d → (ℕ → ℝ) → ℝ), IsWhiteNoise LQGDimension.ExistAsm.stdP W ∧ IsBandSequence LQGDimension.ExistAsm.stdP W K H := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨H, hH⟩ := ST.exists_isBandSequence hK hW
  exact ⟨W, H, hW, hH⟩

theorem slope_unique {K : Space d → ℝ} (hK : IsBandKernel K) {a a' : ℝ} (h : RT4.BandSlope d K a) (h' : RT4.BandSlope d K a') : a = a' := by
  obtain ⟨W, H, hW, hH⟩ := exists_model hK
  have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
  obtain ⟨ω, h1, h2⟩ := ((h _ W H hW hH).and (h' _ W H hW hH)).exists
  exact tendsto_nhds_unique h1 h2

theorem exists_isCharge (hd : 1 ≤ d) (ξ : ℝ) : ∃ q, RT6.IsCharge d ξ q := by
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier hd
  have h0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine ⟨_, ϱ, 1 / (200 * √d), by positivity, ?_, rfl⟩
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- `a - d/ξ ≤ -q ≤ a` for the slope `a` of any kernel, `d ≥ 2`. -/
theorem slope_bounds (s1 : X.StS1) (hd : 2 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {a : ℝ} (ha : RT4.BandSlope d K a) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) :
    a - d / ξ ≤ -q ∧ -q ≤ a := by
  obtain ⟨a', h1, h2⟩ := s1 hd K hK
  rw [slope_unique hK @ha @h1]
  exact h2 hξ hq

/-- **P15, from S1**: the slope does not depend on the kernel. -/
theorem P15_of_S1 (s1 : X.StS1) : RT4.StP15 := by
  intro d K K' a hd hK hK' ha
  obtain ⟨a', h1, h2⟩ := s1 hd K' hK'
  suffices e : a = a' by rw [e]; exact @h1
  have key : ∀ ξ : ℝ, 0 < ξ → |a - a'| ≤ d / ξ := fun ξ hξ => by
    obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
    have b1 := slope_bounds s1 hd hK @ha hξ hq
    have b2 := h2 hξ hq
    generalize (d : ℝ) / ξ = D at b1 b2 ⊢
    exact abs_le.2 ⟨by linarith [b1.1, b1.2, b2.1, b2.2], by linarith [b1.1, b1.2, b2.1, b2.2]⟩
  have hl : Tendsto (fun ξ : ℝ => (d : ℝ) / ξ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h0 : |a - a'| ≤ 0 := ge_of_tendsto hl ((eventually_gt_atTop 0).mono key)
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))

/-- The bands of the noise `-W` are `-H`: a dyadic realization in the sense of the libraries. -/
theorem isDyadicRealization_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (hH : IsBandSequence P W K H) : IsDyadicRealization K P (fun f ω => -W f ω) fun n z ω => -H n z ω := by
  refine ⟨HigherDimLQGMetric.DGZ.isWhiteNoise_neg hW, fun n => HigherDimLQGMetric.DGZ.isBandVersion_neg ?_⟩
  have h := hH n
  unfold IsBand at h
  rwa [neg_zero, Real.rpow_zero, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow] at h

/-- The charge of the library, for a smooth kernel with support in the unit ball, is the charge `RT6.IsCharge`. -/
theorem charge_eq (l8a : RT6.StL8a.{0}) (hd : 3 ≤ d) (K : NoiseKernel d) (hK : IsBandKernel K.1) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) : charge K ξ = q := by
  obtain ⟨W, H, hW, hH⟩ := exists_model hK
  have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
  obtain ⟨ω, h1, h2⟩ := ((La.band_shell K ξ hd hξ 0 1 one_pos _ _ _ (isDyadicRealization_neg hW hH)).and ((l8a (by omega) hξ hq K.1 hK _ W H hW hH).1 0 1 one_pos)).exists
  have h := tendsto_nhds_unique h1 h2
  have h' : ξ * annularQ K ξ = ξ * q := by linarith
  exact mul_left_cancel₀ hξ.ne' h'

/-- **E0a** for smooth kernels with support in the unit ball. -/
theorem charge_bounds (s1 : X.StS1) (l8a : RT6.StL8a.{0}) (hd : 3 ≤ d) (K : NoiseKernel d) (hK : IsBandKernel K.1) {a : ℝ} (ha : RT4.BandSlope d K.1 a) {ξ : ℝ} (hξ : 0 < ξ) :
    a - d / ξ ≤ -charge K ξ ∧ -charge K ξ ≤ a := by
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  rw [charge_eq l8a hd K hK hξ hq]
  exact slope_bounds s1 (by omega) hK @ha hξ hq

/-- **E0b.** -/
theorem E0b : RT3.StE0b := by
  intro d _ K a ha h η hη
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hξ : 0 < max (1 / η) (max (d / η) (d / a)) := lt_max_of_lt_left (by positivity)
  have b := h _ hξ
  have b1 : (d : ℝ) / max (1 / η) (max (d / η) (d / a)) ≤ η := by
    rw [div_le_iff₀ hξ, ← div_le_iff₀' hη]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have b2 : (d : ℝ) / max (1 / η) (max (d / η) (d / a)) ≤ a := by
    rw [div_le_iff₀ hξ, ← div_le_iff₀' ha]
    exact (le_max_right _ _).trans (le_max_right _ _)
  generalize (d : ℝ) / max (1 / η) (max (d / η) (d / a)) = D at b b1 b2
  exact ⟨_, le_max_left _ _, by linarith, by linarith⟩

theorem slopeBelow (s1 : X.StS1) (l8a : RT6.StL8a.{0}) [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) (hK : IsBandKernel K.1) {a : ℝ} (ha : RT4.BandSlope d K.1 a) (h0 : 0 < a) :
    RT3.SlopeBelow K a :=
  E0b K a h0 fun _ hξ => (charge_bounds s1 l8a hd K hK @ha hξ).1

end ThickPoints.Oi
