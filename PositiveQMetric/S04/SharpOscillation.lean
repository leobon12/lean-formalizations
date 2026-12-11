import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Field.OscBlock
import HigherDimLFPP.Exist.CrudeBounds

/-!
# Short-scale sharp oscillations (SV-04.2)

Paper Lemma 4.1, §4.1, source text lines 906–929 (PDF p. 18).
The cutoff-kernel increment estimate and the Gaussian block tail are reused.
A grid with mesh equal to the requested spatial separation, rather than the
cutoff scale, retains the sharp linear dependence on that separation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Real
open HigherDimLFPP HigherDimLFPP.Osc HigherDimLFPP.Crude

namespace PositiveQMetric

private theorem short_oscillation_grid_event {d : ℕ} {φ : Space d → ℝ}
    {R δ t : ℝ} (hδ : 0 < δ) {z w : Space d}
    (hz : z ∈ box 0 R) (hzw : ‖z - w‖ ≤ δ) (hlarge : 2 * t < |φ z - φ w|) :
    ∃ g ∈ grid 0 R δ, ∃ x ∈ closedBall g ((1 + √(d : ℝ)) * δ),
      t < |φ x - φ g| := by
  let g := gridOf (0 : Space d) R δ z
  have hzg : ‖z - g‖ ≤ √(d : ℝ) * δ := norm_sub_gridOf_le 0 hδ hz
  refine ⟨g, gridOf_mem_grid 0 hδ hz, ?_⟩
  have htri : |φ z - φ w| ≤ |φ z - φ g| + |φ w - φ g| := by
    have h := abs_sub_le (φ z) (φ g) (φ w)
    rwa [abs_sub_comm (φ g) (φ w)] at h
  by_cases hzt : t < |φ z - φ g|
  · refine ⟨z, ?_, hzt⟩
    rw [mem_closedBall, dist_eq_norm]
    linarith
  · refine ⟨w, ?_, by linarith⟩
    rw [mem_closedBall, dist_eq_norm]
    calc
      ‖w - g‖ ≤ ‖w - z‖ + ‖z - g‖ := norm_sub_le_norm_sub_add_norm_sub w z g
      _ ≤ δ + √(d : ℝ) * δ := by rw [norm_sub_rev w z]; linarith
      _ = (1 + √(d : ℝ)) * δ := by ring

/-- The Gaussian grid bound underlying SV-04.2, at an arbitrary spatial
scale `δ`. Its linear `δ/a` threshold is retained even below the cutoff `a`. -/
theorem sharp_short_oscillation_grid_tail {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {κ : Space d → ℝ}
    (hW : IsWhiteNoise P W) {a b R δ L s : ℝ} (ha : 0 < a)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hL : 0 < L) (hs : 0 ≤ s)
    {H : Space d → Ω → ℝ} (hH : IsBandVersion P W κ a b H)
    (hinc : ∀ z w : Space d,
      ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2) :
    P {ω | ∃ z ∈ box 0 R, ∃ w ∈ box 0 R, ‖z - w‖ ≤ δ ∧
      2 * (δ / a) * (blockConst d L (1 + √(d : ℝ)) + s) < |H z ω - H w ω|} ≤
      ENNReal.ofReal ((2 * R / δ + 1) ^ d *
        (2 * Real.exp (-s ^ 2 / (2 * ((1 + √(d : ℝ)) ^ 2 * L))))) := by
  let r : ℝ := 1 + √(d : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  let v : ℝ := δ / a
  have hv : 0 < v := div_pos hδ ha
  have hrad : (r * v) * a = r * δ := by dsimp [v]; field_simp
  have hconst : blockConst d L (r * v) + v * s =
      v * (blockConst d L r + s) := by unfold blockConst; ring
  have hblock : ∀ g : Space d,
      P {ω | ∃ x ∈ closedBall g (r * δ),
        v * (blockConst d L r + s) < |H x ω - H g ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * (r ^ 2 * L)))) := by
    intro g
    have h := block_tail hW ha hH hL.le hinc g (mul_pos hr hv).le
      (mul_nonneg hv.le hs)
    rw [hrad, hconst] at h
    convert h using 1
    congr 2
    field_simp
  have hsub : {ω | ∃ z ∈ box 0 R, ∃ w ∈ box 0 R, ‖z - w‖ ≤ δ ∧
      2 * (δ / a) * (blockConst d L r + s) < |H z ω - H w ω|} ⊆
      ⋃ g ∈ grid (0 : Space d) R δ,
        {ω | ∃ x ∈ closedBall g (r * δ),
          v * (blockConst d L r + s) < |H x ω - H g ω|} := by
    intro ω hω
    obtain ⟨z, hz, w, _, hzw, hlarge⟩ := hω
    obtain ⟨g, hg, x, hx, hxt⟩ := short_oscillation_grid_event
      (φ := fun x => H x ω) hδ hz hzw
      (t := v * (blockConst d L r + s)) (by simpa only [v, mul_assoc] using hlarge)
    exact mem_iUnion₂.2 ⟨g, hg, x, hx, hxt⟩
  calc
    _ ≤ P (⋃ g ∈ grid (0 : Space d) R δ,
        {ω | ∃ x ∈ closedBall g (r * δ),
          v * (blockConst d L r + s) < |H x ω - H g ω|}) := measure_mono hsub
    _ ≤ ∑ g ∈ grid (0 : Space d) R δ,
        P {ω | ∃ x ∈ closedBall g (r * δ),
          v * (blockConst d L r + s) < |H x ω - H g ω|} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _g ∈ grid (0 : Space d) R δ,
        ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * (r ^ 2 * L)))) :=
      Finset.sum_le_sum fun g _ => hblock g
    _ = ENNReal.ofReal ((grid (0 : Space d) R δ).card *
        (2 * Real.exp (-s ^ 2 / (2 * (r ^ 2 * L))))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (card_grid_le (0 : Space d) hR hδ) (by positivity))

private theorem grid_gaussian_log_threshold (d : ℕ) {R den ε : ℝ}
    (hR : 0 ≤ R) (hden : 0 < den) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ →
      (2 * R / δ + 1) ^ d *
        (2 * Real.exp (-(D * √(Real.log (2 + δ⁻¹))) ^ 2 / den)) ≤ ε := by
  let A : ℝ := (2 * R + 1) ^ d
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨T, hT, hsmall⟩ := exists_two_mul_exp_le
    (c := den / Real.log 2) (δ := ε / A) (div_pos hden hlog) (div_pos hε hA)
  let D : ℝ := √((d : ℝ) * den + T ^ 2)
  have hD : 0 < D := by dsimp [D]; exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hT])
  have hDsq : D ^ 2 = (d : ℝ) * den + T ^ 2 := by
    dsimp [D]
    exact Real.sq_sqrt (by positivity)
  refine ⟨D, hD, ?_⟩
  intro δ hδ
  let X : ℝ := 2 + δ⁻¹
  have hX : 0 < X := by dsimp [X]; positivity
  have hX2 : (2 : ℝ) ≤ X := by dsimp [X]; have := inv_pos.mpr hδ; linarith
  have hℓ : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hℓ0 : 0 ≤ Real.log X := hlog.le.trans hℓ
  have hN : 1 ≤ Real.log X / Real.log 2 := (le_div_iff₀ hlog).mpr (by simpa using hℓ)
  have hbase : 2 * R / δ + 1 ≤ (2 * R + 1) * X := by
    dsimp [X]
    rw [div_eq_mul_inv]
    have : 0 < δ⁻¹ := inv_pos.mpr hδ
    nlinarith
  have hcard : (2 * R / δ + 1) ^ d ≤ A * X ^ d := by
    simpa only [A, mul_pow] using pow_le_pow_left₀ (by positivity) hbase d
  have hpow : X ^ d = Real.exp ((d : ℝ) * Real.log X) := by
    rw [Real.exp_nat_mul, Real.exp_log hX]
  have hexp : X ^ d * (2 * Real.exp (-(D * √(Real.log X)) ^ 2 / den)) =
      2 * Real.exp (-(T ^ 2 * (Real.log X / Real.log 2) / (den / Real.log 2))) := by
    rw [hpow, mul_pow, Real.sq_sqrt hℓ0]
    calc
      Real.exp ((d : ℝ) * Real.log X) *
          (2 * Real.exp (-(D ^ 2 * Real.log X) / den)) =
          2 * Real.exp ((d : ℝ) * Real.log X + -(D ^ 2 * Real.log X) / den) := by
        rw [Real.exp_add]
        ring
      _ = _ := by
        congr 1
        rw [hDsq]
        field_simp
        <;> ring
  calc
    _ ≤ (A * X ^ d) * (2 * Real.exp (-(D * √(Real.log X)) ^ 2 / den)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = A * (2 * Real.exp (-(T ^ 2 * (Real.log X / Real.log 2) /
        (den / Real.log 2)))) := by rw [mul_assoc, hexp]
    _ ≤ A * (ε / A) :=
      mul_le_mul_of_nonneg_left (hsmall T le_rfl (Real.log X / Real.log 2) hN) hA.le
    _ = ε := by field_simp

/-- The sharp short-scale oscillation bound of SV-04.2 / Lemma 4.1. Constants
are uniform over cutoff depth and deterministic separation scale; the event
does not claim simultaneous control over all choices of `δ`. -/
theorem sharp_short_scale_oscillation_prob {d : ℕ} [NeZero d]
    (K : NoiseKernel d) (V : Set (Space d)) (hV : Bornology.IsBounded V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ m : ℕ, ∀ H : Space d → Ω → ℝ,
      IsBandVersion P W K.1 ((2 : ℝ) ^ m)⁻¹ 1 H →
      ∀ δ : ℝ, 0 < δ → δ ≤ ((2 : ℝ) ^ m)⁻¹ →
      P {ω | ∃ z ∈ V, ∃ w ∈ V, ‖z - w‖ ≤ δ ∧
        C * (2 : ℝ) ^ m * δ * √(Real.log (2 + δ⁻¹)) < |H z ω - H w ω|} ≤
        ENNReal.ofReal ε := by
  obtain ⟨R, hR, hVR⟩ := hV.exists_pos_norm_le
  obtain ⟨L₀, hL₀, hinc₀⟩ := exists_norm_bandVec_sub_sq_le K.2
  let L := L₀ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  let r : ℝ := 1 + √(d : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  let B := blockConst d L r
  have hB : 0 ≤ B := blockConst_nonneg d hr.le
  let den := 2 * (r ^ 2 * L)
  have hden : 0 < den := by dsimp [den]; positivity
  obtain ⟨D, hD, hsmall⟩ := grid_gaussian_log_threshold d hR.le hden hε
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hslog : 0 < √(Real.log (2 : ℝ)) := Real.sqrt_pos.mpr hlog
  let C := 2 * (B / √(Real.log 2) + D)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW m H hH δ hδ _hδle
  let a : ℝ := ((2 : ℝ) ^ m)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hinc : ∀ z w : Space d,
      ‖bandVec K.1 a 1 z - bandVec K.1 a 1 w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    refine (hinc₀ a ha 1 z w).trans ?_
    gcongr
    dsimp [L]
    linarith
  have hℓ : Real.log 2 ≤ Real.log (2 + δ⁻¹) :=
    Real.log_le_log (by norm_num) (by have := inv_pos.mpr hδ; linarith)
  have hℓ0 : 0 ≤ Real.log (2 + δ⁻¹) := hlog.le.trans hℓ
  have hB' : B ≤ (B / √(Real.log 2)) * √(Real.log (2 + δ⁻¹)) := by
    calc
      B = (B / √(Real.log 2)) * √(Real.log 2) := (div_mul_cancel₀ _ hslog.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hℓ) (div_nonneg hB hslog.le)
  have hscale : δ / a = (2 : ℝ) ^ m * δ := by dsimp [a]; rw [div_inv_eq_mul]; ring
  have hthreshold :
      2 * (δ / a) * (B + D * √(Real.log (2 + δ⁻¹))) ≤
        C * (2 : ℝ) ^ m * δ * √(Real.log (2 + δ⁻¹)) := by
    calc
      _ ≤ 2 * (δ / a) *
          ((B / √(Real.log 2)) * √(Real.log (2 + δ⁻¹)) +
            D * √(Real.log (2 + δ⁻¹))) :=
        mul_le_mul_of_nonneg_left (add_le_add hB' le_rfl) (by positivity)
      _ = _ := by rw [hscale]; dsimp [C]; ring
  have htail := sharp_short_oscillation_grid_tail
    (s := D * √(Real.log (2 + δ⁻¹))) hW ha hR.le hδ hL
    (mul_nonneg hD.le (Real.sqrt_nonneg _)) hH hinc
  have hVbox : V ⊆ box (0 : Space d) R := by
    intro z hz i
    simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using
      (PiLp.norm_apply_le z i).trans (hVR z hz)
  refine (measure_mono fun ω hω => ?_).trans
    (htail.trans (ENNReal.ofReal_le_ofReal (hsmall δ hδ)))
  obtain ⟨z, hz, w, hw, hzw, hlarge⟩ := hω
  exact ⟨z, hVbox hz, w, hVbox hw, hzw, hthreshold.trans_lt hlarge⟩

/-- The deterministic comparison giving the weaker oscillation threshold
also stated in Lemma 4.1, when the separation is below the cutoff. -/
theorem sharp_oscillation_threshold_le_weaker {m : ℕ} {δ C : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ ((2 : ℝ) ^ m)⁻¹) (hC : 0 ≤ C) :
    C * (2 : ℝ) ^ m * δ * √(Real.log (2 + δ⁻¹)) ≤
      C * √((2 : ℝ) ^ m * δ * Real.log (2 + δ⁻¹)) := by
  have hp : 0 < (2 : ℝ) ^ m := by positivity
  have hx : (2 : ℝ) ^ m * δ ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ := mul_le_mul_of_nonneg_left hδle hp.le
      _ = 1 := mul_inv_cancel₀ hp.ne'
  have hx0 : 0 ≤ (2 : ℝ) ^ m * δ := by positivity
  have hsx : (2 : ℝ) ^ m * δ ≤ √((2 : ℝ) ^ m * δ) := by
    have := Real.sq_sqrt hx0
    have := Real.sqrt_nonneg ((2 : ℝ) ^ m * δ)
    nlinarith
  rw [Real.sqrt_mul hx0]
  calc
    _ = C * ((2 : ℝ) ^ m * δ) * √(Real.log (2 + δ⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx hC)
      (Real.sqrt_nonneg _)
    _ = _ := by ring

#print axioms sharp_short_oscillation_grid_tail
#print axioms sharp_short_scale_oscillation_prob
#print axioms sharp_oscillation_threshold_le_weaker

end PositiveQMetric
