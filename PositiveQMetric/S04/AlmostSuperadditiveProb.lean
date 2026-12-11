import PositiveQMetric.S04.AlmostSuperadditive
import PositiveQMetric.S04.AlmostSuperadditiveScale

/-!
# SV-04.8: almost superadditivity of the sharp crossing log medians, (4.9)

Proposition 4.4, display (4.9), paper p. 20, source text lines 1040–1074.
For all positive integers `m,n`,
`a_{m+n} ≥ a_m + a_n - C √((m+n) log(m+n+2)) ≥ a_m + a_n - C' (m+n)^{2/3}`,
where `a_n = log ĉ_n` is the log lower median of the sharp reference crossing
`T_n = D_n(B̄₁, S₂; B̄₂)`.

The proof intersects four events of probability at least `0.99`:
(i) SV-04.7's bound `C₁(j+1)^d` on radius-three bad fine-shell components;
(ii) the SV-04.2 short-scale oscillation bound for `H_m`;
(iii) the SV-04.2 intermediate band bound for `H_j - H_m`;
(iv) the SV-04.3 lower crossing window for `T_m`.
On the intersection the deterministic erasure inequality `crossing_log_erasure`
(SV-04.6) gives a lower bound for `log T_N`; since the intersection has
probability `> 1/2`, the lower median obeys it too. SV-04.4 replaces `a_ℓ` by
`a_n`. The intermediate gap is `k = 2h`, `h = almostSuperadditiveHalfGap`, of
logarithmic size (the dimension-dependent coefficient replacing the source's
eight is the blueprint's internal choice). No point exponent, `Q_a > 0`, or
normalizer comparison is used.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)

namespace PositiveQMetric

/-- One-sided lower-quantile bound: a small lower tail below `lo` forces the
lower `p`-quantile to be at least `lo`. -/
theorem le_lowerQuantile_of_measure_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → ℝ} (hD : AEMeasurable D P)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) {lo : ℝ}
    (hbad : P {ω | D ω < lo} < p) :
    lo ≤ LQGMetric.lowerQuantile (P.map D) p := by
  by_contra hlt
  push Not at hlt
  have hq := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := P.map D) hp0 hp1).2
    (le_refl (LQGMetric.lowerQuantile (P.map D) p))
  rw [Measure.map_apply_of_aemeasurable hD measurableSet_Iic] at hq
  have hsub : D ⁻¹' Iic (LQGMetric.lowerQuantile (P.map D) p) ⊆ {ω | D ω < lo} :=
    fun ω hω => lt_of_le_of_lt hω hlt
  exact absurd (hq.trans (measure_mono hsub)) (not_le.mpr hbad)

/-- The library's dyadic realization is exactly a coherent family of the
shared sharp versions `IsSharpVersion` of F-0. -/
theorem isSharpVersion_of_dyadicRealization {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) (n : ℕ) :
    IsSharpVersion P W K (n : ℝ≥0) (Y n) := by
  have h := hY.band n
  simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow] using h

theorem bandVersion_of_dyadicRealization {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) (n : ℕ) :
    IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (Y n) := by
  simpa only [inv_pow] using hY.band n

/-- A mesh center relevant to `B̄₂` at mesh `2⁻ʲ` lies in the inspection box
of SV-04.7 with physical radius `3`. -/
theorem relevant_center_mem_boxF {d : ℕ} (j : ℕ) {z : Zd d}
    (hz : S04.RelevantMeshCenter (cbox (0 : Space d) 2) ((2 : ℝ)⁻¹ ^ j) z) :
    z ∈ boxF 0 (3 * 2 ^ j) := by
  obtain ⟨p, hp, hpz⟩ := hz
  rw [mem_boxF]
  intro i
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpi : |p i| ≤ 2 := by simpa using hp i
  have hzi := hpz i
  simp only [latPt] at hzi
  change |p i - (2 : ℝ)⁻¹ ^ j * (z i : ℝ)| ≤ (2 : ℝ)⁻¹ ^ j / 2 at hzi
  have hbound : (2 : ℝ)⁻¹ ^ j * |(z i : ℝ)| ≤ 3 := by
    have h1 : |(2 : ℝ)⁻¹ ^ j * (z i : ℝ)| ≤ |p i| + (2 : ℝ)⁻¹ ^ j / 2 := by
      have := abs_sub_abs_le_abs_sub ((2 : ℝ)⁻¹ ^ j * (z i : ℝ)) (p i)
      rw [abs_sub_comm] at hzi
      linarith [abs_sub_comm ((2 : ℝ)⁻¹ ^ j * (z i : ℝ)) (p i)]
    rw [abs_mul, abs_of_pos hr] at h1
    linarith
  have h2 : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have hz' : |(z i : ℝ)| ≤ 3 * (2 : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity)
    rw [← mul_assoc, h2, one_mul] at this
    linarith
  simp only [Pi.zero_apply, sub_zero]
  have : ((|z i| : ℤ) : ℝ) ≤ ((3 * 2 ^ j : ℕ) : ℝ) := by
    push_cast
    exact hz'
  exact_mod_cast this

/-- `log x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.sqrt_eq_rpow]
  calc Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) := h
    _ = 2 * x ^ (1 / 2 : ℝ) := by ring

/-- A relevant mesh center of `B̄₂` and every small cube around it lie in `B̄₃`. -/
theorem relevant_center_cube_subset {d : ℕ} {r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hρ : ρ ≤ 1 / 2) {z : Zd d}
    (hz : S04.RelevantMeshCenter (cbox (0 : Space d) 2) r z) :
    latPt r z ∈ cbox (0 : Space d) 3 ∧ cbox (latPt r z) ρ ⊆ cbox (0 : Space d) 3 := by
  obtain ⟨p, hp, hpz⟩ := hz
  have hc : ∀ i, |latPt r z i| ≤ 5 / 2 := by
    intro i
    have hpi : |p i| ≤ 2 := by simpa using hp i
    have h1 := abs_le.mp hpi
    have h2 := abs_le.mp (hpz i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun i => by simpa using (hc i).trans (by norm_num), fun u hu i => ?_⟩
  have h1 := abs_le.mp (hc i)
  have h2 := abs_le.mp (hu i)
  have : |u i| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using this

theorem sqrt_one_le_sqrt_mul_log {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.log ((N : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  apply Real.sqrt_le_sqrt
  calc (1 : ℝ) ≤ 2 * 1 := by norm_num
    _ ≤ (N : ℝ) * Real.log ((N : ℝ) + 2) := mul_le_mul hN' hlog (by norm_num) (by linarith)

theorem sqrt_succ_le_sqrt_mul_log {N i : ℕ} (hN : 2 ≤ N) (hi : i ≤ N) :
    Real.sqrt ((i : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hlog : 1 ≤ Real.log ((N : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  have : (N : ℝ) ≤ (N : ℝ) * Real.log ((N : ℝ) + 2) := le_mul_of_one_le_right (by linarith) hlog
  linarith

theorem sqrt_gap_le_sqrt_mul_log {N i k : ℕ} {B : ℝ} (hN : 2 ≤ N) (hi : i ≤ N)
    (hk : (k : ℝ) ≤ B * Real.log ((N : ℝ) + 2)) :
    Real.sqrt ((k : ℝ) * ((i : ℝ) + 1)) ≤
      Real.sqrt (2 * B) * Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hlog : 1 ≤ Real.log ((N : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hB : 0 ≤ B * Real.log ((N : ℝ) + 2) := (Nat.cast_nonneg k).trans hk
  have hB0 : 0 ≤ B := by
    by_contra hneg
    push Not at hneg
    have : B * Real.log ((N : ℝ) + 2) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hiN : (i : ℝ) + 1 ≤ 2 * N := by linarith
  calc (k : ℝ) * ((i : ℝ) + 1) ≤ B * Real.log ((N : ℝ) + 2) * (2 * N) :=
        mul_le_mul hk hiN (by positivity) hB
    _ = 2 * B * ((N : ℝ) * Real.log ((N : ℝ) + 2)) := by ring

theorem log_component_le_sqrt_mul_log {d N : ℕ} (hN : 2 ≤ N) {C L : ℝ} (hC : 0 < C)
    (hL0 : 0 ≤ L) (hL : L + 1 ≤ C * ((N : ℝ) + 1) ^ d) {a : ℝ} (ha : 0 < a) :
    Real.log (a * (L + 1)) ≤ Real.log (a * C) +
      2 * Real.sqrt 2 * d * Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2)) := by
  have hpos2 : (0 : ℝ) < ((N : ℝ) + 1) ^ d := by positivity
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * (Real.sqrt 2 *
      Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2))) :=
    (log_le_two_mul_sqrt (by positivity)).trans
      (mul_le_mul_of_nonneg_left (sqrt_succ_le_sqrt_mul_log hN le_rfl) (by norm_num))
  calc Real.log (a * (L + 1)) ≤ Real.log (a * C * ((N : ℝ) + 1) ^ d) := by
        apply Real.log_le_log (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hL ha.le
    _ = Real.log (a * C) + d * Real.log ((N : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hpos2.ne', Real.log_pow]
    _ ≤ Real.log (a * C) + d * (2 * (Real.sqrt 2 *
          Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2)))) := by
        gcongr
    _ = _ := by ring

/-- Pure arithmetic of the scale choice in SV-04.8. Here `C₁'` stands for
`C₁+1`, `L` for the component bound, `r = 2⁻ʲ`, `δ = 8√d (L+1) r`. -/
theorem superadd_scale_numerics {d : ℕ} (hd : 1 ≤ d) {ξ Cosc C₁' : ℝ} (hξ : 0 < ξ)
    (hCosc : 0 < Cosc) (hC₁' : 1 ≤ C₁') {m h j N : ℕ} (hh0 : 0 < h)
    (hj : j = m + 2 * h) (hjN : j ≤ N) {L : ℝ} (hL0 : 0 ≤ L)
    (hLle : L + 1 ≤ C₁' * ((N : ℝ) + 1) ^ d)
    (hX : (16 * Real.sqrt d * (1 + ξ * Cosc) + 12) *
      (C₁' * ((N : ℝ) + 1) ^ d * (2 : ℝ)⁻¹ ^ h) ≤ 1)
    (hY : (2 : ℝ)⁻¹ ^ h * Real.sqrt (((N : ℝ) + 2) * Real.log 2) ≤ 1) :
    6 * (L + 1) * (2 : ℝ)⁻¹ ^ j < 1 ∧
    8 * (L + 1) * (2 : ℝ)⁻¹ ^ j ≤ 1 / 2 ∧
    8 * Real.sqrt d * (L + 1) * (2 : ℝ)⁻¹ ^ j ≤ ((2 : ℝ) ^ m)⁻¹ ∧
    (2 : ℝ)⁻¹ ^ j ≤ 8 * Real.sqrt d * (L + 1) * (2 : ℝ)⁻¹ ^ j ∧
    ξ * (Cosc * (2 : ℝ) ^ m * (8 * Real.sqrt d * (L + 1) * (2 : ℝ)⁻¹ ^ j) *
      Real.sqrt (Real.log (2 + (8 * Real.sqrt d * (L + 1) * (2 : ℝ)⁻¹ ^ j)⁻¹))) ≤ 1 := by
  set q : ℝ := (2 : ℝ)⁻¹ ^ h with hq
  set rm : ℝ := (2 : ℝ)⁻¹ ^ m with hrm
  set X : ℝ := C₁' * ((N : ℝ) + 1) ^ d * q with hXdef
  have hq0 : 0 < q := by positivity
  have hrm0 : 0 < rm := by positivity
  have hq12 : q ≤ 1 / 2 := by
    have : (2 : ℝ)⁻¹ ^ h ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hh0
    simpa [hq] using this
  have hrm1 : rm ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : (2 : ℝ)⁻¹ ^ j = rm * q * q := by
    rw [hj, two_mul, pow_add, pow_add, hrm, hq, mul_assoc]
  have hsqd : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hLr : (L + 1) * (2 : ℝ)⁻¹ ^ j ≤ X * q * rm := by
    rw [hr, hXdef]
    have := mul_le_mul_of_nonneg_right hLle (show 0 ≤ rm * q * q by positivity)
    calc (L + 1) * (rm * q * q) ≤ C₁' * ((N : ℝ) + 1) ^ d * (rm * q * q) := this
      _ = C₁' * ((N : ℝ) + 1) ^ d * q * q * rm := by ring
  have hXq : X * q * rm ≤ X / 2 := by
    have : q * rm ≤ 1 / 2 := by
      calc q * rm ≤ 1 / 2 * 1 := mul_le_mul hq12 hrm1 hrm0.le (by norm_num)
        _ = 1 / 2 := by norm_num
    calc X * q * rm = X * (q * rm) := by ring
      _ ≤ X * (1 / 2) := mul_le_mul_of_nonneg_left this hX0
      _ = X / 2 := by ring
  have hbig0 : 16 * Real.sqrt d ≤ 16 * Real.sqrt d * (1 + ξ * Cosc) + 12 := by
    have : 0 ≤ 16 * Real.sqrt d * (ξ * Cosc) := by positivity
    nlinarith
  have hX16 : 16 * Real.sqrt d * X ≤ 1 :=
    (mul_le_mul_of_nonneg_right hbig0 hX0).trans hX
  have hX12 : 12 * X ≤ 1 := by
    have : (12 : ℝ) ≤ 16 * Real.sqrt d * (1 + ξ * Cosc) + 12 := by
      have : 0 ≤ 16 * Real.sqrt d * (1 + ξ * Cosc) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right this hX0).trans hX
  have hX16' : 16 * X ≤ 1 := by
    have : 16 * X ≤ 16 * Real.sqrt d * X := by nlinarith
    linarith
  have hξX : ξ * Cosc * 8 * Real.sqrt d * X ≤ 1 := by
    have : ξ * Cosc * 8 * Real.sqrt d ≤ 16 * Real.sqrt d * (1 + ξ * Cosc) + 12 := by
      have : 0 ≤ ξ * Cosc := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_right this hX0).trans hX
  set r : ℝ := (2 : ℝ)⁻¹ ^ j with hrdef
  have hr0 : 0 < r := by rw [hrdef]; positivity
  set δ : ℝ := 8 * Real.sqrt d * (L + 1) * r with hδdef
  have hδ8 : δ = 8 * Real.sqrt d * ((L + 1) * r) := by rw [hδdef]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 6 * (L + 1) * r = 6 * ((L + 1) * r) := by ring
      _ ≤ 6 * (X / 2) := by linarith
      _ < 1 := by linarith
  · calc 8 * (L + 1) * r = 8 * ((L + 1) * r) := by ring
      _ ≤ 8 * (X / 2) := by linarith
      _ ≤ 1 / 2 := by linarith
  · rw [← inv_pow, hδ8]
    calc 8 * Real.sqrt d * ((L + 1) * r) ≤ 8 * Real.sqrt d * (X * q * rm) :=
          mul_le_mul_of_nonneg_left hLr (by positivity)
      _ = (8 * Real.sqrt d * X) * q * rm := by ring
      _ ≤ 1 * 1 * rm := by
          apply mul_le_mul_of_nonneg_right _ hrm0.le
          apply mul_le_mul (by linarith) (by linarith) hq0.le (by norm_num)
      _ = rm := by ring
  · have : 1 ≤ 8 * Real.sqrt d * (L + 1) := by nlinarith
    calc r = 1 * r := by ring
      _ ≤ 8 * Real.sqrt d * (L + 1) * r := mul_le_mul_of_nonneg_right this hr0.le
  · have hδr : r ≤ δ := by
      have : 1 ≤ 8 * Real.sqrt d * (L + 1) := by nlinarith
      calc r = 1 * r := by ring
        _ ≤ δ := by rw [hδdef]; exact mul_le_mul_of_nonneg_right this hr0.le
    have hδpos : 0 < δ := lt_of_lt_of_le hr0 hδr
    have hδlog : Real.log (2 + δ⁻¹) ≤ ((N : ℝ) + 2) * Real.log 2 := by
      have hinv : δ⁻¹ ≤ (2 : ℝ) ^ j := by
        have : δ⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hδr
        simpa [hrdef, inv_pow] using this
      have h2 : 2 + δ⁻¹ ≤ (2 : ℝ) ^ (N + 2) := by
        have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hjN
        have h4 : (2 : ℝ) ^ (N + 2) = 4 * (2 : ℝ) ^ N := by rw [pow_add]; ring
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
        linarith
      calc Real.log (2 + δ⁻¹) ≤ Real.log ((2 : ℝ) ^ (N + 2)) :=
            Real.log_le_log (by positivity) h2
        _ = ((N : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have h2m : (2 : ℝ) ^ m * δ ≤ 8 * Real.sqrt d * X * q := by
      have he : (2 : ℝ) ^ m * rm = 1 := by rw [hrm, ← mul_pow]; norm_num
      rw [hδ8]
      calc (2 : ℝ) ^ m * (8 * Real.sqrt d * ((L + 1) * r))
          ≤ (2 : ℝ) ^ m * (8 * Real.sqrt d * (X * q * rm)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hLr (by positivity)
        _ = 8 * Real.sqrt d * X * q * ((2 : ℝ) ^ m * rm) := by ring
        _ = 8 * Real.sqrt d * X * q := by rw [he, mul_one]
    have hsq : Real.sqrt (Real.log (2 + δ⁻¹)) ≤ Real.sqrt (((N : ℝ) + 2) * Real.log 2) :=
      Real.sqrt_le_sqrt hδlog
    calc ξ * (Cosc * (2 : ℝ) ^ m * δ * Real.sqrt (Real.log (2 + δ⁻¹)))
        = ξ * Cosc * ((2 : ℝ) ^ m * δ) * Real.sqrt (Real.log (2 + δ⁻¹)) := by ring
      _ ≤ ξ * Cosc * (8 * Real.sqrt d * X * q) *
          Real.sqrt (((N : ℝ) + 2) * Real.log 2) := by
        gcongr
      _ = (ξ * Cosc * 8 * Real.sqrt d * X) *
          (q * Real.sqrt (((N : ℝ) + 2) * Real.log 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hξX hY (by positivity) (by norm_num)
      _ = 1 := by norm_num

/-- The large-depth step of (4.9): for `m ≤ n` and `N = m+n` beyond a fixed
threshold, the crossing log medians satisfy the logarithmic-error bound. -/
theorem crossingLogMedian_superadd_large {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ m n : ℕ, m ≤ n → N₀ ≤ m + n →
      crossingLogMedian P ξ Y m + crossingLogMedian P ξ Y n -
          C * Real.sqrt (((m + n : ℕ) : ℝ) * Real.log (((m + n : ℕ) : ℝ) + 2)) ≤
        crossingLogMedian P ξ Y (m + n) := by
  haveI : NeZero d := ⟨by omega⟩
  -- (i) bad components
  obtain ⟨A, hA, C₁, hC₁, hbadc⟩ := fine_shell_bad_components hd K hξ 3
  -- (ii) oscillation of the coarse field on a fixed bounded region
  let V : Set (Space d) := cbox (0 : Space d) 3
  have hVb : Bornology.IsBounded V := (isCompact_cbox (0 : Space d) 3).isBounded
  obtain ⟨Cosc, hCosc, hosc⟩ :=
    sharp_short_scale_oscillation_prob K V hVb (ε := 1 / 100) (by norm_num)
  -- (iii) intermediate band
  obtain ⟨Cb, hCb, hband⟩ := sharp_cutoff_difference_prob K (cbox (0 : Space d) 2)
    (isCompact_cbox (0 : Space d) 2).isBounded (ε := 1 / 100) (by norm_num)
  -- (iv) coarse crossing window
  obtain ⟨Ct, hCt, htail⟩ := log_crossing_median_tail hd K hξ
  let t₀ : ℝ := Real.sqrt (Ct * Real.log (100 * Ct + 1))
  have hlog100 : 0 ≤ Real.log (100 * Ct + 1) := Real.log_nonneg (by linarith)
  -- SV-04.4 short shift for the crossing median
  obtain ⟨Cs, hCs, hshift⟩ := sharp_crossing_quantile_short_shift hd K hξ
    (q := 1 / 2) (by norm_num) (by norm_num)
  -- scale choice
  let Cbig : ℝ := 16 * Real.sqrt d * (1 + ξ * Cosc) + 12
  have hCbig : 12 ≤ Cbig := by
    dsimp [Cbig]; have : 0 ≤ 16 * Real.sqrt d * (1 + ξ * Cosc) := by positivity
    linarith
  let Cscale : ℝ := Cbig * ((C₁ : ℝ) + 1)
  have hCscale : 0 < Cscale := by dsimp [Cscale]; positivity
  obtain ⟨Kh, B, hB, N₀, hN₀, hscale⟩ := exists_almostSuperadditive_scale d hCscale
  -- final error constant
  let c₀ : ℝ := Real.log (12 * Real.sqrt d * ((C₁ : ℝ) + 1))
  have hc₀ : 0 ≤ c₀ := Real.log_nonneg (by
    have : (1 : ℝ) ≤ Real.sqrt d := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
    have : (1 : ℝ) ≤ (C₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C₁]
    nlinarith)
  let Cfin : ℝ := t₀ * Real.sqrt 2 + A * Real.sqrt 2 + 2 + c₀ + 2 * Real.sqrt 2 * d +
    ξ * Cb * Real.sqrt (2 * B) + Cs * Real.sqrt (2 * B)
  have hCfin : 0 < Cfin := by dsimp [Cfin, t₀]; positivity
  refine ⟨Cfin, hCfin, N₀, hN₀, ?_⟩
  intro Ω _ P W Y hY m n hmn hN
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hsharp := isSharpVersion_of_dyadicRealization hY
  have hbandv := bandVersion_of_dyadicRealization hY
  set N := m + n with hNdef
  obtain ⟨hh0, hh1, hhB, hhX, hhY⟩ := hscale N hN
  set h := almostSuperadditiveHalfGap d Kh N with hhdef
  set k := 2 * h with hkdef
  set j := m + k with hjdef
  set ℓ := n - k with hℓdef
  have hkn : k < n := by
    have : 2 * h < N / 2 := hh1
    omega
  have hjN : j < N := by omega
  have hNj : N - j = ℓ := by omega
  have hℓ : 0 < ℓ := by omega
  have hjm : j - m = k := by omega
  have hN2 : 2 ≤ N := hN₀.trans hN
  -- abbreviations
  let r : ℝ := (2 : ℝ)⁻¹ ^ j
  have hr : 0 < r := by positivity
  let L : ℕ := C₁ * (j + 1) ^ d
  let ĉℓ : ℝ := crossingMedian P ξ Y ℓ
  have hĉℓ : 0 < ĉℓ := crossingQuantile_pos hd P ξ Y ℓ (hbandv ℓ).continuous
    (hbandv ℓ).measurable (by norm_num) (by norm_num)
  let T : ℝ := ĉℓ * Real.exp (-A * Real.sqrt ((ℓ : ℝ) + 1))
  have hT : 0 < T := by positivity
  -- numerical consequences of the scale choice
  have hLle : ((L : ℝ) + 1) ≤ ((C₁ : ℝ) + 1) * ((N : ℝ) + 1) ^ d := by
    have hj1 : ((j : ℝ) + 1) ^ d ≤ ((N : ℝ) + 1) ^ d := by
      gcongr
    have h1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
    have : (L : ℝ) = (C₁ : ℝ) * ((j : ℝ) + 1) ^ d := by dsimp [L]; push_cast; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg (α := ℝ) C₁)]
  have hX : Cbig * (((C₁ : ℝ) + 1) * ((N : ℝ) + 1) ^ d * (2 : ℝ)⁻¹ ^ h) ≤ 1 := by
    have := hhX
    dsimp only [Cscale] at this
    calc Cbig * (((C₁ : ℝ) + 1) * ((N : ℝ) + 1) ^ d * (2 : ℝ)⁻¹ ^ h) =
        Cbig * ((C₁ : ℝ) + 1) * ((N : ℝ) + 1) ^ d * (2 : ℝ)⁻¹ ^ h := by ring
      _ ≤ 1 := this
  have hYle : (2 : ℝ)⁻¹ ^ h * Real.sqrt (((N : ℝ) + 2) * Real.log 2) ≤ 1 := by
    have h1 : 1 ≤ Cscale := by
      dsimp only [Cscale]
      have : (1 : ℝ) ≤ (C₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C₁]
      calc (1 : ℝ) ≤ 12 * 1 := by norm_num
        _ ≤ Cbig * ((C₁ : ℝ) + 1) := mul_le_mul hCbig this (by norm_num) (by linarith)
    have h2 : 0 ≤ (2 : ℝ)⁻¹ ^ h * Real.sqrt (((N : ℝ) + 2) * Real.log 2) := by positivity
    calc (2 : ℝ)⁻¹ ^ h * Real.sqrt (((N : ℝ) + 2) * Real.log 2)
        ≤ Cscale * ((2 : ℝ)⁻¹ ^ h * Real.sqrt (((N : ℝ) + 2) * Real.log 2)) :=
          le_mul_of_one_le_left h2 h1
      _ = Cscale * (2 : ℝ)⁻¹ ^ h * Real.sqrt (((N : ℝ) + 2) * Real.log 2) := by ring
      _ ≤ 1 := hhY
  obtain ⟨hsep, h8, hδm, hδr, hoscthr⟩ := superadd_scale_numerics (d := d) (by omega) hξ hCosc
    (C₁' := (C₁ : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) C₁]) hh0
    (show j = m + 2 * h by omega) hjN.le (Nat.cast_nonneg (α := ℝ) L) hLle hX hYle
  set δ : ℝ := 8 * Real.sqrt d * ((L : ℝ) + 1) * r with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  -- the four bad sets
  obtain ⟨G1, hG1m, hG1, hG1good⟩ := hbadc hY N j hjN
  let E2 : Set Ω := {ω | ∃ z ∈ V, ∃ w ∈ V, ‖z - w‖ ≤ δ ∧
    Cosc * (2 : ℝ) ^ m * δ * √(Real.log (2 + δ⁻¹)) < |Y m z ω - Y m w ω|}
  have hE2 : P E2 ≤ ENNReal.ofReal (1 / 100) :=
    hosc hW m (Y m) (hbandv m) δ hδpos hδm
  let B₀ : ℝ := Cb * √(((j - m : ℕ) : ℝ) * ((j : ℝ) + 1))
  let E3 : Set Ω := {ω | ∃ z ∈ cbox (0 : Space d) 2, B₀ < |Y j z ω - Y m z ω|}
  have hE3 : P E3 ≤ ENNReal.ofReal (1 / 100) :=
    hband hW Y hsharp m j (by omega)
  let tm : ℝ := t₀ * Real.sqrt ((m : ℝ) + 1)
  let E4 : Set Ω := {ω | tm < |Real.log (crossingDistance ξ Y m ω) - crossingLogMedian P ξ Y m|}
  have hE4 : P E4 ≤ ENNReal.ofReal (1 / 100) := by
    refine (htail hW Y hbandv m tm (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hexp : -tm ^ 2 / (Ct * ((m : ℝ) + 1)) = -Real.log (100 * Ct + 1) := by
      dsimp only [tm, t₀]
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm1.le]
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  -- deterministic lower bound on the good set
  let x : ℝ := crossingLogMedian P ξ Y m - tm + (crossingLogMedian P ξ Y ℓ -
    A * Real.sqrt ((ℓ : ℝ) + 1)) - 2 - Real.log (12 * Real.sqrt d * ((L : ℝ) + 1)) - ξ * B₀
  have hgood : ∀ ω, ω ∈ G1 → ω ∉ E2 → ω ∉ E3 → ω ∉ E4 →
      x ≤ Real.log (crossingDistance ξ Y N ω) := by
    intro ω h1 h2 h3 h4
    have hcm := (hbandv m).continuous ω
    have hcj := (hbandv j).continuous ω
    have hcN := (hbandv N).continuous ω
    have herase := S04.crossing_log_erasure hd hξ (fun z => Y m z ω)
      (fun z => Y N z ω - Y j z ω) (fun z => Y j z ω - Y m z ω) hcm (hcN.sub hcj)
      (hcj.sub hcm) r T B₀ L hr hT (fun v => ω ∈ fineSharpShellBad P ξ Y A 3 N j v)
      (hG1good ω h1) ?shell ?osc ?mid hsep
    case shell =>
      intro z hz hzg
      have hbox := relevant_center_mem_boxF j hz
      by_contra hlt
      push Not at hlt
      apply hzg
      refine ⟨hbox, ?_⟩
      have he : r * T = (2 : ℝ)⁻¹ ^ j * crossingMedian P ξ Y (N - j) *
          Real.exp (-A * Real.sqrt (((N - j : ℕ) : ℝ) + 1)) := by
        dsimp only [r, T, ĉℓ]; rw [hNj]; ring
      rw [← he]
      exact hlt
    case osc =>
      intro z hz u hu
      obtain ⟨p, hp, hpz⟩ := hz
      have hcube := relevant_center_cube_subset (ρ := 8 * ((L : ℝ) + 1) * r) hr.le
        (pow_le_one₀ (by norm_num) (by norm_num)) h8 ⟨p, hp, hpz⟩
      have hcV : latPt r z ∈ V := hcube.1
      have huV : u ∈ V := hcube.2 hu
      have hdist : ‖u - latPt r z‖ ≤ δ := by
        have hmax : ∀ i, |(u - latPt r z) i| ≤ 8 * ((L : ℝ) + 1) * r := by
          intro i; simpa using hu i
        have := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := u) (y := latPt r z)
          (s := 8 * ((L : ℝ) + 1) * r) (by simpa using hmax)
        dsimp only [δ]
        calc ‖u - latPt r z‖ ≤ Real.sqrt d * (8 * ((L : ℝ) + 1) * r) := this
          _ = 8 * Real.sqrt d * ((L : ℝ) + 1) * r := by ring
      have hnot : ¬ (Cosc * (2 : ℝ) ^ m * δ * √(Real.log (2 + δ⁻¹)) <
          |Y m u ω - Y m (latPt r z) ω|) := fun hlt => h2 ⟨u, huV, latPt r z, hcV, hdist, hlt⟩
      push Not at hnot
      have : |ξ * Y m u ω - ξ * Y m (latPt r z) ω| =
          ξ * |Y m u ω - Y m (latPt r z) ω| := by
        rw [← mul_sub, abs_mul, abs_of_pos hξ]
      rw [this]
      calc ξ * |Y m u ω - Y m (latPt r z) ω| ≤
          ξ * (Cosc * (2 : ℝ) ^ m * δ * √(Real.log (2 + δ⁻¹))) :=
            mul_le_mul_of_nonneg_left hnot hξ.le
        _ ≤ 1 := hoscthr
    case mid =>
      intro z hz
      by_contra hlt
      push Not at hlt
      exact h3 ⟨z, hz, hlt⟩
    have hsum : (fun z => Y m z ω + (Y j z ω - Y m z ω) + (Y N z ω - Y j z ω)) =
        fun z => Y N z ω := by funext z; ring
    rw [hsum] at herase
    have hTm : crossingLogMedian P ξ Y m - tm ≤ Real.log (acrossDist ξ (fun z => Y m z ω) 0 2 1) := by
      have : ¬ tm < |Real.log (crossingDistance ξ Y m ω) - crossingLogMedian P ξ Y m| := h4
      push Not at this
      have := (abs_le.mp this).1
      change crossingLogMedian P ξ Y m - tm ≤ Real.log (crossingDistance ξ Y m ω)
      linarith
    have hlogT : Real.log T = crossingLogMedian P ξ Y ℓ - A * Real.sqrt ((ℓ : ℝ) + 1) := by
      dsimp only [T, ĉℓ]
      rw [Real.log_mul hĉℓ.ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [crossingLogMedian]
      ring
    change x ≤ Real.log (acrossDist ξ (fun z => Y N z ω) 0 2 1)
    dsimp only [x]
    rw [← hlogT]
    linarith
  -- probability of the good set
  have hbadset : {ω | crossingDistance ξ Y N ω < Real.exp x} ⊆ G1ᶜ ∪ E2 ∪ E3 ∪ E4 := by
    intro ω hω
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    have := hgood ω h1 h2 h3 h4
    have hpos := crossingDistance_pos hd ξ Y N ω ((hbandv N).continuous ω)
    have := Real.exp_le_exp.mpr this
    rw [Real.exp_log hpos] at this
    exact absurd hω (not_lt.mpr this)
  have hG1c : P G1ᶜ ≤ ENNReal.ofReal (1 / 100) := by
    rw [measure_compl hG1m (measure_ne_top _ _), measure_univ]
    have hsum : ENNReal.ofReal (99 / 100 : ℝ) + ENNReal.ofReal (1 / 100 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    calc 1 - P G1 ≤ 1 - ENNReal.ofReal (99 / 100 : ℝ) := tsub_le_tsub_left hG1 1
      _ = ENNReal.ofReal (1 / 100 : ℝ) := by
        rw [← hsum, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have hprob : P {ω | crossingDistance ξ Y N ω < Real.exp x} < ENNReal.ofReal (1 / 2 : ℝ) := by
    calc P {ω | crossingDistance ξ Y N ω < Real.exp x}
        ≤ P (G1ᶜ ∪ E2 ∪ E3 ∪ E4) := measure_mono hbadset
      _ ≤ P G1ᶜ + P E2 + P E3 + P E4 := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100) +
          ENNReal.ofReal (1 / 100) := by gcongr
      _ = ENNReal.ofReal (4 / 100) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      _ < ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
  have hmedN : Real.exp x ≤ crossingMedian P ξ Y N :=
    le_lowerQuantile_of_measure_lt
      (measurable_crossingDistance ξ Y N (hbandv N).continuous (hbandv N).measurable).aemeasurable
      (ENNReal.ofReal_pos.mpr (by norm_num)) (ENNReal.ofReal_lt_one.mpr (by norm_num)) hprob
  have haN : x ≤ crossingLogMedian P ξ Y N := by
    have := Real.log_le_log (Real.exp_pos x) hmedN
    rwa [Real.log_exp] at this
  -- SV-04.4 replaces `a_ℓ` by `a_n`
  have hsh := hshift hW Y hsharp ℓ n (by omega)
  have hnl : n - ℓ = k := by omega
  rw [hnl] at hsh
  change |crossingLogMedian P ξ Y n - crossingLogMedian P ξ Y ℓ| ≤ _ at hsh
  have haℓ := (abs_le.mp hsh).2
  -- error estimate
  set s : ℝ := Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 2)) with hsdef
  have hs1 : 1 ≤ s := sqrt_one_le_sqrt_mul_log hN2
  have hsqrt_m : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt 2 * s :=
    sqrt_succ_le_sqrt_mul_log hN2 (by omega)
  have hsqrt_ℓ : Real.sqrt ((ℓ : ℝ) + 1) ≤ Real.sqrt 2 * s :=
    sqrt_succ_le_sqrt_mul_log hN2 (by omega)
  have hkB : (k : ℝ) ≤ B * Real.log ((N : ℝ) + 2) := by
    have := hhB; push_cast at this ⊢; linarith
  have hsqrt_k : ∀ i : ℕ, i ≤ N → Real.sqrt ((k : ℝ) * ((i : ℝ) + 1)) ≤
      Real.sqrt (2 * B) * s := fun i hi => sqrt_gap_le_sqrt_mul_log hN2 hi hkB
  have hB₀ : B₀ ≤ Cb * (Real.sqrt (2 * B) * s) := by
    dsimp only [B₀]
    rw [hjm]
    exact mul_le_mul_of_nonneg_left (hsqrt_k j hjN.le) hCb.le
  have hlogL : Real.log (12 * Real.sqrt d * ((L : ℝ) + 1)) ≤ c₀ + 2 * Real.sqrt 2 * d * s := by
    have := log_component_le_sqrt_mul_log (d := d) hN2 (C := (C₁ : ℝ) + 1) (by positivity)
      (Nat.cast_nonneg (α := ℝ) L) hLle (a := 12 * Real.sqrt d) (by positivity)
    simpa only [c₀, mul_assoc] using this
  have htm : tm ≤ t₀ * (Real.sqrt 2 * s) :=
    mul_le_mul_of_nonneg_left hsqrt_m (Real.sqrt_nonneg _)
  have hcs : Cs * Real.sqrt ((k : ℝ) * ((n : ℝ) + 1)) ≤ Cs * (Real.sqrt (2 * B) * s) :=
    mul_le_mul_of_nonneg_left (hsqrt_k n (by omega)) hCs.le
  have hAℓ : A * Real.sqrt ((ℓ : ℝ) + 1) ≤ A * (Real.sqrt 2 * s) :=
    mul_le_mul_of_nonneg_left hsqrt_ℓ hA.le
  have hξB : ξ * B₀ ≤ ξ * (Cb * (Real.sqrt (2 * B) * s)) :=
    mul_le_mul_of_nonneg_left hB₀ hξ.le
  have hc₀s : c₀ ≤ c₀ * s := le_mul_of_one_le_right hc₀ hs1
  have htot : Cfin * s = t₀ * (Real.sqrt 2 * s) + A * (Real.sqrt 2 * s) + 2 * s + c₀ * s +
      2 * Real.sqrt 2 * d * s + ξ * (Cb * (Real.sqrt (2 * B) * s)) +
      Cs * (Real.sqrt (2 * B) * s) := by dsimp only [Cfin]; ring
  have hfinal : crossingLogMedian P ξ Y m + crossingLogMedian P ξ Y n - Cfin * s ≤
      crossingLogMedian P ξ Y N := by
    rw [htot]
    dsimp only [x] at haN
    have h2s : (2 : ℝ) ≤ 2 * s := by linarith
    linarith
  push_cast
  exact hfinal

end PositiveQMetric
