import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S13.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The raw ratio bound (13.2) for a canonical profile

Blueprint SV-13.3, paper §13 item 3, text lines 2767–2772:
"The raw constants satisfy, for every `η > 0`,
`C_η⁻¹ (r/R)^{ξQ+η} ≤ c_r/c_R ≤ C_η (r/R)^{ξQ−η}`, `0 < r ≤ R`."

Route (SV-13.3): prelimit covariance expresses the radius-`r` unit as
`r a_{ε/r}/a_ε`; the all-real normalizer ratio bounds of Theorem 11.1(1)
(the first clause of the assembly predicate `Assembly.UniformEstimates`, real
cutoffs `2^{-s}` with `s ≥ 0` real) bound the quotient of the units at `r` and
`R` by `(r/R)^{1-χ±η} = (r/R)^{ξQ±η}`, since `1 - χ = ξQ`; the closed bounds
pass to the extracted limit of the units. The raw profile and its extraction
sequence form the named §12 input `CanonicalProfileLimitInput`. XR-F01 is
respected: the ratio bounds used are those of the actual pinned median
normalizer `Assembly.a`, not of a stationary quantile unit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace PositiveQMetric.S13

open Assembly

/-- SV-12 / Proposition 12.3 (enhanced extraction, retained normalizer
coordinates; "§12 coordinate consistency" in SV-13.3): the raw profile `c` of a
canonical subsequential limit is, at every radius, the positive limit of the
prelimit units `r a_{ε_n/r}/a_{ε_n}` along the extraction sequence `ε_n → 0`. -/
def CanonicalProfileLimitInput (p : Parameters) (c : ℝ → ℝ) : Prop :=
  ∃ ε : ℕ → Scale, Tendsto (fun n => (ε n).1) atTop (𝓝 0) ∧
    ∀ r : ℝ, ∀ hr : 0 < r, 0 < c r ∧
      Tendsto (fun n => r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n))
        atTop (𝓝 (c r))

/-- Every cutoff in `(0,1]` is a dyadic real cutoff `2^{-s}`, `s ≥ 0`. -/
theorem exists_dyadicScale_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∃ s : ℝ≥0, (s : ℝ) = -Real.logb 2 x ∧ dyadicScale s = ⟨x, hx0⟩ := by
  have hs : 0 ≤ -Real.logb 2 x := neg_nonneg.mpr (Real.logb_nonpos one_lt_two hx0.le hx1)
  refine ⟨⟨-Real.logb 2 x, hs⟩, rfl, Subtype.ext ?_⟩
  change (2 : ℝ) ^ (-(-Real.logb 2 x)) = x
  rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hx0]

/-- The all-real normalizer ratio bound between two cutoffs in `(0,1]`. -/
theorem normalizer_ratio_bounds (p : Parameters) {η c₀ C₀ : ℝ}
    (hbd : ∀ s t : ℝ≥0, s ≤ t →
      c₀ * (2 : ℝ) ^ ((χ p - η) * (t - s)) ≤ a p (dyadicScale s) / a p (dyadicScale t) ∧
      a p (dyadicScale s) / a p (dyadicScale t) ≤ C₀ * (2 : ℝ) ^ ((χ p + η) * (t - s)))
    {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    c₀ * (x / y) ^ (χ p - η) ≤ a p ⟨x, hy0.trans_le hyx⟩ / a p ⟨y, hy0⟩ ∧
      a p ⟨x, hy0.trans_le hyx⟩ / a p ⟨y, hy0⟩ ≤ C₀ * (x / y) ^ (χ p + η) := by
  have hx0 : 0 < x := hy0.trans_le hyx
  obtain ⟨s, hs, hsx⟩ := exists_dyadicScale_eq hx0 hx1
  obtain ⟨t, ht, hty⟩ := exists_dyadicScale_eq hy0 (hyx.trans hx1)
  have hst : s ≤ t := by
    rw [← NNReal.coe_le_coe, hs, ht, neg_le_neg_iff]
    exact Real.logb_le_logb_of_le one_lt_two hy0 hyx
  have hdiff : (t : ℝ) - s = Real.logb 2 (x / y) := by
    rw [hs, ht, Real.logb_div hx0.ne' hy0.ne']
    ring
  have hpow (e : ℝ) : (2 : ℝ) ^ (e * ((t : ℝ) - s)) = (x / y) ^ e := by
    rw [hdiff, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb two_pos (by norm_num) (div_pos hx0 hy0)]
  obtain ⟨h1, h2⟩ := hbd s t hst
  rw [hsx, hty, hpow] at h1
  rw [hsx, hty, hpow] at h2
  exact ⟨h1, h2⟩

/-- SV-13.3, (13.2) for a canonical raw profile: from the all-real normalizer
ratio bounds of Theorem 11.1(1) and the extracted limit of the prelimit units,
for every `η > 0` there is `C_η ≥ 1` with
`C_η⁻¹ (r/R)^{ξQ+η} ≤ c_r/c_R ≤ C_η (r/R)^{ξQ−η}` for all `0 < r ≤ R`. -/
theorem canonicalProfile_ratio_bound (p : Parameters) (hU : UniformEstimates p)
    (c : ℝ → ℝ) (hc : CanonicalProfileLimitInput p c) :
    ∀ η > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      C⁻¹ * (r / R) ^ (p.ξ.1 * Q p + η) ≤ c r / c R ∧
        c r / c R ≤ C * (r / R) ^ (p.ξ.1 * Q p - η) := by
  intro η hη
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := hU.1 η hη
  obtain ⟨ε, hε, hlim⟩ := hc
  refine ⟨max 1 (max C₀ c₀⁻¹), le_max_left _ _, fun r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  set C := max 1 (max C₀ c₀⁻¹)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCc₀ : c₀⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hcr, hlr⟩ := hlim r hr
  obtain ⟨hcR, hlR⟩ := hlim R hR
  have hquot := hlr.div hlR hcR.ne'
  have hχ : 1 - χ p = p.ξ.1 * Q p := by simp only [χ]; ring
  have hrR1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hrR0 : 0 < r / R := div_pos hr hR
  -- the elementary power identities
  have hpow (e : ℝ) : r / R * ((r / R)⁻¹) ^ e = (r / R) ^ (1 - e) := by
    rw [Real.inv_rpow hrR0.le, Real.rpow_sub hrR0, Real.rpow_one]
    exact (div_eq_mul_inv _ _).symm
  -- eventually both cutoffs lie in (0,1] and the bounds hold for the quotient
  have hsmall : ∀ᶠ n in atTop, (ε n).1 ≤ r := hε.eventually (ge_mem_nhds hr)
  have hone : ∀ᶠ n in atTop, (ε n).1 ≤ 1 := hε.eventually (ge_mem_nhds one_pos)
  have hev : ∀ᶠ n in atTop,
      c₀ * (r / R) ^ (p.ξ.1 * Q p + η) ≤
        (r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n)) /
          (R * a p ⟨(ε n).1 / R, div_pos (ε n).2 hR⟩ / a p (ε n)) ∧
      (r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n)) /
          (R * a p ⟨(ε n).1 / R, div_pos (ε n).2 hR⟩ / a p (ε n)) ≤
        C₀ * (r / R) ^ (p.ξ.1 * Q p - η) := by
    filter_upwards [hsmall, hone] with n hn hn1
    have hε0 := (ε n).2
    have hx1 : (ε n).1 / r ≤ 1 := (div_le_one hr).mpr hn
    have hyx : (ε n).1 / R ≤ (ε n).1 / r := div_le_div_of_nonneg_left hε0.le hr hrR
    obtain ⟨h1, h2⟩ := normalizer_ratio_bounds p hbd (div_pos hε0 hR) hyx hx1
    have hxy : (ε n).1 / r / ((ε n).1 / R) = (r / R)⁻¹ := by
      field_simp
    rw [hxy] at h1 h2
    have haε : a p (ε n) ≠ 0 := by
      intro h0
      have h3 := (normalizer_ratio_bounds p hbd hε0 le_rfl hn1).1
      simp only [Subtype.coe_eta, h0, div_zero] at h3
      have : 0 < c₀ * ((ε n).1 / (ε n).1) ^ (χ p - η) := by positivity
      linarith
    have hq : (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) /
        (R * a p ⟨(ε n).1 / R, div_pos hε0 hR⟩ / a p (ε n)) =
        r / R * (a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p ⟨(ε n).1 / R, div_pos hε0 hR⟩) := by
      rw [div_div_div_cancel_right₀ haε, mul_div_mul_comm]
    rw [hq]
    constructor
    · calc c₀ * (r / R) ^ (p.ξ.1 * Q p + η)
          = r / R * (c₀ * ((r / R)⁻¹) ^ (χ p - η)) := by
            rw [mul_left_comm, hpow, ← hχ]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hrR0.le
    · calc r / R * (a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p ⟨(ε n).1 / R, div_pos hε0 hR⟩)
          ≤ r / R * (C₀ * ((r / R)⁻¹) ^ (χ p + η)) := mul_le_mul_of_nonneg_left h2 hrR0.le
        _ = C₀ * (r / R) ^ (p.ξ.1 * Q p - η) := by
            rw [mul_left_comm, hpow, ← hχ]; ring_nf
  have hlo := ge_of_tendsto hquot (hev.mono fun n hn => hn.1)
  have hhi := le_of_tendsto hquot (hev.mono fun n hn => hn.2)
  have hCinv : C⁻¹ ≤ c₀ := inv_le_of_inv_le₀ hc₀ hCc₀
  constructor
  · exact (mul_le_mul_of_nonneg_right hCinv (by positivity)).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_right hCC₀ (by positivity))

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.canonicalProfile_ratio_bound
