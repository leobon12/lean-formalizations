import PositiveQMetric.S13.CanonicalProfile
import PositiveQMetric.Interfaces.I12Inputs
import PositiveQMetric.S11.LFPPModel
import Mathlib.Order.Filter.ENNReal

/-!
# SV-13.3 bridged: the raw profile and (13.2) in the I12 / S19 form

Blueprint SV-13.3, paper §13 item 3, (13.2), text lines 2767–2772:
"The raw constants satisfy, for every `η > 0`,
`C_η⁻¹ (r/R)^{ξQ+η} ≤ c_r/c_R ≤ C_η (r/R)^{ξQ−η}`, `0 < r ≤ R`."

"Prelimit covariance expresses a radius-`r` normalized crossing unit as
`r a_{ε/r}/a_ε`" (SV-13.3). For a cutoff sequence `ε_n → 0` the raw profile
is the limit of these units along the extraction (the §12 retained
normalizer coordinates, `S11ScalarIndex`'s ratio coordinates). It is defined
here for every real `r > 0`, without assuming that the limit exists, as the
`ℝ≥0∞` upper limit of the units (`rawProfile`); when the units converge it is
their limit (`rawProfile_eq_of_tendsto`). For a canonical rule the sequence
is the one in its `Canonical` witness (`canonicalRaw`).

The ratio bound needs only the all-real normalizer ratio bounds of Theorem
11.1(1) (the first clause of `Assembly.UniformEstimates`, owned by §10 / I06)
and the positivity of the median normalizer (`S11.a_pos`). Since the I12
input `I12RawScaleComparisonInput` already takes `UniformEstimates p` as its
premise, it is proved here with **no** further input
(`i12RawScaleComparisonInput_canonicalRaw`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S13

open Assembly

/-- The prelimit unit `r a_{ε_n/r} / a_{ε_n}` (value `1` for `r ≤ 0`). -/
def prelimitUnit (p : Parameters) (ε : ℕ → Scale) (r : ℝ) (n : ℕ) : ℝ :=
  if hr : 0 < r then r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n) else 1

/-- The raw profile `c_r`: the upper limit of the prelimit units. -/
def rawProfile (p : Parameters) (ε : ℕ → Scale) (r : ℝ) : ℝ :=
  (limsup (fun n => ENNReal.ofReal (prelimitUnit p ε r n)) atTop).toReal

/-- The raw profile of a canonical rule, along the cutoff sequence of its
`Canonical` witness (value `1` for a non-canonical rule). -/
def canonicalRaw (p : Parameters) (D : Rule p) : ℝ → ℝ := by
  classical
  exact if h : Canonical p D then rawProfile p (Classical.choose h.2) else fun _ => 1

theorem prelimitUnit_of_pos (p : Parameters) (ε : ℕ → Scale) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    prelimitUnit p ε r n = r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n) := by
  simp [prelimitUnit, hr]

theorem prelimitUnit_pos (p : Parameters) (ε : ℕ → Scale) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < prelimitUnit p ε r n := by
  rw [prelimitUnit_of_pos p ε hr]
  exact div_pos (mul_pos hr (S11.a_pos p _)) (S11.a_pos p _)

theorem prelimitUnit_one (p : Parameters) (ε : ℕ → Scale) (n : ℕ) :
    prelimitUnit p ε 1 n = 1 := by
  rw [prelimitUnit_of_pos p ε one_pos]
  have he : (⟨(ε n).1 / 1, div_pos (ε n).2 one_pos⟩ : Scale) = ε n := Subtype.ext (div_one _)
  rw [he, one_mul, div_self (S11.a_pos p _).ne']

/-- When the units converge, the raw profile is their limit. -/
theorem rawProfile_eq_of_tendsto (p : Parameters) (ε : ℕ → Scale) {r c : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => prelimitUnit p ε r n) atTop (𝓝 c)) : rawProfile p ε r = c := by
  have hc : 0 ≤ c := ge_of_tendsto h (Eventually.of_forall fun n => (prelimitUnit_pos p ε hr n).le)
  unfold rawProfile
  rw [(ENNReal.tendsto_ofReal h).limsup_eq, ENNReal.toReal_ofReal hc]

/-- Theorem 11.1(1) for the units: eventually in `n`,
`c₀ (r/R)^{ξQ+η} u_n(R) ≤ u_n(r) ≤ C₀ (r/R)^{ξQ−η} u_n(R)` for `0 < r ≤ R`. -/
theorem eventually_unit_bounds (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ r R : ℝ, 0 < r → r ≤ R → ∀ᶠ n in atTop,
      c₀ * (r / R) ^ (p.ξ.1 * Q p + η) * prelimitUnit p ε R n ≤ prelimitUnit p ε r n ∧
      prelimitUnit p ε r n ≤ C₀ * (r / R) ^ (p.ξ.1 * Q p - η) * prelimitUnit p ε R n := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := hU.1 η hη
  refine ⟨c₀, C₀, hc₀, hC₀, fun r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hrR0 : 0 < r / R := div_pos hr hR
  have hχ : 1 - χ p = p.ξ.1 * Q p := by simp only [χ]; ring
  have hpow (e : ℝ) : r / R * ((r / R)⁻¹) ^ e = (r / R) ^ (1 - e) := by
    rw [Real.inv_rpow hrR0.le, Real.rpow_sub hrR0, Real.rpow_one]
    exact (div_eq_mul_inv _ _).symm
  filter_upwards [hε.eventually (ge_mem_nhds hr), hε.eventually (ge_mem_nhds one_pos)]
    with n hn hn1
  have hε0 := (ε n).2
  have hx1 : (ε n).1 / r ≤ 1 := (div_le_one hr).mpr hn
  have hyx : (ε n).1 / R ≤ (ε n).1 / r := div_le_div_of_nonneg_left hε0.le hr hrR
  obtain ⟨h1, h2⟩ := normalizer_ratio_bounds p hbd (div_pos hε0 hR) hyx hx1
  have hxy : (ε n).1 / r / ((ε n).1 / R) = (r / R)⁻¹ := by field_simp
  rw [hxy] at h1 h2
  have haR : 0 < a p ⟨(ε n).1 / R, div_pos hε0 hR⟩ := S11.a_pos p _
  have hae : 0 < a p (ε n) := S11.a_pos p _
  have hu : prelimitUnit p ε r n = r / R * (a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ /
      a p ⟨(ε n).1 / R, div_pos hε0 hR⟩) * prelimitUnit p ε R n := by
    rw [prelimitUnit_of_pos p ε hr, prelimitUnit_of_pos p ε hR]
    field_simp
  have huR : 0 < prelimitUnit p ε R n := prelimitUnit_pos p ε hR n
  rw [hu]
  constructor
  · have : c₀ * (r / R) ^ (p.ξ.1 * Q p + η) = r / R * (c₀ * ((r / R)⁻¹) ^ (χ p - η)) := by
      rw [mul_left_comm, hpow, ← hχ]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hrR0.le) huR.le
  · have : C₀ * (r / R) ^ (p.ξ.1 * Q p - η) = r / R * (C₀ * ((r / R)⁻¹) ^ (χ p + η)) := by
      rw [mul_left_comm, hpow, ← hχ]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hrR0.le) huR.le

/-- The `ℝ≥0∞` upper limit of the units. -/
abbrev rawLimsup (p : Parameters) (ε : ℕ → Scale) (r : ℝ) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (prelimitUnit p ε r n)) atTop

theorem rawLimsup_one (p : Parameters) (ε : ℕ → Scale) : rawLimsup p ε 1 = 1 := by
  simp only [rawLimsup, prelimitUnit_one, ENNReal.ofReal_one, limsup_const]

/-- The limsup comparison inherited from eventual unit bounds. -/
theorem rawLimsup_bounds (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      ENNReal.ofReal (c₀ * (r / R) ^ (p.ξ.1 * Q p + η)) * rawLimsup p ε R ≤ rawLimsup p ε r ∧
      rawLimsup p ε r ≤ ENNReal.ofReal (C₀ * (r / R) ^ (p.ξ.1 * Q p - η)) * rawLimsup p ε R := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hev⟩ := eventually_unit_bounds p hU hε hη
  refine ⟨c₀, C₀, hc₀, hC₀, fun r R hr hrR => ⟨?_, ?_⟩⟩
  · have hq : 0 ≤ c₀ * (r / R) ^ (p.ξ.1 * Q p + η) :=
      mul_nonneg hc₀.le (Real.rpow_nonneg (div_pos hr (hr.trans_le hrR)).le _)
    rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hev r R hr hrR] with n hn
    rw [← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal hn.1
  · have hq : 0 ≤ C₀ * (r / R) ^ (p.ξ.1 * Q p - η) :=
      mul_nonneg hC₀.le (Real.rpow_nonneg (div_pos hr (hr.trans_le hrR)).le _)
    rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hev r R hr hrR] with n hn
    rw [← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal hn.2

/-- The upper limit of the units is positive and finite at every positive radius. -/
theorem rawLimsup_pos_lt_top (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    0 < rawLimsup p ε r ∧ rawLimsup p ε r < ⊤ := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hb⟩ := rawLimsup_bounds p hU hε one_pos
  rcases le_total r 1 with hr1 | hr1
  · obtain ⟨hlo, hhi⟩ := hb r 1 hr hr1
    rw [rawLimsup_one, mul_one] at hlo hhi
    exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hlo,
      lt_of_le_of_lt hhi ENNReal.ofReal_lt_top⟩
  · obtain ⟨hlo, hhi⟩ := hb 1 r one_pos hr1
    rw [rawLimsup_one] at hlo hhi
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (c₀ * (1 / r) ^ (p.ξ.1 * Q p + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    refine ⟨?_, ?_⟩
    · by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, mul_zero] at hhi
      exact absurd hhi (not_le.mpr one_pos)
    · by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hpos.ne'] at hlo
      exact absurd hlo (not_le.mpr ENNReal.one_lt_top)

/-- **SV-13.3, (13.2)** for the raw profile of any cutoff sequence `ε_n → 0`,
from Theorem 11.1(1) alone, in the exact form `S19RawScaleComparisonInput`. -/
theorem rawProfile_comparison (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) :
    S19RawScaleComparisonInput (rawProfile p ε) p.ξ.1 (Q p) := by
  intro η hη
  obtain ⟨c₀, C₀, hc₀, hC₀, hb⟩ := rawLimsup_bounds p hU hε hη
  refine ⟨max 1 (max C₀ c₀⁻¹), le_max_left _ _, fun r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  set C := max 1 (max C₀ c₀⁻¹)
  have hCC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCc₀ : c₀⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCinv : C⁻¹ ≤ c₀ := inv_le_of_inv_le₀ hc₀ hCc₀
  obtain ⟨hr0, hrT⟩ := rawLimsup_pos_lt_top p hU hε hr
  obtain ⟨hR0, hRT⟩ := rawLimsup_pos_lt_top p hU hε hR
  have hcr : 0 < rawProfile p ε r := ENNReal.toReal_pos hr0.ne' hrT.ne
  have hcR : 0 < rawProfile p ε R := ENNReal.toReal_pos hR0.ne' hRT.ne
  obtain ⟨hlo, hhi⟩ := hb r R hr hrR
  have hlo' : c₀ * (r / R) ^ (p.ξ.1 * Q p + η) * rawProfile p ε R ≤ rawProfile p ε r := by
    have := ENNReal.toReal_mono hrT.ne hlo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hhi' : rawProfile p ε r ≤ C₀ * (r / R) ^ (p.ξ.1 * Q p - η) * rawProfile p ε R := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRT.ne) hhi
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hrRp : 0 < r / R := div_pos hr hR
  constructor
  · rw [le_div_iff₀ hcR]
    calc C⁻¹ * (r / R) ^ (p.ξ.1 * Q p + η) * rawProfile p ε R
        ≤ c₀ * (r / R) ^ (p.ξ.1 * Q p + η) * rawProfile p ε R := by gcongr
      _ ≤ rawProfile p ε r := hlo'
  · rw [div_le_iff₀ hcR]
    calc rawProfile p ε r ≤ C₀ * (r / R) ^ (p.ξ.1 * Q p - η) * rawProfile p ε R := hhi'
      _ ≤ C * (r / R) ^ (p.ξ.1 * Q p - η) * rawProfile p ε R := by gcongr

/-- **SV-13.3 → I12.** The raw-scale comparison input of interface I12 holds
for the canonical raw profile with no further input: its own premise
`UniformEstimates p` (Theorem 11.1(1), owned by §10 / I06) is all that is used. -/
theorem i12RawScaleComparisonInput_canonicalRaw (p : Parameters) :
    Interfaces.I12RawScaleComparisonInput p (canonicalRaw p) := by
  intro hU D hD _
  have he : canonicalRaw p D = rawProfile p (Classical.choose hD.2) := by
    simp only [canonicalRaw, dif_pos hD]
  rw [he]
  obtain ⟨C, hC⟩ := Classical.choose_spec hD.2
  have hε : Tendsto (fun n => (Classical.choose hD.2 n).1) atTop (𝓝 0) := by
    have h := hC.1.1
    rw [smallScales, tendsto_comap_iff] at h
    exact h
  exact rawProfile_comparison p hU hε

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.rawProfile_eq_of_tendsto
#print axioms PositiveQMetric.S13.rawProfile_comparison
#print axioms PositiveQMetric.S13.i12RawScaleComparisonInput_canonicalRaw
