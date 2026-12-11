import PositiveQMetric.S13.CanonicalProfile
import PositiveQMetric.S11.LFPPModel

/-!
# A tight profile for the limit metric of a coupling: `c_r = ½ liminf_n r a_{ε_n/r}/a_{ε_n}`

Packet PR-SV-10 (round 4). PR-SV-14's bundles `SrcMeshPinFree` and `PairSrcInputs` need ONE profile
`c` with (13.2) for which both the upper (fine-edge) and the lower (inverse crossing) moments of the
limit metric hold, uniformly in scale (PR-SV-14's finding F15). IF-11's profile `r^{ξQ+1}` serves
only the lower direction. The prelimit unit at radius `r` is `ρ_n(r) = r a_{ε_n/r}/a_{ε_n}`
(the LFPP covariance under `x ↦ z + r x`); along the coupling's cutoffs it need not converge, but by
Theorem 11.1(1) (`UniformEstimates`) it is eventually bounded above and below. The profile

`c_r := ½ liminf_n ρ_n(r)`

is positive, satisfies `c_r < ρ_n(r)` for all large `n` (the lower direction: the prelimit unit
dominates `c_r` eventually), `ρ_n(r) < 3 c_r` for infinitely many `n` (the upper direction: Fatou
along those `n`), and (13.2) with exponent `ξQ - 1` (`s10l_profile_ratio`, from (11.1) at `η = 1`).

* `s10lUnit p ε r n`: the unit `ρ_n(r)`; `s10lProfile p ε r`: the profile;
* `s10l_unit_bounds`, `s10lProfile_pos`, `s10l_eventually_lt_unit`, `s10l_frequently_unit_lt`,
  `s10l_unit_ratio_le`, `s10l_profile_ratio`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set

namespace PositiveQMetric

open Assembly

/-- The prelimit unit at radius `r`: `ρ_n(r) = r a_{ε_n/r}/a_{ε_n}` (`1` for `r ≤ 0`). -/
def s10lUnit (p : Parameters) (ε : ℕ → Scale) (r : ℝ) (n : ℕ) : ℝ :=
  if hr : 0 < r then r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n) else 1

/-- The tight profile `c_r = ½ liminf_n ρ_n(r)`. -/
def s10lProfile (p : Parameters) (ε : ℕ → Scale) (r : ℝ) : ℝ :=
  liminf (s10lUnit p ε r) atTop / 2

theorem s10lUnit_of_pos (p : Parameters) (ε : ℕ → Scale) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    s10lUnit p ε r n = r * a p ⟨(ε n).1 / r, div_pos (ε n).2 hr⟩ / a p (ε n) := by
  simp [s10lUnit, hr]

/-- **Eventual two-sided bounds for the unit** (Theorem 11.1(1) at `η = 1`). -/
theorem s10l_unit_bounds (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∃ L U : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ s10lUnit p ε r n ∧ s10lUnit p ε r n ≤ U := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := hU.1 1 one_pos
  have hsmall : ∀ᶠ n in atTop, (ε n).1 ≤ min r 1 := hε.eventually (ge_mem_nhds (lt_min hr one_pos))
  rcases le_total r 1 with hr1 | hr1
  · -- `r ≤ 1`: compare `ε/r` with `ε`
    refine ⟨c₀ * r ^ (2 - χ p), C₀ * r ^ (-χ p), by positivity, ?_⟩
    filter_upwards [hsmall] with n hn
    have hε0 := (ε n).2
    have hnr : (ε n).1 ≤ r := hn.trans (min_le_left _ _)
    have hyx : (ε n).1 ≤ (ε n).1 / r := le_div_self hε0.le hr hr1
    have hx1 : (ε n).1 / r ≤ 1 := (div_le_one hr).mpr hnr
    obtain ⟨h1, h2⟩ := S13.normalizer_ratio_bounds p hbd hε0 hyx hx1
    have hxy : (ε n).1 / r / (ε n).1 = r⁻¹ := by field_simp
    rw [hxy] at h1 h2
    rw [s10lUnit_of_pos p ε hr, mul_div_assoc]
    have e1 : r * (r⁻¹) ^ (χ p - 1) = r ^ (2 - χ p) := by
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
        show (2 : ℝ) - χ p = 1 + -(χ p - 1) by ring, Real.rpow_add hr, Real.rpow_one]
    have e2 : r * (r⁻¹) ^ (χ p + 1) = r ^ (-χ p) := by
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
        show -χ p = 1 + -(χ p + 1) by ring, Real.rpow_add hr, Real.rpow_one]
    have hq : a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n) =
        a p ⟨(ε n).1 / r, hε0.trans_le hyx⟩ / a p ⟨(ε n).1, hε0⟩ := rfl
    rw [hq]
    constructor
    · calc c₀ * r ^ (2 - χ p) = r * (c₀ * (r⁻¹) ^ (χ p - 1)) := by rw [← e1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hr.le
    · calc r * (a p ⟨(ε n).1 / r, hε0.trans_le hyx⟩ / a p ⟨(ε n).1, hε0⟩)
          ≤ r * (C₀ * (r⁻¹) ^ (χ p + 1)) := mul_le_mul_of_nonneg_left h2 hr.le
        _ = C₀ * r ^ (-χ p) := by rw [← e2]; ring
  · -- `r ≥ 1`: compare `ε` with `ε/r`
    refine ⟨C₀⁻¹ * r ^ (-χ p), c₀⁻¹ * r ^ (2 - χ p), by positivity, ?_⟩
    filter_upwards [hsmall] with n hn
    have hε0 := (ε n).2
    have hn1 : (ε n).1 ≤ 1 := hn.trans (min_le_right _ _)
    have hy0 : 0 < (ε n).1 / r := div_pos hε0 hr
    have hyx : (ε n).1 / r ≤ (ε n).1 := div_le_self hε0.le hr1
    obtain ⟨h1, h2⟩ := S13.normalizer_ratio_bounds p hbd hy0 hyx hn1
    have hxy : (ε n).1 / ((ε n).1 / r) = r := by field_simp
    rw [hxy] at h1 h2
    have ha1 : 0 < a p ⟨(ε n).1, hy0.trans_le hyx⟩ := S11.a_pos p _
    have ha2 : 0 < a p ⟨(ε n).1 / r, hy0⟩ := S11.a_pos p _
    set q := a p ⟨(ε n).1, hy0.trans_le hyx⟩ / a p ⟨(ε n).1 / r, hy0⟩ with hqdef
    have hqpos : 0 < q := div_pos ha1 ha2
    have hunit : s10lUnit p ε r n = r / q := by
      rw [s10lUnit_of_pos p ε hr, hqdef]
      have : a p (ε n) = a p ⟨(ε n).1, hy0.trans_le hyx⟩ := rfl
      rw [this]; field_simp
    rw [hunit]
    have e1 : r / (C₀ * r ^ (χ p + 1)) = C₀⁻¹ * r ^ (-χ p) := by
      have : r ^ (-χ p) = r / r ^ (χ p + 1) := by
        rw [Real.rpow_add hr, Real.rpow_one, Real.rpow_neg hr.le]; field_simp
      rw [this]; field_simp
    have e2 : r / (c₀ * r ^ (χ p - 1)) = c₀⁻¹ * r ^ (2 - χ p) := by
      have : r ^ (2 - χ p) = r / r ^ (χ p - 1) := by
        rw [Real.rpow_sub hr, Real.rpow_sub hr, Real.rpow_one]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hr, Real.rpow_one]; field_simp
      rw [this]; field_simp
    constructor
    · rw [← e1]; exact div_le_div_of_nonneg_left hr.le hqpos h2
    · rw [← e2]; exact div_le_div_of_nonneg_left hr.le (by positivity) h1

/-- The profile is positive. -/
theorem s10lProfile_pos (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    0 < s10lProfile p ε r := by
  obtain ⟨L, U, hL, hev⟩ := s10l_unit_bounds p hU hε hr
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (s10lUnit p ε r) :=
    isCoboundedUnder_ge_of_eventually_le atTop (hev.mono fun _ h => h.2)
  have h := le_liminf_of_le hcob (hev.mono fun _ h => h.1)
  unfold s10lProfile
  linarith

/-- **Lower direction**: the prelimit unit eventually exceeds the profile. -/
theorem s10l_eventually_lt_unit (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, s10lProfile p ε r < s10lUnit p ε r n := by
  obtain ⟨L, U, hL, hev⟩ := s10l_unit_bounds p hU hε hr
  have hb : IsBoundedUnder (· ≥ ·) atTop (s10lUnit p ε r) :=
    isBoundedUnder_of_eventually_ge (hev.mono fun _ h => h.1)
  have hpos := s10lProfile_pos p hU hε hr
  have hlt : s10lProfile p ε r < liminf (s10lUnit p ε r) atTop := by
    unfold s10lProfile at hpos ⊢; linarith
  exact eventually_lt_of_lt_liminf hlt hb

/-- **Upper direction**: the prelimit unit is below three times the profile infinitely often. -/
theorem s10l_frequently_unit_lt (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∃ᶠ n in atTop, s10lUnit p ε r n < 3 * s10lProfile p ε r := by
  obtain ⟨L, U, hL, hev⟩ := s10l_unit_bounds p hU hε hr
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (s10lUnit p ε r) :=
    isCoboundedUnder_ge_of_eventually_le atTop (hev.mono fun _ h => h.2)
  have hpos := s10lProfile_pos p hU hε hr
  have hlt : liminf (s10lUnit p ε r) atTop < 3 * s10lProfile p ε r := by
    unfold s10lProfile at hpos ⊢; linarith
  exact frequently_lt_of_liminf_lt hcob hlt

/-- The unit ratio (13.2) at `η = 1`, eventually in `n`. -/
theorem s10l_unit_ratio_le (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ s r : ℝ, 0 < s → s ≤ r → ∀ᶠ n in atTop,
      s10lUnit p ε s n ≤ C₀ * (s / r) ^ (p.ξ.1 * Q p - 1) * s10lUnit p ε r n := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := hU.1 1 one_pos
  refine ⟨C₀, hC₀, fun s r hs hsr => ?_⟩
  have hr : 0 < r := hs.trans_le hsr
  have hsmall : ∀ᶠ n in atTop, (ε n).1 ≤ s := hε.eventually (ge_mem_nhds hs)
  filter_upwards [hsmall] with n hn
  have hε0 := (ε n).2
  have hx1 : (ε n).1 / s ≤ 1 := (div_le_one hs).mpr hn
  have hyx : (ε n).1 / r ≤ (ε n).1 / s := div_le_div_of_nonneg_left hε0.le hs hsr
  obtain ⟨-, h2⟩ := S13.normalizer_ratio_bounds p hbd (div_pos hε0 hr) hyx hx1
  have hxy : (ε n).1 / s / ((ε n).1 / r) = (s / r)⁻¹ := by field_simp
  rw [hxy] at h2
  have hχ : 1 - χ p = p.ξ.1 * Q p := by simp only [χ]; ring
  have hsr0 : 0 < s / r := div_pos hs hr
  have haε := S11.a_pos p (ε n)
  have har := S11.a_pos p ⟨(ε n).1 / r, div_pos hε0 hr⟩
  rw [s10lUnit_of_pos p ε hs, s10lUnit_of_pos p ε hr]
  -- `ρ(s) = (s/r) · (a(ε/s)/a(ε/r)) · ρ(r)`
  have hρ : s * a p ⟨(ε n).1 / s, div_pos hε0 hs⟩ / a p (ε n) =
      (s / r) * (a p ⟨(ε n).1 / s, div_pos hε0 hs⟩ / a p ⟨(ε n).1 / r, div_pos hε0 hr⟩) *
        (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by
    field_simp
  rw [hρ]
  have hpow : s / r * ((s / r)⁻¹) ^ (χ p + 1) = (s / r) ^ (p.ξ.1 * Q p - 1) := by
    rw [Real.inv_rpow hsr0.le, ← Real.rpow_neg hsr0.le]
    rw [show p.ξ.1 * Q p - 1 = 1 + -(χ p + 1) by rw [← hχ]; ring]
    rw [Real.rpow_add hsr0, Real.rpow_one]
  have hU0 : 0 ≤ r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n) := by positivity
  calc s / r * (a p ⟨(ε n).1 / s, div_pos hε0 hs⟩ / a p ⟨(ε n).1 / r, div_pos hε0 hr⟩) *
        (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n))
      ≤ s / r * (C₀ * ((s / r)⁻¹) ^ (χ p + 1)) *
        (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by
        gcongr
    _ = C₀ * (s / r) ^ (p.ξ.1 * Q p - 1) *
        (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by
        rw [← hpow]; ring

/-- **(13.2) for the profile**: `c_s / c_r ≤ C₀ (s/r)^{ξQ - 1}` for `0 < s ≤ r`. -/
theorem s10l_profile_ratio (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ s r : ℝ, 0 < s → s ≤ r →
      s10lProfile p ε s / s10lProfile p ε r ≤ C₀ * (s / r) ^ (p.ξ.1 * Q p - 1) := by
  obtain ⟨C₀, hC₀, hev⟩ := s10l_unit_ratio_le p hU hε
  refine ⟨C₀, hC₀, fun s r hs hsr => ?_⟩
  have hr : 0 < r := hs.trans_le hsr
  set K := C₀ * (s / r) ^ (p.ξ.1 * Q p - 1) with hK
  have hKpos : 0 < K := by positivity
  have hcr := s10lProfile_pos p hU hε hr
  obtain ⟨Ls, Us, hLs, hevs⟩ := s10l_unit_bounds p hU hε hs
  have hbs : IsBoundedUnder (· ≥ ·) atTop (s10lUnit p ε s) :=
    isBoundedUnder_of_eventually_ge (hevs.mono fun _ h => h.1)
  obtain ⟨Lr, Ur, hLr, hevr⟩ := s10l_unit_bounds p hU hε hr
  have hcobr : IsCoboundedUnder (· ≥ ·) atTop (s10lUnit p ε r) :=
    isCoboundedUnder_ge_of_eventually_le atTop (hevr.mono fun _ h => h.2)
  -- `liminf ρ(s) ≤ K · liminf ρ(r)`
  have key : liminf (s10lUnit p ε s) atTop ≤ K * liminf (s10lUnit p ε r) atTop := by
    by_contra hcon
    push Not at hcon
    set b := (liminf (s10lUnit p ε s) atTop / K + liminf (s10lUnit p ε r) atTop) / 2 with hb
    have hb1 : liminf (s10lUnit p ε r) atTop < b := by
      have : K * liminf (s10lUnit p ε r) atTop < liminf (s10lUnit p ε s) atTop := hcon
      have h' : liminf (s10lUnit p ε r) atTop < liminf (s10lUnit p ε s) atTop / K := by
        rw [lt_div_iff₀ hKpos]; linarith
      rw [hb]; linarith
    have hb2 : K * b < liminf (s10lUnit p ε s) atTop := by
      have h' : liminf (s10lUnit p ε r) atTop < liminf (s10lUnit p ε s) atTop / K := by
        rw [lt_div_iff₀ hKpos]; linarith
      have : b < liminf (s10lUnit p ε s) atTop / K := by rw [hb]; linarith
      rwa [lt_div_iff₀ hKpos, mul_comm] at this
    have hfr := frequently_lt_of_liminf_lt hcobr hb1
    have hfs : ∃ᶠ n in atTop, s10lUnit p ε s n ≤ K * b := by
      refine (hfr.and_eventually (hev s r hs hsr)).mono fun n hn => ?_
      exact hn.2.trans (mul_le_mul_of_nonneg_left hn.1.le hKpos.le)
    have := liminf_le_of_frequently_le hfs hbs
    linarith
  unfold s10lProfile
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_le_iff₀ (by
    have := hcr; unfold s10lProfile at this; linarith)]
  exact key

end PositiveQMetric

#print axioms PositiveQMetric.s10l_unit_bounds
#print axioms PositiveQMetric.s10lProfile_pos
#print axioms PositiveQMetric.s10l_eventually_lt_unit
#print axioms PositiveQMetric.s10l_frequently_unit_lt
#print axioms PositiveQMetric.s10l_unit_ratio_le
#print axioms PositiveQMetric.s10l_profile_ratio
