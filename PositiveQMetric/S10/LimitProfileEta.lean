import PositiveQMetric.S10.LimitProfile
import PositiveQMetric.S03.Inputs

/-!
# PR-SV-10 round 4: two-sided `η`-ratio bounds for the tight profile

Theorem 11.1(1) at every `η > 0` (I06's `UniformEstimates`, first item) gives, for the tight
profile `c_r = ½ liminf_n r a(ε_n/r)/a(ε_n)` of `S10/LimitProfile.lean`,

  `c₀ (s/r)^{ξQ+η} ≤ c_s / c_r ≤ C₀ (s/r)^{ξQ-η}`   for `0 < s ≤ r`

(`s10l_profile_ratio_eta`). Applied to two profiles (two canonical rules with their own cutoff
sequences) at `η = τ` this is `PairSrcInputs.hprofR` (`s10l_profile_rel`).
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set

namespace PositiveQMetric

open Assembly

/-- **Eventual two-sided `η`-bounds for the unit ratio.** -/
theorem s10l_unit_ratio_eta (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s r : ℝ, 0 < s → s ≤ r → ∀ᶠ n in atTop,
      c * (s / r) ^ (p.ξ.1 * Q p + η) * s10lUnit p ε r n ≤ s10lUnit p ε s n ∧
      s10lUnit p ε s n ≤ C * (s / r) ^ (p.ξ.1 * Q p - η) * s10lUnit p ε r n := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := hU.1 η hη
  refine ⟨c₀, C₀, hc₀, hC₀, fun s r hs hsr => ?_⟩
  have hr : 0 < r := hs.trans_le hsr
  have hsmall : ∀ᶠ n in atTop, (ε n).1 ≤ s := hε.eventually (ge_mem_nhds hs)
  filter_upwards [hsmall] with n hn
  have hε0 := (ε n).2
  have hx1 : (ε n).1 / s ≤ 1 := (div_le_one hs).mpr hn
  have hyx : (ε n).1 / r ≤ (ε n).1 / s := div_le_div_of_nonneg_left hε0.le hs hsr
  obtain ⟨h1, h2⟩ := S13.normalizer_ratio_bounds p hbd (div_pos hε0 hr) hyx hx1
  have hxy : (ε n).1 / s / ((ε n).1 / r) = (s / r)⁻¹ := by field_simp
  rw [hxy] at h1 h2
  have hχ : 1 - χ p = p.ξ.1 * Q p := by simp only [χ]; ring
  have hsr0 : 0 < s / r := div_pos hs hr
  have haε := S11.a_pos p (ε n)
  have har := S11.a_pos p ⟨(ε n).1 / r, div_pos hε0 hr⟩
  rw [s10lUnit_of_pos p ε hs, s10lUnit_of_pos p ε hr]
  have hρ : s * a p ⟨(ε n).1 / s, div_pos hε0 hs⟩ / a p (ε n) =
      (s / r) * (a p ⟨(ε n).1 / s, div_pos hε0 hs⟩ / a p ⟨(ε n).1 / r, div_pos hε0 hr⟩) *
        (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by
    field_simp
  rw [hρ]
  have hpowU : s / r * ((s / r)⁻¹) ^ (χ p + η) = (s / r) ^ (p.ξ.1 * Q p - η) := by
    rw [Real.inv_rpow hsr0.le, ← Real.rpow_neg hsr0.le]
    rw [show p.ξ.1 * Q p - η = 1 + -(χ p + η) by rw [← hχ]; ring]
    rw [Real.rpow_add hsr0, Real.rpow_one]
  have hpowL : s / r * ((s / r)⁻¹) ^ (χ p - η) = (s / r) ^ (p.ξ.1 * Q p + η) := by
    rw [Real.inv_rpow hsr0.le, ← Real.rpow_neg hsr0.le]
    rw [show p.ξ.1 * Q p + η = 1 + -(χ p - η) by rw [← hχ]; ring]
    rw [Real.rpow_add hsr0, Real.rpow_one]
  have hU0 : 0 ≤ r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n) := by positivity
  constructor
  · calc c₀ * (s / r) ^ (p.ξ.1 * Q p + η) * (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n))
        = s / r * (c₀ * ((s / r)⁻¹) ^ (χ p - η)) *
            (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by
          rw [← hpowL]; ring
      _ ≤ _ := by gcongr
  · calc _ ≤ s / r * (C₀ * ((s / r)⁻¹) ^ (χ p + η)) *
            (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by gcongr
      _ = C₀ * (s / r) ^ (p.ξ.1 * Q p - η) *
            (r * a p ⟨(ε n).1 / r, div_pos hε0 hr⟩ / a p (ε n)) := by
          rw [← hpowU]; ring

/-- `liminf f ≤ K · liminf g` from an eventual bound `f ≤ K g` (`K > 0`). -/
theorem s10l_liminf_le_mul {f g : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hfb : IsBoundedUnder (· ≥ ·) atTop f) (hgc : IsCoboundedUnder (· ≥ ·) atTop g)
    (h : ∀ᶠ n in atTop, f n ≤ K * g n) : liminf f atTop ≤ K * liminf g atTop := by
  by_contra hcon
  push Not at hcon
  set b := (liminf f atTop / K + liminf g atTop) / 2 with hb
  have h' : liminf g atTop < liminf f atTop / K := by
    rw [lt_div_iff₀ hK]; linarith
  have hb1 : liminf g atTop < b := by rw [hb]; linarith
  have hb2 : K * b < liminf f atTop := by
    have : b < liminf f atTop / K := by rw [hb]; linarith
    rwa [lt_div_iff₀ hK, mul_comm] at this
  have hfr := frequently_lt_of_liminf_lt hgc hb1
  have hfs : ∃ᶠ n in atTop, f n ≤ K * b := by
    refine (hfr.and_eventually h).mono fun n hn => ?_
    exact hn.2.trans (mul_le_mul_of_nonneg_left hn.1.le hK.le)
  have := liminf_le_of_frequently_le hfs hfb
  linarith

/-- **(13.2) with `η`, both directions, for the tight profile.** -/
theorem s10l_profile_ratio_eta (p : Parameters) (hU : UniformEstimates p) {ε : ℕ → Scale}
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s r : ℝ, 0 < s → s ≤ r →
      c * (s / r) ^ (p.ξ.1 * Q p + η) ≤ s10lProfile p ε s / s10lProfile p ε r ∧
      s10lProfile p ε s / s10lProfile p ε r ≤ C * (s / r) ^ (p.ξ.1 * Q p - η) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hev⟩ := s10l_unit_ratio_eta p hU hε hη
  refine ⟨c₀, C₀, hc₀, hC₀, fun s r hs hsr => ?_⟩
  have hr : 0 < r := hs.trans_le hsr
  have hsr0 : 0 < s / r := div_pos hs hr
  have hcr := s10lProfile_pos p hU hε hr
  obtain ⟨Ls, Us, hLs, hevs⟩ := s10l_unit_bounds p hU hε hs
  obtain ⟨Lr, Ur, hLr, hevr⟩ := s10l_unit_bounds p hU hε hr
  have hbs : IsBoundedUnder (· ≥ ·) atTop (s10lUnit p ε s) :=
    isBoundedUnder_of_eventually_ge (hevs.mono fun _ h => h.1)
  have hbr : IsBoundedUnder (· ≥ ·) atTop (s10lUnit p ε r) :=
    isBoundedUnder_of_eventually_ge (hevr.mono fun _ h => h.1)
  have hcobs : IsCoboundedUnder (· ≥ ·) atTop (s10lUnit p ε s) :=
    isCoboundedUnder_ge_of_eventually_le atTop (hevs.mono fun _ h => h.2)
  have hcobr : IsCoboundedUnder (· ≥ ·) atTop (s10lUnit p ε r) :=
    isCoboundedUnder_ge_of_eventually_le atTop (hevr.mono fun _ h => h.2)
  have hcr' : 0 < liminf (s10lUnit p ε r) atTop := by
    have := hcr; unfold s10lProfile at this; linarith
  set KU := C₀ * (s / r) ^ (p.ξ.1 * Q p - η) with hKU
  set KL := c₀ * (s / r) ^ (p.ξ.1 * Q p + η) with hKL
  have hKU0 : 0 < KU := by positivity
  have hKL0 : 0 < KL := by positivity
  have hup : liminf (s10lUnit p ε s) atTop ≤ KU * liminf (s10lUnit p ε r) atTop :=
    s10l_liminf_le_mul hKU0 hbs hcobr ((hev s r hs hsr).mono fun _ h => h.2)
  have hlo : liminf (s10lUnit p ε r) atTop ≤ KL⁻¹ * liminf (s10lUnit p ε s) atTop := by
    refine s10l_liminf_le_mul (inv_pos.mpr hKL0) hbr hcobs
      ((hev s r hs hsr).mono fun n h => ?_)
    rw [← div_eq_inv_mul, le_div_iff₀ hKL0, mul_comm]
    exact h.1
  unfold s10lProfile
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · rw [le_div_iff₀ hcr']
    rw [← div_eq_inv_mul, le_div_iff₀ hKL0] at hlo
    linarith
  · rw [div_le_iff₀ hcr']
    exact hup

/-- **The relative profile bound** `PairSrcInputs.hprofR` for two tight profiles, at `η = τ`. -/
theorem s10l_profile_rel (p : Parameters) (hU : UniformEstimates p) {εD εE : ℕ → Scale}
    (hεD : Tendsto (fun n => (εD n).1) atTop (𝓝 0))
    (hεE : Tendsto (fun n => (εE n).1) atTop (𝓝 0)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ Cprof : ℝ, 1 ≤ Cprof ∧ ∀ r, 0 < r → ∀ ℓ : ℕ,
      s10lProfile p εE (r * rscale (ℓ + 1)) / s10lProfile p εD (r * rscale (ℓ + 1)) ≤
        Cprof * (s10lProfile p εE r / s10lProfile p εD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) := by
  obtain ⟨cD, CD, hcD, _hCD, hD⟩ := s10l_profile_ratio_eta p hU hεD hτ
  obtain ⟨cE, CE, _hcE, hCE, hE⟩ := s10l_profile_ratio_eta p hU hεE hτ
  refine ⟨max 1 (CE / cD), le_max_left _ _, fun r hr ℓ => ?_⟩
  have hρ : 0 < rscale (ℓ + 1) := rscale_pos _
  have hρ1 : rscale (ℓ + 1) ≤ 1 := by
    unfold rscale; exact pow_le_one₀ (by norm_num) (by norm_num)
  set x := r * rscale (ℓ + 1) with hx
  have hx0 : 0 < x := mul_pos hr hρ
  have hxr : x ≤ r := by
    calc x = r * rscale (ℓ + 1) := rfl
      _ ≤ r * 1 := by gcongr
      _ = r := mul_one r
  have hxr' : x / r = rscale (ℓ + 1) := by rw [hx]; field_simp
  obtain ⟨hDl, -⟩ := hD x r hx0 hxr
  obtain ⟨-, hEu⟩ := hE x r hx0 hxr
  rw [hxr'] at hDl hEu
  have hcDx := s10lProfile_pos p hU hεD hx0
  have hcDr := s10lProfile_pos p hU hεD hr
  have hcEx := s10lProfile_pos p hU hεE hx0
  have hcEr := s10lProfile_pos p hU hεE hr
  set A := s10lProfile p εE x
  set B := s10lProfile p εD x
  set A' := s10lProfile p εE r
  set B' := s10lProfile p εD r
  set s := rscale (ℓ + 1) with hs
  -- `A ≤ CE s^{ξQ-τ} A'`, `cD s^{ξQ+τ} B' ≤ B`
  have hA : A ≤ CE * s ^ (p.ξ.1 * Q p - τ) * A' := by
    rwa [div_le_iff₀ hcEr] at hEu
  have hB : cD * s ^ (p.ξ.1 * Q p + τ) * B' ≤ B := by
    rwa [le_div_iff₀ hcDr] at hDl
  have hspow : s ^ (p.ξ.1 * Q p - τ) / s ^ (p.ξ.1 * Q p + τ) = (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) := by
    rw [← Real.rpow_sub hρ, show p.ξ.1 * Q p - τ - (p.ξ.1 * Q p + τ) = -(2 * τ) by ring, hs]
    unfold rscale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  have hsp1 : 0 < s ^ (p.ξ.1 * Q p + τ) := Real.rpow_pos_of_pos hρ _
  have hsp2 : 0 < s ^ (p.ξ.1 * Q p - τ) := Real.rpow_pos_of_pos hρ _
  have hBpos : 0 < cD * s ^ (p.ξ.1 * Q p + τ) * B' := by positivity
  calc A / B ≤ (CE * s ^ (p.ξ.1 * Q p - τ) * A') / (cD * s ^ (p.ξ.1 * Q p + τ) * B') := by
        gcongr
    _ = (CE / cD) * (A' / B') * (s ^ (p.ξ.1 * Q p - τ) / s ^ (p.ξ.1 * Q p + τ)) := by
        field_simp
    _ ≤ max 1 (CE / cD) * (A' / B') * (s ^ (p.ξ.1 * Q p - τ) / s ^ (p.ξ.1 * Q p + τ)) := by
        gcongr
        exact le_max_right _ _
    _ = _ := by rw [hspow]

end PositiveQMetric

#print axioms PositiveQMetric.s10l_unit_ratio_eta
#print axioms PositiveQMetric.s10l_liminf_le_mul
#print axioms PositiveQMetric.s10l_profile_ratio_eta
#print axioms PositiveQMetric.s10l_profile_rel
