import PositiveQMetric.S21.UnitRange
import PositiveQMetric.S21.ChainDrift

/-!
# SV-21.3: the Gaussian terminal term of the core chain

Blueprint SV-21.3: "its terminal term is smaller than the desired power error.
This uses Gaussian unit-ratio moments and (13.2)." The terminal condition of the
chain at depth `N` is `q^N A S_R ≤ cap₂ u_N`, `u_N = s_{r_N}(c)`, `S_R = s_R(0)`. Its
failure is a Gaussian lower deviation of `h_{r_N}(c) - h_R(0)`:

* `s21_unit_ratio_tail`: for `0 < r ≤ R`, `L, cap₂ > 0`,
  `P(cap₂ s_r(c) < L s_R(0)) ≤ 2 exp(-2T₀ + 2V)`, `T₀ = (log(cap₂/L) - ξQ log(R/r))/ξ`,
  `V = log(R/r) + 2 log⁺(‖c‖/R) + K` (centred Gaussian, Chernoff, variance bound);
* `s21_terminal_union`: union over a finite set of depths of the chain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Gaussian lower deviation of a unit ratio** (one depth). -/
theorem s21_unit_ratio_tail (p : Parameters) :
    ∃ K : ℝ, ∀ {r R L cap₂ : ℝ}, 0 < r → r ≤ R → 0 < L → 0 < cap₂ → ∀ c : Space p.d,
      normLGFLaw p.d {h | cap₂ * s21Unit p r c h < L * s21Unit p R 0 h} ≤
        ENNReal.ofReal (2 * Real.exp (-2 * ((Real.log (cap₂ / L) -
          p.ξ.1 * Q p * Real.log (R / r)) / p.ξ.1) +
          2 * (Real.log (R / r) + 2 * max 0 (Real.log (‖c - 0‖ / R)) + K))) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_sub_le hd2
  refine ⟨K, fun {r R L cap₂} hr hrR hL hcap c => ?_⟩
  have hR : 0 < R := hr.trans_le hrR
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set μ := normLGFLaw p.d
  set X : Distribution p.d → ℝ := fun h => sphereAvg h r c - sphereAvg h R 0 with hXdef
  obtain ⟨hgauss, hmean⟩ := hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 hr hR c 0
  have hvar : Var[X; μ] ≤ Real.log (R / r) + 2 * max 0 (Real.log (‖c - 0‖ / R)) + K :=
    (hK hnorm.1 hr hR c 0).1 hrR
  set T₀ := (Real.log (cap₂ / L) - p.ξ.1 * Q p * Real.log (R / r)) / p.ξ.1 with hT₀
  have htail := ScaleBin.gaussian_abs_tail_le (P := μ) (X := X) hgauss hmean (A := T₀) hvar
  have hsub : {h | cap₂ * s21Unit p r c h < L * s21Unit p R 0 h} ⊆ {h | T₀ ≤ |X h|} := by
    intro h hh
    simp only [mem_setOf_eq, s21Unit, abs_of_pos hr, abs_of_pos hR] at hh
    -- take logarithms
    have hpos1 : 0 < cap₂ * (r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r c)) := by
      positivity
    have hlog := Real.log_lt_log hpos1 hh
    rw [Real.log_mul hcap.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_mul hL.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow hr, Real.log_rpow hR] at hlog
    have hlogd : Real.log (R / r) = Real.log R - Real.log r := Real.log_div hR.ne' hr.ne'
    have hlogc : Real.log (cap₂ / L) = Real.log cap₂ - Real.log L := Real.log_div hcap.ne' hL.ne'
    have hX : X h * p.ξ.1 < -(T₀ * p.ξ.1) := by
      rw [hT₀, div_mul_cancel₀ _ hξ.ne', hlogd, hlogc]
      simp only [hXdef]
      nlinarith
    have hX' : X h < -T₀ := by
      by_contra hge
      push_neg at hge
      nlinarith
    show T₀ ≤ |X h|
    have := neg_le_abs (X h)
    linarith
  calc μ {h | cap₂ * s21Unit p r c h < L * s21Unit p R 0 h} ≤ μ {h | T₀ ≤ |X h|} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {h | T₀ ≤ |X h|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal htail

/-- **Union over finitely many depths.** -/
theorem s21_terminal_union {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι)
    (Bad : ι → Set Ω) {b : ι → ℝ} (hb : ∀ i ∈ I, μ (Bad i) ≤ ENNReal.ofReal (b i)) :
    μ {ω | ∃ i ∈ I, ω ∈ Bad i} ≤ ENNReal.ofReal (∑ i ∈ I, max (b i) 0) := by
  classical
  have hset : {ω | ∃ i ∈ I, ω ∈ Bad i} = ⋃ i ∈ I, Bad i := by ext ω; simp
  rw [hset]
  calc μ (⋃ i ∈ I, Bad i) ≤ ∑ i ∈ I, μ (Bad i) := measure_biUnion_finset_le I Bad
    _ ≤ ∑ i ∈ I, ENNReal.ofReal (max (b i) 0) :=
        Finset.sum_le_sum fun i hi => (hb i hi).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (∑ i ∈ I, max (b i) 0) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _).symm

/-- **The terminal term along the chain** (finitely many depths): with
`q = e^{-a}`, `r_N = (ρR/128) 64^{-N} ≤ R` and the chain centre in `K_{0,R}`,
`P(∃ N ∈ J, cap₂ u_N < q^N A S_R) ≤ Σ_{N ∈ J} 2 e^{-βN + D}`,
`β = 2a/ξ − 2(Q+1) log 64`. -/
theorem s21_terminal_depths (p : Parameters) {ρ A cap₂ a : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (hcap₂ : 0 < cap₂) :
    ∃ D : ℝ, ∀ R : ℝ, 0 < R → ∀ c : Space p.d, cubicalRadius (c - 0) ≤ 6 * R →
      ∀ J : Finset ℕ, (∀ N ∈ J, ρ / 128 * 64⁻¹ ^ N ≤ 1) →
      normLGFLaw p.d {h | ∃ N ∈ J, cap₂ * s21Unit p (ρ * R / 128 * 64⁻¹ ^ N) c h <
          Real.exp (-a) ^ N * A * s21Unit p R 0 h} ≤
        ENNReal.ofReal (∑ N ∈ J, max (2 * Real.exp (-(2 * a / p.ξ.1 -
          2 * (Q p + 1) * Real.log 64) * N + D)) 0) := by
  obtain ⟨K, hK⟩ := s21_unit_ratio_tail p
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set D := -(2 / p.ξ.1) * Real.log (cap₂ / A) + 2 * (Q p + 1) * Real.log (128 / ρ) +
    4 * max 0 (Real.log (Real.sqrt p.d * 6)) + 2 * K with hD
  refine ⟨D, fun R hR c hc J hJ => ?_⟩
  apply s21_terminal_union
  intro N hN
  have hr : 0 < ρ * R / 128 * 64⁻¹ ^ N := by positivity
  have hrR : ρ * R / 128 * 64⁻¹ ^ N ≤ R := by
    have := hJ N hN
    calc ρ * R / 128 * 64⁻¹ ^ N = (ρ / 128 * 64⁻¹ ^ N) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right this hR.le
      _ = R := one_mul R
  have hL : 0 < Real.exp (-a) ^ N * A := by positivity
  have htail := hK hr hrR hL hcap₂ c
  have hset : {h | ∃ N' ∈ ({N} : Finset ℕ), cap₂ * s21Unit p (ρ * R / 128 * 64⁻¹ ^ N') c h <
      Real.exp (-a) ^ N' * A * s21Unit p R 0 h} =
      {h | cap₂ * s21Unit p (ρ * R / 128 * 64⁻¹ ^ N) c h < Real.exp (-a) ^ N * A * s21Unit p R 0 h} := by
    ext h; simp
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  -- logarithms of the radii and of the cap ratio
  have h1 : Real.log (R / (ρ * R / 128 * 64⁻¹ ^ N)) = Real.log (128 / ρ) + N * Real.log 64 := by
    have : R / (ρ * R / 128 * 64⁻¹ ^ N) = 128 / ρ * 64 ^ N := by
      field_simp
      rw [one_div_pow, div_mul_cancel₀ _ (by positivity)]
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 : Real.log (cap₂ / (Real.exp (-a) ^ N * A)) = Real.log (cap₂ / A) + N * a := by
    have : cap₂ / (Real.exp (-a) ^ N * A) = cap₂ / A * Real.exp (N * a) := by
      rw [← Real.exp_nat_mul, show (N : ℝ) * -a = -(N * a) by ring, Real.exp_neg]
      field_simp
    rw [this, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h3 : max 0 (Real.log (‖c - 0‖ / R)) ≤ max 0 (Real.log (Real.sqrt p.d * 6)) := by
    rcases (norm_nonneg (c - 0)).eq_or_lt with h0 | h0
    · rw [← h0, zero_div, Real.log_zero, max_self]
      exact le_max_left _ _
    · apply max_le_max le_rfl
      have hb : ‖c - 0‖ / R ≤ Real.sqrt p.d * 6 := by
        rw [div_le_iff₀ hR]
        have := norm_le_sqrt_mul_cubicalRadius (c - 0)
        nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
      exact Real.log_le_log (div_pos h0 hR) hb
  rw [h1, h2]
  have e : (Real.log (cap₂ / A) + N * a - p.ξ.1 * Q p * (Real.log (128 / ρ) + N * Real.log 64)) /
      p.ξ.1 = Real.log (cap₂ / A) / p.ξ.1 + N * a / p.ξ.1 -
        Q p * (Real.log (128 / ρ) + N * Real.log 64) := by
    field_simp
  rw [e, hD]
  have e2 : 2 / p.ξ.1 * Real.log (cap₂ / A) = 2 * (Real.log (cap₂ / A) / p.ξ.1) := by ring
  have e3 : 2 * a / p.ξ.1 * N = 2 * (N * a / p.ξ.1) := by ring
  nlinarith [h3, e2, e3]

theorem s21Depth_radius_lt {r₀ : ℝ} {j : ℤ} (h : 4 * (64 : ℝ) ^ j ≤ r₀) :
    r₀ * 64⁻¹ ^ s21Depth r₀ j < 256 * (64 : ℝ) ^ j := by
  have hpos : 0 < 4 * (64 : ℝ) ^ j := by positivity
  have hr₀ : 0 < r₀ := hpos.trans_le h
  set x := Real.logb 64 (r₀ / (4 * (64 : ℝ) ^ j)) with hx
  have hlt : x < (s21Depth r₀ j : ℝ) + 1 := Nat.lt_floor_add_one x
  have h64 : (64 : ℝ) ^ x < (64 : ℝ) ^ ((s21Depth r₀ j : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [hx, Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_add (by norm_num),
    Real.rpow_natCast, Real.rpow_one] at h64
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hpos] at h64
  nlinarith

theorem s21Depth_ge {ρ R η : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hη : 0 < η) (hη1 : η ≤ 1) {j : ℤ}
    (hj : j ∈ HigherDimLQGMetric.scaleWin η R) (hdepth : 4 * (64 : ℝ) ^ j ≤ ρ * R / 128) :
    ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) + Real.logb 64 (ρ / 512) - 2 ≤
      s21Depth (ρ * R / 128) j := by
  have hW := s21_scaleWin_ncard_le hη hη1 hR
  have hup : (64 : ℝ) ^ j ≤ η * R := hj.2
  set x := Real.logb 64 (ρ * R / 128 / (4 * (64 : ℝ) ^ j)) with hx
  have hx0 : 0 ≤ x := Real.logb_nonneg (by norm_num) ((one_le_div (by positivity)).mpr hdepth)
  have hfl : x - 1 < (s21Depth (ρ * R / 128) j : ℝ) := by
    have := Nat.lt_floor_add_one x
    unfold s21Depth; linarith
  have hxlow : Real.logb 64 (ρ / 512) + Real.logb 64 η⁻¹ ≤ x := by
    rw [← Real.logb_mul (by positivity) (by positivity), hx]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    rw [show ρ / 512 * η⁻¹ = ρ * R / 128 / (4 * (η * R)) by field_simp; ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  linarith

/-- **The terminal component at the window level**: for small `η` and a chain
centre in `K_{0,R}`, no window depth fails the terminal condition outside
probability `C₃ e^{-rate |Win|}`, provided `β = 2a/ξ − 2(Q+1)log 64 ≥ rate + 1`. -/
theorem s21_terminal_window (p : Parameters) {ρ A cap₂ a : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (hcap₂ : 0 < cap₂)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤ 2 * a / p.ξ.1 - 2 * (Q p + 1) * Real.log 64) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 256 → η < ρ / 512 →
      ∀ c : Space p.d, cubicalRadius (c - 0) ≤ 6 * R →
      normLGFLaw p.d {h | ∃ j ∈ HigherDimLQGMetric.scaleWin η R,
          cap₂ * s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c h <
            Real.exp (-a) ^ s21Depth (ρ * R / 128) j * A * s21Unit p R 0 h} ≤
        ENNReal.ofReal (C₃ * Real.exp (-(1 + 2 * p.d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  obtain ⟨D, hD⟩ := s21_terminal_depths p (a := a) hρ hA hcap₂
  set β := 2 * a / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 with hβdef
  set rate := 1 + 2 * p.d * Real.log 64 with hrate
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hrate0 : 0 < rate := by have : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _; positivity
  set c₄ := 2 - Real.logb 64 (ρ / 512) with hc₄
  refine ⟨2 * Real.exp (D + β * |c₄|), by positivity, fun R hR η hη0 hη1 hηρ c hc => ?_⟩
  classical
  set W := HigherDimLQGMetric.scaleWin η R
  have hWfin : W.Finite := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  set Nf := s21Depth (ρ * R / 128)
  have hdepth : ∀ j ∈ W, 4 * (64 : ℝ) ^ j ≤ ρ * R / 128 := by
    intro j hj
    have : (64 : ℝ) ^ j ≤ η * R := hj.2
    nlinarith
  set J := hWfin.toFinset.image Nf with hJ
  have hJr : ∀ N ∈ J, ρ / 128 * 64⁻¹ ^ N ≤ 1 := by
    intro N hN
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hN
    rw [Set.Finite.mem_toFinset] at hj
    have h1 := s21Depth_radius_lt (hdepth j hj)
    have h2 : (64 : ℝ) ^ j ≤ η * R := hj.2
    have h3 : ρ * R / 128 * 64⁻¹ ^ Nf j = (ρ / 128 * 64⁻¹ ^ Nf j) * R := by ring
    rw [h3] at h1
    have : (ρ / 128 * 64⁻¹ ^ Nf j) * R < R := by nlinarith
    nlinarith
  have hsub : {h | ∃ j ∈ W, cap₂ * s21Unit p (ρ * R / 128 * 64⁻¹ ^ Nf j) c h <
      Real.exp (-a) ^ Nf j * A * s21Unit p R 0 h} ⊆
      {h | ∃ N ∈ J, cap₂ * s21Unit p (ρ * R / 128 * 64⁻¹ ^ N) c h <
        Real.exp (-a) ^ N * A * s21Unit p R 0 h} := by
    rintro h ⟨j, hj, hjh⟩
    exact ⟨Nf j, Finset.mem_image.mpr ⟨j, (Set.Finite.mem_toFinset _).mpr hj, rfl⟩, hjh⟩
  refine (measure_mono hsub).trans ((hD R hR c hc J hJr).trans (ENNReal.ofReal_le_ofReal ?_))
  -- the sum over depths
  have hNmin : ∀ N ∈ J, (W.ncard : ℝ) - c₄ ≤ N := by
    intro N hN
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hN
    rw [Set.Finite.mem_toFinset] at hj
    have := s21Depth_ge hρ hR hη0 (by linarith) hj (hdepth j hj)
    rw [hc₄]; linarith
  have hcardJ : (J.card : ℝ) ≤ W.ncard := by
    have h := Finset.card_image_le (s := hWfin.toFinset) (f := Nf)
    rw [← Set.ncard_eq_toFinset_card W hWfin] at h
    exact_mod_cast h
  have hterm : ∀ N ∈ J, max (2 * Real.exp (-β * N + D)) 0 ≤
      2 * Real.exp (D + β * |c₄|) * Real.exp (-(rate + 1) * W.ncard) := by
    intro N hN
    rw [max_eq_left (by positivity), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have h1 := hNmin N hN
    have hβ0 : rate + 1 ≤ β := hβ
    have hβpos : 0 ≤ β := by linarith
    have hc4 : -c₄ ≥ -|c₄| := neg_le_neg (le_abs_self c₄)
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) W.ncard]
  calc ∑ N ∈ J, max (2 * Real.exp (-β * N + D)) 0
      ≤ ∑ _N ∈ J, 2 * Real.exp (D + β * |c₄|) * Real.exp (-(rate + 1) * W.ncard) :=
        Finset.sum_le_sum hterm
    _ = J.card * (2 * Real.exp (D + β * |c₄|) * Real.exp (-(rate + 1) * W.ncard)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ W.ncard * (2 * Real.exp (D + β * |c₄|) * Real.exp (-(rate + 1) * W.ncard)) :=
        mul_le_mul_of_nonneg_right hcardJ (by positivity)
    _ ≤ 2 * Real.exp (D + β * |c₄|) * Real.exp (-rate * W.ncard) := by
        have hW0 : (0 : ℝ) ≤ W.ncard := Nat.cast_nonneg _
        have hx : (W.ncard : ℝ) * Real.exp (-W.ncard) ≤ 1 := by
          have := Real.add_one_le_exp (W.ncard : ℝ)
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith
        have he : Real.exp (-(rate + 1) * W.ncard) = Real.exp (-W.ncard) * Real.exp (-rate * W.ncard) := by
          rw [← Real.exp_add]; ring_nf
        rw [he]
        have hpos : 0 ≤ 2 * Real.exp (D + β * |c₄|) * Real.exp (-rate * W.ncard) := by positivity
        calc (W.ncard : ℝ) * (2 * Real.exp (D + β * |c₄|) *
              (Real.exp (-W.ncard) * Real.exp (-rate * W.ncard)))
            = (W.ncard * Real.exp (-W.ncard)) *
                (2 * Real.exp (D + β * |c₄|) * Real.exp (-rate * W.ncard)) := by ring
          _ ≤ 1 * (2 * Real.exp (D + β * |c₄|) * Real.exp (-rate * W.ncard)) :=
              mul_le_mul_of_nonneg_right hx hpos
          _ = _ := one_mul _

end PositiveQMetric

#print axioms PositiveQMetric.s21_unit_ratio_tail
#print axioms PositiveQMetric.s21_terminal_union
#print axioms PositiveQMetric.s21_terminal_depths
#print axioms PositiveQMetric.s21Depth_radius_lt
#print axioms PositiveQMetric.s21Depth_ge
#print axioms PositiveQMetric.s21_terminal_window
