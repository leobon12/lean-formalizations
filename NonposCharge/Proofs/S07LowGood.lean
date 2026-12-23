import NonposCharge.Proofs.S07LowEvt

/-!
# Proposition 7.6 (`prop:lowevent`): the good outcomes have high probability
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Low

open S05Mta (tl tl_pos osc_tail bigBox mem_bigBox card_bigBox)

theorem tendsto_exp_tl {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 ≤ q) : Tendsto (fun k : ℕ => Real.exp (q * k) * tl c k) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (mul_pos (Real.exp_pos _) (tl_pos c k)).le) (fun k => ?_) (summable_exp_log hc 1 q).tendsto_atTop_zero
  rw [one_mul]
  refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) le_rfl (tl_pos c k).le (Real.exp_pos _).le

theorem tendsto_tl {c : ℝ} (hc : 0 < c) : Tendsto (tl c) atTop (𝓝 0) := by
  simpa using tendsto_exp_tl hc le_rfl

/-- The total bound of the bad outcomes tends to zero. -/
theorem tendsto_total (d : ℕ) {δ ca Ca cb Cb c C : ℝ} (hδ : 0 < δ) (hca : 0 < ca) (hcb : 0 < cb) (hc : 0 < c) (hC : 0 < C) :
    Tendsto (fun m : ℕ => Ca * tl ca m + Cb * tl cb ⌊δ / 8 * m⌋₊ +
      ((2 * (20 : ℕ) + 5) ^ d * Real.exp (d * Real.log 2 * m)) * (⌈δ * m⌉₊ * (2 * Real.exp (-((d + 2) * m))) + C * tl c ⌈δ * m⌉₊)) atTop (𝓝 0) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : Tendsto (fun m : ℕ => ⌊δ / 8 * (m : ℝ)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp (hcast.const_mul_atTop (by positivity))
  have h2 : Tendsto (fun m : ℕ => ⌈δ * (m : ℝ)⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp (hcast.const_mul_atTop hδ)
  have hl := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 : Tendsto (fun m : ℕ => ((2 * (20 : ℕ) + 5) ^ d * Real.exp (d * Real.log 2 * m)) * (⌈δ * m⌉₊ * (2 * Real.exp (-((d + 2) * m))) + C * tl c ⌈δ * m⌉₊)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun m : ℕ => (2 * (20 : ℕ) + 5 : ℝ) ^ d * (2 * (δ + 1)) * Real.exp (-(m : ℝ)) +
        (2 * (20 : ℕ) + 5 : ℝ) ^ d * C * (Real.exp (d * Real.log 2 / δ * (⌈δ * (m : ℝ)⌉₊ : ℕ)) * tl c ⌈δ * (m : ℝ)⌉₊)) atTop (𝓝 0) := by
      have a1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcast).const_mul ((2 * (20 : ℕ) + 5 : ℝ) ^ d * (2 * (δ + 1)))
      have a2 := ((tendsto_exp_tl hc (q := d * Real.log 2 / δ) (by positivity)).comp h2).const_mul ((2 * (20 : ℕ) + 5 : ℝ) ^ d * C)
      simpa using a1.add a2
    refine squeeze_zero (fun m => ?_) (fun m => ?_) h4
    · have := tl_pos c ⌈δ * m⌉₊; positivity
    · have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have b1 : Real.exp (d * Real.log 2 * m) ≤ Real.exp (d * Real.log 2 / δ * (⌈δ * (m : ℝ)⌉₊ : ℕ)) := by
        refine Real.exp_le_exp.2 ?_
        calc d * Real.log 2 * m = d * Real.log 2 / δ * (δ * m) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
      have b2 : (⌈δ * (m : ℝ)⌉₊ : ℝ) ≤ (δ + 1) * Real.exp m := by
        have c1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ * (m : ℝ))).le
        have c2 := Real.add_one_le_exp (m : ℝ)
        nlinarith
      have b3 : Real.exp (d * Real.log 2 * m) * (Real.exp m * Real.exp (-((d + 2) * m))) ≤ Real.exp (-(m : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : (d : ℝ) * Real.log 2 * m ≤ d * m := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right d.cast_nonneg hl1) hm
        nlinarith
      have ht := tl_pos c ⌈δ * m⌉₊
      calc _ = (2 * (20 : ℕ) + 5 : ℝ) ^ d * 2 * (⌈δ * (m : ℝ)⌉₊ * (Real.exp (d * Real.log 2 * m) * Real.exp (-((d + 2) * m)))) +
            (2 * (20 : ℕ) + 5 : ℝ) ^ d * C * (Real.exp (d * Real.log 2 * m) * tl c ⌈δ * m⌉₊) := by ring
        _ ≤ (2 * (20 : ℕ) + 5 : ℝ) ^ d * 2 * (((δ + 1) * Real.exp m) * (Real.exp (d * Real.log 2 * m) * Real.exp (-((d + 2) * m)))) +
            (2 * (20 : ℕ) + 5 : ℝ) ^ d * C * (Real.exp (d * Real.log 2 / δ * (⌈δ * (m : ℝ)⌉₊ : ℕ)) * tl c ⌈δ * m⌉₊) := by gcongr
        _ = (2 * (20 : ℕ) + 5 : ℝ) ^ d * (2 * (δ + 1)) * (Real.exp (d * Real.log 2 * m) * (Real.exp m * Real.exp (-((d + 2) * m)))) +
            (2 * (20 : ℕ) + 5 : ℝ) ^ d * C * (Real.exp (d * Real.log 2 / δ * (⌈δ * (m : ℝ)⌉₊ : ℕ)) * tl c ⌈δ * m⌉₊) := by ring
        _ ≤ _ := by gcongr
  simpa using (((tendsto_tl hca).const_mul Ca).add (((tendsto_tl hcb).comp h1).const_mul Cb)).add h3

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- Step 2 (ii): the escape distance of `H_m`. -/
theorem tail_esc (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {δ : ℝ} (hδ : 0 < δ) : ∃ (c C : ℝ) (m₁ : ℕ), 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), m₁ ≤ m →
      P {ω | ¬ ENNReal.ofReal ((2 : ℝ) ^ (-((chi K ξ + δ) * m))) ≤ escape ξ (S.sharp m ω) (cbox 0 3) (1 / 16)} ≤ ENNReal.ofReal (C * tl c ⌊δ / 8 * m⌋₊) := by
  obtain ⟨c, C, hc, hC, h⟩ := escape_tail hd K hξ (cbox 0 3) (1 / 16) (isCompact_cbox _ _).isBounded (by norm_num)
  obtain ⟨b, hb, hlow⟩ := (normalizer_lower_ratio.{_, 0, 0} hd K hξ).1 (δ / 2) (half_pos hδ)
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  set a₀ := S₀.a ξ 0 with ha₀
  have ha₀0 : 0 < a₀ := S₀.a_pos hξ 0
  have hlim : Tendsto (fun m : ℕ => Real.exp (-(δ / 8 * (m : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hlim.eventually_le_const (mul_pos hb ha₀0))
  refine ⟨c, C, m₁, hc, hC, fun {Ω _ P} S m hm => ?_⟩
  set j := ⌊δ / 8 * (m : ℝ)⌋₊ with hj
  refine (measure_mono fun ω hω => ?_).trans (h S m j j.cast_nonneg)
  refine lt_of_lt_of_le (not_le.1 hω) (ENNReal.ofReal_le_ofReal ?_)
  have h1 := hlow S 0 m
  rw [zero_add, S.a_eq S₀ ξ 0, ← ha₀] at h1
  have h2 := hm₁ m hm
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have h3 : (j : ℝ) ≤ δ / 8 * m := Nat.floor_le (by positivity)
  have hl := Real.log_two_gt_d9
  have h4 : (2 : ℝ) ^ (-((chi K ξ + δ) * m)) ≤ Real.exp (-(j : ℝ)) * (Real.exp (-(δ / 8 * (m : ℝ))) * (2 : ℝ) ^ (-(chi K ξ + δ / 2) * m)) := by
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ δ * m := by positivity
    nlinarith
  refine h4.trans (mul_le_mul_of_nonneg_left (le_trans ?_ h1) (Real.exp_pos _).le)
  have h5 : (0 : ℝ) < (2 : ℝ) ^ (-(chi K ξ + δ / 2) * m) := Real.rpow_pos_of_pos two_pos _
  calc _ ≤ b * a₀ * (2 : ℝ) ^ (-(chi K ξ + δ / 2) * m) := mul_le_mul_of_nonneg_right h2 h5.le
    _ = b * (2 : ℝ) ^ (-(chi K ξ + δ / 2) * ((m : ℝ≥0) : ℝ)) * a₀ := by rw [NNReal.coe_natCast]; ring

/-- Steps 2 and 4: outcomes which are not good have small probability, uniformly in `n = m + N`. -/
theorem exists_good (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : ∃ θ : ℝ, 0 < θ ∧
    ∀ ε₁ ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) (θ * ε₁ ^ 2), ∀ p : ℝ, 0 < p → ∃ m₂ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m N : ℕ), m₂ ≤ m →
        P {ω | ¬ IsGood S ξ δ ε₁ m N ⌈δ * m⌉₊ ω} ≤ ENNReal.ofReal p := by
  obtain ⟨θ, c, C, hθ, hc, hC, hpt⟩ := tail_point hd K hξ
  refine ⟨θ, hθ, fun ε₁ hε δ hδ p hp => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hpt ε₁ hε δ hδ
  obtain ⟨ca, Ca, hca, hCa, hosc⟩ := osc_tail K hδ.1 (geo d) 1
  obtain ⟨cb, Cb, m₃, hcb, hCb, hesc⟩ := tail_esc hd K hξ hδ.1
  obtain ⟨m₄, hm₄⟩ := eventually_atTop.1 ((tendsto_total d (Ca := Ca) (Cb := Cb) hδ.1 hca hcb hc hC).eventually_le_const hp)
  refine ⟨max m₁ (max m₃ m₄), fun {Ω _ P} S m N hm => ?_⟩
  have h1 := (le_max_left _ _).trans hm
  have h3 := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have h4 := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  set k₀ := ⌈δ * (m : ℝ)⌉₊ with hk₀
  set β : ℝ := k₀ * (2 * Real.exp (-((d + 2) * m))) + C * tl c k₀ with hβ
  have hβ0 : 0 ≤ β := by have := tl_pos c k₀; positivity
  set A₁ : Set Ω := {ω | ¬ ∀ x ∈ (geo d).domPlus, ∀ y ∈ (geo d).domPlus, (∀ i, |x i - y i| ≤ 16 * (1 : Polynomial ℝ).eval (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) →
    |S.H 0 m x ω - S.H 0 m y ω| ≤ δ * m}
  set A₂ : Set Ω := {ω | ¬ ENNReal.ofReal ((2 : ℝ) ^ (-((chi K ξ + δ) * m))) ≤ escape ξ (S.sharp m ω) (cbox 0 3) (1 / 16)}
  set B : Zd d → Set Ω := fun p => {ω | ¬ ((∀ l < k₀, l ≤ N → ∀ v ∈ cbox (0 : Space d) 2, |hatH S m p l ω v| ≤ ε₁ * m) ∧
        ∀ (φ : Space d → ℝ) (Q : ℝ → Space d) (q q' : Space d) (x : ℝ → Space d), HigherDimLFPP.IsPcwC1Path Q q q' →
          IsSection φ Q (1 / 16) (1 / 8) (7 / 8) x → (∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), x τ ∈ cbox (0 : Space d) 2) → ∀ k, k₀ ≤ k → k ≤ N →
            ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) / 100)) * S.a ξ ((N - k : ℕ) : ℝ≥0) * Real.exp (ξ * hatH S m p k ω (x τ))) ≤
              5 ^ d * weightedLength ξ (hatH S m p N ω) Q)}
  have hbox : ∀ p : Zd d, latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) p ∈ cbox (0 : Space d) (5 / 2) → p ∈ bigBox d 20 m := fun p hp => by
    refine mem_bigBox fun i => ?_
    have h5 := hp i
    rw [HigherDimLFPP.DGZ.latPt_apply, PiLp.zero_apply, sub_zero, abs_mul, abs_of_pos (by have := scale_pos (-(m : ℝ)); positivity), Real.rpow_neg two_pos.le,
      Real.rpow_natCast, div_mul_eq_mul_div, div_le_iff₀ (by norm_num), inv_mul_le_iff₀ (by positivity)] at h5
    have h6 : (0 : ℝ) < 2 ^ m := by positivity
    push_cast
    linarith
  have hsplit : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ x, S.H 0 (m + l : ℕ) x ω = S.H 0 m x ω + S.H m (m + l : ℕ) x ω := by
    refine ae_all_iff.2 fun l => ?_
    filter_upwards [ae_band_split hd S ((m + l : ℕ) : ℝ≥0)] with ω hω x
    have := hω m (by exact_mod_cast Nat.le_add_right m l) x
    simpa only [NNReal.coe_natCast] using this
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ IsGood S ξ δ ε₁ m N k₀ ω} → ω ∈ (A₁ ∪ A₂) ∪ ⋃ p ∈ bigBox d 20 m, B p := by
    filter_upwards [hsplit] with ω hω hbad
    by_contra hno
    rw [mem_union, not_or, mem_union, not_or, mem_iUnion₂] at hno
    obtain ⟨⟨n1, n2⟩, n3⟩ := hno
    have g1 := not_not.1 n1
    have g3 : ∀ p : Zd d, latPt ((2 : ℝ) ^ (-(m : ℝ)) / 8) p ∈ cbox (0 : Space d) (5 / 2) → _ := fun p hp =>
      not_not.1 fun h : ω ∈ B p => n3 ⟨p, hbox p hp, h⟩
    refine hbad ⟨fun x hx y hy hxy => g1 x (cbox_subset_domPlus hx) y (cbox_subset_domPlus hy) fun i => (hxy i).trans ?_, not_not.1 n2, fun l _ => hω l,
      fun p hp => (g3 p hp).1, fun p hp => (g3 p hp).2⟩
    have := scale_pos (-(m : ℝ))
    rw [Polynomial.eval_one]
    linarith
  have hsum : P (⋃ p ∈ bigBox d 20 m, B p) ≤ ENNReal.ofReal (((2 * (20 : ℕ) + 5) ^ d * Real.exp (d * Real.log 2 * m)) * β) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ => hm₁ S m N h1 p).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_bigBox d 20 m) hβ0)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (hosc S m) (hesc S m h3))) hsum).trans ?_))
  have t1 := tl_pos ca m
  have t2 := tl_pos cb ⌊δ / 8 * (m : ℝ)⌋₊
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hm₄ m h4)

end NonposCharge.Proofs.S07Low
