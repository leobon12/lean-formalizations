import NonposCharge.Proofs.S07GapGraph
import NonposCharge.Proofs.S07GapCon
import NonposCharge.Proofs.S07Low

/-!
# Lemma 7.8 (`lem:nogap`), part 4: Step 3

At a contact index `j`, with `m = ⌊j/λ⌋` and a large fixed integer `λ`: `F ≤ 𝒞_j e^{λτm}` outside an event of probability `2 e^{-cj}`. The number `log F` is concentrated on the scale `√j`, and it is
at most `log 𝒞_j + λεm + log 5` with probability at least `2^{-c₁m}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Gap

variable {d : ℕ} [NeZero d]

/-- Concentration about an unknown constant and one typical outcome. -/
theorem upper_of_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {E t b q ρ : ℝ} {A : Set Ω}
    (hq0 : 0 ≤ q) (hc : P.real {ω | t < |X ω - E|} ≤ q) (hA : ENNReal.ofReal ρ ≤ P A) (hqρ : q < ρ) (hXA : ∀ ω ∈ A, X ω ≤ b) :
    P {ω | ¬ X ω ≤ b + 2 * t} ≤ ENNReal.ofReal q := by
  have hc' : P {ω | t < |X ω - E|} ≤ ENNReal.ofReal q := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0).2 hc
  obtain ⟨ω, hω, hω'⟩ : ∃ ω ∈ A, ¬ t < |X ω - E| := by
    by_contra hcon
    push Not at hcon
    have h1 := hA.trans ((measure_mono fun ω hω => hcon ω hω).trans hc')
    exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (hq0.trans_lt hqρ)).2 hqρ))
  have h1 := (abs_le.1 (not_lt.1 hω')).1
  have h2 := hXA ω hω
  refine (measure_mono fun ω' hω'' => ?_).trans hc'
  have h3 : b + 2 * t < X ω' := not_le.1 hω''
  exact (show t < X ω' - E by linarith).trans_le (le_abs_self _)

/-- **Step 3.** -/
theorem exists_markF_le (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ ηε : ℝ, 0 < ηε ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), η ≤ ηε → ∃ (lam : ℕ) (c : ℝ) (j₀ : ℕ), 2 ≤ lam ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (a j : ℕ), j₀ ≤ j → S.envC ξ η j = S.a ξ j →
        ∃ w₀ w₁ : Target d (j / lam), TargetPair w₀ w₁ ∧
          P {ω | ¬ S.markF ξ η a ⟨j, j / lam, lam, w₀, w₁⟩ (S.levels ω) ≤
            ENNReal.ofReal (S.envC ξ η j * Real.exp (lam * τ * (j / lam : ℕ)))} ≤ ENNReal.ofReal (2 * Real.exp (-c * j)) := by
  obtain ⟨CL, hCL, hcon⟩ := exists_markF_concentration K hξ
  obtain ⟨ηε, hηε, hcheap⟩ := cheap_marked_graphs hd K hξ hq (τ / 8) ⟨by positivity, by linarith⟩
  refine ⟨ηε, hηε, fun η hη hηη => ?_⟩
  obtain ⟨m₂, hm₂⟩ := hcheap η hη hηη 1
  set c : ℝ := (τ / 16) ^ 2 / (8 * CL ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set c₁ : ℝ := 2 * (d : ℝ) + 1 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨lam, hlam⟩ := exists_nat_ge (max 2 (2 * c₁ / c))
  have hlam2' : (2 : ℝ) ≤ lam := (le_max_left _ _).trans hlam
  have hlam2 : 2 ≤ lam := by exact_mod_cast hlam2'
  have hlamc : 2 * c₁ ≤ c * lam := by
    have := (div_le_iff₀ hc0).1 ((le_max_right _ _).trans hlam)
    linarith
  obtain ⟨j₁, hj₁⟩ := exists_nat_ge (max (2 / c) (16 / τ))
  refine ⟨lam, c, max (max j₁ 1) (max (lam * m₂) (lam ^ 2)), hlam2, hc0, fun {Ω _ P} S a j hj hCa => ?_⟩
  have g1 : j₁ ≤ j := ((le_max_left _ _).trans (le_max_left _ _)).trans hj
  have g2 : 1 ≤ j := ((le_max_right _ _).trans (le_max_left _ _)).trans hj
  have g3 : lam * m₂ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have g4 : lam ^ 2 ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hlam0 : 0 < lam := by omega
  set m : ℕ := j / lam with hm
  have hmj : lam * m ≤ j := Nat.mul_div_le j lam
  have hmj' : j < lam * m + lam := Nat.lt_mul_div_succ j hlam0
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast g2
  have hj0 : (0 : ℝ) < j := by linarith
  have hmjR : (lam : ℝ) * m ≤ j := by exact_mod_cast hmj
  have hmjR' : (j : ℝ) < lam * m + lam := by exact_mod_cast hmj'
  have g4R : (lam : ℝ) ^ 2 ≤ j := by exact_mod_cast g4
  have g1R : max (2 / c) (16 / τ) ≤ j := hj₁.trans (by exact_mod_cast g1)
  have hcj : 2 ≤ c * j := by
    have := (div_le_iff₀ hc0).1 ((le_max_left _ _).trans g1R)
    linarith
  have hτj : 16 ≤ τ * j := by
    have := (div_le_iff₀ hτ).1 ((le_max_right _ _).trans g1R)
    linarith
  -- `j ≤ 2 λ m`
  have hj2 : (j : ℝ) ≤ 2 * (lam * m) := by nlinarith
  obtain ⟨w₀, w₁, hw, hP⟩ := hm₂ S m j ((Nat.le_div_iff_mul_le hlam0).2 (by rw [mul_comm]; exact g3)) ((Nat.mul_le_mul_right m hlam2).trans hmj)
    (by rw [one_mul, hCa])
  refine ⟨w₀, w₁, hw, ?_⟩
  have := S.isProbabilityMeasure
  set M : MarkData d := ⟨j, m, lam, w₀, w₁⟩ with hM
  have hMl : 0 ≤ M.lam := Nat.cast_nonneg lam
  have hC := S.envC_pos hξ η j
  obtain ⟨E, hE⟩ := hcon S η a M hMl (Nat.div_le_self j lam)
  have hpos : ∀ ω, 0 < (S.markF ξ η a M (S.levels ω)).toReal := fun ω =>
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 (mul_pos two_pos hC)).trans_le (le_markF S hξ η a M hMl _)).ne' (markF_lt_top S ξ η a M _).ne
  -- the tail at `t = τ j / 16`
  have htail : P.real {ω | τ / 16 * j < |Real.log (S.markF ξ η a M (S.levels ω)).toReal - E|} ≤ 2 * Real.exp (-c * j) := by
    refine (hE (τ / 16 * j) (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    have hs := Real.sq_sqrt hj0.le
    have hs0 := Real.sqrt_nonneg (j : ℝ)
    have h1 : (lam : ℝ) ≤ √(j : ℝ) := Real.le_sqrt_of_sq_le g4R
    have h2 : (CL * (√(j : ℝ) + lam)) ^ 2 ≤ 4 * CL ^ 2 * j := by
      calc _ ≤ (CL * (√(j : ℝ) + √(j : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hCL.le) 2
        _ = 4 * CL ^ 2 * √(j : ℝ) ^ 2 := by ring
        _ = _ := by rw [hs]
    have h3 : 0 < (CL * (√(j : ℝ) + lam)) ^ 2 := by positivity
    change -(τ / 16 * (j : ℝ)) ^ 2 / (2 * (CL * (√(j : ℝ) + lam)) ^ 2) ≤ _
    rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc c * j * (2 * (CL * (√(j : ℝ) + lam)) ^ 2) ≤ c * j * (2 * (4 * CL ^ 2 * j)) := by gcongr
      _ = (τ / 16 * j) ^ 2 := by rw [hc]; field_simp; ring
  -- comparison with the probability of the cheap event
  have hsmall : 2 * Real.exp (-c * j) < (2 : ℝ) ^ (-(c₁ * m)) := by
    have hl2 := Real.log_two_lt_d9
    have hl0 := Real.log_pos one_lt_two
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log two_pos, ← Real.exp_add, Real.exp_log two_pos]
    refine Real.exp_lt_exp.2 ?_
    have h1 : 2 * (c₁ * m) ≤ c * j := by
      calc 2 * (c₁ * m) = 2 * c₁ * m := by ring
        _ ≤ c * lam * m := mul_le_mul_of_nonneg_right hlamc m.cast_nonneg
        _ = c * (lam * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmjR hc0.le
    have h2 : Real.log 2 * (c₁ * m) ≤ 1 * (c₁ * m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hup := upper_of_concentration (P := P) (b := Real.log (5 * S.envC ξ η j * Real.exp (lam * (τ / 8) * m))) (by positivity) htail hP hsmall (by
    rintro ω ⟨Q, x, y, hQ, h2, hlen, hU⟩
    have h1 := markF_le_of_cheap S hξ a M hMl (show 0 ≤ τ / 8 by positivity) hCa.ge hQ h2 hlen hU
    exact Real.log_le_log (hpos ω) (ENNReal.toReal_le_of_le_ofReal (by positivity) h1))
  refine (measure_mono fun ω hω => ?_).trans hup
  refine fun hle => hω ?_
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) hC.ne', Real.log_exp] at hle
  have h5 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h6 : Real.log (S.markF ξ η a M (S.levels ω)).toReal ≤ Real.log (S.envC ξ η j) + lam * τ * m := by
    have e1 : τ * j ≤ τ * (2 * (lam * m)) := mul_le_mul_of_nonneg_left hj2 hτ.le
    linarith
  rw [← ENNReal.ofReal_toReal (markF_lt_top S ξ η a M (S.levels ω)).ne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log (hpos ω), ← Real.exp_log hC, ← Real.exp_add]
  exact Real.exp_le_exp.2 h6

end NonposCharge.Proofs.S07Gap
