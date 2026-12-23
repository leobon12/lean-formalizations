import NonposCharge.Proofs.S07GapProb
import NonposCharge.Proofs.S06Mar
import NonposCharge.Proofs.S06Mom

/-!
# Lemma 7.8 (`lem:nogap`), part 5: Step 4

At a contact index `j` with `R_j ≥ 2^{gj/2}` the `p`-th moment of `D_{H_j^{z₀,z₁}}(z₀,z₁;C_8)/B_j` is exponentially small.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Gap

/-- A bound outside a small event and a bound for the `4p`-th moment; `s` is a free level. -/
theorem moment_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {A : Set Ω} {p y s b C : ℝ}
    (hp : 0 < p) (hy : 0 ≤ y) (hs : 0 < s) (hb : 0 ≤ b) (hC : 0 ≤ C) (hX : ∀ ω ∉ A, X ω ≤ ENNReal.ofReal y) (hA : P A ≤ ENNReal.ofReal b)
    (hm : ∫⁻ ω, X ω ^ (4 * p) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, X ω ^ p ∂P ≤ ENNReal.ofReal (y ^ p + s ^ p * b + s ^ (-(3 * p)) * C) := by
  set A' := toMeasurable P A with hA'
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable P A
  have hs' : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hsp : ENNReal.ofReal s ^ (-(3 * p)) = ENNReal.ofReal (s ^ (-(3 * p))) := ENNReal.ofReal_rpow_of_pos hs
  have key : ∀ ω, X ω ^ p ≤ (ENNReal.ofReal (y ^ p) + A'.indicator (fun _ => ENNReal.ofReal (s ^ p)) ω) + ENNReal.ofReal (s ^ (-(3 * p))) * X ω ^ (4 * p) := by
    intro ω
    by_cases hω : ω ∈ A'
    · rw [indicator_of_mem hω]
      rcases le_total (X ω) (ENNReal.ofReal s) with h | h
      · refine le_trans ?_ (le_add_right (le_add_left le_rfl))
        rw [← ENNReal.ofReal_rpow_of_pos hs]
        exact ENNReal.rpow_le_rpow h hp.le
      · refine le_trans ?_ (le_add_left le_rfl)
        rw [← hsp]
        rcases eq_or_ne (X ω) ∞ with ht | ht
        · rw [ht, ENNReal.top_rpow_of_pos (by positivity : 0 < 4 * p), ENNReal.mul_top]
          · exact le_top
          · rw [hsp]; exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs _)).ne'
        · have h0 : X ω ≠ 0 := (pos_iff_ne_zero.2 hs').trans_le h |>.ne'
          have h1 : X ω ^ p = X ω ^ (-(3 * p)) * X ω ^ (4 * p) := by
            rw [← ENNReal.rpow_add _ _ h0 ht]; congr 1; ring
          rw [h1]
          refine mul_le_mul_left ?_ _
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by positivity))
    · have h1 : ω ∉ A := fun h => hω (subset_toMeasurable P A h)
      refine le_trans ?_ (le_add_right (le_add_right le_rfl))
      rw [← ENNReal.ofReal_rpow_of_nonneg hy hp.le]
      exact ENNReal.rpow_le_rpow (hX ω h1) hp.le
  refine (lintegral_mono key).trans ?_
  have hm1 : Measurable fun ω => ENNReal.ofReal (y ^ p) + A'.indicator (fun _ => ENNReal.ofReal (s ^ p)) ω :=
    Measurable.add (f := fun _ => ENNReal.ofReal (y ^ p)) measurable_const (measurable_const.indicator hA'm)
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy _
  have hsp0 : 0 ≤ s ^ p := Real.rpow_nonneg hs.le _
  have hsp1 : 0 ≤ s ^ (-(3 * p)) := Real.rpow_nonneg hs.le _
  rw [lintegral_add_left hm1, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator hA'm, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hA', measure_toMeasurable, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hyp (by positivity),
    ENNReal.ofReal_mul hsp0, ENNReal.ofReal_mul hsp1]
  gcongr

/-- The three terms are exponentially small, with the level `s = e^{c₂j/(2p)}`. -/
theorem three_terms_le {p y b C C₁ C₂ c₁ c₂ x : ℝ} (hp : 0 < p) (hy : 0 ≤ y) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc₂ : 0 ≤ c₂) (hx : 0 ≤ x)
    (h1 : y ≤ C₁ * Real.exp (-c₁ * x)) (h2 : b ≤ C₂ * Real.exp (-c₂ * x)) :
    y ^ p + Real.exp (c₂ * x / (2 * p)) ^ p * b + Real.exp (c₂ * x / (2 * p)) ^ (-(3 * p)) * C ≤
      (C₁ ^ p + C₂ + C) * Real.exp (-(min (p * c₁) (c₂ / 2)) * x) := by
  have e0 : ∀ z : ℝ, min (p * c₁) (c₂ / 2) ≤ z → Real.exp (-z * x) ≤ Real.exp (-(min (p * c₁) (c₂ / 2)) * x) := fun z hz =>
    Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hz hx; linarith)
  have t1 : y ^ p ≤ C₁ ^ p * Real.exp (-(min (p * c₁) (c₂ / 2)) * x) := by
    refine (Real.rpow_le_rpow hy h1 hp.le).trans ?_
    rw [Real.mul_rpow hC₁ (Real.exp_pos _).le, ← Real.exp_mul, show -c₁ * x * p = -(p * c₁) * x by ring]
    exact mul_le_mul_of_nonneg_left (e0 _ (min_le_left _ _)) (Real.rpow_nonneg hC₁ _)
  have t2 : Real.exp (c₂ * x / (2 * p)) ^ p * b ≤ C₂ * Real.exp (-(min (p * c₁) (c₂ / 2)) * x) := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Real.exp_pos _).le _)).trans ?_
    rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add, show c₂ * x / (2 * p) * p + -c₂ * x = -(c₂ / 2) * x by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (e0 _ (min_le_right _ _)) hC₂
  have t3 : Real.exp (c₂ * x / (2 * p)) ^ (-(3 * p)) * C ≤ C * Real.exp (-(min (p * c₁) (c₂ / 2)) * x) := by
    rw [← Real.exp_mul, mul_comm, show c₂ * x / (2 * p) * -(3 * p) = -(3 * (c₂ / 2)) * x by field_simp]
    exact mul_le_mul_of_nonneg_left (e0 _ ((min_le_right _ _).trans (by linarith))) hC
  linarith

/-- The bound of Proposition 7.7, divided by `B = R 𝒞`. -/
theorem good_value_le {Cn R C₃ τ g lam m j : ℝ} (hg : 0 < g) (hτg : τ ≤ g / 16) (hC : 0 < Cn) (hC₃ : 0 < C₃) (hlam : 0 < lam) (hm : 0 ≤ m)
    (hj : 0 ≤ j) (hmj : lam * m ≤ j) (hj2 : j ≤ 2 * (lam * m)) (hR0 : 0 < R) (hR : (2 : ℝ) ^ (g / 2 * j) ≤ R) :
    (2 * Cn * Real.exp (lam * τ * m) + C₃ * (2 : ℝ) ^ (-(m / 10)) * (R * Cn)) / (R * Cn) ≤ (2 + C₃) * Real.exp (-(min (g / 8) (1 / (40 * lam))) * j) := by
  have hlh : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set e₁ : ℝ := min (g / 8) (1 / (40 * lam)) with he₁
  have a1 : Real.exp (lam * τ * m) ≤ R * Real.exp (-e₁ * j) := by
    have b1 : Real.exp (g / 4 * j) ≤ R := by
      refine le_trans ?_ hR
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.2 ?_
      have : 1 / 2 * (g / 2 * j) ≤ Real.log 2 * (g / 2 * j) := mul_le_mul_of_nonneg_right hlh.le (by positivity)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have b2 : τ * (lam * m) ≤ g / 16 * j := mul_le_mul hτg hmj (by positivity) (by positivity)
    have b3 : e₁ * j ≤ g / 8 * j := mul_le_mul_of_nonneg_right (min_le_left _ _) hj
    have b4 : 0 ≤ g * j := by positivity
    linarith
  have a2 : (2 : ℝ) ^ (-(m / 10)) ≤ Real.exp (-e₁ * j) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have b1 : e₁ * j ≤ 1 / (40 * lam) * (2 * (lam * m)) := mul_le_mul (min_le_right _ _) hj2 hj (by positivity)
    have b2 : 1 / (40 * lam) * (2 * (lam * m)) = 1 / 2 * (m / 10) := by field_simp; ring
    have b3 : 1 / 2 * (m / 10) ≤ Real.log 2 * (m / 10) := mul_le_mul_of_nonneg_right hlh.le (by positivity)
    linarith
  rw [div_le_iff₀ (by positivity)]
  have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * Cn by positivity)
  have a4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 hC₃.le) (show 0 ≤ R * Cn by positivity)
  calc _ ≤ 2 * Cn * (R * Real.exp (-e₁ * j)) + C₃ * Real.exp (-e₁ * j) * (R * Cn) := add_le_add a3 a4
    _ = _ := by ring

/-- The probability of the two exceptional events. -/
theorem bad_prob_le {c₂ c₃ C₃ lam m j : ℝ} (hc₃ : 0 < c₃) (hC₃ : 0 < C₃) (hlam : 0 < lam) (hj : 0 ≤ j) (hj2 : j ≤ 2 * (lam * m)) :
    2 * Real.exp (-c₂ * j) + C₃ * Real.exp (-c₃ * m) ≤ (2 + C₃) * Real.exp (-(min c₂ (c₃ / (2 * lam))) * j) := by
  have a1 : Real.exp (-c₂ * j) ≤ Real.exp (-(min c₂ (c₃ / (2 * lam))) * j) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_left c₂ (c₃ / (2 * lam))) hj; linarith)
  have a2 : Real.exp (-c₃ * m) ≤ Real.exp (-(min c₂ (c₃ / (2 * lam))) * j) := Real.exp_le_exp.2 (by
    have b1 : min c₂ (c₃ / (2 * lam)) * j ≤ c₃ / (2 * lam) * (2 * (lam * m)) := mul_le_mul (min_le_right _ _) hj2 hj (by positivity)
    have b2 : c₃ / (2 * lam) * (2 * (lam * m)) = c₃ * m := by field_simp
    linarith)
  have := mul_le_mul_of_nonneg_left a2 hC₃.le
  linarith

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem center_mem {m : ℕ} (w : Target d m) : w.center ∈ cbox (0 : Space d) 3 := fun i => (w.site_mem i).trans (by norm_num)

/-- **Step 4**, the upper bound. -/
theorem exists_moment_decay (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {g : ℝ} (hg : 0 < g) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 200), ∃ (c C : ℝ) (j₀ : ℕ), 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (j : ℕ), j₀ ≤ j → S.envC ξ η j = S.a ξ j → (2 : ℝ) ^ (g / 2 * j) ≤ S.envR ξ η j →
        ∃ z₀ ∈ cbox (0 : Space d) 3, ∃ z₁ ∈ cbox (0 : Space d) 3, 1 / 4 ≤ ‖z₀ - z₁‖ ∧ ‖z₀ - z₁‖ ≤ 1 / 2 * ellZero d ∧
          ∫⁻ ω, (weightedDistanceIn ξ (fun x => S.inserted ξ j z₀ z₁ x ω) (cbox 0 8) z₀ z₁ / ENNReal.ofReal (S.envB ξ η j)) ^ pPar ξ ∂P ≤
            ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have hl0 := Real.log_pos one_lt_two
  have hp := pPar_pos hξ
  set τ : ℝ := min (min 1 (Real.log 2 / (20 * ξ))) (g / 16) with hτdef
  have hτ : 0 < τ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hτ1 : τ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hτg : τ ≤ g / 16 := min_le_right _ _
  obtain ⟨Cpp, hCpp⟩ := exists_isFloorConst.{0} K
  obtain ⟨c₃, C₃, m₃, hc₃, hC₃, hins⟩ := marked_to_inserted hd K hξ hq hCpp
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  obtain ⟨C₄, hC₄, hmom⟩ := inserted_distance_moments hd K hξ hq K₀
  obtain ⟨ηε, hηε, hF⟩ := exists_markF_le hd K hξ hq hτ hτ1
  set η : ℝ := min ηε (1 / 200) with hη
  have hηm : η ∈ Ioc (0 : ℝ) (1 / 200) := ⟨lt_min hηε (by norm_num), min_le_right _ _⟩
  obtain ⟨lam, c₂, j₁, hlam, hc₂, hF⟩ := hF η hηm (min_le_left _ _)
  have hlam0 : 0 < lam := by omega
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam0
  set e₁ : ℝ := min (g / 8) (1 / (40 * lam)) with he₁
  set e₂ : ℝ := min c₂ (c₃ / (2 * lam)) with he₂
  have he₂0 : 0 < e₂ := lt_min hc₂ (by positivity)
  have he₁0 : 0 < e₁ := lt_min (by positivity) (by positivity)
  refine ⟨η, hηm, min (pPar ξ * e₁) (e₂ / 2), (2 + C₃) ^ pPar ξ + (2 + C₃) + C₄, max j₁ (max (lam * max m₃ (mStar d)) (2 * lam)), lt_min (by positivity) (by positivity),
    by positivity, fun {Ω _ P} S j hj hCa hR => ?_⟩
  have g1 : j₁ ≤ j := (le_max_left _ _).trans hj
  have g2 : lam * max m₃ (mStar d) ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have g3 : 2 * lam ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hF' := hF S (expA ξ Cpp) j g1 hCa
  obtain ⟨m, hm⟩ : ∃ m, m = j / lam := ⟨_, rfl⟩
  rw [← hm] at hF'
  obtain ⟨w₀, w₁, hw, hP⟩ := hF'
  have hm1 : max m₃ (mStar d) ≤ m := hm ▸ (Nat.le_div_iff_mul_le hlam0).2 (by rw [mul_comm]; exact g2)
  have hmj : (lam : ℝ) * m ≤ j := by rw [hm]; exact_mod_cast Nat.mul_div_le j lam
  have hj2 : (j : ℝ) ≤ 2 * (lam * m) := by
    have h1 : (j : ℝ) < lam * m + lam := by rw [hm]; exact_mod_cast Nat.lt_mul_div_succ j hlam0
    have h2 : (2 : ℝ) * lam ≤ j := by exact_mod_cast g3
    linarith
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  set M : MarkData d := ⟨j, m, lam, w₀, w₁⟩ with hM
  have hV : M.Valid := ⟨(le_max_right _ _).trans hm1, hm.trans_le (Nat.div_le_self j lam), show (1 : ℝ) ≤ lam by exact_mod_cast hlam0, hw⟩
  have h7 := hins η hηm S M hV ((le_max_left _ _).trans hm1)
  have hB := S.envB_pos hξ η j
  have hC := S.envC_pos hξ η j
  have hRpos : 0 < S.envR ξ η j := one_pos.trans_le (S.one_le_envR ξ η j)
  have := S.isProbabilityMeasure
  refine ⟨w₀.center, center_mem w₀, w₁.center, center_mem w₁, hw.1, hw.2, ?_⟩
  have h4 := hmom S _ _ (henv η hηm S).2.1.1 (j : ℝ≥0) ⟨j, rfl⟩ w₀.center w₁.center (cbox 0 8) (Or.inr ⟨center_mem w₀, center_mem w₁, hw.1, hw.2, rfl⟩)
  rw [envProfile_nat] at h4
  set Y : ℝ := 2 * S.envC ξ η j * Real.exp (lam * τ * m) + C₃ * (2 : ℝ) ^ (-((m : ℝ) / 10)) * S.envB ξ η j with hY
  have hY0 : 0 ≤ Y := by positivity
  -- the bound for good outcomes
  have hYle : Y / S.envB ξ η j ≤ (2 + C₃) * Real.exp (-e₁ * j) :=
    good_value_le hg hτg hC hC₃ hlamR m.cast_nonneg hj0 hmj hj2 hRpos hR
  set A₁ : Set Ω := {ω | ¬ S.markF ξ η (expA ξ Cpp) M (S.levels ω) ≤ ENNReal.ofReal (S.envC ξ η j * Real.exp (lam * τ * m))} with hA₁
  have hbad := bad_prob_le (c₂ := c₂) hc₃ hC₃ hlamR hj0 hj2
  have hx := moment_split (P := P) (s := Real.exp (e₂ * j / (2 * pPar ξ))) hp (div_nonneg hY0 hB.le) (Real.exp_pos _) (by positivity) hC₄.le
    (A := A₁ ∪ _) (fun ω hω => ?_) ((measure_union_le _ _).trans ((add_le_add hP h7).trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm)) h4
  · exact hx.trans (ENNReal.ofReal_le_ofReal (three_terms_le hp (div_nonneg hY0 hB.le) hC₄.le (by positivity) (by positivity) he₂0.le hj0 hYle hbad))
  · rw [mem_union, not_or] at hω
    have h1 := not_not.1 hω.1
    have h2 := not_not.1 hω.2 τ ⟨hτ, min_le_left _ _⟩ h1
    rw [ENNReal.ofReal_div_of_pos hB]
    exact ENNReal.div_le_div_right h2 _

end NonposCharge.Proofs.S07Gap
