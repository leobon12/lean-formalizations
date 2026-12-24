import ChargeContinuity.A2Osc

/-!
# `StA2`, (c) for two depths

`depth_tail`: the averages at the depths `k + l`, `l ≤ A log(k+2)`, against those at the depth `k`, at distance `Π(k) 2^{-k}`:
`P{sup_l sup_{x ∈ F, |x-y| ≤ Π(k)2^{-k}} |h_{k+l}(y) - h_k(x)| > u} ≤ C e^{Ck - cu²/log(k+2)}`, for every `u ≥ 0` (used in `StD1`, `StD2`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge.Proofs StrongConfluence
open NonposCharge (Setup)
open HigherDimLFPP.DGZ (cbox latPt)
open NonposCharge.Proofs.S05Mta (bigBox card_bigBox)
open StrongConfluence.Gbd (exists_cell exists_cbox_of_isBounded band_sup_tail exists_poly_geo_bound)
open StrongConfluence.Noi (zoom)
open scoped ENNReal NNReal

namespace ChargeContinuity.A2

theorem log_le (k : ℕ) : Real.log ((k : ℝ) + 2) ≤ k + 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)]

/-- union over the depths `l ≤ A log(k+2)` -/
theorem depth_union {A c C a : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (k : ℕ) (u : ℝ) {E : ℕ → Set Ω}
    (h : ∀ l : ℕ, (l : ℝ) ≤ A * Real.log (k + 2) → P (E l) ≤ ENNReal.ofReal (C * Real.exp (a * k - c * u ^ 2 / Real.log (k + 2)))) :
    P {ω | ∃ l : ℕ, (l : ℝ) ≤ A * Real.log (k + 2) ∧ ω ∈ E l} ≤ ENNReal.ofReal (oscB c ((A + 1) * C + (a + 1)) k u) := by
  have hl := log_ge k
  have hA' : 0 ≤ A * Real.log (k + 2) := by positivity
  set n := ⌊A * Real.log (k + 2)⌋₊ + 1 with hn
  have hsub : {ω | ∃ l : ℕ, (l : ℝ) ≤ A * Real.log (k + 2) ∧ ω ∈ E l} ⊆ ⋃ l ∈ Finset.range n, E l := by
    rintro ω ⟨l, h1, h2⟩
    exact mem_iUnion₂.2 ⟨l, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h1)), h2⟩
  have hcard : (n : ℝ) ≤ (A + 1) * Real.exp k := by
    have h1 := Nat.floor_le hA'
    have h2 := mul_le_mul_of_nonneg_left (log_le k) hA
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k : ℝ)) (by linarith : 0 ≤ A + 1)
    have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hn]; push_cast; nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun l hl' =>
    h l ((Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl'))).trans (Nat.floor_le hA'))).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (n : ℝ) * (C * Real.exp (a * k - c * u ^ 2 / Real.log (k + 2))) ≤ ((A + 1) * Real.exp k) * (C * Real.exp (a * k - c * u ^ 2 / Real.log (k + 2))) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (A + 1) * C * Real.exp ((a + 1) * k - c * u ^ 2 / Real.log (k + 2)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ oscB c ((A + 1) * C + (a + 1)) k u := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        have : 0 ≤ (A + 1) * C * k := by positivity
        linarith

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- the band `H_{k,k+l}` on a fixed region: `P{sup_F |H_{k,k+l}| > u} ≤ C e^{C(k+l) - cu²/(l+1)}` -/
theorem band_cells_tail {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k l : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, u < |S.H k (k + l) x ω|} ≤ ENNReal.ofReal (C * Real.exp (C * (k + l) - c * u ^ 2 / (l + 1))) := by
  obtain ⟨N, hN, -⟩ := exists_cbox_of_isBounded hF
  obtain ⟨c, C, hc, hC, h⟩ := band_sup_tail K 1
  have hlog := Real.log_nonneg one_le_two
  set D : ℝ := (2 * N + 5) ^ d with hD
  have hD0 : 0 < D := by positivity
  refine ⟨c, D * C + (d * Real.log 2 + C), hc, by positivity, fun {Ω _ P} S k l u hu => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hsub : {ω | ∃ x ∈ F, u < |S.H k (k + l) x ω|} ⊆ ⋃ n ∈ bigBox d N k, {ω | ∃ y ∈ cbox (0 : Space d) (1 : ℕ), u < |(zoom S (latPt (2⁻¹ ^ k) n) hr).H 0 l y ω|} := by
    rintro ω ⟨x, hx, hlt⟩
    obtain ⟨n, hn, y, hy, rfl⟩ := exists_cell N k (hN hx)
    refine mem_iUnion₂.2 ⟨n, hn, y, by simpa using hy, ?_⟩
    have g2 : (zoom S (latPt (2⁻¹ ^ k) n) hr).H 0 l y ω = S.H k (k + l) (latPt (2⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y) ω := by
      change S.H (0 + Noi.lev (2⁻¹ ^ k)) (l + Noi.lev (2⁻¹ ^ k)) (latPt (2⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y) ω = _
      rw [lev_half_pow, zero_add, add_comm (l : ℝ)]
    change u < |_|
    rwa [g2]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => h (zoom S (latPt (2⁻¹ ^ k) n) hr) l u hu).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (D * Real.exp (d * Real.log 2 * k)) * (C * Real.exp (C * l - c * u ^ 2 / (l + 1))) := mul_le_mul_of_nonneg_right (card_bigBox d N k) (mul_nonneg hC.le (Real.exp_pos _).le)
    _ = D * C * Real.exp (d * Real.log 2 * k + (C * l - c * u ^ 2 / (l + 1))) := by rw [mul_mul_mul_comm, ← Real.exp_add]
    _ ≤ _ := by
      refine mul_le_mul (by linarith [mul_nonneg d.cast_nonneg hlog]) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have a1 : 0 ≤ D * C * (k + l) := by positivity
      have a2 : 0 ≤ d * Real.log 2 * l := by positivity
      have a3 : 0 ≤ C * k := by positivity
      nlinarith

/-- **(c), two depths.** The constants depend on `K, φ, F, Π, A` only. -/
theorem depth_tail (hd : 2 ≤ d) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) (Q : Polynomial ℝ) {A : ℝ} (hA : 0 ≤ A) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ l : ℕ, (l : ℝ) ≤ A * Real.log (k + 2) ∧ ∃ x ∈ F, ∃ y : Space d, ‖x - y‖ ≤ Q.eval (k : ℝ) * 2⁻¹ ^ k ∧ u < |smoothAvg φ (S.h ω) (k + l) y - smoothAvg φ (S.h ω) k x|} ≤
        ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / Real.log (k + 2))) := by
  obtain ⟨M, hM⟩ := exists_poly_geo_bound Q
  have hF' : Bornology.IsBounded (Metric.cthickening M F) := hF.cthickening
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := H_osc_tail K hd φ hF Q
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := avg_sub_tail K hd φ hF'
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := band_cells_tail K hF'
  -- `k + l ≤ (1 + A)(k + 1)`
  have hkl : ∀ {k l : ℕ}, (l : ℝ) ≤ A * Real.log (k + 2) → (k : ℝ) + l ≤ (1 + A) * k + A := fun {k l} h => by
    have := h.trans (mul_le_mul_of_nonneg_left (log_le k) hA)
    linarith
  set B₂ : ℝ := C₂ * Real.exp (C₂ * A) with hB₂
  set B₃ : ℝ := C₃ * Real.exp (C₃ * A) with hB₃
  refine ⟨min (c₁ / 9) (min (c₂ / 18) (c₃ / (9 * (A + 2)))), C₁ + (((A + 1) * B₂ + (C₂ * (1 + A) + 1)) + ((A + 1) * B₃ + (C₃ * (1 + A) + 1))), by positivity, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have hu3 : 0 ≤ u / 3 := by positivity
  have hl := log_ge k
  let E₂ : ℕ → Set Ω := fun l => {ω | ∃ y ∈ Metric.cthickening M F, u / 3 < |smoothAvg φ (S.h ω) (k + l) y - S.H 0 (k + l : ℕ) y ω|}
  let E₃ : ℕ → Set Ω := fun l => {ω | ∃ y ∈ Metric.cthickening M F, u / 3 < |S.H k (k + l) y ω|}
  have p₁ : _ ≤ ENNReal.ofReal (oscB (c₁ / 9) C₁ k u) := (h₁ S k _ hu3).trans (le_of_eq (by rw [oscB]; congr 4; ring))
  have p₂ := depth_union (P := P) (E := E₂) (c := c₂ / 18) (C := B₂) (a := C₂ * (1 + A)) hA (by positivity) (by positivity) k u fun l hl' =>
    (h₂ S (k + l) _ hu3).trans (ENNReal.ofReal_le_ofReal (by
      rw [hB₂, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le
      have a1 := mul_le_mul_of_nonneg_left (hkl hl') hC₂.le
      have a2 : c₂ / 18 * u ^ 2 / Real.log (k + 2) ≤ c₂ * (u / 3) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hc₂.le (sq_nonneg u)]
      push_cast; linarith))
  have p₃ := depth_union (P := P) (E := E₃) (c := c₃ / (9 * (A + 2))) (C := B₃) (a := C₃ * (1 + A)) hA (by positivity) (by positivity) k u fun l hl' =>
    (h₃ S k l _ hu3).trans (ENNReal.ofReal_le_ofReal (by
      rw [hB₃, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₃.le
      have a1 := mul_le_mul_of_nonneg_left (hkl hl') hC₃.le
      have a2 : c₃ / (9 * (A + 2)) * u ^ 2 / Real.log (k + 2) ≤ c₃ * (u / 3) ^ 2 / (l + 1) := by
        have e : c₃ / (9 * (A + 2)) * u ^ 2 / Real.log (k + 2) = c₃ * (u / 3) ^ 2 / ((A + 2) * Real.log (k + 2)) := by
          have : Real.log ((k : ℝ) + 2) ≠ 0 := by positivity
          field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith))
  refine oscB_union (by positivity) (by positivity) k u (le_trans (measure_mono_ae ?_) (measure_union_le _ _)) p₁ (oscB_union (by positivity) (by positivity) k u (measure_union_le _ _) p₂ p₃)
  have hadd : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ x, S.H 0 (k + l : ℕ) x ω = S.H 0 k x ω + S.H k (k + l) x ω := ae_all_iff.2 fun l => by
    have := ae_band_add S (r := 0) (s := k) (t := k + l) k.cast_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
    simpa only [Nat.cast_add] using this
  filter_upwards [hadd] with ω hω
  rintro ⟨l, hl', x, hx, y, hxy, hlt⟩
  by_contra hn
  have hy : y ∈ Metric.cthickening (M : ℝ) F := Metric.mem_cthickening_of_dist_le y x _ F hx (by rw [dist_comm, dist_eq_norm]; exact hxy.trans (hM k))
  have hn' : ¬ (_ ∨ _ ∨ _) := hn
  simp only [E₂, E₃, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn'
  obtain ⟨b1, b2, b3⟩ := hn'
  have x1 := b1 x hx y hxy
  have x2 := abs_le.1 (b2 l hl' y hy)
  have x3 := abs_le.1 (b3 l hl' y hy)
  rw [hω l y] at x2
  have x4 := abs_le.1 (le_trans (le_add_of_nonneg_right (abs_nonneg _)) x1)
  have x5 : |S.H 0 k x ω - S.H 0 k y ω - (S.H 0 k x ω - smoothAvg φ (S.h ω) k x) * (-1) * (-1)| ≤ u / 3 := by
    refine (abs_sub _ _).trans (le_trans (le_of_eq ?_) x1)
    rw [mul_assoc, neg_one_mul, neg_neg, mul_one, abs_sub_comm (smoothAvg φ (S.h ω) k x)]
  have x6 := abs_le.1 x5
  exact hlt.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)

end ChargeContinuity.A2
