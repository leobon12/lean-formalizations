import Mathlib

/-!
# PR-SV-10 round 4: layering by oscillation levels (abstract measure theory)

The inverse shell moment is controlled by splitting the sample space by the level `k` of the
coarse-field oscillation: on the event "oscillation ≤ B" the integrand is at most `A₀ Z`, and
otherwise it is at most `A_k Z` on a bad event of level `k`. Cauchy–Schwarz on each layer gives
`∫ X ≤ (A₀ + Σ_k A_k P(Bad_k)^{1/2}) (∫ Z²)^{1/2}` (`s10l_layer_bound`); the series is finite for
Gaussian tails against exponential prefactors (`s10l_tsum_gauss_lt_top`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Cauchy–Schwarz against an indicator. -/
theorem s10l_lintegral_indicator_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) {S : Set Ω} (hS : MeasurableSet S) :
    ∫⁻ ω, S.indicator Z ω ∂P ≤ P S ^ (1 / 2 : ℝ) * (∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  have hI : AEMeasurable (S.indicator fun _ => (1 : ℝ≥0∞)) P :=
    (measurable_const.indicator hS).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hI hZ
  have e : (fun ω => S.indicator Z ω) = (S.indicator fun _ => (1 : ℝ≥0∞)) * Z := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  have e2 : (fun ω => (S.indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ (2 : ℝ)) =
      S.indicator fun _ => (1 : ℝ≥0∞) := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [e2, lintegral_indicator_const hS, one_mul]

/-- **Layering bound.** -/
theorem s10l_layer_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Z : Ω → ℝ≥0∞) (hZ : AEMeasurable Z P) (A0 : ℝ≥0∞) (A : ℕ → ℝ≥0∞) (Bad : ℕ → Set Ω)
    (hdom : ∀ ω, X ω ≤ A0 * Z ω ∨ ∃ k, ω ∈ Bad k ∧ X ω ≤ A k * Z ω) :
    ∫⁻ ω, X ω ∂P ≤
      (A0 + ∑' k, A k * P (Bad k) ^ (1 / 2 : ℝ)) * (∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  set Mk : ℕ → Set Ω := fun k => toMeasurable P (Bad k) with hMk
  have hMm : ∀ k, MeasurableSet (Mk k) := fun k => measurableSet_toMeasurable _ _
  set N := (∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) with hN
  have hpt : ∀ ω, X ω ≤ A0 * Z ω + ∑' k, A k * (Mk k).indicator Z ω := by
    intro ω
    rcases hdom ω with h | ⟨k, hk, h⟩
    · exact h.trans le_self_add
    · refine h.trans (le_trans ?_ le_add_self)
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum k)
      rw [indicator_of_mem (subset_toMeasurable P (Bad k) hk)]
  have hZ1 : ∫⁻ ω, Z ω ∂P ≤ N := by
    have h := s10l_lintegral_indicator_le P hZ MeasurableSet.univ
    simp only [indicator_univ, measure_univ, ENNReal.one_rpow, one_mul] at h
    exact h
  have hZk : ∀ k, ∫⁻ ω, (Mk k).indicator Z ω ∂P ≤ P (Bad k) ^ (1 / 2 : ℝ) * N := by
    intro k
    have h := s10l_lintegral_indicator_le P hZ (hMm k)
    rwa [hMk, measure_toMeasurable] at h
  calc ∫⁻ ω, X ω ∂P ≤ ∫⁻ ω, (A0 * Z ω + ∑' k, A k * (Mk k).indicator Z ω) ∂P :=
        lintegral_mono hpt
    _ = A0 * ∫⁻ ω, Z ω ∂P + ∑' k, A k * ∫⁻ ω, (Mk k).indicator Z ω ∂P := by
        rw [lintegral_add_left' (hZ.const_mul A0), lintegral_const_mul'' _ hZ,
          lintegral_tsum fun k => ((hZ.indicator (hMm k)).const_mul (A k))]
        congr 1
        refine tsum_congr fun k => ?_
        exact lintegral_const_mul'' _ (hZ.indicator (hMm k))
    _ ≤ A0 * N + ∑' k, A k * (P (Bad k) ^ (1 / 2 : ℝ) * N) := by
        gcongr with k
        · exact hZk k
    _ = (A0 + ∑' k, A k * P (Bad k) ^ (1 / 2 : ℝ)) * N := by
        rw [add_mul, ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun k => ?_
        rw [mul_assoc]

/-- An elementary bound: `b k - k²/(2 s) ≤ (b+1)² s / 2 - k`. -/
theorem s10l_quad_le (b s : ℝ) (hs : 0 < s) (k : ℝ) :
    b * k - k ^ 2 / (2 * s) ≤ (b + 1) ^ 2 * s / 2 - k := by
  have h : (b + 1) * k - (b + 1) ^ 2 * s / 2 ≤ k ^ 2 / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (k - (b + 1) * s)]
  linarith

/-- **Gaussian tails beat exponential prefactors.** -/
theorem s10l_tsum_gauss_lt_top (κ ξ a B s : ℝ) (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s) :
    ∑' k : ℕ, ENNReal.ofReal (κ * Real.exp (ξ * (B + ((k : ℝ) + 1)))) ^ a *
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s)) ^ (1 / 2 : ℝ) < ⊤ := by
  set b : ℝ := a * ξ with hb
  set K0 : ℝ := κ ^ a * Real.exp (a * ξ * (B + 1)) * 2 with hK0
  have hK0n : 0 ≤ K0 := by positivity
  set f : ℕ → ℝ := fun k => K0 * Real.exp ((b + 1) ^ 2 * s / 2) * Real.exp (-(k : ℝ))
    with hf
  have hfs : Summable f := (Real.summable_exp_neg_nat).mul_left _
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hterm : ∀ k : ℕ, ENNReal.ofReal (κ * Real.exp (ξ * (B + ((k : ℝ) + 1)))) ^ a *
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (f k) := by
    intro k
    have hx0 : 0 ≤ κ * Real.exp (ξ * (B + ((k : ℝ) + 1))) := by positivity
    have hy0 : 0 ≤ 2 * Real.exp (-(k : ℝ) ^ 2 / s) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hx0 ha.le, ENNReal.ofReal_rpow_of_nonneg hy0 (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hκ (Real.exp_pos _).le, Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hq := s10l_quad_le b s hs k
    have he : Real.exp (ξ * (B + ((k : ℝ) + 1)) * a) * Real.exp (-(k : ℝ) ^ 2 / s * (1 / 2)) ≤
        Real.exp (a * ξ * (B + 1)) * (Real.exp ((b + 1) ^ 2 * s / 2) * Real.exp (-(k : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e1 : -(k : ℝ) ^ 2 / s * (1 / 2) = -((k : ℝ) ^ 2 / (2 * s)) := by
        field_simp
      rw [e1]
      rw [hb] at hq
      nlinarith [hq]
    calc κ ^ a * Real.exp (ξ * (B + ((k : ℝ) + 1)) * a) *
          (2 ^ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) ^ 2 / s * (1 / 2)))
        = κ ^ a * 2 ^ (1 / 2 : ℝ) *
            (Real.exp (ξ * (B + ((k : ℝ) + 1)) * a) * Real.exp (-(k : ℝ) ^ 2 / s * (1 / 2))) := by
          ring
      _ ≤ κ ^ a * 2 * (Real.exp (a * ξ * (B + 1)) *
            (Real.exp ((b + 1) ^ 2 * s / 2) * Real.exp (-(k : ℝ)))) := by
          gcongr
      _ = f k := by simp only [hf, hK0]; ring
  calc ∑' k : ℕ, ENNReal.ofReal (κ * Real.exp (ξ * (B + ((k : ℝ) + 1)))) ^ a *
        ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2 / s)) ^ (1 / 2 : ℝ)
      ≤ ∑' k, ENNReal.ofReal (f k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k, f k) := (ENNReal.ofReal_tsum_of_nonneg hf0 hfs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

end PositiveQMetric

#print axioms PositiveQMetric.s10l_lintegral_indicator_le
#print axioms PositiveQMetric.s10l_layer_bound
#print axioms PositiveQMetric.s10l_tsum_gauss_lt_top
