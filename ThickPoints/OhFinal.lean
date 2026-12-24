import ThickPoints.OhKernel
import ThickPoints.OgFinal
import ThickPoints.OfFinal
import ThickPoints.NfMain
import ThickPoints.StatementBKernels

/-!
# Theorem 10.1 without hypotheses, for every admissible kernel

`main_distance_exponents_kernel`, `main_point_to_point_kernel` have the types of `distance_exponents_kernel`, `point_to_point_kernel` in `Proofs.lean`. They use only theorems (`Nf.main_F9b`, `Of.main_L8a`, `Oe.main_L6`, `Og.main_L8c`).
Then the steps L8d, L8e and the theorems of `Proofs.lean` for the ball kernel and for the number `lfppExponent`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval ENNReal

namespace ThickPoints.Oh

universe u

/-! ### The steps F9b, L8a, L6, L8c -/

theorem stL8a : RT6.StL8a.{u} := Of.main_L8a Nf.main_F9b

theorem stL6 : RT6.StL6.{u} := Oe.main_L6 Nf.main_F9b

theorem stL8c : RT6.StL8c.{u} := Og.main_L8c Nf.main_F9b

/-- **L8d**, without hypotheses. -/
theorem stL8d : RT6.StL8d := main_L8d stL8a stL8c

/-- **L8e**, without hypotheses. -/
theorem stL8e : RT6.StL8e.{u} := main_L8e stL8a stL8c stL8a stL8c

variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Theorem 10.1 for every admissible kernel -/

/-- **Theorem 10.1(i) for every admissible `K`.** -/
theorem main_distance_exponents_kernel (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal) (m n)) →
        Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * lfppExponent d ξ)) := by
  have hprob := hW.isProbabilityMeasure
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  rw [(stL8d hd hξ hq).2.2.1]
  have hcross := (stL8a (by omega) hξ hq K hK P W H hW hH).2
  have hmeas : ∀ {Γ : Set (Curve d)} (n : ℕ), (Measurable fun ω => passageDist ξ (fun z => H n z ω) Γ) → Measurable fun ω => passageHeight ξ n (fun z => H n z ω) Γ := fun n h =>
    (Real.measurable_log.comp (h.ennreal_toReal.const_mul _)).const_mul _
  refine ⟨hcross, fun a ha => median_div (fun n => hmeas n ?_) hcross ha, fun A B hA hB hAB hAi hBi => ?_⟩
  · have h : ∀ ω, passageDist ξ (fun z => H n z ω) (crossings d) = ENNReal.ofReal (HigherDimLQGMetric.DGZ.acrossDist ξ (fun z => -H n z ω) 0 2 1) := fun ω =>
      Li.passageDist_crossings (by omega) ((hH n).continuous ω) ξ
    simp only [h]
    exact (HigherDimLQGMetric.DGZ.measurable_acrossDist (fun ω => ((hH n).continuous ω).neg) (fun z => ((hH n).measurable z).neg) ξ 0 2 1).ennreal_ofReal
  · have hlog := sets_limit_kernel stL8a stL6 hd hK hξ hq hW hH hA hB hAB hAi hBi
    have hpos := sets_pos_kernel hH ξ hA hB hAB (hAi.mono interior_subset) (hBi.mono interior_subset)
    have hdist : ∀ n, Measurable fun ω => passageDist ξ (fun z => H n z ω) (pathsBetween A B univ) := fun n => ST2.measurable_passageDist (hH n).continuous (hH n).measurable ξ A B
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-q)) := by
      filter_upwards [hlog] with ω h
      exact (tendsto_height hξ fun n => hpos n ω).2 h
    exact ⟨hlim, fun a ha => median_div (fun n => hmeas n (hdist n)) hlim ha, fun m hm => median_exponent (fun n => (hdist n).ennreal_toReal) hpos hlog hm⟩

/-- **Theorem 10.1(ii), (10.2), for every admissible `K`.** -/
theorem main_point_to_point_kernel (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (∀ᵐ ω ∂P, ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertionK K n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β))) ∧
    ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) →
      Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) := by
  have hprob := hW.isProbabilityMeasure
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  rw [(stL8d hd hξ hq).2.2.1]
  have hlim := points_limit_kernel stL8a stL6 hd hK hξ hq hW hH hU hUc hx hy hxy
  refine ⟨hlim, fun m hm => ?_⟩
  refine median_exponent (fun n => (measurable_points (hH n).continuous (hH n).measurable ξ hU hUc hx hy).ennreal_toReal) (fun n ω => ?_) ?_ hm
  · have h := ST2.passageDist_pos_lt_top ((hH n).continuous ω) ξ hU hUc hx hy hxy
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  · filter_upwards [hlim] with ω h
    have h0 := h 0
    rw [ST2.zero_charge] at h0
    simpa only [zero_mul, add_zero] using h0

/-! ### The theorems of `Proofs.lean`, without hypotheses -/

theorem main_lfppExponent_spec (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : IsLFPPExponent d ξ (lfppExponent d ξ) ∧ ∀ Q, IsLFPPExponent d ξ Q → Q = lfppExponent d ξ :=
  lfppExponent_spec stL8a stL8c hd hξ

theorem main_lfppExponent_eq_setCharge (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : NoiseKernel d) : lfppExponent d ξ = AllChargeCovariance.setCharge K ξ :=
  lfppExponent_eq_setCharge stL8a stL8c hd hξ K

theorem main_distance_exponents (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ)) :=
  distance_exponents stL8a stL8c stL8a stL8c hd hξ W hW H hH

theorem main_point_to_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β)) :=
  point_to_point stL8a stL8c stL8a stL8c hd hξ W hW H hH hU hUc hx hy hxy

theorem main_point_to_point_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (m : ℕ → ℝ) (hm : ∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) :=
  point_to_point_exponent stL8a stL8c stL8a stL8c hd hξ W hW H hH hU hUc hx hy hxy m hm

end ThickPoints.Oh
