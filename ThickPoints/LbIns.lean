import ThickPoints.LbDefs
import NonposCharge.Proofs.S16Ins
import NonposCharge.Proofs.S03Low

/-!
# L2: inserted endpoints for a charge `≤ 0`

`E[(D_n/a_n)^p] ≤ C` (`inserted_moments`), Markov, Borel–Cantelli, and `log₂ a_n / n → -chi` (`normalizer_lower_ratio`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Lb

theorem AtMost.of_nat {D : ℕ → ℝ≥0∞} {c : ℝ}
    (h : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (Real.exp ((c + 1 / ((m : ℝ) + 1)) * bandTime n))) : AtMost D c := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h m] with n hn
  refine hn.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ?_)))
  unfold bandTime; positivity

/-- Bounded moments of `D_n / a_n` and the order of `a_n` give the almost sure order of `D_n`. -/
theorem ae_atMost_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : ℕ → Ω → ℝ≥0∞} {a : ℕ → ℝ} {c p C : ℝ} (hp : 0 < p)
    (hD : ∀ n, Measurable (D n)) (ha : ∀ n, 0 < a n) (hac : Tendsto (fun n : ℕ => Real.logb 2 (a n) / n) atTop (𝓝 c))
    (hm : ∀ n, ∫⁻ ω, (ENNReal.ofReal (a n)⁻¹ * D n ω) ^ p ∂P ≤ ENNReal.ofReal C) : ∀ᵐ ω ∂P, AtMost (fun n => D n ω) c := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, D n ω ≤ ENNReal.ofReal (Real.exp ((c + 1 / ((m : ℝ) + 1)) * bandTime n)) := by
    intro m
    set ε : ℝ := 1 / ((m : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    set θ : ℝ := p * (ε / 2 * Real.log 2) with hθ
    have hθ0 : 0 < θ := by positivity
    let E : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (Real.exp (θ * n)) ≤ (ENNReal.ofReal (a n)⁻¹ * D n ω) ^ p}
    have hE : ∀ n, P (E n) ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-θ)) ^ n := fun n => by
      have h1 := (mul_meas_ge_le_lintegral (((hD n).const_mul (ENNReal.ofReal (a n)⁻¹)).pow_const p) (ENNReal.ofReal (Real.exp (θ * n))) (μ := P)).trans (hm n)
      have e : ENNReal.ofReal (Real.exp (-θ)) ^ n * ENNReal.ofReal (Real.exp (θ * n)) = 1 := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        rw [show (n : ℝ) * -θ + θ * n = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
      calc P (E n) = ENNReal.ofReal (Real.exp (-θ)) ^ n * (ENNReal.ofReal (Real.exp (θ * n)) * P (E n)) := by rw [← mul_assoc, e, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-θ)) ^ n * ENNReal.ofReal C := by gcongr
        _ = _ := mul_comm _ _
    have hs : ∑' n, P (E n) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne')
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((Real.exp_lt_exp.2 (by linarith : -θ < 0)).trans_eq Real.exp_zero)
    filter_upwards [ae_eventually_notMem hs] with ω hω
    filter_upwards [hω, hac.eventually_lt_const (show c < c + ε / 2 by linarith), eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (ENNReal.ofReal (a n)⁻¹ * D n ω) ^ p ≤ ENNReal.ofReal (Real.exp (ε / 2 * (n * Real.log 2))) ^ p := by
      refine (not_le.1 h1).le.trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; rw [hθ]; ring
    have h4 : D n ω ≤ ENNReal.ofReal (a n) * ENNReal.ofReal (Real.exp (ε / 2 * (n * Real.log 2))) := by
      calc D n ω = ENNReal.ofReal (a n) * (ENNReal.ofReal (a n)⁻¹ * D n ω) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (ha n).le, mul_inv_cancel₀ (ha n).ne', ENNReal.ofReal_one, one_mul]
        _ ≤ _ := by gcongr; exact (ENNReal.rpow_le_rpow_iff hp).1 h3
    have h5 : a n ≤ Real.exp ((c + ε / 2) * (n * Real.log 2)) := by
      rw [div_lt_iff₀ hn', Real.logb, div_lt_iff₀ hl] at h2
      rw [← Real.log_le_iff_le_exp (ha n)]
      linarith
    refine h4.trans ?_
    rw [← ENNReal.ofReal_mul (ha n).le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1; unfold bandTime; ring
  filter_upwards [ae_all_iff.2 key] with ω hω
  exact AtMost.of_nat hω

/-- L2 on every probability space (any universe). -/
theorem inserted_atMost {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) {b : ℝ}
    (hb : 0 ≤ b) (hqb : 0 < charge K ξ + b) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {x y : Space d} (hx : x ∈ G.core) (hy : y ∈ G.core) :
    ∀ᵐ ω ∂P, AtMost (fun n => weightedDistanceIn ξ (S.insertedB b (n : ℝ≥0) x y ω) G.dom x y) (-1 + ξ * charge K ξ) := by
  obtain ⟨p, hp, C, -, hm⟩ := NonposCharge.Proofs.inserted_moments hd hξ hq G hb hqb
  have hlim := ((NonposCharge.Proofs.normalizer_lower_ratio.{0, _, 0} hd K hξ).2.1 S).comp tendsto_natCast_atTop_atTop
  refine ae_atMost_of_moments (a := fun n : ℕ => S.a ξ n) (C := C) hp.1
    (fun n => NonposCharge.Proofs.S16Ins.measurable_dist hd hξ G S b n (G.core_subset hx) (G.core_subset hy))
    (fun n => S.a_pos hξ n) ?_ fun n => hm S n x hx y hy
  convert hlim using 2
  · simp
  · unfold chi; ring

/-- L2 for all rational strengths `b > -charge` on one event. -/
theorem inserted_atMost_rat {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {x y : Space d} (hx : x ∈ G.core) (hy : y ∈ G.core) :
    ∀ᵐ ω ∂P, ∀ b : ℚ, -charge K ξ < b →
      AtMost (fun n => weightedDistanceIn ξ (S.insertedB b (n : ℝ≥0) x y ω) G.dom x y) (-1 + ξ * charge K ξ) := by
  refine ae_all_iff.2 fun b => ?_
  by_cases h : -charge K ξ < b
  · filter_upwards [inserted_atMost hd K hξ hq G (b := b) (by linarith) (by linarith) S hx hy] with ω hω _ using hω
  · exact .of_forall fun ω h' => absurd h' h

/-- **L2.** -/
theorem main_L2 : StL2 := fun hd K _ hξ hq G _ hb hqb _ _ _ S _ hx _ hy => inserted_atMost hd K hξ hq G hb hqb S hx hy

end ThickPoints.Lb
