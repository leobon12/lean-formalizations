import StrongConfluence.CrsRatio
import PositiveQMetric.S13.B_15

/-!
# The lower bound for crossings

* `cross_pos`: almost surely every shell has positive crossing cost.
* `tail_strip_loglog`: the tail of the crossing cost for one shell.
* `strip_inverse_moments`, **`cross_inverse_moments`**: all inverse moments, `≤ C_p δ^{-C_p}`, for the stripped cost and for `Cross(z + r·A(a,a+δ)) / s_r(z)`.
* **`lower_bound`**: the lower bound, for every whole-space field. **`template_crossing`**: the inverse moments of the crossings, for all templates `(z,r)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open StrongConfluence.Tkt StrongConfluence.Noi StrongConfluence.Lem StrongConfluence.Nrm
open AllChargeCovariance (IsWholeSpaceField)
open scoped ENNReal

namespace StrongConfluence.Crs
variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-! ### From the tail to the moments -/

theorem moments_of_rate {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {p : ℝ} (hp : 0 < p) : ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞) (δ : ℝ), 0 < δ → δ ≤ 1 →
    (∀ v : ℝ, 0 ≤ v → P {ω | X ω < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (rate c C δ v)) → ∫⁻ ω, (X ω)⁻¹ ^ p ∂P ≤ ENNReal.ofReal (C' * δ ^ (-C')) := by
  obtain ⟨M, C₁, hM, hC₁, hsh⟩ := rate_shift hc hC (m := 2 * p) (by positivity)
  set B : ℝ := |LQGMetric.DFGPS.momBd p (2 * p) C₁ 1| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  refine ⟨B * Real.exp (M * p) + M * p, by positivity, fun {Ω _} P _ X δ hδ hδ1 htail => ?_⟩
  have hℓ := log_inv_nonneg hδ hδ1
  set κ : ℝ := Real.exp (-(M * (1 + Real.log (1 / δ)))) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκe : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ0).ne'
  have h1 := LQGMetric.DFGPS.lintegral_rpow_le_of_tail P (fun ω => (X ω)⁻¹ * ENNReal.ofReal κ) (a := 2 * p) (C := C₁) (t₀ := 1) hp (by linarith) hC₁.le le_rfl fun t ht => by
    have ht0 : 0 < t := by linarith
    have hv : 0 ≤ Real.log t := Real.log_nonneg ht
    refine (measure_mono fun ω hω => ?_).trans ((htail (Real.log t + M * (1 + Real.log (1 / δ))) (by positivity)).trans (ENNReal.ofReal_le_ofReal ((hsh δ (Real.log t) hδ hδ1 hv).trans (le_of_eq ?_))))
    · rw [mem_ofPred_eq] at hω ⊢
      by_contra hge
      rw [not_lt] at hge
      have e : ENNReal.ofReal (Real.exp (-(Real.log t + M * (1 + Real.log (1 / δ))))) = ENNReal.ofReal κ / ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_div_of_pos ht0, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log ht0, ← hκ, div_eq_mul_inv, mul_comm]
      rw [e] at hge
      have h2 := mul_le_mul_left (ENNReal.inv_le_inv.2 hge) (ENNReal.ofReal κ)
      rw [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (ENNReal.ofReal_pos.2 ht0).ne'), ENNReal.div_mul_cancel hκe ENNReal.ofReal_ne_top] at h2
      exact hω.not_ge h2
    · rw [Real.rpow_def_of_pos ht0]; congr 2; ring
  have h2 : ∀ ω, (X ω)⁻¹ ^ p = ((X ω)⁻¹ * ENNReal.ofReal κ) ^ p * ENNReal.ofReal (κ ^ (-p)) := fun ω => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_assoc, ENNReal.ofReal_rpow_of_pos hκ0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hκ0.le _), ← Real.rpow_add hκ0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
  simp only [h2]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left (h1.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _).trans ?_
  rw [← ENNReal.ofReal_mul hB0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : κ ^ (-p) = Real.exp (M * p) * δ ^ (-(M * p)) := by
    rw [hκ, ← Real.exp_mul, Real.rpow_def_of_pos hδ, ← Real.exp_add, one_div, Real.log_inv]; congr 1; ring
  have hBe : 0 ≤ B * Real.exp (M * p) := by positivity
  have hMp : 0 < M * p := by positivity
  have h3 : δ ^ (-(M * p)) ≤ δ ^ (-(B * Real.exp (M * p) + M * p)) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  rw [e, ← mul_assoc]
  exact mul_le_mul (by linarith) h3 (Real.rpow_nonneg hδ.le _) (by positivity)

/-! ### The stripped crossing -/

section strip
variable [NeZero d] (K : NoiseKernel d)

/-- **The tail of the crossing cost** for one shell `A(a,a+δ)`, with `T = e^v` -/
theorem tail_strip_loglog (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (a T : ℝ), 0 < a → a + δ ≤ b₀ → Real.exp (Real.exp 1) ≤ T →
      P {ω | shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ) < ENNReal.ofReal T⁻¹} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.log T ^ 2 / Real.log (Real.log T))) := by
  obtain ⟨c, C, hc, hC, h⟩ := tail_strip K hd hξ hD b₀
  obtain ⟨c', C', hc', hC', h'⟩ := rate_fixed hc hC hδ hδ1
  refine ⟨c', C', hc', hC', fun {Ω _ P} S a T ha hab hT => ?_⟩
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hv : Real.exp 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  have h1 := h S a δ (Real.log T) ha hδ hδ1 hab ((Real.exp_pos 1).le.trans hv)
  rw [Real.exp_neg, Real.exp_log hT0] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal (h' _ hv))

theorem strip_inverse_moments (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (a δ : ℝ), 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ →
      ∫⁻ ω, (shCross (strip ξ q ρ D S 1 ω) 0 1 a (a + δ))⁻¹ ^ p ∂P ≤ ENNReal.ofReal (C * δ ^ (-C)) := by
  obtain ⟨c, C, hc, hC, h⟩ := tail_strip K hd hξ hD b₀
  obtain ⟨C', hC', h'⟩ := moments_of_rate hc hC hp
  exact ⟨C', hC', fun {Ω _ P} S a δ ha hδ hδ1 hab => by
    have := isProb S
    exact h' P _ δ hδ hδ1 fun v hv => h S a δ v ha hδ hδ1 hab hv⟩

end strip

/-! ### The crossing in `D` -/

/-- **`Cross(Σ) > 0` for all shells at once** -/
theorem cross_pos (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) :
    ∀ᵐ ω ∂P, ∀ (z : Space d) (r a b : ℝ), 0 < r → a < b → 0 < shCross (nrm ξ ρ D (h ω)).toExtMetric z r a b ∧ 0 < ratio ξ q ρ D z r a b (h ω) :=
  ((as_good hD).field inv_good P h hh).mono fun _ hg z _ _ _ hr hab =>
    ⟨shCross_pos hg.regular z hr hab, ENNReal.div_pos (shCross_pos hg.regular z hr hab).ne' ENNReal.ofReal_ne_top⟩

/-- **All inverse moments of `Cross(z + r·A(a,a+δ)) / s_r(z)`**; `C` depends on `p` and `b₀` only. -/
theorem cross_inverse_moments (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r a δ : ℝ), 0 < r → 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ →
      ∫⁻ ω, (ratio ξ q ρ D z r a (a + δ) (h ω))⁻¹ ^ p ∂P ≤ ENNReal.ofReal (C * δ ^ (-C)) := by
  obtain ⟨c, C, hc, hC, H⟩ := tail_ratio hd hξ hD b₀
  obtain ⟨C', hC', h'⟩ := moments_of_rate hc hC hp
  exact ⟨C', hC', fun {Ω _} P _ h hh z r a δ hr ha hδ hδ1 hab => h' P _ δ hδ hδ1 fun v hv => H P h hh z r a δ v hr ha hδ hδ1 hab hv⟩

/-- **The lower bound for crossings.** For the shell `A(a,a+δ)`, `0 < a`, `a + δ ≤ b₀`, `0 < δ ≤ 1`: positivity; the tail of the crossing cost in the unit `s_1(0)`; its inverse moments, at most `C_p δ^{-C_p}`. -/
theorem lower_bound (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) (b₀ : ℝ) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P →
      ∀ᵐ ω ∂P, ∀ a δ : ℝ, 0 < δ → 0 < shCross (nrm ξ ρ D (h ω)).toExtMetric 0 1 a (a + δ)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P →
      ∀ a T : ℝ, 0 < a → a + δ ≤ b₀ → Real.exp (Real.exp 1) ≤ T →
        P {ω | shCross (nrm ξ ρ D (h ω)).toExtMetric 0 1 a (a + δ) / ENNReal.ofReal (unit ξ q (h ω) 1 0) < ENNReal.ofReal T⁻¹} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.log T ^ 2 / Real.log (Real.log T)))) ∧
    ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P →
      ∀ a δ : ℝ, 0 < a → 0 < δ → δ ≤ 1 → a + δ ≤ b₀ →
        ∫⁻ ω, (shCross (nrm ξ ρ D (h ω)).toExtMetric 0 1 a (a + δ) / ENNReal.ofReal (unit ξ q (h ω) 1 0))⁻¹ ^ p ∂P ≤ ENNReal.ofReal (C * δ ^ (-C)) := by
  refine ⟨fun {Ω _} P _ h hh => (cross_pos (q := q) hD P h hh).mono fun ω hω a δ hδ => (hω 0 1 a (a + δ) one_pos (by linarith)).1, fun δ hδ hδ1 => ?_, fun p hp => ?_⟩
  · obtain ⟨c, C, hc, hC, H⟩ := tail_ratio hd hξ hD b₀
    obtain ⟨c', C', hc', hC', h'⟩ := rate_fixed hc hC hδ hδ1
    refine ⟨c', C', hc', hC', fun {Ω _} P _ h hh a T ha hab hT => ?_⟩
    have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
    have hv : Real.exp 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
    have h1 := H P h hh 0 1 a δ (Real.log T) one_pos ha hδ hδ1 hab ((Real.exp_pos 1).le.trans hv)
    rw [Real.exp_neg, Real.exp_log hT0] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (h' _ hv))
  · obtain ⟨C, hC, H⟩ := cross_inverse_moments hd hξ hD b₀ hp
    exact ⟨C, hC, fun {Ω _} P _ h hh a δ ha hδ hδ1 hab => H P h hh 0 1 a δ one_pos ha hδ hδ1 hab⟩

/-- **The crossings of the test shells.** `X_c = Cross(z + r·A(2,3)) / s_r(z)`, all templates `(z,r)` with the same constants. Almost surely it is positive and it is the
crossing cost of `2 ≤ |x| ≤ 3` in the template `D̃(k_{z,r})`; `E[X_c^{-p}] ≤ C_p` for all `p > 0`. -/
theorem template_crossing (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r →
      AEMeasurable (fun ω => ratio ξ q ρ D z r 2 3 (h ω)) P ∧ ∀ᵐ ω ∂P, 0 < ratio ξ q ρ D z r 2 3 (h ω) ∧ ratio ξ q ρ D z r 2 3 (h ω) = ratio ξ q ρ D 0 1 2 3 (loc (h ω) r z)) ∧
    ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)), IsWholeSpaceField h P → ∀ (z : Space d) (r : ℝ), 0 < r →
      ∫⁻ ω, (ratio ξ q ρ D z r 2 3 (h ω))⁻¹ ^ p ∂P ≤ ENNReal.ofReal C := by
  refine ⟨fun {Ω _} P _ h hh z r hr => ⟨aemeasurable_ratio_field hd hD hh z hr (by norm_num), ?_⟩, fun p hp => ?_⟩
  · filter_upwards [cross_pos (q := q) hD P h hh, ratio_loc hd hD hh z hr] with ω h1 h2 using ⟨(h1 z r 2 3 hr (by norm_num)).2, h2 2 3⟩
  · obtain ⟨C, hC, H⟩ := cross_inverse_moments hd hξ hD 3 hp
    refine ⟨C, hC, fun {Ω _} P _ h hh z r hr => ?_⟩
    have h1 := H P h hh z r 2 1 hr two_pos one_pos le_rfl (by norm_num)
    rw [Real.one_rpow, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] at h1
    exact h1

end StrongConfluence.Crs
