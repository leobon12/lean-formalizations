import StrongConfluence.GbdClose

/-!
# The Gaussian bounds, assembly: the Gaussian bounds for a bounded region

* `var_avg_ratio_le`: the second part of the bound of the variances for scales whose ratio is `2^i`, `|i| ≤ n`
* `gaussian_bounds`: the bound of the variances, the bound for two close scales, the tail of the oscillation and the bound for `inf (H_r - H_1)`, for every bounded `F`. The constants depend on the kernel, the pin, `F`, `Q`, `σ`, `A`, and not on the probability space.

`h = pinned S ρ ω`, `h_r(x) = avg (pinned S ρ ω) r x`, `H_r = Hpin S ρ r ω`, `r = 2^{-k}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Gbd

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

theorem var_avg_sub_eq {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ρ : PinDensity (Space d)) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (z z' : Space d) :
    Var[fun ω => avg (pinned S ρ ω) r z - avg (pinned S ρ ω) r' z'; P] = ‖fv K (tst r z) - fv K (tst r' z')‖ ^ 2 := by
  simp only [avg_pinned S ρ hr, avg_pinned S ρ hr', sub_sub_sub_cancel_right]
  exact var_sub S (avg_ae S r z) (avg_ae S r' z')

/-- The second part of the bound of the variances, for ratios `2^i`, `|i| ≤ n` -/
theorem var_avg_ratio_le (A : ℝ) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ρ : PinDensity (Space d)) (r r' : ℝ) (z z' : Space d), 0 < r → 0 < r' →
    (∃ i ≤ n, r' = 2 ^ i * r ∨ r = 2 ^ i * r') → ‖z - z'‖ ≤ A * r → Var[fun ω => avg (pinned S ρ ω) r z - avg (pinned S ρ ω) r' z'; P] ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := var_avg_sub_le K A
  obtain ⟨C₂, hC₂, h₂⟩ := var_avg_sub_le K 0
  refine ⟨(√C₁ + n * √C₂) ^ 2, by positivity, fun {Ω _ P} S ρ r r' z z' hr hr' hi hz => ?_⟩
  have step : ∀ s : ℝ, 0 < s → ‖fv K (tst s z') - fv K (tst (2 * s) z')‖ ≤ √C₂ := fun s hs => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← var_avg_sub_eq S ρ hs (by positivity)]
    exact h₂ S ρ s (2 * s) z' z' hs (by linarith) le_rfl (by simp)
  have chain : ∀ (i : ℕ) (s : ℝ), 0 < s → ‖fv K (tst s z') - fv K (tst (2 ^ i * s) z')‖ ≤ i * √C₂ := fun i => by
    induction i with
    | zero => intro s _; simp
    | succ i ih =>
      intro s hs
      have e : (2 : ℝ) ^ (i + 1) * s = 2 * (2 ^ i * s) := by ring
      have := (norm_sub_le_norm_sub_add_norm_sub _ (fv K (tst (2 ^ i * s) z')) _).trans (add_le_add (ih s hs) (step (2 ^ i * s) (by positivity)))
      rw [e]; push_cast; linarith
  have a1 : ‖fv K (tst r z) - fv K (tst r z')‖ ≤ √C₁ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← var_avg_sub_eq S ρ hr hr]
    exact h₁ S ρ r r z z' hr (by linarith) (by linarith) hz
  have a2 : ‖fv K (tst r z') - fv K (tst r' z')‖ ≤ n * √C₂ := by
    obtain ⟨i, hin, rfl | rfl⟩ := hi
    · exact (chain i r hr).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hin) (Real.sqrt_nonneg _))
    · rw [norm_sub_rev]
      exact (chain i r' hr').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hin) (Real.sqrt_nonneg _))
  rw [var_avg_sub_eq S ρ hr hr']
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)) 2

omit [NeZero d] in
theorem exists_cbox_of_isBounded {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ N : ℕ, F ⊆ cbox (0 : Space d) N ∧ ∀ x ∈ F, ‖x‖ ≤ N := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have h : ∀ x ∈ F, ‖x‖ ≤ N := fun x hx => (mem_closedBall_zero_iff.1 (hR hx)).trans hN
  exact ⟨N, fun x hx => mem_cbox_of_norm_le (h x hx), h⟩

theorem setOf_mono {Ω X : Type*} {F G : Set X} (h : F ⊆ G) (p : Ω → X → Prop) : {ω | ∃ x ∈ F, p ω x} ⊆ {ω | ∃ x ∈ G, p ω x} := fun _ ⟨x, hx, hy⟩ => ⟨x, h hx, hy⟩

/-- **The Gaussian bounds.** The bounds, for a bounded region `F`. `|·|` in the bound for two close scales is the maximum norm. -/
theorem gaussian_bounds (ρ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) :
    -- the bound of the variances
    (∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ), ∀ z ∈ F, Var[fun ω => avg (pinned S ρ ω) (2⁻¹ ^ k) z; P] ≤ k * Real.log 2 + C) ∧
    (∀ A : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r r' : ℝ) (z z' : Space d), 0 < r → r / 2 ≤ r' → r' ≤ 2 * r → ‖z - z'‖ ≤ A * r →
      Var[fun ω => avg (pinned S ρ ω) r z - avg (pinned S ρ ω) r' z'; P] ≤ C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r : ℝ) (z : Space d), 0 < r → Var[fun ω => Hpin S ρ r ω z - avg (pinned S ρ ω) r z; P] ≤ C) ∧
    -- the bound for two close scales
    (∀ (Q : Polynomial ℝ) (σ : ℝ), 0 < σ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
      P {ω | ∃ x ∈ F, ∃ y : Space d, (∀ i, |y i - x i| ≤ Q.eval (k : ℝ) * 2⁻¹ ^ k) ∧ ∃ j : ℕ, (j = k ∨ j = k + 1) ∧
        σ * k < |Hpin S ρ (2⁻¹ ^ j) ω y - avg (pinned S ρ ω) (2⁻¹ ^ k) x| + |avg (pinned S ρ ω) (2⁻¹ ^ j) y - avg (pinned S ρ ω) (2⁻¹ ^ k) x|} ≤
        ENNReal.ofReal (C * Real.exp (-c * (k : ℝ) ^ 2 / Real.log (k + 2)))) ∧
    -- the tail of the oscillation and the infimum
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, u < |Hpin S ρ (2⁻¹ ^ k) ω x| + |avg (pinned S ρ ω) (2⁻¹ ^ k) x|} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / (k + 1))) ∧
      P {ω | ∃ x ∈ F, Hpin S ρ (2⁻¹ ^ k) ω x - Hpin S ρ 1 ω x < -u} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / (k + 1)))) := by
  obtain ⟨N, hN, hN'⟩ := exists_cbox_of_isBounded hF
  refine ⟨?_, fun A => ?_, ⟨‖fv K (tst 1 0)‖ ^ 2 + 1, by positivity, fun {Ω _ P} S r z hr => by rw [var_H_sub_avg S ρ hr]; linarith⟩, fun Q σ hσ => ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := var_avg_dyadic K ρ N
    exact ⟨C, hC, fun {Ω _ P} S k z hz => h S k z (hN' z hz)⟩
  · obtain ⟨C, hC, h⟩ := var_avg_sub_le K A
    exact ⟨C, hC, fun {Ω _ P} S r r' z z' => h S ρ r r' z z'⟩
  · obtain ⟨c, C, hc, hC, h⟩ := close_tail K N Q hσ
    exact ⟨c, C, hc, hC, fun {Ω _ P} S k => (measure_mono (setOf_mono hN _)).trans (h S ρ k)⟩
  · obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := sup_tail K ρ N
    obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := inf_tail K N
    refine ⟨min c₁ c₂, C₁ + C₂, by positivity, by positivity, fun {Ω _ P} S k u hu => ⟨?_, ?_⟩⟩
    · exact (measure_mono (setOf_mono hN _)).trans ((h₁ S k u hu).trans (ENNReal.ofReal_le_ofReal (rhs_mono (min_le_left _ _) hC₁.le (by linarith) k u)))
    · exact (measure_mono (setOf_mono hN _)).trans ((h₂ S ρ k u hu).trans (ENNReal.ofReal_le_ofReal (rhs_mono (min_le_right _ _) hC₂.le (by linarith) k u)))

end StrongConfluence.Gbd
