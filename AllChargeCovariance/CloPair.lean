import AllChargeCovariance.AdmCov

/-!
# Convergence of the pairings of a field with converging test functions

`pairing_L2`, `pairing_prob`: `⟨η_k, F_k⟩ - ⟨η_k, f⟩ → 0` in `L²` and in probability, if `η_k` are whole-space fields (on any probability spaces) and the test functions `F_k → f` uniformly, with
supports in one compact set and the same integrals. The test functions `F_k - f` have integral zero, so the second moment is the logarithmic energy, at most `C · sup |F_k - f|²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Clo

variable {d : ℕ}

/-- The logarithmic energy is bounded by the square of the supremum. -/
theorem exists_energy_bound (hd : 1 ≤ d) {K : Set (Space d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Space d → ℝ) (S : ℝ), 0 ≤ S → (∀ x, |g x| ≤ S) → (∀ x ∉ K, g x = 0) →
      |∫ x, ∫ y, g x * (-Real.log ‖x - y‖) * g y| ≤ C * S ^ 2 := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let L : Space d → ℝ := (Metric.closedBall (0 : Space d) (R + R)).indicator fun z => |Real.log ‖z‖|
  have hL : Integrable L := by
    refine IntegrableOn.integrable_indicator ?_ Metric.isClosed_closedBall.measurableSet
    exact (((locallyIntegrable_iff.1 (HigherDimLQGMetric.markov_locallyIntegrable_log_norm hd)) _ (isCompact_closedBall _ _)).norm)
  have hL0 : ∀ z, 0 ≤ L z := fun z => indicator_nonneg (fun _ _ => abs_nonneg _) z
  have hA : 0 ≤ ∫ z, L z := integral_nonneg hL0
  refine ⟨(∫ z, L z) * volume.real K, by positivity, fun g S hS hg hgK => ?_⟩
  have h1 : ∀ x, ‖∫ y, g x * (-Real.log ‖x - y‖) * g y‖ ≤ K.indicator (fun _ => S ^ 2 * ∫ z, L z) x := fun x => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← integral_sub_left_eq_self L volume x, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hL.comp_sub_left x).const_mul _) (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ K
      · have hm : x - y ∈ Metric.closedBall (0 : Space d) (R + R) := by
          rw [mem_closedBall_zero_iff]
          exact (norm_sub_le _ _).trans (add_le_add (hR x hx) (hR y hy))
        simp only [L, indicator_of_mem hm]
        rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |g x| * |Real.log ‖x - y‖| * |g y| ≤ S * |Real.log ‖x - y‖| * S := by gcongr <;> exact hg _
          _ = _ := by ring
      · rw [hgK y hy, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg S) (hL0 _)
    · rw [indicator_of_notMem hx, hgK x hx]; simp
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall h1)).trans (le_of_eq ?_)
  · exact (integrable_indicator_iff hK.isClosed.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul]; ring

section Pairing
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {η : ∀ k, Ω k → 𝓓'((⊤ : Opens (Space d)), ℝ)}
  {F : ℕ → 𝓓((⊤ : Opens (Space d)), ℝ)} {f : 𝓓((⊤ : Opens (Space d)), ℝ)} {K : Set (Space d)}

/-- The second moment of `⟨η, F - f⟩` for test functions with the same integral. -/
theorem pairing_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {η : Ω → 𝓓'((⊤ : Opens (Space d)), ℝ)} (hη : IsWholeSpaceField η P)
    {F f : 𝓓((⊤ : Opens (Space d)), ℝ)} (h : ∫ x, F x = ∫ x, f x) :
    MemLp (fun ω => η ω F - η ω f) 2 P ∧ ∫ ω, (η ω F - η ω f) ∂P = 0 ∧
      ∫ ω, (η ω F - η ω f) ^ 2 ∂P = ∫ x, ∫ y, (F x - f x) * (-Real.log ‖x - y‖) * (F y - f y) := by
  have hz : ∫ x, (F - f) x = 0 := by
    change ∫ x, (F x - f x) = 0
    rw [integral_sub (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport), h, sub_self]
  let a : {ψ : 𝓓((⊤ : Opens (Space d)), ℝ) // ∫ z, ψ z = 0} := ⟨F - f, hz⟩
  have e : (fun ω => η ω F - η ω f) = fun ω => η ω a.1 := funext fun ω => (map_sub (η ω) F f).symm
  have hm : MemLp (fun ω => η ω a.1) 2 P := (hη.gaussian.hasGaussianLaw_eval a).memLp_two
  have h0 := hη.centered a
  refine ⟨e ▸ hm, by rw [e]; exact h0, ?_⟩
  have h1 : ∫ ω, (η ω a.1) ^ 2 ∂P = cov[fun ω => η ω a.1, fun ω => η ω a.1; P] := by
    rw [covariance_self hm.aemeasurable, variance_of_integral_eq_zero hm.aemeasurable h0]
  have e' : (fun ω => (η ω F - η ω f) ^ 2) = fun ω => (η ω a.1) ^ 2 := funext fun ω => by rw [← congrFun e ω]
  rw [e', h1, hη.covariance_eq a a]
  rfl

theorem pairing_L2 (hd : 1 ≤ d) (hη : ∀ k, IsWholeSpaceField (η k) (P k)) (hint : ∀ᶠ k in atTop, ∫ x, F k x = ∫ x, f x) (hK : IsCompact K)
    (hsupp : ∀ᶠ k in atTop, ∀ x ∉ K, F k x = f x) (hF : TendstoUniformlyOn (fun k => ⇑(F k)) f atTop K) :
    Tendsto (fun k => ∫ ω, (η k ω (F k) - η k ω f) ^ 2 ∂P k) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCb⟩ := exists_energy_bound hd hK
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨S, hS, hSε⟩ : ∃ S : ℝ, 0 < S ∧ C * S ^ 2 < ε := by
    have h1 : Tendsto (fun S : ℝ => C * S ^ 2) (𝓝[>] 0) (𝓝 (C * 0 ^ 2)) := (by fun_prop : Continuous fun S : ℝ => C * S ^ 2).continuousWithinAt
    rw [zero_pow two_ne_zero, mul_zero] at h1
    obtain ⟨S, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨S, h3, h2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hint.and (hsupp.and (Metric.tendstoUniformlyOn_iff.1 hF S hS)))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN k hk.le
  rw [Real.dist_eq, sub_zero, (pairing_moment (hη k) h1).2.2]
  refine lt_of_le_of_lt (hCb (fun x => F k x - f x) S hS.le (fun x => ?_) fun x hx => by rw [h2 x hx, sub_self]) hSε
  by_cases hx : x ∈ K
  · have := h3 x hx
    rw [dist_comm, Real.dist_eq] at this
    exact this.le
  · rw [h2 x hx, sub_self, abs_zero]; exact hS.le

/-- Chebyshev for a sequence which converges in `L²`. -/
theorem prob_of_L2 {Z : ∀ k, Ω k → ℝ} (hZ : ∀ᶠ k in atTop, MemLp (Z k) 2 (P k)) (h : Tendsto (fun k => ∫ ω, Z k ω ^ 2 ∂P k) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => P k {ω | ε ≤ |Z k ω|}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ENNReal.ofReal ((∫ ω, Z k ω ^ 2 ∂P k) / ε ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) (hZ.mono fun k hk => ?_)
  have h2 := meas_ge_le_lintegral_div (μ := P k) (f := fun ω => ENNReal.ofReal (Z k ω ^ 2)) (hk.integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    (ε := ENNReal.ofReal (ε ^ 2)) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos (by positivity), ofReal_integral_eq_lintegral_ofReal hk.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)]
  refine (measure_mono fun ω hω => ?_).trans h2
  have h3 : ε ≤ |Z k ω| := hω
  change ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (Z k ω ^ 2)
  rw [← sq_abs (Z k ω)]
  gcongr

theorem pairing_prob (hd : 1 ≤ d) (hη : ∀ k, IsWholeSpaceField (η k) (P k)) (hint : ∀ᶠ k in atTop, ∫ x, F k x = ∫ x, f x) (hK : IsCompact K)
    (hsupp : ∀ᶠ k in atTop, ∀ x ∉ K, F k x = f x) (hF : TendstoUniformlyOn (fun k => ⇑(F k)) f atTop K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => P k {ω | ε ≤ |η k ω (F k) - η k ω f|}) atTop (𝓝 0) :=
  prob_of_L2 (hint.mono fun k hk => (pairing_moment (hη k) hk).1) (pairing_L2 hd hη hint hK hsupp hF) hε

end Pairing

end AllChargeCovariance.Clo
