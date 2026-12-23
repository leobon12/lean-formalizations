import NonposCharge.Proofs.S15AtoArc

/-!
# Lemma 15.19 (`lem:atom1`): the law of a crossing has no atoms

Step 2: some function of a countable family of bumps vanishes on the minimizer and has positive pinning value; along its line the crossing decreases exponentially. Step 3: so each line meets the event at most once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- A countable family of bumps: near every point all of whose neighbourhoods are charged there is one with positive pinning value. -/
theorem exists_bump_family (hd : 3 ≤ d) (pin : Pinning d) :
    ∃ φ : ℕ × ℕ → Test d, ∀ w : Space d, (∀ δ : ℝ, 0 < δ → 0 < pinMeas pin (Metric.ball w δ)) → ∀ δ : ℝ, 0 < δ →
      ∃ n, 0 < pin.value (ofCont (testC (φ n))) ∧ ∀ x, δ ≤ dist x w → φ n x = 0 := by
  have := isProbabilityMeasure_pinMeas hd pin
  have h1 : ∀ n : ℕ × ℕ, ∃ φ : Test d, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ (∀ x ∈ Metric.closedBall (denseSeq (Space d) n.1) (1 / (n.2 + 1 : ℝ)), φ x = 1) ∧
      ∀ x, x ∉ Metric.ball (denseSeq (Space d) n.1) (2 * (1 / (n.2 + 1 : ℝ))) → φ x = 0 := fun n => by
    have h : (0 : ℝ) < 1 / (n.2 + 1 : ℝ) := by positivity
    exact exists_test_bump (isCompact_closedBall _ _) Metric.isOpen_ball Metric.isBounded_ball (Metric.closedBall_subset_ball (by linarith))
  choose φ h0 _ h2 h3 using h1
  refine ⟨φ, fun w hw δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 3)
  have hρ : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (Space d)).exists_dist_lt w hρ
  refine ⟨(k, m), ?_, fun x hx => h3 (k, m) x fun h => ?_⟩
  · rw [value_ofCont]
    refine (integral_pos_iff_support_of_nonneg (f := testC (φ (k, m))) (fun x => h0 (k, m) x)
      ((φ (k, m)).continuous.integrable_of_hasCompactSupport (φ (k, m)).hasCompactSupport)).2 ?_
    refine (hw _ (sub_pos.2 hk)).trans_le (measure_mono fun x hx => ?_)
    have h4 : φ (k, m) x = 1 := h2 (k, m) x (by
      rw [Metric.mem_closedBall]
      linarith [dist_triangle x w (denseSeq (Space d) k), Metric.mem_ball.1 hx])
    change φ (k, m) x ≠ 0
    rw [h4]; exact one_ne_zero
  · have h4 := Metric.mem_ball.1 h
    simp only at h4
    linarith [dist_triangle x (denseSeq (Space d) k) w, dist_comm w (denseSeq (Space d) k)]

/-- The integral over a path of a function which is constant on it. -/
theorem lintegral_arclength_const {X : Type*} [EMetricSpace X] {Q : ℝ → X} {α β : ℝ} (hab : α ≤ β) (hQ : ContinuousOn Q (Icc α β)) (hL : curveLength Q α β ≠ ∞)
    {F : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hF : ∀ t ∈ Icc α β, F t = c) : ∫⁻ t, F t ∂(curveArclengthMeasure Q hab hQ hL) = c * curveLength Q α β := by
  have hae : ∀ᵐ t ∂(curveArclengthMeasure Q hab hQ hL), t ∈ Ioc α β := by
    rw [curveArclengthMeasure]; exact ae_restrict_mem measurableSet_Ioc
  rw [lintegral_congr_ae (hae.mono fun t ht => hF t (Ioc_subset_Icc_self ht)), lintegral_const, curveArclengthMeasure_univ]

/-- Step 2: if `φ = 0` on a path of minimal length, then `D_{g + s(φ - p(φ))}(C_a,S_b) ≤ e^{-ξ s p(φ)} D_g(C_a,S_b)`. -/
theorem GoodOutcome.lineT_le_exp {ξ : ℝ} {D : Distribution d → LSCMetric (Space d)} {g : Distribution d} (h : GoodOutcome ξ D g) (pin : Pinning d) (φ : Test d)
    {a b : ℝ} (hT : crossT (D g) a b < ∞) {P : ℝ → Space d} {α β : ℝ} (hP : (D g).toExtMetric.IsCurve P α β) (h0 : P α ∈ cbox (0 : Space d) a)
    (h1 : P β ∈ lsph (0 : Space d) b) (hL : (D g).toExtMetric.len P α β = crossT (D g) a b) (hφ : ∀ t ∈ Icc α β, φ (P t) = 0) (s : ℝ) :
    lineT D g (pinShift pin φ) a b s ≤ ENNReal.ofReal (Real.exp (-(ξ * s * pin.value (ofCont (testC φ))))) * crossT (D g) a b := by
  have hL' : (D g).toExtMetric.len P α β ≠ ∞ := hL ▸ hT.ne
  refine (iInf₂_le_of_le (P α) h0 (iInf₂_le (P β) h1)).trans ?_
  rw [h.weyl_eq]
  refine (weyl_le _ _ hP hL').trans (le_of_eq ?_)
  rw [← hL]
  refine lintegral_arclength_const hP.1 hP.2 hL' fun t ht => ?_
  have h2 : (s • pinShift pin φ) (P t) = -(s * pin.value (ofCont (testC φ))) := by
    change s * (φ (P t) - pin.value (ofCont (testC φ))) = _
    rw [hφ t ht]; ring
  beta_reduce
  rw [h2]
  congr 2; ring

/-- Step 3, for one outcome: a line meets the event at most once. -/
theorem GoodOutcome.subsingleton_line {ξ : ℝ} {D : Distribution d → LSCMetric (Space d)} {g : Distribution d} (h : GoodOutcome ξ D g) (hξ : 0 < ξ) {ψ : C(Space d, ℝ)}
    {M m : ℝ} (hM : ∀ x, |ψ x| ≤ M) (hm : 0 < m) {a b : ℝ} (hT : crossT (D g) a b < ∞) {u : ℝ≥0∞} (hu : u ≠ 0) (hu' : u ≠ ∞) :
    {s : ℝ | addFun g (s • ψ) ∈ {g' | crossT (D g') a b = u ∧ ∀ r : ℚ, 0 < (r : ℝ) → lineT D g' ψ a b r ≤ ENNReal.ofReal (Real.exp (-(ξ * r * m))) * u}}.Subsingleton := by
  have hlt : ∀ s t : ℝ, s < t → addFun g (s • ψ) ∈ {g' | crossT (D g') a b = u ∧ ∀ r : ℚ, 0 < (r : ℝ) → lineT D g' ψ a b r ≤ ENNReal.ofReal (Real.exp (-(ξ * r * m))) * u} →
      crossT (D (addFun g (t • ψ))) a b = u → False := by
    rintro s t hst ⟨-, h2⟩ ht
    have hc := h.continuous_lineT hξ hM hT
    have hcl : IsClosed {r : ℝ | lineT D g ψ a b (s + r) ≤ ENNReal.ofReal (Real.exp (-(ξ * r * m))) * u} := by
      refine isClosed_le (hc.comp (continuous_const.add continuous_id)) ?_
      exact (ENNReal.continuous_mul_const hu').comp (ENNReal.continuous_ofReal.comp (by fun_prop))
    have hsub : Ioi (0 : ℝ) ⊆ {r : ℝ | lineT D g ψ a b (s + r) ≤ ENNReal.ofReal (Real.exp (-(ξ * r * m))) * u} := by
      refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioi).trans (closure_minimal ?_ hcl)
      rintro _ ⟨hr, r, rfl⟩
      have h3 := h2 r hr
      rwa [lineT_shift] at h3
    have h3 : lineT D g ψ a b (s + (t - s)) ≤ ENNReal.ofReal (Real.exp (-(ξ * (t - s) * m))) * u := hsub (sub_pos.2 hst)
    rw [add_sub_cancel, lineT, ht] at h3
    have h4 : ENNReal.ofReal (Real.exp (-(ξ * (t - s) * m))) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff, neg_lt_zero]
      exact mul_pos (mul_pos hξ (sub_pos.2 hst)) hm
    have h5 := ENNReal.mul_lt_mul_left hu hu' h4
    rw [one_mul] at h5
    exact absurd h3 (not_le.2 h5)
  intro s hs t ht
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact (hlt s t h1 hs ht.1).elim
  · exact h1
  · exact (hlt t s h1 ht hs.1).elim

/-- **Lemma 15.19** (`lem:atom1`): the law of `D_{h^p}(C_a,S_b)` has no atoms, for every strong exponential metric `D`. -/
theorem crossing_no_atom [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) {a b : ℝ} (ha : 0 < a) (hab : a < b) (u : ℝ≥0∞) :
    P {ω | crossT (D (S.hp pin ω)) a b = u} = 0 := by
  have hcr := (crossing_pos_finite hd hξ hD S pin).1 a b ha hab
  rcases eq_or_ne u 0 with rfl | hu
  · exact measure_eq_zero_iff_ae_notMem.2 (hcr.mono fun ω h h' => h.1.ne' h')
  rcases eq_or_ne u ∞ with rfl | hu'
  · exact measure_eq_zero_iff_ae_notMem.2 (hcr.mono fun ω h h' => h.2.ne h')
  have hgood := ae_goodOutcome hd hξ hD S pin
  have hT : Measurable fun g => crossT (D g) a b := (measurable_crossT a b).comp hD.measurable
  obtain ⟨φ, hφ⟩ := exists_bump_family hd pin
  obtain ⟨z, r, hr, hz⟩ := exists_charged_sphere hd pin
  let A : ℕ × ℕ → Set (Distribution d) := fun n => {g' | crossT (D g') a b = u ∧ ∀ r : ℚ, 0 < (r : ℝ) →
    lineT D g' (pinShift pin (φ n)) a b r ≤ ENNReal.ofReal (Real.exp (-(ξ * r * pin.value (ofCont (testC (φ n)))))) * u}
  have hA : ∀ n, MeasurableSet (A n) := fun n => by
    have e : A n = (fun g => crossT (D g) a b) ⁻¹' {u} ∩ ⋂ (r : ℚ) (_ : 0 < (r : ℝ)), {g' | lineT D g' (pinShift pin (φ n)) a b r ≤
        ENNReal.ofReal (Real.exp (-(ξ * r * pin.value (ofCont (testC (φ n)))))) * u} := by
      ext g'
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter]
    rw [e]
    refine (hT (measurableSet_singleton u)).inter ?_
    refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
    exact hT.comp (measurable_addFun_left _)
  -- Step 3
  have h1 : ∀ n, 0 < pin.value (ofCont (testC (φ n))) → P {ω | S.hp pin ω ∈ A n} = 0 := fun n hn => by
    obtain ⟨M, hM⟩ := exists_pinShift_bound pin (φ n)
    refine (line_null_iff hd S pin (φ n) (hA n)).2 ?_
    filter_upwards [hgood, hcr] with ω h2 h3
    exact (h2.subsingleton_line hξ hM hn h3.2 hu hu').measure_zero _
  have h2 : ∀ᵐ ω ∂P, ∀ n, 0 < pin.value (ofCont (testC (φ n))) → S.hp pin ω ∉ A n := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 0 < pin.value (ofCont (testC (φ n)))
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h1 n hn)] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h => absurd h hn
  -- Steps 1 and 2
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hgood, hcr, h2] with ω hg h3 h4 h5
  have h5' : crossT (D (S.hp pin ω)) a b = u := h5
  obtain ⟨Q, α, β, hQ, h6, h7, h8⟩ := exists_crossing_minimizer hg.regular ha hab h3.2
  obtain ⟨w, hw, hwQ⟩ := exists_notMem_minimizer hd hg.regular h3.2 hQ h6 h7 h8 z hr
  have hcl : IsClosed (Q '' Icc α β) := (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hg.regular hQ)).isClosed
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl w hwQ
  obtain ⟨n, hn, h9⟩ := hφ w (hz w hw) δ hδ
  refine h4 n hn ⟨h5', fun r _ => ?_⟩
  rw [← h5']
  exact hg.lineT_le_exp pin (φ n) h3.2 hQ h6 h7 h8 (fun t ht => h9 _ (not_lt.1 fun h => hsub (Metric.mem_ball.2 h) (mem_image_of_mem Q ht))) r

end NonposCharge.Proofs
