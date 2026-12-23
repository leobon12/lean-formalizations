import NonposCharge.Proofs.S15AtoLine

/-!
# Lemma 15.20 (`lem:atom2`): the quantiles of a crossing are unique

Step 1: in the direction `ψ = φ - p(φ)`, where `φ = 1` on a shell and `p(φ) ≤ 1/2`, the crossing tends to `∞`. Step 2: by continuity each line which starts at or below `m` spends positive time in `(m,m')`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-! ### Pieces of paths in shells -/

/-- A continuous function which passes from `≤ a` to `≥ b` has a piece with values in `[a,b]` which starts at `a` and ends at `b`. -/
theorem exists_shell_piece {f : ℝ → ℝ} {α β a b : ℝ} (hαβ : α ≤ β) (hf : ContinuousOn f (Icc α β)) (hab : a ≤ b) (h0 : f α ≤ a) (h1 : b ≤ f β) :
    ∃ s t : ℝ, α ≤ s ∧ s ≤ t ∧ t ≤ β ∧ f s = a ∧ f t = b ∧ ∀ u ∈ Icc s t, f u ∈ Icc a b := by
  have hc1 : IsClosed (Icc α β ∩ f ⁻¹' Ici b) := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t, ⟨ht, htb⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset hc1 inter_subset_left).exists_isLeast ⟨β, right_mem_Icc.2 hαβ, h1⟩
  have hft : ContinuousOn f (Icc α t) := hf.mono (Icc_subset_Icc_right ht.2)
  have hlt : ∀ u ∈ Icc α t, f u ≤ b := fun u hu => by
    by_contra h
    obtain ⟨v, hv, hvb⟩ := intermediate_value_Icc hu.1 (hft.mono (Icc_subset_Icc_right hu.2)) ⟨h0.trans hab, (not_le.1 h).le⟩
    have h2 : t ≤ v := hmin ⟨⟨hv.1, hv.2.trans (hu.2.trans ht.2)⟩, hvb.ge⟩
    have h3 : v = u := le_antisymm hv.2 (hu.2.trans h2)
    rw [h3] at hvb
    exact h hvb.le
  have hc2 : IsClosed (Icc α t ∩ f ⁻¹' Iic a) := hft.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨s, ⟨hs, hsa⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hc2 inter_subset_left).exists_isGreatest ⟨α, left_mem_Icc.2 ht.1, h0⟩
  have hgt : ∀ u ∈ Icc s t, a ≤ f u := fun u hu => by
    by_contra h
    obtain ⟨v, hv, hvb⟩ := intermediate_value_Icc hu.2 (hft.mono (Icc_subset_Icc_left (hs.1.trans hu.1))) ⟨(not_le.1 h).le, hab.trans htb⟩
    have h2 : v ≤ s := hmax ⟨⟨hs.1.trans (hu.1.trans hv.1), hv.2⟩, hvb.le⟩
    have h3 : v = u := le_antisymm (h2.trans hu.1) hv.1
    rw [h3] at hvb
    exact h hvb.ge
  exact ⟨s, t, hs.1, hs.2, ht.2, le_antisymm hsa (hgt s (left_mem_Icc.2 hs.2)), le_antisymm (hlt t (right_mem_Icc.2 ht.1)) htb,
    fun u hu => ⟨hgt u hu, hlt u ⟨hs.1.trans hu.1, hu.2⟩⟩⟩

/-- The same for a path between `C_a` and `S_b` and a shell between them. -/
theorem exists_shell_piece_path {P : ℝ → Space d} {α β a b a' b' : ℝ} (hαβ : α ≤ β) (hP : ContinuousOn P (Icc α β)) (ha : 0 < a) (ha' : a ≤ a') (hab : a' < b')
    (hb' : b' ≤ b) (h0 : P α ∈ cbox (0 : Space d) a) (h1 : P β ∈ lsph (0 : Space d) b) :
    ∃ s t : ℝ, α ≤ s ∧ s ≤ t ∧ t ≤ β ∧ P s ∈ cbox (0 : Space d) a' ∧ P t ∈ lsph (0 : Space d) b' ∧ ∀ u ∈ Icc s t, a' ≤ ‖WithLp.ofLp (P u)‖ ∧ ‖WithLp.ofLp (P u)‖ ≤ b' := by
  have ha0 : 0 < a' := ha.trans_le ha'
  have hb0 : 0 < b' := ha0.trans hab
  have hn : ContinuousOn (fun t => ‖WithLp.ofLp (P t)‖) (Icc α β) := ((PiLp.continuous_ofLp 2 _).comp_continuousOn hP).norm
  obtain ⟨s, t, h2, h3, h4, h5, h6, h7⟩ := exists_shell_piece hαβ hn hab.le (((mem_cbox_zero_iff ha.le).1 h0).trans ha')
    (hb'.trans ((mem_lsph_zero_iff (hb0.trans_le hb')).1 h1).ge)
  exact ⟨s, t, h2, h3, h4, (mem_cbox_zero_iff ha0.le).2 h5.le, (mem_lsph_zero_iff hb0).2 h6, h7⟩

/-! ### Step 1 -/

/-- A weight which is at least `c` on the shell `a' ≤ |x|_∞ ≤ b'` makes the crossing at least `c D(C_{a'},S_{b'})`. -/
theorem weyl_crossT_ge {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} {c a b a' b' : ℝ} (ha : 0 < a) (ha' : a ≤ a') (hab : a' < b') (hb' : b' ≤ b)
    (hw : ∀ x : Space d, a' ≤ ‖WithLp.ofLp x‖ → ‖WithLp.ofLp x‖ ≤ b' → c ≤ w x) :
    ENNReal.ofReal c * crossT D a' b' ≤ crossT (weyl D w) a b := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_weyl fun P α β hP hL h0 h1 => ?_
  simp only at h0 h1
  obtain ⟨s, t, h2, h3, h4, h5, h6, h7⟩ := exists_shell_piece_path hP.1 (isCurve_continuousOn hD hP) ha ha' hab hb' (h0 ▸ hx) (h1 ▸ hy)
  calc ENNReal.ofReal c * crossT D a' b' ≤ ENNReal.ofReal c * D.len P s t :=
        mul_le_mul' le_rfl ((iInf₂_le_of_le (P s) h5 (iInf₂_le (P t) h6)).trans (D.le_len P h3))
    _ = ENNReal.ofReal c * curveArclengthMeasure (D.pt ∘ P) hP.1 hP.2 hL (Ioc s t) := by
        rw [curveArclengthMeasure_Ioc _ hP.1 hP.2 hL ⟨h2, h3.trans h4⟩ ⟨h2.trans h3, h4⟩ h3]; rfl
    _ ≤ ∫⁻ u in Ioc s t, ENNReal.ofReal (w (P u)) ∂(curveArclengthMeasure (D.pt ∘ P) hP.1 hP.2 hL) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_Ioc fun u hu => ENNReal.ofReal_le_ofReal ?_
        exact hw _ (h7 u (Ioc_subset_Icc_self hu)).1 (h7 u (Ioc_subset_Icc_self hu)).2
    _ ≤ arcIntegral D w P hP hL := setLIntegral_le_lintegral _ _

/-- A direction in which a shell inside the annulus becomes expensive. -/
theorem exists_shell_direction (hd : 3 ≤ d) (pin : Pinning d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (φ : Test d) (a' b' : ℝ), a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ x : Space d, a' ≤ ‖WithLp.ofLp x‖ → ‖WithLp.ofLp x‖ ≤ b' → 1 / 2 ≤ pinShift pin φ x := by
  have := isProbabilityMeasure_pinMeas hd pin
  have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
  set e := (b - a) / 5 with he
  have he0 : 0 < e := by rw [he]; linarith
  have key : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ∃ φ : Test d, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x : Space d, u ≤ ‖WithLp.ofLp x‖ → ‖WithLp.ofLp x‖ ≤ v → φ x = 1) ∧ ∀ x : Space d, ¬ (u - e / 2 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < v + e / 2) → φ x = 0 := by
    intro u v hu huv hv
    have hbox : ∀ r : ℝ, 0 ≤ r → {x : Space d | ‖WithLp.ofLp x‖ ≤ r} = cbox 0 r := fun r hr => Set.ext fun x => (mem_cbox_zero_iff hr).symm
    have hA : IsCompact {x : Space d | u ≤ ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ ≤ v} := by
      refine (isCompact_cbox (0 : Space d) v).of_isClosed_subset ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)) fun x hx => ?_
      rw [← hbox v (by linarith)]; exact hx.2
    have hO : IsOpen {x : Space d | u - e / 2 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < v + e / 2} :=
      (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
    obtain ⟨φ, h0, h1, h2, h3⟩ := exists_test_bump hA hO ((isCompact_cbox (0 : Space d) (v + e / 2)).isBounded.subset fun x hx => by
      rw [← hbox _ (by linarith)]; exact hx.2.le) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨φ, h0, h1, fun x hx hx' => h2 x ⟨hx, hx'⟩, h3⟩
  obtain ⟨φ₁, h10, h11, h12, h13⟩ := key (a + e) (a + 2 * e) (by linarith) (by linarith) (by linarith)
  obtain ⟨φ₂, h20, h21, h22, h23⟩ := key (a + 3 * e) (a + 4 * e) (by linarith) (by linarith) (by linarith)
  have hint : ∀ φ : Test d, Integrable (testC φ) (pinMeas pin) := fun φ => φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hsum : pin.value (ofCont (testC φ₁)) + pin.value (ofCont (testC φ₂)) ≤ 1 := by
    rw [value_ofCont, value_ofCont, ← integral_add (hint _) (hint _)]
    have h : ∫ x, testC φ₁ x + testC φ₂ x ∂(pinMeas pin) ≤ ∫ _, (1 : ℝ) ∂(pinMeas pin) := by
      refine integral_mono ((hint _).add (hint _)) (integrable_const _) fun x => ?_
      change φ₁ x + φ₂ x ≤ 1
      by_cases hx : a + e - e / 2 < ‖WithLp.ofLp x‖ ∧ ‖WithLp.ofLp x‖ < a + 2 * e + e / 2
      · rw [h23 x fun h => by linarith [hx.2, h.1], add_zero]; exact h11 x
      · rw [h13 x hx, zero_add]; exact h21 x
    simpa using h
  rcases le_total (pin.value (ofCont (testC φ₁))) (pin.value (ofCont (testC φ₂))) with h | h
  · refine ⟨φ₁, a + e, a + 2 * e, by linarith, by linarith, by linarith, fun x hx hx' => ?_⟩
    change 1 / 2 ≤ φ₁ x - pin.value (ofCont (testC φ₁))
    rw [h12 x hx hx']; linarith
  · refine ⟨φ₂, a + 3 * e, a + 4 * e, by linarith, by linarith, by linarith, fun x hx hx' => ?_⟩
    change 1 / 2 ≤ φ₂ x - pin.value (ofCont (testC φ₂))
    rw [h22 x hx hx']; linarith

/-- Step 1: along this direction the crossing is unbounded. -/
theorem GoodOutcome.exists_lineT_ge {ξ : ℝ} {D : Distribution d → LSCMetric (Space d)} {g : Distribution d} (h : GoodOutcome ξ D g) (hξ : 0 < ξ) {ψ : C(Space d, ℝ)}
    {a b a' b' : ℝ} (ha : 0 < a) (ha' : a ≤ a') (hab : a' < b') (hb' : b' ≤ b) (hψ : ∀ x : Space d, a' ≤ ‖WithLp.ofLp x‖ → ‖WithLp.ofLp x‖ ≤ b' → 1 / 2 ≤ ψ x)
    (hT : 0 < crossT (D g) a' b') {v : ℝ≥0∞} (hv : v < ∞) : ∃ s : ℝ, 0 ≤ s ∧ v ≤ lineT D g ψ a b s := by
  have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (ξ * (s / 2)))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_div_const two_pos).const_mul_atTop hξ))
  have h2 : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (ξ * (s / 2))) * crossT (D g) a' b') atTop (𝓝 ∞) := by
    have := ENNReal.Tendsto.mul_const (b := crossT (D g) a' b') h1 (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hT.ne'] at this
  obtain ⟨s, hs, hs0⟩ := ((h2.eventually (lt_mem_nhds hv)).and (eventually_ge_atTop 0)).exists
  refine ⟨s, hs0, hs.le.trans ?_⟩
  have h3 : (fun p => D (addFun g (s • ψ)) p) = weyl (D g).toExtMetric (fun z => Real.exp (ξ * (s • ψ) z)) := funext fun p => h.weyl_eq _ p
  change _ ≤ crossT (fun p => D (addFun g (s • ψ)) p) a b
  rw [h3]
  refine weyl_crossT_ge h.regular ha ha' hab hb' fun x hx hx' => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le)
  have := hψ x hx hx'
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  nlinarith

/-! ### Quantiles -/

/-- There is a quantile of every order. -/
theorem exists_isQuantileOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) {τ : ℝ≥0∞} (hτ : τ ≤ 1) :
    ∃ m, IsQuantileOf P X τ m := by
  set A : Set ℝ≥0∞ := {m | τ ≤ P {ω | X ω ≤ m}} with hA
  have hAne : A.Nonempty := ⟨∞, by simpa [hA] using hτ⟩
  refine ⟨sInf A, ?_, ?_⟩
  · obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf hAne (OrderBot.bddBelow A)
    have h1 : {ω | X ω ≤ sInf A} = ⋂ n, {ω | X ω ≤ u n} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h n => h.trans (sInf_le (hmem n)), fun h => ge_of_tendsto' hlim h⟩
    rw [h1]
    have h2 := tendsto_measure_iInter_atTop (μ := P) (s := fun n => {ω | X ω ≤ u n}) (fun n => (hX measurableSet_Iic).nullMeasurableSet)
      (fun m n hmn ω h => h.trans (hu hmn)) ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto' h2 hmem
  · have key : P {ω | X ω < sInf A} ≤ τ := by
      rcases eq_or_ne (sInf A) 0 with h0 | h0
      · simp [h0]
      · obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
        have h1 : {ω | X ω < sInf A} = ⋃ n, {ω | X ω ≤ u n} := by
          ext ω
          simp only [mem_ofPred_eq, mem_iUnion]
          exact ⟨fun h => (hlim.eventually (lt_mem_nhds h)).exists.imp fun _ hn => hn.le, fun ⟨n, hn⟩ => hn.trans_lt (hlt n).2⟩
        rw [h1, (monotone_nat_of_le_succ fun n ω h => le_trans h (hu n.lt_succ_self).le : Monotone fun n => {ω | X ω ≤ u n}).measure_iUnion]
        exact iSup_le fun n => (not_le.1 fun h => notMem_of_lt_csInf (hlt n).2 (OrderBot.bddBelow _) h).le
    have h2 : {ω | sInf A ≤ X ω} = {ω | X ω < sInf A}ᶜ := by ext ω; simp
    have hs : MeasurableSet {ω | X ω < sInf A} := hX measurableSet_Iio
    rw [h2, prob_compl_eq_one_sub hs]
    exact tsub_le_tsub_left key 1

/-- Between two quantiles of the same order there is no mass. -/
theorem measure_between_quantiles {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) {τ m m' : ℝ≥0∞}
    (hτ : τ ≤ 1) (h : IsQuantileOf P X τ m) (h' : IsQuantileOf P X τ m') (hm : m < m') : P {ω | X ω ∈ Ioo m m'} = 0 := by
  have h1 : P {ω | X ω ≤ m} + P {ω | m' ≤ X ω} + P {ω | X ω ∈ Ioo m m'} ≤ 1 := by
    have e1 : Disjoint {ω | X ω ≤ m} {ω | m' ≤ X ω} := disjoint_left.2 fun ω h1 h2 => absurd (le_trans h2 h1) (not_le.2 hm)
    have e2 : Disjoint ({ω | X ω ≤ m} ∪ {ω | m' ≤ X ω}) {ω | X ω ∈ Ioo m m'} :=
      disjoint_left.2 fun ω h1 h2 => h1.elim (fun h => absurd h (not_le.2 h2.1)) fun h => absurd h (not_le.2 h2.2)
    have m1 : MeasurableSet {ω | m' ≤ X ω} := hX measurableSet_Ici
    have m2 : MeasurableSet {ω | X ω ∈ Ioo m m'} := hX measurableSet_Ioo
    rw [← measure_union e1 m1, ← measure_union e2 m2]
    exact prob_le_one
  have h2 : 1 ≤ P {ω | X ω ≤ m} + P {ω | m' ≤ X ω} := by
    rw [← add_tsub_cancel_of_le hτ]
    exact add_le_add h.1 h'.2
  have h3 : 1 + P {ω | X ω ∈ Ioo m m'} ≤ 1 + 0 := by rw [add_zero]; exact (add_le_add_left h2 _).trans h1
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h3)

/-- **Lemma 15.20** (`lem:atom2`): the quantiles of every order `τ ∈ (0,1)` of `D_{h^p}(C_a,S_b)` are unique. -/
theorem crossing_unique_quantile [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) {a b : ℝ} (ha : 0 < a) (hab : a < b) {τ : ℝ≥0∞} (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃! m : ℝ≥0∞, IsQuantileOf P (fun ω => crossT (D (S.hp pin ω)) a b) τ m := by
  have := S.isProbabilityMeasure
  have hT : Measurable fun g => crossT (D g) a b := (measurable_crossT a b).comp hD.measurable
  have hX : Measurable fun ω => crossT (D (S.hp pin ω)) a b := hT.comp (S.measurable_hp pin)
  -- no two quantiles
  have key : ∀ m m' : ℝ≥0∞, m < m' → IsQuantileOf P (fun ω => crossT (D (S.hp pin ω)) a b) τ m →
      IsQuantileOf P (fun ω => crossT (D (S.hp pin ω)) a b) τ m' → False := by
    intro m m' hm h h'
    obtain ⟨φ, a', b', ha', hab', hb', hφ⟩ := exists_shell_direction hd pin ha hab
    obtain ⟨M, hM⟩ := exists_pinShift_bound pin φ
    have h1 := (line_null_iff hd S pin φ (hT measurableSet_Ioo)).1 (measure_between_quantiles hX hτ'.le h h' hm)
    have h2 : ∀ᵐ ω ∂P, ¬ crossT (D (S.hp pin ω)) a b ≤ m := by
      filter_upwards [h1, ae_goodOutcome hd hξ hD S pin, (crossing_pos_finite hd hξ hD S pin).1 a b ha hab,
        (crossing_pos_finite hd hξ hD S pin).1 a' b' (ha.trans_le ha') hab'] with ω h1 hg h3 h4 h5
      have hc := hg.continuous_lineT hξ hM (a := a) (b := b) h3.2
      obtain ⟨v, hv, hv'⟩ := exists_between hm
      obtain ⟨s, hs, hsv⟩ := hg.exists_lineT_ge hξ ha ha' hab' hb' hφ h4.1 (hv'.trans_le le_top)
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc hs hc.continuousOn ⟨by rw [lineT_zero]; exact h5.trans hv.le, hsv⟩
      have h6 : IsOpen (lineT D (S.hp pin ω) (pinShift pin φ) a b ⁻¹' Ioo m m') := isOpen_Ioo.preimage hc
      exact (h6.measure_pos volume ⟨t, by rw [mem_preimage, ht]; exact ⟨hv, hv'⟩⟩).ne' h1
    have h3 : P {ω | crossT (D (S.hp pin ω)) a b ≤ m} = 0 := by simpa only [ae_iff, not_not] using h2
    exact hτ.ne' (nonpos_iff_eq_zero.1 (h.1.trans h3.le))
  obtain ⟨m, hm⟩ := exists_isQuantileOf (P := P) hX hτ'.le
  refine ⟨m, hm, fun m' hm' => ?_⟩
  rcases lt_trichotomy m' m with h | h | h
  · exact (key m' m h hm' hm).elim
  · exact h
  · exact (key m m' h hm hm').elim

end NonposCharge.Proofs
