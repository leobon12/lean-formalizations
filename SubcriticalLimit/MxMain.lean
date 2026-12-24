import SubcriticalLimit.MxHeight
import SubcriticalLimit.MxOsc

/-! # Lemma 2.1: the oscillation given `H_n(z)`

`D_t(w) = H_t(w) - H_t(z)` is split as `(D_t(w) - s H_n(z)) + s H_n(z)`; the first part is independent of `H_n(z)`, and `|s| ≤ D/n`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the residual `H_t(x_i) - H_t(z) - s H_n(z)` at the points of the dense sequence -/
def resid (S : Setup K P) (r n : ℝ) (z : Space d) (t : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  Ht S t (pts z r i) ω - Ht S t z ω - slp K n t z (pts z r i) * Ht S n z ω

theorem oscGiven_eq (S : Setup K P) {T : Set ℝ} {r n : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n) (hT : T ⊆ Icc 0 n) (z : Space d) (a : ℝ) (ω : Ω) :
    oscGiven S T r n z a ω = ⨆ t : T, ⨆ i : ℕ, ENNReal.ofReal |resid S r n z t i ω + slp K n t z (pts z r i) * a| := by
  rw [oscGiven, iSup_subtype']
  refine iSup_congr fun t => ?_
  have ht := (hT t.2).1
  have hc : Continuous fun w => |Ht S t w ω - Ht S t z ω - slp K n t z w * Ht S n z ω + slp K n t z w * a| := by
    have h1 := continuous_Ht S ht ω
    have h2 := continuous_slp K n ht z
    fun_prop
  simp only [slope_eq S hn ht]
  exact iSup_cbox z hr hc

theorem osc_eq_given (S : Setup K P) (T : Set ℝ) (r n : ℝ) (z : Space d) (ω : Ω) : oscGiven S T r n z (Ht S n z ω) ω = osc S T r z ω := by
  simp only [oscGiven, osc, sub_add_cancel]

theorem measurable_resid (S : Setup K P) {r n : ℝ} (hn : 0 ≤ n) (z : Space d) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : Measurable (resid S r n z t i) :=
  ((measurable_Ht S ht _).sub (measurable_Ht S ht _)).sub ((measurable_Ht S hn z).const_mul _)

theorem measurable_osc (S : Setup K P) {T : Set ℝ} (hTc : T.Countable) {r n : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n) (hT : T ⊆ Icc 0 n) (z : Space d) : Measurable (osc S T r z) := by
  have : Countable T := hTc.to_subtype
  have e : osc S T r z = fun ω => ⨆ t : T, ⨆ i : ℕ, ENNReal.ofReal |resid S r n z t i ω + slp K n t z (pts z r i) * Ht S n z ω| := by
    funext ω; rw [← osc_eq_given S T r n z ω, oscGiven_eq S hr hn hT]
  rw [e]
  exact Measurable.iSup fun t => Measurable.iSup fun i => (((measurable_resid S hn z (hT t.2).1 i).add ((measurable_Ht S hn z).const_mul _)).abs).ennreal_ofReal

/-- the residual process is independent of `H_n(z)` -/
theorem indep_resid (S : Setup K P) {T : Set ℝ} {r n : ℝ} (hn : 1 ≤ n) (hT : T ⊆ Icc 0 n) (z : Space d) :
    IndepFun (fun ω (p : T × ℕ) => resid S r n z p.1 p.2 ω) (Ht S n z) P := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have h := HigherDimLFPP.IsWhiteNoise.indepFun_of_ae_eq S.whiteNoise (fun p : T × ℕ => dvec K p.1 z (pts z r p.2) - slp K n p.1 z (pts z r p.2) • hvec K n z) (fun _ : Unit => hvec K n z)
    (fun p _ => inner_resid K hn p.1 z _) (X := fun p => resid S r n z p.1 p.2) (Y := fun _ => Ht S n z) (fun p => by
      filter_upwards [ae_dvec S (hT p.1.2).1 z (pts z r p.2), Ht_ae S hn0 z, S.whiteNoise.sub_ae (dvec K p.1 z (pts z r p.2)) (slp K n p.1 z (pts z r p.2) • hvec K n z),
        S.whiteNoise.smul_ae (slp K n p.1 z (pts z r p.2)) (hvec K n z)] with ω h1 h2 h3 h4
      rw [h3, h4, resid, h2, h1]) (fun _ => Ht_ae S hn0 z)
  exact h.comp measurable_id (measurable_pi_apply ())

/-- Gaussian tail of the residual process -/
theorem resid_tail (K : NoiseKernel d) {R : ℝ} (hR : 0 < R) : ∃ D c C : ℝ, 0 < D ∧ 0 < c ∧ 0 < C ∧
    (∀ n : ℝ, 1 ≤ n → ∀ t ∈ Icc 0 n, ∀ z : Space d, ∀ w ∈ cbox z (R * Real.exp (-n)), |slp K n t z w| ≤ D / n) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℝ), 1 ≤ n → ∀ (z : Space d) (T : Set ℝ), T.Countable → T ⊆ Icc 0 n → ∀ u : ℝ, 0 ≤ u →
      P {ω | ∃ t : T, ∃ i, u < |resid S (R * Real.exp (-n)) n z t i ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  obtain ⟨D, hD, hs⟩ := slp_bound K hR
  obtain ⟨c, C, hc, hC, h⟩ := osc_tail K hR
  refine ⟨D, min (c / 4) (1 / (8 * D ^ 2)), C + 2, hD, by positivity, by positivity, hs, fun {Ω _ P} S n hn z T hTc hT u hu => ?_⟩
  have hn0 : 0 < n := one_pos.trans_le hn
  have hr : 0 ≤ R * Real.exp (-n) := by positivity
  set m := min (c / 4) (1 / (8 * D ^ 2)) with hm
  have h1 := h S n hn0.le z T hTc hT (u / 2) (by positivity)
  have h2 : P {ω | u / 2 * n / D < |Ht S n z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(u / 2 * n / D) ^ 2 / (2 * √n ^ 2))) := by
    refine (measure_mono_ae ?_).trans (noise_tail S.whiteNoise (f := hvec K n z) (A := √n) (Real.sqrt_pos.2 hn0) (Real.le_sqrt_of_sq_le (norm_hvec_sq K hn0.le z).le) (by positivity))
    filter_upwards [Ht_ae S hn0.le z] with ω hω (h : u / 2 * n / D < |Ht S n z ω|)
    rwa [hω] at h
  have hsub : {ω | ∃ t : T, ∃ i, u < |resid S (R * Real.exp (-n)) n z t i ω|} ⊆
      {ω | ∃ t ∈ T, ∃ i, u / 2 < |Ht S t (pts z (R * Real.exp (-n)) i) ω - Ht S t z ω|} ∪ {ω | u / 2 * n / D < |Ht S n z ω|} := by
    rintro ω ⟨t, i, hi⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
    have a1 := hcon.1 t t.2 i
    have a2 := hs n hn t (hT t.2) z _ (pts_mem z hr i)
    have a3 : |slp K n t z (pts z (R * Real.exp (-n)) i) * Ht S n z ω| ≤ u / 2 := by
      rw [abs_mul]
      calc _ ≤ D / n * (u / 2 * n / D) := mul_le_mul a2 hcon.2 (abs_nonneg _) (by positivity)
        _ = u / 2 := by field_simp
    have a4 := abs_sub (Ht S t (pts z (R * Real.exp (-n)) i) ω - Ht S t z ω) (slp K n t z (pts z (R * Real.exp (-n)) i) * Ht S n z ω)
    rw [resid] at hi
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Real.exp (-c * (u / 2) ^ 2) ≤ Real.exp (-m * u ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_left (c / 4) (1 / (8 * D ^ 2))) (sq_nonneg u)
    rw [← hm] at this; linarith
  have e2 : Real.exp (-(u / 2 * n / D) ^ 2 / (2 * √n ^ 2)) ≤ Real.exp (-m * u ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right (min_le_right (c / 4) (1 / (8 * D ^ 2))) (sq_nonneg u)
    rw [← hm] at h3
    rw [Real.sq_sqrt hn0.le]
    have e : -(u / 2 * n / D) ^ 2 / (2 * n) = -(1 / (8 * D ^ 2) * u ^ 2 * n) := by field_simp; ring
    rw [e]
    have h4 : 1 / (8 * D ^ 2) * u ^ 2 ≤ 1 / (8 * D ^ 2) * u ^ 2 * n := le_mul_of_one_le_right (by positivity) hn
    linarith
  calc C * Real.exp (-c * (u / 2) ^ 2) + 2 * Real.exp (-(u / 2 * n / D) ^ 2 / (2 * √n ^ 2)) ≤ C * Real.exp (-m * u ^ 2) + 2 * Real.exp (-m * u ^ 2) := by gcongr
    _ = _ := by ring

/-- For `|a| ≤ M n` the value of `H_n(z)` moves the oscillation by at most `D M`. -/
theorem given_subset (S : Setup K P) {T : Set ℝ} {r n D M : ℝ} (hr : 0 ≤ r) (hn : 1 ≤ n) (hD : 0 < D) (hT : T ⊆ Icc 0 n) (z : Space d)
    (hs : ∀ t ∈ Icc 0 n, ∀ w ∈ cbox z r, |slp K n t z w| ≤ D / n) {a u : ℝ} (ha : |a| ≤ M * n) (hu : 2 * (D * M) ≤ u) (hu0 : 0 ≤ u) {ω : Ω}
    (h : ENNReal.ofReal u < oscGiven S T r n z a ω) : ∃ t : T, ∃ i, u / 2 < |resid S r n z t i ω| := by
  have hn0 : 0 < n := one_pos.trans_le hn
  rw [oscGiven_eq S hr hn0.le hT] at h
  obtain ⟨t, h⟩ := lt_iSup_iff.1 h
  obtain ⟨i, h⟩ := lt_iSup_iff.1 h
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0] at h
  refine ⟨t, i, ?_⟩
  have h1 : |slp K n t z (pts z r i) * a| ≤ D * M := by
    rw [abs_mul]
    calc _ ≤ D / n * (M * n) := mul_le_mul (hs t (hT t.2) _ (pts_mem z hr i)) ha (abs_nonneg _) (by positivity)
      _ = D * M := by field_simp
  have h2 := abs_add_le (resid S r n z t i ω) (slp K n t z (pts z r i) * a)
  linarith

/-- **Lemma 2.1**, integrated form -/
theorem osc_statement (d : ℕ) [NeZero d] : OscStatement d := by
  intro K R M hR hM
  obtain ⟨D, c, C, hD, hc, hC, hs, h⟩ := resid_tail K hR
  refine ⟨c / 4, max C (2 * (D * M)), by positivity, by positivity, fun {Ω _ P} S n hn z T hTc hT u hu B hB hBM => ?_⟩
  have hr : 0 ≤ R * Real.exp (-n) := by positivity
  have hu0 : 0 ≤ u := hC.le.trans ((le_max_left _ _).trans hu)
  have hcount : Countable T := hTc.to_subtype
  have hA : MeasurableSet {y : T × ℕ → ℝ | ∃ t : T, ∃ i, u / 2 < |y (t, i)|} := by
    refine (MeasurableSet.iUnion fun t : T => MeasurableSet.iUnion fun i : ℕ => measurableSet_lt (measurable_const (a := u / 2)) (measurable_pi_apply (t, i)).abs).congr ?_
    ext y; simp only [mem_iUnion]; exact Iff.rfl
  have hi := (indep_resid S (r := R * Real.exp (-n)) hn hT z).measure_inter_preimage_eq_mul _ _ hA hB
  calc P {ω | ENNReal.ofReal u < osc S T (R * Real.exp (-n)) z ω ∧ Ht S n z ω ∈ B}
      ≤ P ((fun ω (p : T × ℕ) => resid S (R * Real.exp (-n)) n z p.1 p.2 ω) ⁻¹' {y | ∃ t : T, ∃ i, u / 2 < |y (t, i)|} ∩ Ht S n z ⁻¹' B) := by
        refine measure_mono fun ω ⟨h1, h2⟩ => ⟨?_, h2⟩
        rw [← osc_eq_given S T _ n z ω] at h1
        exact given_subset S hr hn hD hT z (fun t ht w hw => hs n hn t ht z w hw) (abs_le.2 (hBM h2)) ((le_max_right _ _).trans hu) hu0 h1
    _ = P {ω | ∃ t : T, ∃ i, u / 2 < |resid S (R * Real.exp (-n)) n z t i ω|} * P {ω | Ht S n z ω ∈ B} := hi
    _ ≤ _ := by
        refine mul_le_mul_left ((h S n hn z T hTc hT (u / 2) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)) _
        rw [show -c * (u / 2) ^ 2 = -(c / 4) * u ^ 2 by ring]
        gcongr; exact le_max_left _ _

/-- **Lemma 2.1**, for every value `a` -/
theorem osc_given_statement (d : ℕ) [NeZero d] : OscGivenStatement d := by
  intro K R M hR hM
  obtain ⟨D, c, C, hD, hc, hC, hs, h⟩ := resid_tail K hR
  refine ⟨c / 4, max C (2 * (D * M)), by positivity, by positivity, fun {Ω _ P} S n hn z T hTc hT => ⟨fun a => ?_, osc_eq_given S T _ n z, fun a ha u hu => ?_⟩⟩
  all_goals have hr : 0 ≤ R * Real.exp (-n) := by positivity
  · have hcount : Countable T := hTc.to_subtype
    have hφ : Measurable fun y : T × ℕ → ℝ => ⨆ t : T, ⨆ i : ℕ, ENNReal.ofReal |y (t, i) + slp K n t z (pts z (R * Real.exp (-n)) i) * a| :=
      Measurable.iSup fun t => Measurable.iSup fun i => (((measurable_pi_apply (t, i)).add_const _).abs).ennreal_ofReal
    have hi := (indep_resid S (r := R * Real.exp (-n)) hn hT z).comp hφ measurable_id
    have e : oscGiven S T (R * Real.exp (-n)) n z a = (fun y : T × ℕ → ℝ => ⨆ t : T, ⨆ i : ℕ, ENNReal.ofReal |y (t, i) + slp K n t z (pts z (R * Real.exp (-n)) i) * a|) ∘
        fun ω (p : T × ℕ) => resid S (R * Real.exp (-n)) n z p.1 p.2 ω := funext fun ω => oscGiven_eq S hr (zero_le_one.trans hn) hT z a ω
    rw [e]; exact hi
  · have hu0 : 0 ≤ u := hC.le.trans ((le_max_left _ _).trans hu)
    refine (measure_mono fun ω h1 => given_subset S hr hn hD hT z (fun t ht w hw => hs n hn t ht z w hw) ha ((le_max_right _ _).trans hu) hu0 h1).trans
      ((h S n hn z T hTc hT (u / 2) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show -c * (u / 2) ^ 2 = -(c / 4) * u ^ 2 by ring]
    gcongr; exact le_max_left _ _

/-- **Lemma 2.1** with the regular conditional law -/
theorem osc_cond_statement (d : ℕ) [NeZero d] : OscCondStatement d := by
  intro K R M hR hM
  obtain ⟨c, C, hc, hC, h⟩ := osc_statement d K R M hR hM
  refine ⟨c, C, hc, hC, fun {Ω _ P} _ S n hn z T hTc hT u hu => ?_⟩
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hr : 0 ≤ R * Real.exp (-n) := by positivity
  have hX := measurable_Ht S hn0 z
  have hY := measurable_osc S hTc hr hn0 hT z
  set I : Set ℝ := Icc (-(M * n)) (M * n)
  set κ := condDistrib (osc S T (R * Real.exp (-n)) z) (Ht S n z) P
  have hκ : Measurable fun a => κ a (Ioi (ENNReal.ofReal u)) := Kernel.measurable_coe _ measurableSet_Ioi
  have key : I.indicator (fun a => κ a (Ioi (ENNReal.ofReal u))) ≤ᵐ[P.map (Ht S n z)] fun _ => ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hκ.indicator measurableSet_Icc) fun B hB _ => ?_
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, setLIntegral_const, setLIntegral_map (measurableSet_Icc.inter hB) hκ hX,
      setLIntegral_preimage_condDistrib hX hY.aemeasurable measurableSet_Ioi (measurableSet_Icc.inter hB), Measure.map_apply hX hB]
    have h1 := h S n hn z T hTc hT u hu (I ∩ B) (measurableSet_Icc.inter hB) inter_subset_left
    refine le_trans (measure_mono fun ω (hω : ω ∈ Ht S n z ⁻¹' (I ∩ B) ∩ osc S T (R * Real.exp (-n)) z ⁻¹' Ioi (ENNReal.ofReal u)) => (⟨hω.2, hω.1⟩ : ENNReal.ofReal u < osc S T (R * Real.exp (-n)) z ω ∧ Ht S n z ω ∈ I ∩ B)) (h1.trans (mul_le_mul_right (measure_mono fun ω hω => hω.2) _))
  filter_upwards [key] with a ha haM
  rwa [indicator_of_mem (show a ∈ I from abs_le.1 haM)] at ha

/-- **Lemma 2.1** for all real times, for a version continuous in `t` -/
theorem osc_cont_statement (d : ℕ) [NeZero d] : OscContStatement d := by
  intro K R M hR hM
  obtain ⟨c, C, hc, hC, h⟩ := osc_statement d K R M hR hM
  refine ⟨c, C, hc, hC, fun {Ω _ P} S G hG hGH n hn z u hu B hB hBM => ?_⟩
  have hn0 : 0 < n := one_pos.trans_le hn
  let T : Set ℝ := range ((↑) : ℚ → ℝ) ∩ Icc 0 n
  have hTc : T.Countable := (countable_range _).mono inter_subset_left
  have hGT : ∀ᵐ ω ∂P, ∀ t ∈ T, ∀ x, G t x ω = Ht S t x ω := (ae_ball_iff hTc).2 fun t ht => hGH t ht.2.1
  have h1 := h S n hn z T hTc inter_subset_right u hu B hB hBM
  have e : P {ω | G n z ω ∈ B} = P {ω | Ht S n z ω ∈ B} := measure_congr (by
    filter_upwards [hGH n hn0.le] with ω hω
    exact propext (by rw [hω]))
  rw [e]
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hG, hGT, hGH n hn0.le] with ω h2 h3 h4
  rintro ⟨⟨t, ht, w, hw, hlt⟩, hB'⟩
  refine ⟨?_, by rw [← h4]; exact hB'⟩
  have hcont : ContinuousOn (fun s => |G s w ω - G s z ω|) (Icc 0 n) := ((h2 w).sub (h2 z)).abs.mono Icc_subset_Ici_self
  obtain ⟨t', ht', hlt'⟩ : ∃ t' ∈ T, u < |G t' w ω - G t' z ω| := by
    have h5 : ∀ᶠ s in 𝓝[Icc 0 n] t, u < |G s w ω - G s z ω| := (hcont t ht).eventually (lt_mem_nhds hlt)
    obtain ⟨O, hO, htO, hsub⟩ := mem_nhdsWithin.1 h5
    have h6 : t ∈ closure (Ioo 0 n) := by rw [closure_Ioo hn0.ne]; exact ht
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 h6 O hO htO
    obtain ⟨_, ⟨hq1, hq2⟩, q, rfl⟩ := Rat.denseRange_cast.exists_mem_open (hO.inter isOpen_Ioo) ⟨s, hs1, hs2⟩ |>.elim fun q hq => (⟨_, hq, q, rfl⟩ : ∃ y : ℝ, y ∈ O ∩ Ioo 0 n ∧ ∃ q : ℚ, (q : ℝ) = y)
    exact ⟨q, ⟨mem_range_self q, Ioo_subset_Icc_self hq2⟩, hsub ⟨hq1, Ioo_subset_Icc_self hq2⟩⟩
  rw [h3 t' ht', h3 t' ht'] at hlt'
  have hu0 : 0 ≤ u := hC.le.trans hu
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu0).2 hlt').trans_le (le_iSup₂_of_le (f := fun t (_ : t ∈ T) => ⨆ w ∈ cbox z (R * Real.exp (-n)), ENNReal.ofReal |Ht S t w ω - Ht S t z ω|) t' ht'
    (le_iSup₂_of_le (f := fun w (_ : w ∈ cbox z (R * Real.exp (-n))) => ENNReal.ofReal |Ht S t' w ω - Ht S t' z ω|) w hw le_rfl))

/-- The density of `H_n(z)` near `q n - v`, as in the proof of Lemma 3.3: `P[q n - v - δ ≤ H_n(z) ≤ q n - v] ≤ δ n^{-1/2} e^{-dn + q(v + δ)}`. -/
theorem height_bin (S : Setup K P) {n : ℝ} (hn : 0 < n) (z : Space d) (v : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P {ω | Ht S n z ω ∈ Icc (qd d * n - v - δ) (qd d * n - v)} ≤ ENNReal.ofReal (δ / √n * Real.exp (-d * n + qd d * (v + δ))) := by
  have h := gauss_Icc_le hn (a := qd d * n - v - δ) (b := qd d * n - v) (D := Real.exp (-d * n + qd d * (v + δ))) (by linarith) fun x hx => by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ (by positivity), ← qd_sq d]
    nlinarith [sq_nonneg (x - qd d * n), mul_nonneg (mul_nonneg (qd_pos d).le hn.le) (by linarith [hx.1] : 0 ≤ x - qd d * n + (v + δ))]
  rw [show qd d * n - v - (qd d * n - v - δ) = δ by ring] at h
  rwa [← (hasLaw_Ht S hn.le z).map_eq, Measure.map_apply (measurable_Ht S hn.le z) measurableSet_Icc] at h

end SubcriticalLimit.Mx
