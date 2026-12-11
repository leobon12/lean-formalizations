import GMCTilings.Clock.Anchors
import GMCTilings.Clock.Revuz
import GMCTilings.Environment.LBMGreen
import GMCTilings.Environment.LBMWeight

/-!
# The occupation measure of the LBM without killing (T5 (6.2), (6.M) at `λ = 0`, `d ≥ 3`)

For `ν` with the decay condition whose clock from `0` is a full clock almost surely, and `f ≥ 0` continuous with compact support,
`E_0 ∫_0^∞ f(X_t) dt = ∫ g(y) f(y) ν(dy)`, with `g = greenK` the Brownian Green kernel (`lintegral_occupation_eq`). The steps:

* (6.J) along a path: with `F` a full clock, `L_T = ∫_0^{F(T)} f(w(F⁻¹ t)) dt` has the increments of `∫ f(w) dF` (`incrementBound_timeChange`);
* T5 Lemma 6.F(d) (`incrementBound_clock_wMeas`) and `eq_of_incrementBound`: `clock (f ν)_T = L_T` (`clock_wMeas_eq_integral`);
* `T ↑ ∞`, and the finite-time Revuz identity (GST-W9's `lintegral_clock_withDensity_eq`, T5 Lemma 6.H) with `heatInt n ↑ greenK`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### The time change along a path -/

/-- The occupation integral of `f(X)` up to the clock's value at Brownian time `T`. -/
noncomputable def occInt {F : ℝ≥0 → ℝ≥0} (hF : IsFullClock F) (w : BrownianPath d) (f : Euc d → ℝ≥0) (T : ℝ≥0) : ℝ :=
  ∫ t in (0 : ℝ)..(F T : ℝ), (f (w (hF.inv.symm t.toNNReal)) : ℝ)

theorem continuous_occIntegrand {F : ℝ≥0 → ℝ≥0} (hF : IsFullClock F) (w : BrownianPath d) {f : Euc d → ℝ≥0} (hf : Continuous f) :
    Continuous fun t : ℝ => (f (w (hF.inv.symm t.toNNReal)) : ℝ) :=
  NNReal.continuous_coe.comp (hf.comp (w.continuous.comp (hF.continuous_inv_symm.comp continuous_real_toNNReal)))

/-- **(6.J) in increment form.** -/
theorem incrementBound_timeChange {F : ℝ≥0 → ℝ≥0} (hF : IsFullClock F) (w : BrownianPath d) {f : Euc d → ℝ≥0}
    (hf : Continuous f) : IncrementBound (fun u => (f (w u) : ℝ)) (fun t => (F t : ℝ)) (occInt hF w f) := by
  intro a b hab η hη
  set g : ℝ → ℝ := fun t => (f (w (hF.inv.symm t.toNNReal)) : ℝ) with hgdef
  have hg := continuous_occIntegrand hF w hf
  have hFab : (F a : ℝ) ≤ F b := NNReal.coe_le_coe.2 (hF.strict.monotone hab)
  have e1 : occInt hF w f b - occInt hF w f a = ∫ t in (F a : ℝ)..(F b : ℝ), g t :=
    intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have e2 : (∫ t in (F a : ℝ)..(F b : ℝ), g t) - (f (w a) : ℝ) * ((F b : ℝ) - F a) =
      ∫ t in (F a : ℝ)..(F b : ℝ), (g t - (f (w a) : ℝ)) := by
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
  rw [e1, e2]
  have hb : ∀ x ∈ uIoc (F a : ℝ) (F b : ℝ), ‖g x - (f (w a) : ℝ)‖ ≤ η := by
    intro x hx
    rw [uIoc_of_le hFab] at hx
    have hx0 : (0 : ℝ) ≤ x := (NNReal.coe_nonneg _).trans hx.1.le
    have h1 : F a ≤ x.toNNReal := by
      rw [← Real.toNNReal_coe (r := F a)]; exact Real.toNNReal_le_toNNReal hx.1.le
    have h2 : x.toNNReal ≤ F b := by
      rw [← Real.toNNReal_coe (r := F b)]; exact Real.toNNReal_le_toNNReal hx.2
    have hs1 : a ≤ hF.inv.symm x.toNNReal := by
      have := hF.inv.symm.monotone h1
      rwa [hF.symm_apply] at this
    have hs2 : hF.inv.symm x.toNNReal ≤ b := by
      have := hF.inv.symm.monotone h2
      rwa [hF.symm_apply] at this
    rw [Real.norm_eq_abs]
    exact hη _ ⟨hs1, hs2⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hFab)] at this
  exact this

theorem occInt_zero {F : ℝ≥0 → ℝ≥0} (hF : IsFullClock F) (w : BrownianPath d) (f : Euc d → ℝ≥0) : occInt hF w f 0 = 0 := by
  simp [occInt, hF.zero]

/-- **`clock (f ν)_T = ∫_0^{F(T)} f(X_t) dt`** along a path where both clocks exist and the clock of `ν` is full. -/
theorem clock_wMeas_eq_occInt (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0} (hf : Continuous f)
    (hfc : HasCompactSupport f) [IsLocallyFiniteMeasure (wMeas ν f)] {w : BrownianPath d} (hν : ClockExists ν w)
    (hF : IsFullClock (clock ν w)) (hνf : ClockExists (wMeas ν f) w) (T : ℝ≥0) :
    (clock (wMeas ν f) w T : ℝ) = occInt hF w f T := by
  have hg : Continuous fun u => (f (w u) : ℝ) := NNReal.continuous_coe.comp (hf.comp w.continuous)
  have hmono : Monotone fun t => (clock ν w t : ℝ) := fun s t hst => NNReal.coe_le_coe.2 (hν.monotone hst)
  have := eq_of_incrementBound hg hmono (incrementBound_clock_wMeas ν hf hfc hν hνf) (incrementBound_timeChange hF w hf) T
  rw [occInt_zero, hνf.clock_zero, NNReal.coe_zero, sub_zero, sub_zero] at this
  exact this

/-- **`∫_0^∞ f(X_t) dt = sup_n clock (f ν)_n`** along a good path. -/
theorem lintegral_Ioi_occ_eq_iSup (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0} (hf : Continuous f)
    (hfc : HasCompactSupport f) [IsLocallyFiniteMeasure (wMeas ν f)] {w : BrownianPath d} (hν : ClockExists ν w)
    (hF : IsFullClock (clock ν w)) (hνf : ClockExists (wMeas ν f) w) :
    ∫⁻ t in Ioi (0 : ℝ), (f ((lbmPath ν w).path t.toNNReal) : ℝ≥0∞) = ⨆ n : ℕ, (clock (wMeas ν f) w n : ℝ≥0∞) := by
  have hX : ∀ t : ℝ, (lbmPath ν w).path t.toNNReal = w (hF.inv.symm t.toNNReal) := fun t => lbmPath_path_apply hF _
  simp_rw [hX]
  have hg := continuous_occIntegrand hF w hf
  have hFn : Tendsto (fun n : ℕ => clock ν w n) atTop atTop := hF.tendsto.comp tendsto_natCast_atTop_atTop
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (clock ν w n) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := (tendsto_atTop.1 hFn t.toNNReal).exists
      refine ⟨n, ht, (Real.le_coe_toNNReal t).trans (NNReal.coe_le_coe.2 hn)⟩
    · rintro ⟨n, ht, -⟩; exact ht
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Ioc (0 : ℝ) (clock ν w n) := by
    refine Monotone.directed_le fun m n hmn => Ioc_subset_Ioc le_rfl ?_
    exact NNReal.coe_le_coe.2 (hF.strict.monotone (Nat.cast_le.2 hmn))
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_congr fun n => ?_
  have hint : Integrable (fun t : ℝ => (f (w (hF.inv.symm t.toNNReal)) : ℝ)) (volume.restrict (Ioc (0 : ℝ) (clock ν w n))) :=
    hg.integrableOn_Ioc
  have e1 : ∫⁻ t in Ioc (0 : ℝ) (clock ν w n), (f (w (hF.inv.symm t.toNNReal)) : ℝ≥0∞) =
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) (clock ν w n), (f (w (hF.inv.symm t.toNNReal)) : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [e1, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
  change ENNReal.ofReal (occInt hF w f n) = _
  rw [← clock_wMeas_eq_occInt ν hf hfc hν hF hνf, ENNReal.ofReal_coe_nnreal]

theorem isFiniteMeasure_wMeas (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0} (hf : Continuous f)
    (hfc : HasCompactSupport f) : IsFiniteMeasure (wMeas ν f) := by
  have hfr : Integrable (fun y => (f y : ℝ)) ν :=
    (NNReal.continuous_coe.comp hf).integrable_of_hasCompactSupport (hfc.comp_left NNReal.coe_zero)
  refine isFiniteMeasure_withDensity ?_
  have := hfr.lintegral_lt_top
  simp only [ENNReal.ofReal_coe_nnreal] at this
  exact this.ne

/-- `f ν` inherits the decay condition, with a positive exponent. -/
theorem exists_isLocallyDecaying_wMeas (hd1 : 1 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν)
    {f : Euc d → ℝ≥0} (hf : Continuous f) (hfc : HasCompactSupport f) : ∃ δ' : ℝ, 0 < δ' ∧ IsLocallyDecaying δ' (wMeas ν f) := by
  obtain ⟨δ', hδ'0, hν'⟩ := hν.exists_pos hd1
  have hfr : Continuous fun y => (f y : ℝ) := NNReal.continuous_coe.comp hf
  have hfrc : HasCompactSupport fun y => (f y : ℝ) := hfc.comp_left (g := fun a : ℝ≥0 => (a : ℝ)) NNReal.coe_zero
  obtain ⟨M, hM⟩ := hfr.bounded_above_of_compact_support hfrc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfM : ∀ y, (f y : ℝ≥0∞) ≤ ENNReal.ofReal M := fun y => by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM y))
  have hbound : ∀ S : Set (Euc d), MeasurableSet S → wMeas ν f S ≤ ENNReal.ofReal M * ν S := by
    intro S hS
    rw [wMeas, withDensity_apply _ hS]
    calc ∫⁻ y in S, (f y : ℝ≥0∞) ∂ν ≤ ∫⁻ _ in S, ENNReal.ofReal M ∂ν := lintegral_mono fun y => hfM y
      _ = _ := by rw [setLIntegral_const]
  refine ⟨δ', hδ'0, fun R' => ?_⟩
  obtain ⟨C', h0, h1, hC', hb⟩ := hν' R'
  refine ⟨(M + 1) * C', h0, h1, by positivity, fun z hz r hr0 hr1 => ?_⟩
  refine (hbound _ measurableSet_ball).trans ?_
  have hrp : 0 ≤ r ^ ((d : ℝ) - δ') := Real.rpow_nonneg hr0 _
  calc ENNReal.ofReal M * ν (ball z r) ≤ ENNReal.ofReal M * ENNReal.ofReal (C' * r ^ ((d : ℝ) - δ')) := by
        gcongr
        exact hb z hz r hr0 hr1
    _ = ENNReal.ofReal (M * (C' * r ^ ((d : ℝ) - δ'))) := (ENNReal.ofReal_mul hM0).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ C' * r ^ ((d : ℝ) - δ') := by positivity
        nlinarith

theorem heatInt_mono {s t : ℝ≥0} (hst : s ≤ t) (v : Euc d) : heatInt s v ≤ heatInt t v :=
  lintegral_mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hst))

/-- **The occupation identity without killing, against `f ∈ C_c`** (T5 (6.2) at `λ = 0`): `E_0 ∫_0^∞ f(X_t) dt = ∫ g f dν`. -/
theorem lintegral_occupation_eq (hd : 3 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hν : IsLocallyDecaying δ ν)
    (hfull : ∀ᵐ w ∂euclideanWienerLaw d, ClockExists ν w ∧ IsFullClock (clock ν w))
    {f : Euc d → ℝ≥0} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫⁻ w, (∫⁻ t in Ioi (0 : ℝ), (f ((lbmPath ν w).path t.toNNReal) : ℝ≥0∞)) ∂euclideanWienerLaw d =
      ∫⁻ y, greenK y * (f y : ℝ≥0∞) ∂ν := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have := isFiniteMeasure_wMeas ν hf hfc
  obtain ⟨δ', hδ'0, hdec'⟩ := exists_isLocallyDecaying_wMeas hd1 hν hf hfc
  have hex : ∀ᵐ w ∂euclideanWienerLaw d, ClockExists (wMeas ν f) w := by
    filter_upwards [ae_clockExists hd2 hδ'0 hdec' 0] with w hw
    rwa [pathFrom_zero] at hw
  have h1 : ∀ᵐ w ∂euclideanWienerLaw d, ∫⁻ t in Ioi (0 : ℝ), (f ((lbmPath ν w).path t.toNNReal) : ℝ≥0∞) =
      ⨆ n : ℕ, (clock (wMeas ν f) w n : ℝ≥0∞) := by
    filter_upwards [hfull, hex] with w hw hw'
    exact lintegral_Ioi_occ_eq_iSup ν hf hfc hw.1 hw.2 hw'
  rw [lintegral_congr_ae h1]
  have hmeas : ∀ n : ℕ, AEMeasurable (fun w => (clock (wMeas ν f) w n : ℝ≥0∞)) (euclideanWienerLaw d) := by
    intro n
    have hreal : AEMeasurable (fun w => (clock (wMeas ν f) w n : ℝ)) (euclideanWienerLaw d) :=
      aemeasurable_of_tendsto_metrizable_ae' (fun k => (measurable_clockApprox_path (wMeas ν f) (dyadic_pos k) n).aemeasurable)
        (hex.mono fun w hw => hw.tendsto n)
    refine hreal.ennreal_ofReal.congr (ae_of_all _ fun w => ?_)
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [lintegral_iSup' hmeas (hex.mono fun w hw m n hmn => ENNReal.coe_le_coe.2 (hw.monotone (Nat.cast_le.2 hmn)))]
  have h2 : ∀ n : ℕ, ∫⁻ w, (clock (wMeas ν f) w n : ℝ≥0∞) ∂euclideanWienerLaw d =
      ∫⁻ y, (f y : ℝ≥0∞) * heatInt (n : ℝ≥0) (0 - y) ∂ν := by
    intro n
    have := lintegral_clock_withDensity_eq hd2 hν 0 (n : ℝ≥0) hf hfc
    simp only [pathFrom_zero] at this
    exact this
  simp_rw [h2]
  have hm : ∀ n : ℕ, Measurable fun y : Euc d => (f y : ℝ≥0∞) * heatInt (n : ℝ≥0) (0 - y) := fun n =>
    hf.measurable.coe_nnreal_ennreal.mul ((measurable_heatInt _).comp (measurable_const.sub measurable_id))
  rw [← lintegral_iSup hm fun m n hmn y => by gcongr; exact heatInt_mono (Nat.cast_le.2 hmn) _]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.mul_iSup, iSup_heatInt_eq_greenK, zero_sub, greenK_neg, mul_comm]

end GMCTilings.Environment
