import LBMHigherDim.Spectral.Kato

/-!
# Lemma L3.4: change of density (blueprint L3, Lemma L3.4)

* (a) `pcafClock_withDensity_of_clockExists`: for a continuous `φ ≥ 0` and a path on which the dyadic approximations of the
  clocks of `µ` and `φµ` converge locally uniformly (`ClockExists`), `F^{φµ}_t = ∫_{(0,t]} φ(B_s) dF^µ_s` for every `t`
  (pathwise: the error `|A^{ε,φµ} − ∫ φ(B) dA^{ε,µ}| ≤ ω_φ(ε) A^{ε,µ}` and the weak convergence of `dA^{ε,µ}` on `Λ`).
  Hence `ae_pcafClock_withDensity` under `P_x` for `µ, φµ ∈ 𝒦_pb`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

attribute [local irreducible] GMCTilings.mollTest

/-- `ofReal ((ν * ρ_ε)(z)) = ∫⁻ ρ_ε(z − ·) dν`. -/
theorem ofReal_mollDens (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (z : Euc d) :
    ENNReal.ofReal (GMCTilings.mollDens ν ε z) = ∫⁻ y, ENNReal.ofReal (GMCTilings.mollTest ε z y) ∂ν :=
  ofReal_integral_eq_lintegral_ofReal (integrable_mollTest_of_isLocallyFinite ν ε z)
    (Eventually.of_forall fun y => GMCTilings.mollTest_nonneg hε z y)

theorem mollTest_eq_zero_of_norm_le {ε : ℝ} (hε : 0 < ε) {z y : Euc d} (h : ε ≤ ‖y - z‖) :
    GMCTilings.mollTest ε z y = 0 :=
  GMCTilings.mollTest_eq_zero hε h

/-- The pointwise comparison of the mollified densities of `φµ` and `µ` (upper bound). -/
theorem ofReal_mollDens_withDensity_le (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] {φ : Euc d → ℝ}
    (hφ : Continuous φ) {ε η : ℝ} (hε : 0 < ε) {z : Euc d} (hz : ∀ y, ‖y - z‖ < ε → |φ y - φ z| < η) :
    ENNReal.ofReal (GMCTilings.mollDens (μ.withDensity fun y => ENNReal.ofReal (φ y)) ε z) ≤
      ENNReal.ofReal (φ z) * ENNReal.ofReal (GMCTilings.mollDens μ ε z) +
        ENNReal.ofReal η * ENNReal.ofReal (GMCTilings.mollDens μ ε z) := by
  have : IsLocallyFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal (φ y)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hφ
  have hm : Measurable fun y => ENNReal.ofReal (GMCTilings.mollTest ε z y) :=
    (GMCTilings.mollTest ε z).continuous.measurable.ennreal_ofReal
  rw [ofReal_mollDens _ hε, ofReal_mollDens _ hε, lintegral_withDensity_eq_lintegral_mul _
    hφ.measurable.ennreal_ofReal hm, ← add_mul, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun y => ?_
  simp only [Pi.mul_apply]
  by_cases hy : ‖y - z‖ < ε
  · refine mul_le_mul' ?_ le_rfl
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [(abs_lt.1 (hz y hy)).2]
  · rw [mollTest_eq_zero_of_norm_le hε (not_lt.1 hy)]; simp

/-- The pointwise comparison of the mollified densities of `φµ` and `µ` (lower bound). -/
theorem ofReal_mul_mollDens_le (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] {φ : Euc d → ℝ}
    (hφ : Continuous φ) {ε η : ℝ} (hε : 0 < ε) {z : Euc d} (hz : ∀ y, ‖y - z‖ < ε → |φ y - φ z| < η) :
    ENNReal.ofReal (φ z) * ENNReal.ofReal (GMCTilings.mollDens μ ε z) ≤
      ENNReal.ofReal (GMCTilings.mollDens (μ.withDensity fun y => ENNReal.ofReal (φ y)) ε z) +
        ENNReal.ofReal η * ENNReal.ofReal (GMCTilings.mollDens μ ε z) := by
  have : IsLocallyFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal (φ y)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hφ
  have hm : Measurable fun y => ENNReal.ofReal (GMCTilings.mollTest ε z y) :=
    (GMCTilings.mollTest ε z).continuous.measurable.ennreal_ofReal
  rw [ofReal_mollDens _ hε, ofReal_mollDens _ hε, lintegral_withDensity_eq_lintegral_mul _
    hφ.measurable.ennreal_ofReal hm, ← lintegral_const_mul _ hm, ← lintegral_const_mul _ hm,
    ← lintegral_add_right _ (hm.const_mul _)]
  refine lintegral_mono fun y => ?_
  simp only [Pi.mul_apply]
  by_cases hy : ‖y - z‖ < ε
  · rw [← add_mul]
    refine mul_le_mul' ?_ le_rfl
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [(abs_lt.1 (hz y hy)).1]
  · rw [mollTest_eq_zero_of_norm_le hε (not_lt.1 hy)]; simp

/-- `∫_{(0,t]} c dA^{ε,µ} = ∫_{(0,t]} c(s) (µ * ρ_ε)(B_s) ds`. -/
theorem setLIntegral_clockMeasure_clockApprox (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (ω : BrownianPath d) {c : ℝ → ℝ} (hc : Continuous c) (t : ℝ≥0) :
    ∫⁻ s, ENNReal.ofReal ((Ioc (0 : ℝ) t).indicator c s)
        ∂clockMeasure (fun u => ENNReal.ofReal (GMCTilings.clockApprox μ ε ω u)) =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (c s) * ENNReal.ofReal (GMCTilings.mollDens μ ε (ω s.toNNReal)) := by
  have hind : (fun s => ENNReal.ofReal ((Ioc (0 : ℝ) t).indicator c s)) =
      (Ioc (0 : ℝ) t).indicator fun s => ENNReal.ofReal (c s) := by
    funext s; by_cases hs : s ∈ Ioc (0 : ℝ) t <;> simp [hs]
  rw [hind, PCAF.lintegral_clockMeasure_clockApprox hε ω
    ((hc.measurable.ennreal_ofReal).indicator measurableSet_Ioc)]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc (0 : ℝ) t
  · have hs' : s ∈ Ioi (0 : ℝ) := hs.1
    simp [hs, hs', mul_comm]
  · by_cases hs' : s ∈ Ioi (0 : ℝ) <;> simp [hs, hs']

theorem setLIntegral_clockMeasure_eq (a : ℝ≥0 → ℝ≥0∞) {c : ℝ → ℝ} (t : ℝ≥0) :
    ∫⁻ s, ENNReal.ofReal ((Ioc (0 : ℝ) t).indicator c s) ∂clockMeasure a =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (c s) ∂clockMeasure a := by
  have hind : (fun s => ENNReal.ofReal ((Ioc (0 : ℝ) t).indicator c s)) =
      (Ioc (0 : ℝ) t).indicator fun s => ENNReal.ofReal (c s) := by
    funext s; by_cases hs : s ∈ Ioc (0 : ℝ) t <;> simp [hs]
  rw [hind, lintegral_indicator measurableSet_Ioc]

/-- From two-sided approximate comparisons with an arbitrarily small error `η F`, equality. -/
theorem eq_of_forall_le_add_mul {a b F : ℝ≥0∞} (hF : F ≠ ⊤)
    (h : ∀ η : ℝ, 0 < η → a ≤ b + ENNReal.ofReal η * F ∧ b ≤ a + ENNReal.ofReal η * F) : a = b := by
  have key : ∀ x y : ℝ≥0∞, (∀ η : ℝ, 0 < η → x ≤ y + ENNReal.ofReal η * F) → x ≤ y := by
    intro x y hxy
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set η : ℝ := (ε : ℝ) / (F.toReal + 1) with hη
    have hηpos : 0 < η := div_pos (by exact_mod_cast hε) (by positivity)
    refine (hxy η hηpos).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_mul hηpos.le, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := F), (NNReal.coe_nonneg ε)]
  exact le_antisymm (key a b fun η hη => (h η hη).1) (key b a fun η hη => (h η hη).2)

/-- **Lemma L3.4(a), pathwise**: on `Λ(µ) ∩ Λ(φµ)`, `F^{φµ}_t = ∫_{(0,t]} φ(B_s) dF^µ_s` for every `t`. -/
theorem pcafClock_withDensity_of_clockExists (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] {φ : Euc d → ℝ}
    (hφ : Continuous φ) (hφ0 : ∀ y, 0 ≤ φ y) {ω : BrownianPath d} (hω : GMCTilings.ClockExists μ ω)
    (hω' : GMCTilings.ClockExists (μ.withDensity fun y => ENNReal.ofReal (φ y)) ω) (t : ℝ≥0) :
    pcafClock (μ.withDensity fun y => ENNReal.ofReal (φ y)) ω t =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (φ (ω s.toNNReal)) ∂clockMeasure (pcafClock μ ω) := by
  set ν := μ.withDensity fun y => ENNReal.ofReal (φ y) with hν
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hφ
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
  · subst ht; simp [PCAF.pcafClock_zero]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set c : ℝ → ℝ := fun s => φ (ω s.toNNReal) with hcdef
  have hc : Continuous c := hφ.comp (ω.continuous.comp continuous_real_toNNReal)
  set εk : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hεk
  have hεpos : ∀ k, 0 < εk k := fun k => GMCTilings.dyadic_pos k
  set A : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (GMCTilings.clockApprox ν (εk k) ω t)
  set E : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (GMCTilings.clockApprox μ (εk k) ω t)
  set M : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (c s) * ENNReal.ofReal (GMCTilings.mollDens μ (εk k) (ω s.toNNReal))
  have hA : Tendsto A atTop (𝓝 (pcafClock ν ω t)) := PCAF.ClockExists.tendsto_pcafClock hω' t
  have hE : Tendsto E atTop (𝓝 (pcafClock μ ω t)) := PCAF.ClockExists.tendsto_pcafClock hω t
  have hM : Tendsto M atTop (𝓝 (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (c s) ∂clockMeasure (pcafClock μ ω))) := by
    have h := PCAF.tendsto_lintegral_clockMeasure hω hc (fun s => hφ0 _) htR
    rw [setLIntegral_clockMeasure_eq] at h
    refine h.congr fun k => ?_
    exact setLIntegral_clockMeasure_clockApprox μ (hεpos k) ω hc t
  -- uniform continuity of `φ` near the trace of the path on `[0, t]`
  obtain ⟨Rω, hRω⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    ((ω.continuous.comp continuous_real_toNNReal).continuousOn)
  have huc := (isCompact_closedBall (0 : Euc d) (Rω + 1)).uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  refine eq_of_forall_le_add_mul (PCAF.ClockExists.pcafClock_ne_top hω t) fun η hη => ?_
  obtain ⟨δ, hδ, hδ'⟩ := huc η hη
  have hev : ∀ᶠ k in atTop, εk k < min δ 1 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const (lt_min hδ one_pos)
  have hpt : ∀ k, εk k < min δ 1 → ∀ s ∈ Ioc (0 : ℝ) t, ∀ y, ‖y - ω s.toNNReal‖ < εk k →
      |φ y - φ (ω s.toNNReal)| < η := by
    intro k hk s hs y hy
    have hz : ‖ω s.toNNReal‖ ≤ Rω := by simpa using hRω s (Ioc_subset_Icc_self hs)
    have hyK : y ∈ closedBall (0 : Euc d) (Rω + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' y (ω s.toNNReal)
      linarith [(lt_min_iff.1 hk).2, norm_sub_rev y (ω s.toNNReal)]
    have hzK : ω s.toNNReal ∈ closedBall (0 : Euc d) (Rω + 1) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have := hδ' y hyK _ hzK (by rw [dist_eq_norm]; linarith [(lt_min_iff.1 hk).1])
    rwa [Real.dist_eq] at this
  have hmd : ∀ k, Measurable fun s : ℝ => ENNReal.ofReal (GMCTilings.mollDens μ (εk k) (ω s.toNNReal)) := fun k =>
    (GMCTilings.continuous_mollDens_toNNReal μ (hεpos k) ω).measurable.ennreal_ofReal
  have hAeq : ∀ k, A k = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (GMCTilings.mollDens ν (εk k) (ω s.toNNReal)) :=
    fun k => GMCTilings.ofReal_clockApprox ν (hεpos k) ω t
  have hEeq : ∀ k, E k = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (GMCTilings.mollDens μ (εk k) (ω s.toNNReal)) :=
    fun k => GMCTilings.ofReal_clockApprox μ (hεpos k) ω t
  have h1 : ∀ᶠ k in atTop, A k ≤ M k + ENNReal.ofReal η * E k := by
    filter_upwards [hev] with k hk
    rw [hAeq, hEeq, ← lintegral_const_mul _ (hmd k), ← lintegral_add_right _ ((hmd k).const_mul _)]
    exact setLIntegral_mono' measurableSet_Ioc fun s hs =>
      ofReal_mollDens_withDensity_le μ hφ (hεpos k) (hpt k hk s hs)
  have h2 : ∀ᶠ k in atTop, M k ≤ A k + ENNReal.ofReal η * E k := by
    filter_upwards [hev] with k hk
    rw [hAeq, hEeq, ← lintegral_const_mul _ (hmd k), ← lintegral_add_right _ ((hmd k).const_mul _)]
    exact setLIntegral_mono' measurableSet_Ioc fun s hs =>
      ofReal_mul_mollDens_le μ hφ (hεpos k) (hpt k hk s hs)
  exact ⟨le_of_tendsto_of_tendsto hA (hM.add (ENNReal.Tendsto.const_mul hE (Or.inr ENNReal.ofReal_ne_top))) h1,
    le_of_tendsto_of_tendsto hM (hA.add (ENNReal.Tendsto.const_mul hE (Or.inr ENNReal.ofReal_ne_top))) h2⟩

/-- **Lemma L3.4(a)** (blueprint L3): for `µ, φµ ∈ 𝒦_pb` with `φ ≥ 0` continuous, `P_x`-a.s. for every `x`,
`F^{φµ}_t = ∫_{(0,t]} φ(B_s) dF^µ_s` for all `t ≥ 0`. -/
theorem ae_pcafClock_withDensity (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) {φ : Euc d → ℝ}
    (hφ : Continuous φ) (hφ0 : ∀ y, 0 ≤ φ y) (hφμ : IsKatoPB (μ.withDensity fun y => ENNReal.ofReal (φ y)))
    (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0, pcafClock (μ.withDensity fun y => ENNReal.ofReal (φ y)) ω t =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (φ (ω s.toNNReal)) ∂clockMeasure (pcafClock μ ω) := by
  have := hμ.1
  filter_upwards [PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hμ x,
    PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hφμ x] with ω h1 h2 t
  exact pcafClock_withDensity_of_clockExists μ hφ hφ0 h1 h2 t

/-! ### Lemma L3.4(b): the singular density `φ_β 1_{≠0}` -/

/-- `ψ_n(y) = min(|y|^p, n) · min(n|y|, 1)`: continuous, `0` at `0`, nondecreasing in `n`, eventually `|y|^p` off `0`. -/
noncomputable def logApprox (p : ℝ) (n : ℕ) (y : Euc d) : ℝ := min (‖y‖ ^ p) n * min (n * ‖y‖) 1

theorem logApprox_nonneg (p : ℝ) (n : ℕ) (y : Euc d) : 0 ≤ logApprox p n y :=
  mul_nonneg (le_min (Real.rpow_nonneg (norm_nonneg _) _) n.cast_nonneg) (le_min (by positivity) zero_le_one)

theorem continuous_logApprox (p : ℝ) (n : ℕ) : Continuous (logApprox (d := d) p n) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have h0 : logApprox p n (0 : Euc d) = 0 := by simp [logApprox]
    rw [ContinuousAt, h0]
    have hb : Tendsto (fun z : Euc d => (n : ℝ) * (n * ‖z‖)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun z : Euc d => (n : ℝ) * (n * ‖z‖) := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero (fun z => logApprox_nonneg p n z) (fun z => ?_) hb
    exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min (by positivity) zero_le_one) n.cast_nonneg
  · have h1 : ContinuousAt (fun z : Euc d => ‖z‖ ^ p) y :=
      continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hy))
    exact (h1.min continuousAt_const).mul ((continuousAt_const.mul continuous_norm.continuousAt).min continuousAt_const)

theorem ofReal_logApprox_le (α β : ℝ) (n : ℕ) (y : Euc d) :
    ENNReal.ofReal (logApprox (-(α * β)) n y) ≤ logDensity α β y := by
  by_cases hy : y = 0
  · subst hy; simp [logApprox]
  · rw [logDensity_of_ne hy]
    refine ENNReal.ofReal_le_ofReal ?_
    calc logApprox (-(α * β)) n y ≤ ‖y‖ ^ (-(α * β)) * 1 :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (by positivity) zero_le_one)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := mul_one _

theorem logApprox_mono (p : ℝ) (y : Euc d) : Monotone fun n : ℕ => logApprox p n y := by
  intro n m hnm
  have h1 : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact mul_le_mul (min_le_min le_rfl h1) (min_le_min (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) le_rfl)
    (le_min (by positivity) zero_le_one) (le_min (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))

theorem eventually_ofReal_logApprox_eq (α β : ℝ) (y : Euc d) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (logApprox (-(α * β)) n y) = logDensity α β y := by
  by_cases hy : y = 0
  · subst hy; exact Eventually.of_forall fun n => by simp [logApprox, logDensity_zero]
  · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    filter_upwards [eventually_ge_atTop ⌈max (‖y‖ ^ (-(α * β))) ‖y‖⁻¹⌉₊] with n hn
    have hn' : max (‖y‖ ^ (-(α * β))) ‖y‖⁻¹ ≤ n := (Nat.ceil_le.1 hn)
    rw [logDensity_of_ne hy, logApprox, min_eq_left ((le_max_left _ _).trans hn'), min_eq_right, mul_one]
    have : ‖y‖⁻¹ ≤ n := (le_max_right _ _).trans hn'
    calc (1 : ℝ) = ‖y‖⁻¹ * ‖y‖ := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ n * ‖y‖ := mul_le_mul_of_nonneg_right this hpos.le

theorem iSup_ofReal_logApprox (α β : ℝ) (y : Euc d) :
    ⨆ n : ℕ, ENNReal.ofReal (logApprox (-(α * β)) n y) = logDensity α β y := by
  refine le_antisymm (iSup_le fun n => ofReal_logApprox_le α β n y) ?_
  obtain ⟨n, hn⟩ := (eventually_ofReal_logApprox_eq α β y).exists
  exact hn ▸ le_iSup (fun n : ℕ => ENNReal.ofReal (logApprox (-(α * β)) n y)) n

/-- A measure below a `𝒦_pb` measure is in `𝒦_pb`. -/
theorem isKatoPB_of_le {ν ν' : Measure (Euc d)} (hν : IsKatoPB ν) (h : ν' ≤ ν) : IsKatoPB ν' := by
  obtain ⟨hlf, a, ha, hpow⟩ := hν
  refine ⟨Measure.isLocallyFiniteMeasure_of_le h, a, ha, fun R hR => ?_⟩
  obtain ⟨C, hC⟩ := hpow R hR
  exact ⟨C, fun x hx r hr => (Measure.le_iff'.1 h _).trans (hC x hx r hr)⟩

/-- `F_t ≤ F_{τ_R}` (the total mass of the killed clock) when the path stays in `B(0,R)` up to time `t`. -/
theorem pcafClock_le_totalMass_killedF {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {R : ℝ} {ω : BrownianPath d}
    {t : ℝ≥0} (h : ∀ s : ℝ≥0, s < t → ω s ∈ ball (0 : Euc d) R) :
    pcafClock ν ω t ≤ PCAF.totalMass (PCAF.killedF ν R ω) := by
  have hT : (t : ℝ≥0∞) ≤ exitBall R ω :=
    PCAF.le_exitBall_of_forall fun s hs => h s (by exact_mod_cast hs)
  have h1 : PCAF.killedF ν R ω t = pcafClock ν ω t := by
    rw [PCAF.killedF, PCAF.stopTimeAt_of_ge hT]
  rw [← h1]
  have hmono : PCAF.killedF ν R ω t ≤ PCAF.killedF ν R ω (⌈(t : ℝ)⌉₊ : ℕ) := by
    unfold PCAF.killedF
    refine PCAF.monotone_pcafClock ω ?_
    unfold stopTimeAt
    refine ENNReal.toNNReal_mono ?_ (min_le_min ?_ le_rfl)
    · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    · have : (t : ℝ) ≤ ⌈(t : ℝ)⌉₊ := Nat.le_ceil _
      exact_mod_cast this
  exact hmono.trans (le_iSup (fun n : ℕ => PCAF.killedF ν R ω n) _)

/-- **Lemma L3.4(b)** (blueprint L3): for `µ ∈ 𝒦_pb` with `ν = φ_β 1_{≠0} µ ∈ 𝒦_pb`, for every `x`, `P_x`-a.s.,
`F^ν_t = ∫_{(0,t]} φ_β(B_s) 1_{B_s ≠ 0} dF^µ_s` for all `t ≥ 0`. (No condition `µ({0}) = 0` is needed: the approximating
densities vanish at `0`.) -/
theorem ae_pcafClock_logDensity (hd : 2 ≤ d) {μ : Measure (Euc d)} (hμ : IsKatoPB μ) (α β : ℝ)
    (hν : IsKatoPB (μ.withDensity (logDensity α β))) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0, pcafClock (μ.withDensity (logDensity α β)) ω t =
      ∫⁻ s in Ioc (0 : ℝ) t, logDensity α β (ω s.toNNReal) ∂clockMeasure (pcafClock μ ω) := by
  have := hμ.1
  set f : Euc d → ℝ≥0∞ := logDensity α β with hf
  set ψ : ℕ → Euc d → ℝ := fun n => logApprox (-(α * β)) n with hψ
  set ν := μ.withDensity f with hνdef
  set νn : ℕ → Measure (Euc d) := fun n => μ.withDensity fun y => ENNReal.ofReal (ψ n y) with hνn
  set νr : ℕ → Measure (Euc d) := fun n => μ.withDensity fun y => f y - ENNReal.ofReal (ψ n y) with hνr
  have hfm : Measurable f := measurable_logDensity α β
  have hψm : ∀ n, Measurable fun y => ENNReal.ofReal (ψ n y) := fun n =>
    (continuous_logApprox _ n).measurable.ennreal_ofReal
  have hle : ∀ n y, ENNReal.ofReal (ψ n y) ≤ f y := fun n y => ofReal_logApprox_le α β n y
  have hνn_le : ∀ n, νn n ≤ ν := fun n => withDensity_mono (Eventually.of_forall (hle n))
  have hνr_le : ∀ n, νr n ≤ ν := fun n => withDensity_mono (Eventually.of_forall fun y => tsub_le_self)
  have hsplit : ∀ n, ν = νn n + νr n := by
    intro n
    rw [hνn, hνr, ← withDensity_add_left (hψm n), hνdef]
    congr 1
    funext y
    exact (add_tsub_cancel_of_le (hle n y)).symm
  have hKn : ∀ n, IsKatoPB (νn n) := fun n => isKatoPB_of_le hν (hνn_le n)
  have hKr : ∀ n, IsKatoPB (νr n) := fun n => isKatoPB_of_le hν (hνr_le n)
  have hlfν : IsLocallyFiniteMeasure ν := hν.1
  have ha : ∀ᵐ ω ∂(bm x), ∀ n : ℕ, ∀ t : ℝ≥0, pcafClock (νn n) ω t =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ψ n (ω s.toNNReal)) ∂clockMeasure (pcafClock μ ω) := by
    rw [ae_all_iff]
    intro n
    exact ae_pcafClock_withDensity hd hμ (continuous_logApprox _ n) (fun y => logApprox_nonneg _ _ _) (hKn n) x
  have hrem : ∀ᵐ ω ∂(bm x), ∀ R : ℕ, x ∈ ball (0 : Euc d) R →
      ⨅ n : ℕ, PCAF.totalMass (PCAF.killedF (νr n) R ω) = 0 := by
    rw [ae_all_iff]
    intro R
    by_cases hx : x ∈ ball (0 : Euc d) R
    swap
    · exact Eventually.of_forall fun ω h => absurd h hx
    have hR : (0 : ℝ) < R := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
    set X : ℕ → BrownianPath d → ℝ≥0∞ := fun n ω => PCAF.totalMass (PCAF.killedF (νr n) R ω) with hX
    have hXm : ∀ n, Measurable (X n) := fun n => by
      have := (hKr n).1
      exact PCAF.measurable_totalMass_killedF
    have hEX : ∀ n, ∫⁻ ω, X n ω ∂(bm x) = greenPot R (νr n) x := fun n =>
      PCAF.lintegral_totalMass_killedF hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) (hKr n) hR hx
    have hGm := PCAF.measurable_greenBall_right (d := d) R x
    have hG0 : Tendsto (fun n => greenPot R (νr n) x) atTop (𝓝 0) := by
      have e : ∀ n, greenPot R (νr n) x = ∫⁻ y, (f y - ENNReal.ofReal (ψ n y)) * greenBall d R x y ∂μ := fun n =>
        lintegral_withDensity_eq_lintegral_mul _ (hfm.sub (hψm n)) hGm
      simp_rw [e]
      have hbd : ∫⁻ y, f y * greenBall d R x y ∂μ ≠ ⊤ := by
        have e' : ∫⁻ y, f y * greenBall d R x y ∂μ = greenPot R ν x :=
          (lintegral_withDensity_eq_lintegral_mul _ hfm hGm).symm
        obtain ⟨M, hM, -⟩ := PCAF.exists_greenPot_le hd (greenBallFacts hd) hν hR
        rw [e']
        exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x)
      have h0 := tendsto_lintegral_of_dominated_convergence (f := fun _ => (0 : ℝ≥0∞))
        (F := fun n y => (f y - ENNReal.ofReal (ψ n y)) * greenBall d R x y) (fun y => f y * greenBall d R x y)
        (fun n => (hfm.sub (hψm n)).mul hGm) (fun n => Eventually.of_forall fun y =>
          mul_le_mul' tsub_le_self le_rfl) hbd (Eventually.of_forall fun y => by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ofReal_logApprox_eq α β y] with n hn
            have hn' : ENNReal.ofReal (ψ n y) = f y := hn
            rw [hn', tsub_self, zero_mul])
      simpa using h0
    have hinf : ∫⁻ ω, ⨅ n, X n ω ∂(bm x) = 0 := by
      refine le_antisymm (ge_of_tendsto hG0 (Eventually.of_forall fun n => ?_)) (zero_le : (0 : ℝ≥0∞) ≤ _)
      rw [← hEX n]
      exact lintegral_mono fun ω => iInf_le _ n
    have h3 := (lintegral_eq_zero_iff (Measurable.iInf hXm)).1 hinf
    filter_upwards [h3] with ω hω _
    exact hω
  filter_upwards [ha, hrem] with ω hωa hωr t
  have hlow : ∫⁻ s in Ioc (0 : ℝ) t, f (ω s.toNNReal) ∂clockMeasure (pcafClock μ ω) =
      ⨆ n : ℕ, ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (ψ n (ω s.toNNReal)) ∂clockMeasure (pcafClock μ ω) := by
    rw [← lintegral_iSup]
    · exact lintegral_congr fun s => (iSup_ofReal_logApprox α β _).symm
    · exact fun n => (hψm n).comp ((ω.continuous.comp continuous_real_toNNReal).measurable)
    · exact fun n m hnm s => ENNReal.ofReal_le_ofReal (logApprox_mono _ _ hnm)
  refine le_antisymm ?_ ?_
  · -- upper bound
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      ((ω.continuous.comp continuous_real_toNNReal).continuousOn)
    set R : ℕ := ⌈max B ‖x‖⌉₊ + 1 with hRdef
    have hRB : max B ‖x‖ < R := by
      rw [hRdef]; push_cast; linarith [Nat.le_ceil (max B ‖x‖)]
    have hxR : x ∈ ball (0 : Euc d) R := by
      rw [mem_ball, dist_zero_right]; exact (le_max_right _ _).trans_lt hRB
    have hpath : ∀ s : ℝ≥0, s < t → ω s ∈ ball (0 : Euc d) R := by
      intro s hs
      rw [mem_ball, dist_zero_right]
      have := hB s ⟨s.coe_nonneg, by exact_mod_cast hs.le⟩
      simp only [Real.toNNReal_coe, Function.comp_apply] at this
      exact this.trans_lt ((le_max_left _ _).trans_lt hRB)
    have hn : ∀ n, pcafClock ν ω t ≤ ∫⁻ s in Ioc (0 : ℝ) t, f (ω s.toNNReal) ∂clockMeasure (pcafClock μ ω) +
        PCAF.totalMass (PCAF.killedF (νr n) R ω) := by
      intro n
      have := (hKn n).1
      have := (hKr n).1
      calc pcafClock ν ω t = pcafClock (νn n + νr n) ω t := by rw [← hsplit n]
        _ ≤ pcafClock (νn n) ω t + pcafClock (νr n) ω t := pcafClock_add_le _ _ ω t
        _ ≤ _ := add_le_add ((hωa n t).trans_le (hlow ▸ le_iSup (fun n : ℕ => ∫⁻ s in Ioc (0 : ℝ) t,
            ENNReal.ofReal (ψ n (ω s.toNNReal)) ∂clockMeasure (pcafClock μ ω)) n))
            (pcafClock_le_totalMass_killedF hpath)
    calc pcafClock ν ω t ≤ ⨅ n : ℕ, (∫⁻ s in Ioc (0 : ℝ) t, f (ω s.toNNReal) ∂clockMeasure (pcafClock μ ω) +
          PCAF.totalMass (PCAF.killedF (νr n) R ω)) := le_iInf hn
      _ = _ := by rw [← ENNReal.add_iInf, hωr R hxR, add_zero]
  · -- lower bound
    rw [hlow]
    exact iSup_le fun n => (hωa n t).symm ▸ pcafClock_mono_measure (hνn_le n) ω t

end LBMHigherDim
