import LBMHigherDim.Spectral.Scaling
import LBMHigherDim.TimeChange.Markov2.Basic

/-!
# Proposition L3.6(d): divergence of the clock of `µ̄` (blueprint L3, Proposition L3.6(d), (B4) for `h̄`)

* `tendsto_measure_zoomFactor_le`: `P(λ_{2^n} ≤ M) → 0` (F6: `Var h_{2^n}(0) ≤ n log 2 + C`, Chebyshev).
* Annealed step (start `0`): `F̄_{4^n} = λ_{2^n} Y_n` with `Y_n ∼ Y_0 = F̄_1 > 0` (Lemma L3.5), hence
  `P ⊗ P_0(sup_n F̄_{4^n} ≤ K) ≤ P ⊗ P_0(Y_0 < δ) + P(λ_{2^n} ≤ K/δ) → 0` (no Borel–Cantelli is needed).
* Every start: the Markov property at time `1` (blueprint's Step 2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem measurable_zoomFactor (α β c : ℝ) : Measurable (zoomFactor (d := d) α β c) :=
  measurable_const.mul (((measurable_sphereAvg_left c 0).const_mul α).exp)

/-- **F6 and Chebyshev**: `P(λ_{2^n} ≤ M) → 0` under `normLGFLaw d`, for `α > 0`, `ϰ > 0`. -/
theorem tendsto_measure_zoomFactor_le (hd : 2 ≤ d) {α β : ℝ} (hα : 0 < α) (hκ : 0 < specKappa α β) (M : ℝ) :
    Tendsto (fun n : ℕ => normLGFLaw d {g | zoomFactor α β ((2 : ℝ) ^ n) g ≤ M}) atTop (𝓝 0) := by
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  set L : ℝ := Real.log 2 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  set κ := specKappa α β
  set C : ℝ := max (2 * sphEnergy d + 2 * L) 0 with hC
  -- variance bound
  have hvar : ∀ n : ℕ, Var[fun g : DistRd d => sphereAvg g ((2 : ℝ) ^ n) 0 - sphereAvg g 1 0; normLGFLaw d] ≤
      n * L + C := by
    intro n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have h := hh.1.variance_sphereAvg_sub_le_log hd h2n one_pos (0 : Rd d) 0
    simp only [id, sub_self, norm_zero, zero_div, div_one, zero_add] at h
    refine h.trans ?_
    have h1 : Real.log (1 / 2 ^ n) = -(n * L) := by
      rw [one_div, Real.log_inv, Real.log_pow]
    have h2 : Real.log ((2 : ℝ) ^ n + 1) ≤ (n + 1) * L := by
      have : (2 : ℝ) ^ n + 1 ≤ 2 ^ (n + 1) := by
        rw [pow_succ]; have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := n); linarith
      calc Real.log ((2 : ℝ) ^ n + 1) ≤ Real.log (2 ^ (n + 1)) := Real.log_le_log (by positivity) this
        _ = (n + 1) * L := by rw [Real.log_pow]; push_cast; ring
    rw [h1]
    have := le_max_left (2 * sphEnergy d + 2 * L) 0
    nlinarith
  rcases le_or_gt M 0 with hM | hM
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have : {g : DistRd d | zoomFactor α β ((2 : ℝ) ^ n) g ≤ M} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hM.trans_lt (zoomFactor_pos α β (by positivity) g)
    simp only [this, measure_empty]
  set K : ℝ := 4 * α ^ 2 * (L + C) / (κ ^ 2 * L ^ 2) with hK
  -- eventually the threshold is large
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, 2 * |Real.log M| ≤ κ * n * L := by
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * |Real.log M| / (κ * L))
    refine ⟨N, fun n hn => ?_⟩
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)] at hN
    nlinarith [mul_pos hκ hLpos]
  have hbound : ∀ n ≥ max N 1, normLGFLaw d {g | zoomFactor α β ((2 : ℝ) ^ n) g ≤ M} ≤ ENNReal.ofReal (K / n) := by
    intro n hn
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hnpos : (0 : ℝ) < n := by linarith
    set a : ℝ := κ * n * L / (2 * α) with ha
    have hapos : 0 < a := by positivity
    have hX := hh.1.hasGaussianLaw_sphereAvg_sub hd (r := (2 : ℝ) ^ n) (ρ := 1) (by positivity) one_pos 0 0
    simp only [id] at hX
    have hcheb := meas_ge_le_variance_div_sq hX.1.memLp_two hapos
    rw [hX.2] at hcheb
    simp only [sub_zero] at hcheb
    have hsub : {g : DistRd d | zoomFactor α β ((2 : ℝ) ^ n) g ≤ M} ≤ᵐ[normLGFLaw d]
        {g | a ≤ |sphereAvg g ((2 : ℝ) ^ n) 0 - sphereAvg g 1 0|} := by
      filter_upwards [hh.2] with g hg1 hgM
      have hg1' : sphereAvg g 1 0 = 0 := hg1
      simp only [mem_ofPred_eq, hg1', sub_zero] at hgM ⊢
      unfold zoomFactor at hgM
      have hlog := Real.log_le_log (by positivity) hgM
      rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_rpow (by positivity), Real.log_pow] at hlog
      have hN' := hN n hnN
      have hlm : Real.log M ≤ |Real.log M| := le_abs_self _
      have key : α * sphereAvg g ((2 : ℝ) ^ n) 0 ≤ α * (-a) := by
        have e2 : α * (-a) = -(κ * n * L / 2) := by rw [ha]; field_simp
        rw [e2]
        nlinarith
      have : sphereAvg g ((2 : ℝ) ^ n) 0 ≤ -a := le_of_mul_le_mul_left key hα
      rw [abs_of_nonpos (by linarith)]
      linarith
    refine (measure_mono_ae hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hv := hvar n
    have e : a ^ 2 = κ ^ 2 * L ^ 2 * n ^ 2 / (4 * α ^ 2) := by rw [ha]; field_simp; ring
    have hC0 : 0 ≤ C := le_max_right _ _
    calc Var[fun g : DistRd d => sphereAvg g ((2 : ℝ) ^ n) 0 - sphereAvg g 1 0; normLGFLaw d] / a ^ 2
        ≤ (n * L + C) / a ^ 2 := by gcongr
      _ ≤ (n * (L + C)) / a ^ 2 := by gcongr; nlinarith
      _ = K / n := by rw [e, hK]; field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun n => (zero_le : (0 : ℝ≥0∞) ≤ _)) ((eventually_ge_atTop (max N 1)).mono hbound)
  have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat K)
  rwa [ENNReal.ofReal_zero] at this

/-! ### Every start, from the start `0` (blueprint's Step 2) -/

/-- `E_x[φ(B_t)] = ∫ p_t(x,y) φ(y) dy`. -/
theorem lintegral_bm_eval_heat (x : Euc d) {t : ℝ≥0} (ht : 0 < t) {φ : Euc d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (ω t) ∂(bm x) = ∫⁻ y, ENNReal.ofReal (heat t x y) * φ y := by
  rw [← lintegral_map hφ (measurable_eval_path t), bm_map_eval_eq x ht,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_heat_right _ x).measurable.ennreal_ofReal hφ]
  rfl

/-- The divergence event `{sup_n F_n = ∞}`. -/
def clockDivSet (ν : Measure (Euc d)) : Set (BrownianPath d) := {b | ⨆ n : ℕ, pcafClock ν b n = ⊤}

theorem measurableSet_clockDivSet (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] : MeasurableSet (clockDivSet ν) :=
  measurableSet_eq_fun (Measurable.iSup fun n => PCAF.measurable_pcafClock (n : ℝ≥0)) measurable_const

theorem iSup_pcafClock_succ (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (b : BrownianPath d) :
    ⨆ n : ℕ, pcafClock ν b (1 + n) = ⨆ n : ℕ, pcafClock ν b n := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
  · exact le_iSup_of_le (n + 1) (le_of_eq (by push_cast; rw [add_comm]))
  · exact le_iSup_of_le n (PCAF.monotone_pcafClock b (by simp))

/-- On `Λ`, `b` diverges iff `θ_1 b` does (`F_{1+t} = F_1 + F_t ∘ θ_1`, `F_1 < ∞`). -/
theorem mem_clockDivSet_iff_shift {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {b : BrownianPath d}
    (hb : GMCTilings.ClockExists ν b) : b ∈ clockDivSet ν ↔ shiftPath 1 b ∈ clockDivSet ν := by
  unfold clockDivSet
  simp only [mem_ofPred_eq]
  rw [← iSup_pcafClock_succ]
  simp_rw [PCAF.ClockExists.pcafClock_add hb 1]
  rw [← ENNReal.add_iSup, ENNReal.add_eq_top]
  have h1 := PCAF.ClockExists.pcafClock_ne_top hb 1
  tauto

/-- The Markov property at time `1`: `P_x(E) = ∫ p_1(x,y) P_y(E) dy` for the divergence event. -/
theorem bm_clockDivSet_eq (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (x : Euc d) :
    bm x (clockDivSet ν) = ∫⁻ y, ENNReal.ofReal (heat 1 x y) * bm y (clockDivSet ν) := by
  have := hν.1
  have hE := measurableSet_clockDivSet ν
  have hΦ : Measurable ((clockDivSet ν).indicator (1 : BrownianPath d → ℝ≥0∞)) := measurable_one.indicator hE
  have hφ : Measurable fun y : Euc d => bm y (clockDivSet ν) := (Measure.measurable_coe hE).comp measurable_bm
  have hM := bmMarkovPlus d x 1 (fun _ => 1) measurable_const _ hΦ
  simp only [one_mul] at hM
  calc bm x (clockDivSet ν) = ∫⁻ b, (clockDivSet ν).indicator 1 b ∂(bm x) := (lintegral_indicator_one hE).symm
    _ = ∫⁻ b, (clockDivSet ν).indicator 1 (shiftPath 1 b) ∂(bm x) := by
        refine lintegral_congr_ae ?_
        filter_upwards [PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x]
          with b hb
        by_cases h : b ∈ clockDivSet ν
        · rw [indicator_of_mem h, indicator_of_mem ((mem_clockDivSet_iff_shift hb).1 h)]; rfl
        · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((mem_clockDivSet_iff_shift hb).2 h'))]
    _ = ∫⁻ b, ∫⁻ b', (clockDivSet ν).indicator 1 b' ∂(bm (b 1)) ∂(bm x) := hM
    _ = ∫⁻ b, bm (b 1) (clockDivSet ν) ∂(bm x) := by simp_rw [lintegral_indicator_one hE]
    _ = _ := lintegral_bm_eval_heat x one_pos hφ

theorem lintegral_heat_right {u : ℝ} (hu : 0 < u) (x : Euc d) : ∫⁻ y, ENNReal.ofReal (heat u x y) = 1 := by
  simp_rw [heat_comm u x]
  exact lintegral_heat_left hu x

/-- **Proposition L3.6(d), Step 2** (deterministic in `ν ∈ 𝒦_pb`): divergence from the start `0` gives divergence from every
start. -/
theorem ae_tendsto_top_of_bm_zero (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (h0 : ∀ᵐ b ∂(bm (0 : Euc d)), b ∈ clockDivSet ν) (x : Euc d) :
    ∀ᵐ b ∂(bm x), Tendsto (pcafClock ν b) atTop (𝓝 ⊤) := by
  have := hν.1
  have hE := measurableSet_clockDivSet ν
  have hφ : Measurable fun y : Euc d => bm y (clockDivSet ν) := (Measure.measurable_coe hE).comp measurable_bm
  have hp : ∀ x : Euc d, Measurable fun y : Euc d => ENNReal.ofReal (heat 1 x y) := fun x =>
    (continuous_heat_right _ x).measurable.ennreal_ofReal
  have hφ1 : ∀ y, bm y (clockDivSet ν) ≤ 1 := fun y => prob_le_one
  have h01 : bm (0 : Euc d) (clockDivSet ν) = 1 := by
    rw [← prob_compl_eq_zero_iff hE]
    simpa [compl_def] using ae_iff.1 h0
  -- `P_y(E) = 1` for Lebesgue-a.e. `y`
  have hae : ∀ᵐ y ∂(volume : Measure (Euc d)), bm y (clockDivSet ν) = 1 := by
    have hint : ∫⁻ y, ENNReal.ofReal (heat 1 (0 : Euc d) y) * (1 - bm y (clockDivSet ν)) = 0 := by
      have hfin : ∫⁻ y, ENNReal.ofReal (heat 1 (0 : Euc d) y) * bm y (clockDivSet ν) ≠ ⊤ := by
        rw [← bm_clockDivSet_eq hd hν 0, h01]; exact ENNReal.one_ne_top
      simp_rw [ENNReal.mul_sub (fun _ _ => ENNReal.ofReal_ne_top), mul_one]
      have hs := lintegral_sub ((hp 0).mul hφ) hfin
        (Eventually.of_forall fun y => mul_le_of_le_one_right' (hφ1 y))
      simp only [Pi.sub_apply, Pi.mul_apply] at hs
      rw [hs, lintegral_heat_right one_pos, ← bm_clockDivSet_eq hd hν 0, h01, tsub_self]
    filter_upwards [(lintegral_eq_zero_iff ((hp 0).mul (measurable_const.sub hφ))).1 hint] with y hy
    have hy' : ENNReal.ofReal (heat 1 (0 : Euc d) y) * (1 - bm y (clockDivSet ν)) = 0 := hy
    rw [mul_eq_zero, ENNReal.ofReal_eq_zero] at hy'
    rcases hy' with h | h
    · exact absurd h (not_le.2 (heat_pos one_pos _ _))
    · exact le_antisymm (hφ1 y) (tsub_eq_zero_iff_le.1 h)
  have hx1 : bm x (clockDivSet ν) = 1 := by
    rw [bm_clockDivSet_eq hd hν x, ← lintegral_heat_right one_pos x]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy, mul_one]
  have hxE : ∀ᵐ b ∂(bm x), b ∈ clockDivSet ν := by
    rw [ae_iff]
    have := (prob_compl_eq_zero_iff hE).2 hx1
    simpa [compl_def] using this
  filter_upwards [hxE] with b hb
  have hmono := PCAF.monotone_pcafClock (ν := ν) b
  have htop : ⨆ t, pcafClock ν b t = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← show ⨆ n : ℕ, pcafClock ν b n = ⊤ from hb]
    exact iSup_le fun n => le_iSup (pcafClock ν b) _
  rw [← htop]
  exact tendsto_atTop_iSup hmono

/-! ### The annealed step at the start `0` (blueprint's Step 1) -/

theorem measurable_specGMC (d : ℕ) (γ β : ℝ) : Measurable (specGMC d γ β) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp_rw [specGMC_eq, withDensity_apply _ hS, ← lintegral_indicator hS]
  exact (Measure.measurable_lintegral ((measurable_logDensity _ β).indicator hS)).comp (measurable_canonGMC' _)

theorem map_originZoom (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) : (normLGFLaw d).map (originZoom c) = normLGFLaw d := by
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  have := hh.map_simNorm hd hc (LinearIsometryEquiv.refl ℝ (Rd d)) 0
  rw [Measure.map_id] at this
  exact this

theorem ae_originZoom (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) {p : DistRd d → Prop}
    (h : ∀ᵐ g ∂(normLGFLaw d), p g) : ∀ᵐ g ∂(normLGFLaw d), p (originZoom c g) := by
  rw [← map_originZoom hd hc] at h
  exact ae_of_ae_map (measurable_originZoom c).aemeasurable h

theorem specKappa_pos {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    0 < specKappa (GMCTilings.alpha d γ) β := by
  have h1 := hγ.alpha_mul_coupling'
  have h2 := hγ.alpha_pos
  unfold specKappa
  nlinarith

/-- **Proposition L3.6(d), Step 1** (annealed, start `0`), on the canonical field: a.s. `P_0(sup_n F̄_n = ∞) = 1`. -/
theorem ae_ae_mem_clockDivSet_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hA4 : OriginBallBoundInput d (GMCTilings.alpha d γ)) (hB3 : GMCStrictMonoInput d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ᵐ b ∂(bm (0 : Euc d)), b ∈ clockDivSet (specGMC d γ β g) := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  set P := normLGFLaw d with hPdef
  set Q := P.prod (bm (0 : Euc d)) with hQdef
  set α := GMCTilings.alpha d γ with hα
  set Mf : DistRd d → Measure (Euc d) := locFinCut (specGMC d γ β) with hMf
  have hMm := measurable_specGMC d γ β
  set Y : DistRd d × BrownianPath d → ℝ≥0∞ := fun q => pcafClock (Mf q.1) q.2 1 with hYdef
  have hY : Measurable Y := measurable_pcafClock_locFinCut hMm 1
  set c : ℕ → ℝ≥0 := fun n => 2 ^ n with hcdef
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hcR : ∀ n, ((c n : ℝ≥0) : ℝ) = (2 : ℝ) ^ n := fun n => by simp [hcdef]
  set T : ℕ → DistRd d × BrownianPath d → DistRd d × BrownianPath d :=
    fun n q => (originZoom (c n) q.1, GMCTilings.scalePath 0 (c n) q.2) with hTdef
  have hT : ∀ n, Measurable (T n) := fun n =>
    ((measurable_originZoom _).comp measurable_fst).prodMk ((measurable_scalePath 0 _).comp measurable_snd)
  have hTQ : ∀ n, Q.map (T n) = Q := fun n => map_zoom_prod_scalePath hd (hc n)
  set F : ℕ → DistRd d × BrownianPath d → ℝ≥0∞ := fun n q => pcafClock (Mf q.1) q.2 (c n ^ 2 * 1) with hFdef
  have hFm : ∀ n, Measurable (F n) := fun n => measurable_pcafClock_locFinCut hMm _
  set lam : ℕ → DistRd d → ℝ := fun n g => zoomFactor α β (c n) g with hlam
  have hlamm : ∀ n, Measurable (lam n) := fun n => measurable_zoomFactor α β _
  have hadm := ae_isAdmissible_specGMC hγ hL1 hA4 hB3 hβ
  have hadmZ : ∀ n, ∀ᵐ g ∂P, IsAdmissible (specGMC d γ β (originZoom (c n) g)) := fun n =>
    ae_originZoom hd (by exact_mod_cast hc n) hadm
  -- (i) `Y > 0` a.s.
  have hY0 : Q {q | Y q = 0} = 0 := by
    have hm : MeasurableSet {q : DistRd d × BrownianPath d | Y q ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage hY
    have h : ∀ᵐ q ∂Q, Y q ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [hadm] with g hg
      have hlf := hg.1.1
      filter_upwards [hg.2 0] with b hb
      simp only [hYdef, hMf, locFinCut_of_isLocallyFinite hlf]
      have := hb (show (0 : ℝ≥0) < 1 from one_pos)
      rw [PCAF.pcafClock_zero] at this
      exact this.ne'
    simpa using ae_iff.1 h
  -- (ii) the scaling identity, annealed
  have hF : ∀ n, ∀ᵐ q ∂Q, F n q = ENNReal.ofReal (lam n q.1) * Y (T n q) := by
    intro n
    have hm : MeasurableSet {q : DistRd d × BrownianPath d | F n q = ENNReal.ofReal (lam n q.1) * Y (T n q)} :=
      measurableSet_eq_fun (hFm n) ((ENNReal.measurable_ofReal.comp ((hlamm n).comp measurable_fst)).mul
        (hY.comp (hT n)))
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hadm, hadmZ n, ae_pcafClock_scale_specGMC hγ hL1 β (hc n)] with g hg hgZ hsc
    filter_upwards [hsc hg.1 0] with b hb
    simp only [hFdef, hYdef, hTdef, hMf, locFinCut_of_isLocallyFinite hg.1.1,
      locFinCut_of_isLocallyFinite hgZ.1.1, hlam]
    exact hb 1
  -- (iii) the comparison
  have hiii : ∀ (n K j : ℕ), Q {q | F n q ≤ K} ≤
      Q {q | Y q < ENNReal.ofReal (1 / (j + 1))} + P {g | lam n g ≤ K * (j + 1)} := by
    intro n K j
    have hsub : {q | F n q ≤ K} ≤ᵐ[Q] (T n ⁻¹' {q | Y q < ENNReal.ofReal (1 / (j + 1))}) ∪
        {q | lam n q.1 ≤ K * (j + 1)} := by
      filter_upwards [hF n] with q hq hqK
      simp only [mem_ofPred_eq, mem_union, mem_preimage] at hqK ⊢
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      have hj : (0 : ℝ) < j + 1 := by positivity
      have hK : (K : ℝ) < lam n q.1 * (1 / (j + 1)) := by
        rw [mul_one_div, lt_div_iff₀ hj]; exact h2
      have : (K : ℝ≥0∞) < F n q := by
        rw [hq, ← ENNReal.ofReal_natCast]
        calc ENNReal.ofReal K < ENNReal.ofReal (lam n q.1 * (1 / (j + 1))) :=
              (ENNReal.ofReal_lt_ofReal_iff (mul_pos (zoomFactor_pos α β (by exact_mod_cast hc n) q.1)
                (by positivity))).2 hK
          _ = ENNReal.ofReal (lam n q.1) * ENNReal.ofReal (1 / (j + 1)) :=
              ENNReal.ofReal_mul (zoomFactor_pos α β (by exact_mod_cast hc n) q.1).le
          _ ≤ _ := mul_le_mul' le_rfl h1
      exact absurd hqK (not_le.2 this)
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)))
    · rw [← Measure.map_apply (hT n) (measurableSet_lt hY measurable_const), hTQ n]
    · have e : {q : DistRd d × BrownianPath d | lam n q.1 ≤ K * (j + 1)} = {g | lam n g ≤ K * (j + 1)} ×ˢ univ := by
        ext q; simp
      rw [e, Measure.prod_prod, measure_univ, mul_one]
  -- (iv) `Q(sup_n F_n ≤ K) = 0`
  have hκ := specKappa_pos hγ hβ
  have hiv : ∀ K : ℕ, Q {q | ⨆ n, F n q ≤ K} = 0 := by
    intro K
    have hj : ∀ j : ℕ, Q {q | ⨆ n, F n q ≤ K} ≤ Q {q | Y q < ENNReal.ofReal (1 / (j + 1))} := by
      intro j
      have hlim := tendsto_measure_zoomFactor_le hd hγ.alpha_pos hκ (K * (j + 1))
      have hlim' : Tendsto (fun n => Q {q | Y q < ENNReal.ofReal (1 / (j + 1))} + P {g | lam n g ≤ K * (j + 1)})
          atTop (𝓝 (Q {q | Y q < ENNReal.ofReal (1 / (j + 1))} + 0)) := by
        refine tendsto_const_nhds.add (hlim.congr fun n => ?_)
        simp only [hlam, hcdef, NNReal.coe_pow, NNReal.coe_ofNat]
        rfl
      rw [add_zero] at hlim'
      refine ge_of_tendsto hlim' (Eventually.of_forall fun n => ?_)
      exact (measure_mono fun q hq => (le_iSup (fun n => F n q) n).trans hq).trans (hiii n K j)
    have hdec : Antitone fun j : ℕ => {q | Y q < ENNReal.ofReal (1 / ((j : ℝ) + 1))} := by
      intro i j hij q hq
      refine lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal ?_)
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      gcongr
    have hinter : (⋂ j : ℕ, {q | Y q < ENNReal.ofReal (1 / ((j : ℝ) + 1))}) ⊆ {q | Y q = 0} := by
      intro q hq
      simp only [mem_iInter, mem_ofPred_eq] at hq ⊢
      by_contra hne
      obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hne
      have h1 := hq m
      have h2 : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ (m : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        refine ENNReal.inv_le_inv.2 ?_
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        exact le_self_add
      exact absurd (h1.trans_le h2) (not_lt.2 hm.le)
    have hlimj := tendsto_measure_iInter_atTop (μ := Q)
      (fun j => (measurableSet_lt hY measurable_const).nullMeasurableSet) hdec ⟨0, measure_ne_top _ _⟩
    have h0 : Q (⋂ j : ℕ, {q | Y q < ENNReal.ofReal (1 / ((j : ℝ) + 1))}) = 0 :=
      measure_mono_null hinter hY0
    rw [h0] at hlimj
    exact le_antisymm (ge_of_tendsto hlimj (Eventually.of_forall hj)) (zero_le : (0 : ℝ≥0∞) ≤ _)
  -- (v) a.s. divergence along `4^n`
  have hv : ∀ᵐ q ∂Q, ⨆ n, F n q = ⊤ := by
    rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) (measure_iUnion_null hiv)
    simp only [mem_ofPred_eq, mem_iUnion] at hq ⊢
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.2 hq).ne
    exact ⟨K, hK.le⟩
  have hvv := Measure.ae_ae_of_ae_prod hv
  filter_upwards [hvv, hadm] with g hg hga
  filter_upwards [hg] with b hb
  simp only [hFdef, hMf, locFinCut_of_isLocallyFinite hga.1.1] at hb
  unfold clockDivSet
  simp only [mem_ofPred_eq]
  refine top_le_iff.1 (hb ▸ iSup_le fun n => ?_)
  refine le_iSup_of_le (4 ^ n) (le_of_eq ?_)
  simp only [hcdef, mul_one]
  congr 1
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Proposition L3.6(d)** (blueprint L3, (B4) for `h̄`), on the canonical field: a.s., for every `x`, `P_x`-a.s.
`F̄_t → ∞`. -/
theorem ae_tendsto_pcafClock_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hA4 : OriginBallBoundInput d (GMCTilings.alpha d γ)) (hB3 : GMCStrictMonoInput d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ x : Euc d, ∀ᵐ b ∂(bm x), Tendsto (pcafClock (specGMC d γ β g) b) atTop (𝓝 ⊤) := by
  filter_upwards [ae_ae_mem_clockDivSet_specGMC hγ hL1 hA4 hB3 hβ, ae_isAdmissible_specGMC hγ hL1 hA4 hB3 hβ]
    with g hg ha x
  exact ae_tendsto_top_of_bm_zero hγ.two_le ha.1 hg x

/-- **Hypothesis L2A.1 for `µ̄`** (Proposition L3.6 (a), (c), (d); Remark L3.6′), on the canonical field. -/
theorem ae_isTCMeasure_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hA4 : OriginBallBoundInput d (GMCTilings.alpha d γ)) (hB3 : GMCStrictMonoInput d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d), IsTCMeasure (specGMC d γ β g) := by
  filter_upwards [ae_tendsto_pcafClock_specGMC hγ hL1 hA4 hB3 hβ, ae_isAdmissible_specGMC hγ hL1 hA4 hB3 hβ]
    with g hg ha
  refine ⟨ha.1, fun x => ?_⟩
  filter_upwards [hg x, ha.2 x] with b h1 h2
  exact ⟨h2, h1⟩

end LBMHigherDim
