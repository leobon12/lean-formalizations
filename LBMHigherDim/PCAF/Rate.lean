import LBMHigherDim.PCAF.GreenMart

/-!
# The approximation rate and convergence along every geometric scale (blueprint L2, Theorem L2.10(a))

* `lintegral_iSup_sq_killedClock_sub_killedF_le` (**Theorem L2.10(a)**): `E_x sup_t |A^ε_{t∧τ_R} − F^ν_{t∧τ_R}|² ≤ C ε^c`,
  `ε ∈ (0,1]`, `x ∈ B(0,R)` (Fatou from the Cauchy estimate);
* `ae_tendsto_clockApprox_geometric`: for every `r > 0` and `x`, `P_x`-a.s. `A^{r 2^{-k}}_t → F^ν_t` for all `t` (used for the
  scaling covariance (g), whose approximation scales `r 2^{-k}` are not dyadic).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)} {R : ℝ}

/-- On `Λ ∩ {τ_R < ∞}`, the killed dyadic approximations converge to the stopped clock at every time. -/
theorem tendsto_killedClock_killedF [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) (t : ℝ≥0) :
    Tendsto (fun k : ℕ => killedClock ν ((1 / 2) ^ k) R ω t) atTop (𝓝 (killedF ν R ω t)) := by
  unfold killedClock killedF
  exact ClockExists.tendsto_pcafClock hω _

/-- **Theorem L2.10(a)**: `E_x sup_t |A^ε_{t∧τ_R} − F^ν_{t∧τ_R}|² ≤ C ε^c` for `ε ∈ (0,1]`, `x ∈ B(0,R)`. -/
theorem exists_lintegral_iSup_sq_killedClock_sub_killedF_le (hd : 2 ≤ d) (hMk : BMMarkovPlus d)
    (hOcc : BMOccupation d) (hG : GreenBallFacts d) (hν : IsKatoPB ν) (hR : 0 < R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ ball (0 : Euc d) R,
      ∫⁻ ω, ⨆ t, ENNReal.ofReal (((killedClock ν ε R ω t).toReal - (killedF ν R ω t).toReal) ^ 2) ∂(bm x) ≤
        ENNReal.ofReal (C * ε ^ c) := by
  have := hν.1
  obtain ⟨C, c, hC, hc, hest⟩ := exists_lintegral_iSup_sq_killedClock_sub_le hd hMk hOcc hG hν hR
  refine ⟨C, c, hC, hc, fun ε hε hε1 x hx => ?_⟩
  have hk : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hk1 : ∀ k : ℕ, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hpath : ∀ᵐ ω ∂(bm x), ⨆ t, ENNReal.ofReal (((killedClock ν ε R ω t).toReal - (killedF ν R ω t).toReal) ^ 2) ≤
      liminf (fun k : ℕ => killedDiff ν ε ((1 / 2) ^ k) R ω) atTop := by
    filter_upwards [ae_clockExists hd hMk hOcc hG hν x] with ω hω
    refine iSup_le fun t => ?_
    have hfin : killedF ν R ω t ≠ ⊤ := by unfold killedF; exact ClockExists.pcafClock_ne_top hω _
    have hl : Tendsto (fun k : ℕ => ENNReal.ofReal (((killedClock ν ε R ω t).toReal -
        (killedClock ν ((1 / 2) ^ k) R ω t).toReal) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (((killedClock ν ε R ω t).toReal - (killedF ν R ω t).toReal) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub
        ((ENNReal.tendsto_toReal hfin).comp (tendsto_killedClock_killedF hω t))).pow 2)
    rw [← hl.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k => le_iSup (fun t => ENNReal.ofReal
      (((killedClock ν ε R ω t).toReal - (killedClock ν ((1 / 2) ^ k) R ω t).toReal) ^ 2)) t)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (C * (ε ^ c + (((1 : ℝ) / 2) ^ k) ^ c))) atTop
      (𝓝 (ENNReal.ofReal (C * ε ^ c))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ => (((1 : ℝ) / 2) ^ k) ^ c) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto.comp h1
      rwa [Real.zero_rpow hc.ne'] at this
    simpa using (tendsto_const_nhds.add h2).const_mul C
  calc ∫⁻ ω, ⨆ t, ENNReal.ofReal (((killedClock ν ε R ω t).toReal - (killedF ν R ω t).toReal) ^ 2) ∂(bm x)
      ≤ ∫⁻ ω, liminf (fun k : ℕ => killedDiff ν ε ((1 / 2) ^ k) R ω) atTop ∂(bm x) := lintegral_mono_ae hpath
    _ ≤ liminf (fun k : ℕ => ∫⁻ ω, killedDiff ν ε ((1 / 2) ^ k) R ω ∂(bm x)) atTop :=
        lintegral_liminf_le fun k => measurable_killedDiff hε (hk k)
    _ ≤ liminf (fun k : ℕ => ENNReal.ofReal (C * (ε ^ c + (((1 : ℝ) / 2) ^ k) ^ c))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => hest ε _ hε hε1 (hk k) (hk1 k) x hx)
    _ = ENNReal.ofReal (C * ε ^ c) := hlim.liminf_eq

/-- Chebyshev + Borel–Cantelli: `E D_k ≤ C ρ^k` (`ρ < 1`) forces `D_k → 0` almost surely. -/
theorem ae_tendsto_zero_of_lintegral_le_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ → Ω → ℝ≥0∞} (hD : ∀ k, AEMeasurable (D k) P) {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h : ∀ k, ∫⁻ ω, D k ω ∂P ≤ ENNReal.ofReal (C * ρ ^ k)) : ∀ᵐ ω ∂P, Tendsto (fun k => D k ω) atTop (𝓝 0) := by
  set q : ℝ := Real.sqrt ρ with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hρ0
  have hq1 : q < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hρ1)
  have hρq : ∀ k : ℕ, ρ ^ k = q ^ k * q ^ k := fun k => by rw [← mul_pow, hq, Real.mul_self_sqrt hρ0.le]
  set s : ℕ → Set Ω := fun k => {ω | ENNReal.ofReal (q ^ k) ≤ D k ω}
  have hs : ∀ k, P (s k) ≤ ENNReal.ofReal (C * q ^ k) := by
    intro k
    have hq' : ENNReal.ofReal (q ^ k) ≠ 0 := by simp [pow_pos hq0]
    calc P (s k) ≤ (∫⁻ ω, D k ω ∂P) / ENNReal.ofReal (q ^ k) := meas_ge_le_lintegral_div (hD k) hq' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * ρ ^ k) / ENNReal.ofReal (q ^ k) := by gcongr; exact h k
      _ = ENNReal.ofReal (C * q ^ k) := by
          rw [← ENNReal.ofReal_div_of_pos (pow_pos hq0 k), hρq]
          congr 1; field_simp
  have hsum : ∑' k, P (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_lt_one hq0.le hq1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hqk : Tendsto (fun k : ℕ => ENNReal.ofReal (q ^ k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  filter_upwards [hω, (ENNReal.tendsto_nhds_zero.mp hqk) ε hε] with k hk1 hk2
  exact (lt_of_not_ge hk1).le.trans hk2

/-- **Convergence along every geometric scale**: for `r > 0`, `P_x`-a.s. `A^{r 2^{-k}}_t → F^ν_t` for all `t`. -/
theorem ae_tendsto_clockApprox_geometric (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) {r : ℝ} (hr : 0 < r) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0,
      Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν (r * (1 / 2) ^ k) ω t)) atTop (𝓝 (pcafClock ν ω t)) := by
  have := hν.1
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, r * (1 / 2 : ℝ) ^ k₀ ≤ 1 := by
    obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / r by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨k₀, by rw [lt_div_iff₀ hr] at hk; linarith⟩
  set ε' : ℕ → ℝ := fun k => r * (1 / 2 : ℝ) ^ (k + k₀) with hε'
  have hε'0 : ∀ k, 0 < ε' k := fun k => by positivity
  have hε'1 : ∀ k, ε' k ≤ 1 := fun k => by
    simp only [hε', pow_add]
    calc r * ((1 / 2 : ℝ) ^ k * (1 / 2) ^ k₀) = (1 / 2 : ℝ) ^ k * (r * (1 / 2) ^ k₀) := by ring
      _ ≤ 1 * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 := one_mul 1
  set N₀ : ℕ := ⌈‖x‖⌉₊ + 1 with hN₀
  have hRpos : ∀ n : ℕ, (0 : ℝ) < (n + N₀ : ℕ) := fun n => by positivity
  have hxR : ∀ n : ℕ, x ∈ ball (0 : Euc d) ((n + N₀ : ℕ) : ℝ) := by
    intro n
    rw [mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _
    have h2 : (⌈‖x‖⌉₊ : ℝ) < (n + N₀ : ℕ) := by rw [hN₀]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  -- for each radius, the sup over `t` of the killed difference tends to `0`
  have hrad : ∀ n : ℕ, ∀ᵐ ω ∂(bm x), Tendsto (fun k => ⨆ t, ENNReal.ofReal
      (((killedClock ν (ε' k) ((n + N₀ : ℕ) : ℝ) ω t).toReal - (killedF ν ((n + N₀ : ℕ) : ℝ) ω t).toReal) ^ 2))
      atTop (𝓝 0) := by
    intro n
    obtain ⟨C, c, hC, hc, hest⟩ := exists_lintegral_iSup_sq_killedClock_sub_killedF_le hd hMk hOcc hG hν (hRpos n)
    refine ae_tendsto_zero_of_lintegral_le_geometric (C := C * (r * (1 / 2) ^ k₀) ^ c) (ρ := (1 / 2 : ℝ) ^ c)
      (fun k => ?_) (by positivity) (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hc) (fun k => ?_)
    · have e : (fun ω => ⨆ t, ENNReal.ofReal (((killedClock ν (ε' k) ((n + N₀ : ℕ) : ℝ) ω t).toReal -
          (killedF ν ((n + N₀ : ℕ) : ℝ) ω t).toReal) ^ 2)) =ᵐ[bm x] fun ω => ⨆ q : ℚ, ENNReal.ofReal
          (((killedClock ν (ε' k) ((n + N₀ : ℕ) : ℝ) ω (q : ℝ).toNNReal).toReal -
            (killedF ν ((n + N₀ : ℕ) : ℝ) ω (q : ℝ).toNNReal).toReal) ^ 2) := by
        obtain ⟨M, hM⟩ := isEnergyPair_killedF hd hMk hOcc hG hν (hRpos n)
        filter_upwards [(hM x (hxR n)).path] with ω hb
        exact iSup_eq_iSup_rat (ENNReal.continuous_ofReal.comp (((ENNReal.continuousOn_toReal.comp_continuous
          (continuous_killedClock (hε'0 k) ω) fun t => killedClock_ne_top ω t).sub
            (ENNReal.continuousOn_toReal.comp_continuous hb.2.2.1 fun t =>
              ne_top_of_le_ne_top hb.2.2.2 (le_totalMass hb.2.1 t))).pow 2))
      refine AEMeasurable.congr ?_ e.symm
      exact (Measurable.iSup fun q => ((((measurable_killedClock (hε'0 k) _).ennreal_toReal).sub
        ((measurable_killedF _).ennreal_toReal)).pow_const 2).ennreal_ofReal).aemeasurable
    · refine (hest (ε' k) (hε'0 k) (hε'1 k) x (hxR n)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [hε', pow_add]
      rw [show r * ((1 / 2 : ℝ) ^ k * (1 / 2) ^ k₀) = ((1 / 2 : ℝ) ^ k) * (r * (1 / 2) ^ k₀) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) k,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ c) k, ← Real.rpow_mul (by norm_num),
        mul_comm (k : ℝ) c]
      ring
  filter_upwards [ae_all_iff.mpr hrad, ae_clockExists hd hMk hOcc hG hν x] with ω hω hΛ t
  -- choose a radius with `t < τ_R`
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image ω.continuous).isBounded
  set n : ℕ := ⌈B⌉₊ with hn
  have hτ : ((t : ℝ≥0) : ℝ≥0∞) ≤ exitBall ((n + N₀ : ℕ) : ℝ) ω := by
    refine le_exitBall_of_forall fun s hs => ?_
    have hsT : s ∈ Icc (0 : ℝ≥0) t := ⟨bot_le, (ENNReal.coe_lt_coe.mp hs).le⟩
    have := hB (mem_image_of_mem ω hsT)
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_ball, dist_zero_right]
    have h1 : B ≤ n := Nat.le_ceil _
    have h2 : (n : ℝ) < (n + N₀ : ℕ) := by push_cast; rw [hN₀]; push_cast; linarith [(⌈‖x‖⌉₊.cast_nonneg : (0 : ℝ) ≤ _)]
    linarith
  have hst : stopTimeAt ((n + N₀ : ℕ) : ℝ) t ω = t := stopTimeAt_of_ge hτ
  have hfin : pcafClock ν ω t ≠ ⊤ := ClockExists.pcafClock_ne_top hΛ t
  -- the shifted index
  have hshift : Tendsto (fun k : ℕ => ENNReal.ofReal (clockApprox ν (ε' k) ω t)) atTop (𝓝 (pcafClock ν ω t)) := by
    have hsq : Tendsto (fun k => ENNReal.ofReal (((killedClock ν (ε' k) ((n + N₀ : ℕ) : ℝ) ω t).toReal -
        (killedF ν ((n + N₀ : ℕ) : ℝ) ω t).toReal) ^ 2)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω n) (fun k => bot_le)
        (fun k => le_iSup (fun t => ENNReal.ofReal (((killedClock ν (ε' k) ((n + N₀ : ℕ) : ℝ) ω t).toReal -
          (killedF ν ((n + N₀ : ℕ) : ℝ) ω t).toReal) ^ 2)) t)
    have e1 : ∀ k, (killedClock ν (ε' k) ((n + N₀ : ℕ) : ℝ) ω t).toReal = clockApprox ν (ε' k) ω t := fun k => by
      unfold killedClock; rw [hst, ENNReal.toReal_ofReal (clockApprox_nonneg ν (hε'0 k) _ _)]
    have e2 : killedF ν ((n + N₀ : ℕ) : ℝ) ω t = pcafClock ν ω t := by unfold killedF; rw [hst]
    simp_rw [e1, e2] at hsq
    have hreal : Tendsto (fun k => clockApprox ν (ε' k) ω t) atTop (𝓝 (pcafClock ν ω t).toReal) := by
      have h0 : Tendsto (fun k => (clockApprox ν (ε' k) ω t - (pcafClock ν ω t).toReal) ^ 2) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsq
        simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
      have h1 : Tendsto (fun k => |clockApprox ν (ε' k) ω t - (pcafClock ν ω t).toReal|) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp h0
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h1)
    have := ENNReal.tendsto_ofReal hreal
    rwa [ENNReal.ofReal_toReal hfin] at this
  -- undo the index shift
  have e : (fun k : ℕ => ENNReal.ofReal (clockApprox ν (r * (1 / 2) ^ k) ω t)) ∘ (fun k => k + k₀) =
      fun k => ENNReal.ofReal (clockApprox ν (ε' k) ω t) := rfl
  rw [← e] at hshift
  exact (tendsto_add_atTop_iff_nat k₀).mp hshift

end LBMHigherDim.PCAF
