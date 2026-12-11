import LBMHigherDim.PCAF.StabilityPot

/-!
# Stability of the clock (blueprint L2, Theorem L2.10(e), Lemma L2.7(iii))

`eventually_greenPot_close`: under vague convergence with uniform Kato control, `g_R[ν_k] → g_R[ν]` uniformly (two-sided
`ℝ≥0∞` bounds); `tendsto_stability`: `sup_{x ∈ B(0,R)} E_x sup_{t} |F^{ν_k}_{t∧τ_R} − F^ν_{t∧τ_R}|² → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

theorem IsKatoPB.measure_singleton {ν : Measure (Euc d)} (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) : ν {x} = 0 := by
  obtain ⟨-, a, hda, hpow⟩ := hν
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact measure_singleton_eq_zero (by linarith) hpow x

/-- The Kato modulus of a measure in `𝒦_pb` tends to `0`. -/
theorem IsKatoPB.tendsto_katoMod (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun δ => katoMod R ν δ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hloc, a, hda, hpow⟩ := hν
  obtain ⟨C, hC0, hC⟩ := lintegral_ball_greenProfile_le hd hda hpow (R' := R) (r₀ := 1) hR one_pos
  have hη := katoExp_pos (d := d) hda
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * δ ^ katoExp d a)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hη.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hη.ne', mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  exact iSup₂_le fun x hx => hC x hx δ hδ.1 hδ.2.le

/-- **Lemma L2.7(iii)**: uniform convergence of the potentials (two-sided bounds). -/
theorem eventually_greenPot_close (hd : 2 ≤ d) (hG : GreenBallFacts d) {νs : ℕ → Measure (Euc d)}
    {ν : Measure (Euc d)} (hνs : ∀ k, IsKatoPB (νs k)) (hν : IsKatoPB ν) (hv : IsVagueLimitSeq νs ν)
    (hunif : HasUniformKato νs) {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ y, greenPot R (νs k) y ≤ greenPot R ν y + ENNReal.ofReal η ∧
      greenPot R ν y ≤ greenPot R (νs k) y + ENNReal.ofReal η := by
  have := hν.1
  have : ∀ k, IsLocallyFiniteMeasure (νs k) := fun k => (hνs k).1
  obtain ⟨CG, hCG⟩ := (hG R hR).2.1
  set c : ℝ≥0∞ := ENNReal.ofReal (max CG 0) with hc
  have hcfin : c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- choose `δ` for the near parts
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (⨆ k, katoMod R (νs k) (2 * δ)) ≤ ENNReal.ofReal (η / 3) ∧
      c * katoMod R ν (2 * δ) ≤ ENNReal.ofReal (η / 3) := by
    have h2 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun δ : ℝ => 2 * δ := continuous_const.mul continuous_id
        simpa using hc.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : (0 : ℝ) < δ); exact mul_pos two_pos hδ
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 3) := by simp; positivity
    have t1 := ENNReal.Tendsto.const_mul ((hunif R hR).comp h2) (Or.inr hcfin)
    have t2 := ENNReal.Tendsto.const_mul ((IsKatoPB.tendsto_katoMod hd hν hR.le).comp h2) (Or.inr hcfin)
    rw [mul_zero] at t1 t2
    exact (t1.eventually (ge_mem_nhds hpos)).and (t2.eventually (ge_mem_nhds hpos))
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ0
  filter_upwards [eventually_farKernel_close hG hR hδ hv.2 (show 0 < η / 3 by positivity)] with k hk y
  have hN : ∀ (μ : Measure (Euc d)), (∀ x, μ {x} = 0) → c * katoMod R μ (2 * δ) ≤ ENNReal.ofReal (η / 3) →
      ∫⁻ z, greenBall d R y z * ENNReal.ofReal (cutoff δ (y - z)) ∂μ ≤ ENNReal.ofReal (η / 3) :=
    fun μ hat hle => (lintegral_near_le hδ hCG hat y).trans hle
  have hNk := hN (νs k) (IsKatoPB.measure_singleton hd (hνs k))
    ((mul_le_mul_of_nonneg_left (le_iSup (fun k => katoMod R (νs k) (2 * δ)) k) bot_le).trans hδ1)
  have hNν := hN ν (IsKatoPB.measure_singleton hd hν) hδ2
  rw [greenPot_split hG hR hδ (νs k) y, greenPot_split hG hR hδ ν y]
  have hD := abs_le.mp (hk y)
  have hD1 : ENNReal.ofReal (∫ z, farKernel R δ y z ∂(νs k)) ≤
      ENNReal.ofReal (∫ z, farKernel R δ y z ∂ν) + ENNReal.ofReal (η / 3) := by
    rw [← ENNReal.ofReal_add (integral_nonneg fun z => farKernel_nonneg _ _ _ _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hD2 : ENNReal.ofReal (∫ z, farKernel R δ y z ∂ν) ≤
      ENNReal.ofReal (∫ z, farKernel R δ y z ∂(νs k)) + ENNReal.ofReal (η / 3) := by
    rw [← ENNReal.ofReal_add (integral_nonneg fun z => farKernel_nonneg _ _ _ _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 : ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal (by linarith)
  constructor
  · calc _ ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (∫ z, farKernel R δ y z ∂ν) + ENNReal.ofReal (η / 3)) :=
          add_le_add hNk hD1
      _ ≤ (∫⁻ z, greenBall d R y z * ENNReal.ofReal (cutoff δ (y - z)) ∂ν +
          ENNReal.ofReal (∫ z, farKernel R δ y z ∂ν)) + ENNReal.ofReal η := by
          rw [add_comm (ENNReal.ofReal (η / 3)), add_assoc]
          exact add_le_add (le_add_left le_rfl) (by rw [add_comm]; exact h3)
  · calc _ ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (∫ z, farKernel R δ y z ∂(νs k)) + ENNReal.ofReal (η / 3)) :=
          add_le_add hNν hD2
      _ ≤ (∫⁻ z, greenBall d R y z * ENNReal.ofReal (cutoff δ (y - z)) ∂(νs k) +
          ENNReal.ofReal (∫ z, farKernel R δ y z ∂(νs k))) + ENNReal.ofReal η := by
          rw [add_comm (ENNReal.ofReal (η / 3)), add_assoc]
          exact add_le_add (le_add_left le_rfl) (by rw [add_comm]; exact h3)

/-- The energy pair of the stopped clock with an explicit bound on the potential. -/
theorem isEnergyPair_killedF_of_le (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 < R) {M : ℝ≥0}
    (hM : ∀ y, greenPot R ν y ≤ M) {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) :
    IsEnergyPair (plusFiltration d) (bm x) (killedF ν R) (greenKilled ν R) M := by
  obtain ⟨M₀, h⟩ := isEnergyPair_killedF hd hMk hOcc hG hν hR
  refine { h x hx with le := fun t ω => ?_ }
  unfold greenKilled
  split_ifs
  · exact hM _
  · exact bot_le

/-- **Theorem L2.10(e), stability**: if `ν_k, ν ∈ 𝒦_pb`, `ν_k → ν` vaguely with uniform Kato control, then
`sup_{x ∈ B(0,R)} E_x sup_t |F^{ν_k}_{t∧τ_R} − F^ν_{t∧τ_R}|² → 0` for every `R > 0`. -/
theorem tendsto_stability (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    {νs : ℕ → Measure (Euc d)} {ν : Measure (Euc d)} (hνs : ∀ k, IsKatoPB (νs k)) (hν : IsKatoPB ν)
    (hv : IsVagueLimitSeq νs ν) (hunif : HasUniformKato νs) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k => ⨆ x ∈ ball (0 : Euc d) R, ∫⁻ ω, ⨆ t, ENNReal.ofReal
      (((killedF (νs k) R ω t).toReal - (killedF ν R ω t).toReal) ^ 2) ∂(bm x)) atTop (𝓝 0) := by
  obtain ⟨M, hM, -⟩ := exists_greenPot_le hd hG hν hR
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun k => by rw [hεt]; exact le_top
  set e : ℝ := ε.toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  set η : ℝ := min 1 (e / (32 * M + 18)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηe : η * (32 * M + 18) ≤ e := by
    have := min_le_right 1 (e / (32 * M + 18)); rw [← hη] at this
    rwa [le_div_iff₀ (by positivity)] at this
  filter_upwards [eventually_greenPot_close hd hG hνs hν hv hunif hR hη0] with k hk
  refine iSup₂_le fun x hx => ?_
  have hMk' : ∀ y, greenPot R (νs k) y ≤ ((M + η.toNNReal : ℝ≥0) : ℝ≥0∞) := fun y => by
    rw [ENNReal.coe_add]; exact (hk y).1.trans (add_le_add (hM y) le_rfl)
  have hA := isEnergyPair_killedF_of_le hd hMk hOcc hG (hνs k) hR hMk' hx
  have hB := isEnergyPair_killedF_of_le hd hMk hOcc hG hν hR hM hx
  have hD : ∀ t ω, greenKilled (νs k) R t ω ≤ greenKilled ν R t ω + (η.toNNReal : ℝ≥0∞) := fun t ω => by
    unfold greenKilled; split_ifs
    · exact (hk _).1
    · simp
  have hD' : ∀ t ω, greenKilled ν R t ω ≤ greenKilled (νs k) R t ω + (η.toNNReal : ℝ≥0∞) := fun t ω => by
    unfold greenKilled; split_ifs
    · exact (hk _).2
    · simp
  refine (hA.lintegral_iSup_sq_sub_le hB hD hD').trans ?_
  have hc : ((η.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal η := rfl
  have hMc : ((M + η.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (M + η) := by
    rw [ENNReal.coe_add, hc, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_add M.coe_nonneg hη0.le).symm
  rw [hc, hMc, ← ENNReal.ofReal_coe_nnreal (p := M), ← ENNReal.ofReal_add (by positivity) M.coe_nonneg,
    ← ENNReal.ofReal_pow hη0.le, ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_toReal hεt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
  rw [← he]
  nlinarith

end LBMHigherDim.PCAF
