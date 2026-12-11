import LBMHigherDim.PCAF.RevuzConv

/-!
# The Revuz identity for `1_{(a,b]}(t) g(y)` (blueprint L2, Lemma L2.12, Step 1; Theorem L2.10(d))

`lintegral_clockMeasure_indicator_eq`: for `ν ∈ 𝒦_pb`, `0 ≤ a < b`, `g` continuous, `≥ 0`, vanishing off `B(0,r)`:
`E_x ∫ 1_{(a,b]}(t) g(B_t) dF^ν_t = ∫ g(y) (∫_{(a,b]} p_t(x,y) dt) ν(dy)`.
Proof (blueprint): locality to `ν' = ν|_{B(0,r+1)}`, uniform integrability of the mollified functionals (Kato's second moment,
GMCTilings' `lintegral_sq_clockApprox_le`, with a uniform bound on `E_z A^ε_r` from the global decay bound of `ν'`),
convergence of the right sides (`tendsto_lintegral_mollMeas`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- The global potential bound for a finite measure with a global decay bound. -/
theorem lintegral_rpow_le_of_hasDecayBound {ν : Measure (Euc d)} [IsFiniteMeasure ν] {a A α : ℝ} (hA : 0 ≤ A)
    (hdec : HasDecayBound ν ((d : ℝ) - a) A) (hα0 : 0 ≤ α) (hαa : α < a) (z : Euc d) :
    ∫⁻ w, ENNReal.ofReal (‖z - w‖ ^ (-α)) ∂ν ≤
      ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-(a - α)))) + ν univ := by
  have hαlt : α < (d : ℝ) - ((d : ℝ) - a) := by linarith
  have hexp : (d : ℝ) - ((d : ℝ) - a) - α = a - α := by ring
  have h1 := hdec.lintegral_ball_rpow_le hA hα0 hαlt z one_pos
  rw [hexp, Real.one_rpow, mul_one] at h1
  rw [← lintegral_add_compl _ (measurableSet_ball (x := z) (ε := 1))]
  refine add_le_add h1 ((setLIntegral_mono (g := fun _ => (1 : ℝ≥0∞)) measurable_const fun w hw => ?_).trans ?_)
  · rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt, ← norm_neg, neg_sub] at hw
    exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith))
  · rw [setLIntegral_const, one_mul]; exact measure_mono (subset_univ _)

/-- `IsKatoPB` passes to restrictions. -/
theorem IsKatoPB.restrict {ν : Measure (Euc d)} (hν : IsKatoPB ν) (s : Set (Euc d)) : IsKatoPB (ν.restrict s) := by
  obtain ⟨hloc, a, hda, hpow⟩ := hν
  refine ⟨inferInstance, a, hda, fun R hR => ?_⟩
  obtain ⟨C, hC⟩ := hpow R hR
  exact ⟨C, fun x hx r hr => (Measure.restrict_le_self _).trans (hC x hx r hr)⟩

/-- The mollified functional as a time integral. -/
theorem lintegral_clockMeasure_indicator_clockApprox {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε : ℝ}
    (hε : 0 < ε) (ω : BrownianPath d) {a b : ℝ} (ha : 0 ≤ a) {g : Euc d → ℝ} (hg : Measurable g) :
    ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t)
      ∂clockMeasure (fun u => ENNReal.ofReal (clockApprox ν ε ω u)) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (mollDens ν ε (ω t.toNNReal)) * ENNReal.ofReal (g (ω t.toNNReal)) := by
  have hm : Measurable fun t => ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t) :=
    ((hg.comp (ω.continuous.comp continuous_real_toNNReal).measurable).indicator measurableSet_Ioc).ennreal_ofReal
  rw [lintegral_clockMeasure_clockApprox hε ω hm, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioc a b
  · have ht0 : t ∈ Ioi (0 : ℝ) := ha.trans_lt ht.1
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht0, Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht]; simp
    · rw [Set.indicator_of_notMem ht0]

/-- **Kato's second moment, uniformly in `ε`** for a finite measure with a global decay bound. -/
theorem exists_lintegral_sq_clockApprox_le (hd : 2 ≤ d) {ν : Measure (Euc d)} [IsFiniteMeasure ν] {a A : ℝ}
    (hA : 0 ≤ A) (hdec : HasDecayBound ν ((d : ℝ) - a) A) (hda : (d : ℝ) - 2 < a) (b : ℝ≥0) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Euc d,
      ∫⁻ ω, ENNReal.ofReal (clockApprox ν ε ω b) ^ 2 ∂(bm x) ≤ B := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set α : ℝ := (a + d - 2) / 2 with hα
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hαa : α < a := by rw [hα]; linarith
  obtain ⟨Cb, hCb0, hCb⟩ := exists_heatTime_le (d := d) (α := α) (by rw [hα]; linarith) (by rw [hα]; linarith) b
  set G : ℝ≥0∞ := ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-(a - α)))) + ν univ with hGdef
  have hG : ∀ z : Euc d, ∫⁻ w, ENNReal.ofReal (‖z - w‖ ^ (-α)) ∂ν ≤ G := fun z =>
    lintegral_rpow_le_of_hasDecayBound hA hdec hα0 hαa z
  have hGfin : G ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩
  set C : ℝ≥0∞ := ENNReal.ofReal Cb * G with hCdef
  have hCfin : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin
  refine ⟨2 * (C * C), by simp [ENNReal.mul_eq_top, hCfin], fun ε hε x => ?_⟩
  have hk : Measurable fun y : Euc d => ENNReal.ofReal (Cb * ‖x - y‖ ^ (-α)) :=
    ((measurable_norm_sub_rpow x α).const_mul Cb).ennreal_ofReal
  have hU : ∀ r ≤ b, ∀ z : Euc d, ∫⁻ ω, ENNReal.ofReal (clockApprox ν ε (pathFrom z ω) r) ∂euclideanWienerLaw d ≤ C := by
    intro r hr z
    rw [lintegral_clockApprox_eq ν hε z r]
    have hk' : Measurable fun y : Euc d => ENNReal.ofReal (Cb * ‖z - y‖ ^ (-α)) :=
      ((measurable_norm_sub_rpow z α).const_mul Cb).ennreal_ofReal
    calc ∫⁻ u, (∫⁻ y, ENNReal.ofReal (mollTest ε u y) * heatInt r (z - y)) ∂ν
        ≤ ∫⁻ u in univ, (∫⁻ y, ENNReal.ofReal (Cb * ‖z - y‖ ^ (-α)) * ENNReal.ofReal (mollTest ε u y)) ∂ν := by
          rw [Measure.restrict_univ]
          refine lintegral_mono fun u => lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_singleton_eq_zero hd z)] with y hy
          rw [mul_comm]
          gcongr
          rw [← heatTime_eq_heatInt]
          refine le_trans (lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hr))) ?_
          exact hCb 0 le_rfl z y fun h => hy (h ▸ rfl)
      _ ≤ C := by
          refine lintegral_mollShift_le hk' hε fun w _ => ?_
          rw [Measure.restrict_univ]
          calc ∫⁻ u, ENNReal.ofReal (Cb * ‖z - (u + w)‖ ^ (-α)) ∂ν
              = ENNReal.ofReal Cb * ∫⁻ u, ENNReal.ofReal (‖(z - w) - u‖ ^ (-α)) ∂ν := by
                rw [← lintegral_const_mul _ (measurable_norm_sub_rpow (z - w) α).ennreal_ofReal]
                refine lintegral_congr fun u => ?_
                rw [← ENNReal.ofReal_mul hCb0]; congr 3; abel_nf
            _ ≤ C := by rw [hCdef]; exact mul_le_mul_of_nonneg_left (hG (z - w)) (by positivity)
  have h := lintegral_sq_clockApprox_le ν hε hU x
  rw [lintegral_bm_eq x ((measurable_clockApprox_path ν hε b).ennreal_ofReal.pow_const 2)]
  exact h

/-- **The Revuz identity for `1_{(a,b]}(t) g(y)`** (Lemma L2.12, Step 1, `Φ = 1_{(a,b]}`; `g` continuous with compact support):
`E_x ∫ 1_{(a,b]}(t) g(B_t) dF^ν_t = ∫ g(y) ∫_{(a,b]} p_t(x,y) dt ν(dy)`. -/
theorem lintegral_clockMeasure_indicator_eq (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (x : Euc d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {g : Euc d → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) {r : ℝ} (hr : 0 < r)
    (hgs : ∀ y, y ∉ ball (0 : Euc d) r → g y = 0) :
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ y, ENNReal.ofReal (g y) * heatTime a b x y ∂ν := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have := hν.1
  set ν' : Measure (Euc d) := ν.restrict (ball (0 : Euc d) (r + 1)) with hν'def
  have hν' : IsKatoPB ν' := IsKatoPB.restrict hν _
  have : IsFiniteMeasure ν' := ⟨by rw [hν'def, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨-, a', hda', hpow⟩ := hν
  obtain ⟨A, hA0, hdecC⟩ := hasDecayBound_restrict (by linarith) hpow (R := r + 1) (by linarith)
  have hdec : HasDecayBound ν' ((d : ℝ) - a') A :=
    hdecC.mono (Measure.restrict_mono ball_subset_closedBall le_rfl)
  -- bound on `g`
  obtain ⟨Bg, hBg0, hBg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, g y ≤ B := by
    have hcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) r)
      fun y hy => hgs y fun h => hy (ball_subset_closedBall h)
    obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hg
    exact ⟨max C 0, le_max_right _ _, fun y => (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hC y :
      |g y| ≤ C).trans (le_max_left _ _))⟩
  -- Step A: locality
  have hloc : ∀ᵐ ω ∂(bm x), ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t)
      ∂clockMeasure (pcafClock ν ω) = ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t)
      ∂clockMeasure (pcafClock ν' ω) := by
    filter_upwards [ae_clockExists hd hMk hOcc hG ⟨inferInstance, a', hda', hpow⟩ x,
      ae_clockExists hd hMk hOcc hG hν' x] with ω h1 h2
    exact lintegral_clockMeasure_restrict h1 h2 hab hg hg0 hgs
  rw [lintegral_congr_ae hloc]
  -- Step B: uniform integrability
  set ε : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j with hεdef
  have hε0 : ∀ j, 0 < ε j := fun j => by positivity
  set X : ℕ → BrownianPath d → ℝ≥0∞ := fun j ω =>
    ∫⁻ t in Ioc a b, ENNReal.ofReal (mollDens ν' (ε j) (ω t.toNNReal)) * ENNReal.ofReal (g (ω t.toNNReal)) with hXdef
  have hev : Measurable fun p : BrownianPath d × ℝ => p.1 p.2.toNNReal := by fun_prop
  have hXm : ∀ j, Measurable (X j) := fun j =>
    ((((continuous_mollDens ν' (hε0 j)).measurable.comp hev).ennreal_ofReal).mul
      ((hg.measurable.comp hev).ennreal_ofReal)).lintegral_prod_right'
  have hXeq : ∀ j ω, X j ω = ∫⁻ t, ENNReal.ofReal ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t)
      ∂clockMeasure (fun u => ENNReal.ofReal (clockApprox ν' (ε j) ω u)) := fun j ω =>
    (lintegral_clockMeasure_indicator_clockApprox (hε0 j) ω ha hg.measurable).symm
  obtain ⟨B, hBfin, hB⟩ := exists_lintegral_sq_clockApprox_le hd hA0 hdec hda' b.toNNReal
  have hX2 : ∀ j, ∫⁻ ω, X j ω ^ 2 ∂(bm x) ≤ ENNReal.ofReal Bg ^ 2 * B := by
    intro j
    have hpt : ∀ ω, X j ω ≤ ENNReal.ofReal Bg * ENNReal.ofReal (clockApprox ν' (ε j) ω b.toNNReal) := by
      intro ω
      rw [ofReal_clockApprox ν' (hε0 j), Real.coe_toNNReal _ (ha.trans hab.le), ← lintegral_const_mul]
      · calc X j ω ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal Bg * ENNReal.ofReal (mollDens ν' (ε j) (ω t.toNNReal)) := by
              refine lintegral_mono fun t => ?_
              rw [mul_comm]; gcongr; exact hBg _
          _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_left ha)
      · exact (((continuous_mollDens ν' (hε0 j)).comp (ω.continuous.comp continuous_real_toNNReal)).measurable).ennreal_ofReal
    calc ∫⁻ ω, X j ω ^ 2 ∂(bm x) ≤ ∫⁻ ω, ENNReal.ofReal Bg ^ 2 * ENNReal.ofReal (clockApprox ν' (ε j) ω b.toNNReal) ^ 2
          ∂(bm x) := lintegral_mono fun ω => by rw [← mul_pow]; gcongr; exact hpt ω
      _ = ENNReal.ofReal Bg ^ 2 * ∫⁻ ω, ENNReal.ofReal (clockApprox ν' (ε j) ω b.toNNReal) ^ 2 ∂(bm x) :=
          lintegral_const_mul _ ((measurable_clockApprox_path ν' (hε0 j) _).ennreal_ofReal.pow_const 2)
      _ ≤ _ := by gcongr; exact hB _ (hε0 j) x
  have hlim : ∀ᵐ ω ∂(bm x), Tendsto (fun j => X j ω) atTop (𝓝 (∫⁻ t, ENNReal.ofReal
      ((Ioc a b).indicator (fun t => g (ω t.toNNReal)) t) ∂clockMeasure (pcafClock ν' ω))) := by
    filter_upwards [ae_clockExists hd hMk hOcc hG hν' x] with ω hω
    simp_rw [hXeq]
    exact tendsto_lintegral_clockMeasure hω (hg.comp (ω.continuous.comp continuous_real_toNNReal)) (fun t => hg0 _) hab
  -- the right sides
  set k : Euc d → ℝ≥0∞ := fun y => ENNReal.ofReal (g y) * heatTime a b x y with hkdef
  have hkm : Measurable k := hg.measurable.ennreal_ofReal.mul (by
    unfold heatTime
    exact ((measurable_heat_uncurry x).comp measurable_swap).ennreal_ofReal.lintegral_prod_right')
  set α : ℝ := (a' + d - 2) / 2 with hα
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hαa : α < a' := by rw [hα]; linarith
  obtain ⟨Cb, hCb0, hCb⟩ := exists_heatTime_le (d := d) (α := α) (by rw [hα]; linarith) (by rw [hα]; linarith) b
  have hkb : ∀ y, y ≠ x → k y ≤ ENNReal.ofReal (Bg * Cb * ‖x - y‖ ^ (-α)) := by
    intro y hy
    rw [mul_assoc, ENNReal.ofReal_mul hBg0]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hBg y)) (hCb a ha x y hy.symm)
  have hkf : ∀ y, y ≠ x → k y ≠ ⊤ := fun y hy => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkb y hy)
  have hkc : ∀ y, y ≠ x → ContinuousAt k y := by
    intro y hy
    have h1 : ContinuousAt (fun y => ENNReal.ofReal (g y)) y := (ENNReal.continuous_ofReal.comp hg).continuousAt
    have h2 : ContinuousAt (heatTime a b x) y := continuousAt_heatTime (by omega) ha (Ne.symm hy)
    exact ENNReal.Tendsto.mul h1 (Or.inr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCb a ha x y hy.symm))) h2
      (Or.inr ENNReal.ofReal_ne_top)
  have hkR : ∀ y, y ∉ ball (0 : Euc d) r → k y = 0 := fun y hy => by simp [hkdef, hgs y hy]
  have hL : Tendsto (fun j => ∫⁻ ω, X j ω ∂(bm x)) atTop (𝓝 (∫⁻ y, k y ∂ν')) := by
    have e : ∀ j, ∫⁻ ω, X j ω ∂(bm x) = ∫⁻ y, k y ∂(mollMeas ν' (ε j)) := fun j => by
      simp_rw [hXeq]
      exact lintegral_clockApprox_eq_heatTime (hε0 j) x ha hg.measurable
    simp_rw [e]
    exact tendsto_lintegral_mollMeas hd hda' hA0 hdec hkm hkc hkf (by positivity) hα0 hαa hkb hkR
  have hstep := lintegral_eq_of_tendsto_of_sq_le hXm hlim
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hBfin) hX2 hL
  rw [hstep, hν'def, setLIntegral_eq_of_support_subset]
  intro y hy
  by_contra hyb
  exact hy (hkR y fun h => hyb (ball_subset_ball (by linarith) h))

end LBMHigherDim.PCAF
