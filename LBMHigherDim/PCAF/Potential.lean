import LBMHigherDim.PCAF.Kato
import LBMHigherDim.PCAF.Inputs
import GMCTilings.Clock.Energy
import GMCTilings.Clock.RevuzApprox

/-!
# Potentials of Kato-class measures and of their mollifications (blueprint L2, Lemmas L2.7, L2.9)

`mollMeas ν ε = (ν * ρ_ε)(y) dy` (GMCTilings' `mollDens`, radius `ε`), `greenMoll R ε x w = ∫ G_R(x,y) ρ_ε(y−w) dy`, so that
`g_R[ν * ρ_ε](x) = ∫ greenMoll R ε x w ν(dw)` (`greenPot_mollMeas`).

* `exists_greenPot_le` (Lemma L2.7(i) + L2.9(a)): `g_R[ν]` and `g_R[ν * ρ_ε]`, `ε ∈ (0,1]`, are bounded by one constant;
* `exists_greenPot_moll_rate` (Lemma L2.9(c)): `|g_R[ν * ρ_ε] − g_R[ν]| ≤ C ε^c`, uniformly in `x`, as two one-sided
  `ℝ≥0∞` bounds.
The Green function enters only through `GreenBallFacts d` (Lemma L2.6(a)–(c)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- The mollified measure `(ν * ρ_ε)(y) dy`. -/
noncomputable def mollMeas (ν : Measure (Euc d)) (ε : ℝ) : Measure (Euc d) :=
  volume.withDensity fun y => ENNReal.ofReal (mollDens ν ε y)

/-- `∫ G_R(x,y) ρ_ε(y − w) dy`. -/
noncomputable def greenMoll (R ε : ℝ) (x w : Euc d) : ℝ≥0∞ :=
  ∫⁻ y, greenBall d R x y * ENNReal.ofReal (mollTest ε w y)

theorem measurable_newtonProfile : Measurable (Copy.newtonProfile d) := by
  unfold Copy.newtonProfile
  by_cases h : d = 2
  · simp only [h, ite_true]
    exact (Real.measurable_log.neg).div_const _
  · simp only [h, ite_false]
    exact (measurable_id.pow_const _).div_const _

theorem measurable_ballGreen (R : ℝ) : Measurable fun p : Euc d × Euc d => Copy.ballGreen d 0 R p.1 p.2 := by
  unfold Copy.ballGreen Copy.fundamentalSolution Copy.ballGreenCorrector
  have h1 : Measurable fun p : Euc d × Euc d => ‖p.1 - p.2‖ ^ 2 := by fun_prop
  have h2 : Measurable fun p : Euc d × Euc d => Copy.ballReflectionSq 0 R p.1 p.2 := by
    unfold Copy.ballReflectionSq; fun_prop
  exact (measurable_newtonProfile.comp h1).sub (measurable_newtonProfile.comp h2)

theorem measurable_greenBall (R : ℝ) : Measurable fun p : Euc d × Euc d => greenBall d R p.1 p.2 := by
  classical
  set S : Set (Euc d × Euc d) := {p | p.1 ∈ ball (0 : Euc d) R ∧ p.2 ∈ ball (0 : Euc d) R} with hSdef
  set D : Set (Euc d × Euc d) := {p | p.1 = p.2} with hDdef
  have hS : MeasurableSet S :=
    (measurableSet_ball.preimage measurable_fst).inter (measurableSet_ball.preimage measurable_snd)
  have hD : MeasurableSet D := measurableSet_diagonal
  have hg : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (2 * Copy.ballGreen d 0 R p.1 p.2) :=
    ((measurable_ballGreen R).const_mul 2).ennreal_ofReal
  have e : (fun p : Euc d × Euc d => greenBall d R p.1 p.2) =
      S.indicator (D.piecewise (fun _ => ⊤) fun p => ENNReal.ofReal (2 * Copy.ballGreen d 0 R p.1 p.2)) := by
    funext p
    by_cases h1 : p ∈ S
    · rw [Set.indicator_of_mem h1]
      have h1' : p.1 ∈ ball (0 : Euc d) R ∧ p.2 ∈ ball (0 : Euc d) R := h1
      by_cases h2 : p ∈ D
      · rw [Set.piecewise_eq_of_mem _ _ _ h2]
        have h2' : p.1 = p.2 := h2
        unfold greenBall
        simp only [h1', h2', and_self, ↓reduceIte]
      · rw [Set.piecewise_eq_of_notMem _ _ _ h2]
        have h2' : ¬ p.1 = p.2 := h2
        unfold greenBall
        simp only [h1', h2', and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem h1]
      have h1' : ¬ (p.1 ∈ ball (0 : Euc d) R ∧ p.2 ∈ ball (0 : Euc d) R) := h1
      unfold greenBall
      simp only [h1', ↓reduceIte]
  rw [e]
  exact (Measurable.piecewise hD measurable_const hg).indicator hS

theorem measurable_greenBall_right (R : ℝ) (x : Euc d) : Measurable (greenBall d R x) := by
  have h : Measurable (Function.uncurry (greenBall d R)) := measurable_greenBall R
  exact h.of_uncurry_left

theorem greenBall_eq_zero_of_not_mem_left {R : ℝ} {x : Euc d} (hx : x ∉ ball (0 : Euc d) R) (y : Euc d) :
    greenBall d R x y = 0 := by
  unfold greenBall; simp [hx]

theorem greenBall_eq_zero_of_not_mem_right {R : ℝ} (x : Euc d) {y : Euc d} (hy : y ∉ ball (0 : Euc d) R) :
    greenBall d R x y = 0 := by
  unfold greenBall; simp [hy]

theorem measurable_greenMoll {R ε : ℝ} (hε : 0 < ε) (x : Euc d) : Measurable fun w => greenMoll R ε x w := by
  have : Measurable fun p : Euc d × Euc d => greenBall d R x p.2 * ENNReal.ofReal (mollTest ε p.1 p.2) :=
    ((measurable_greenBall_right R x).comp measurable_snd).mul (measurable_ofReal_mollTest hε)
  exact this.lintegral_prod_right'

theorem mollTest_translate' {ε : ℝ} (hε : 0 < ε) (w z : Euc d) : mollTest ε w (w + z) = mollTest ε 0 z := by
  rw [mollTest_apply_eq hε, mollTest_apply_eq hε, add_sub_cancel_left, sub_zero]

/-- The mass-one bound for the mollifier (as GMCTilings' `lintegral_mollTest_le`). -/
theorem lintegral_mollTest_mul_le {G : Euc d → ℝ≥0∞} {x₀ : Euc d} {ε : ℝ} (hε : 0 < ε) {M : ℝ≥0∞}
    (hle : ∀ y, ‖y - x₀‖ < ε → G y ≤ M) : ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * G y ≤ M := by
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * M := lintegral_mono fun y => by
        by_cases hy : ‖y - x₀‖ < ε
        · exact mul_le_mul' le_rfl (hle y hy)
        · rw [mollTest_eq_zero hε (not_lt.1 hy)]
          simp
    _ = M := by rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right x₀), lintegral_ofReal_mollTest hε, one_mul]

theorem le_lintegral_mollTest_mul {G : Euc d → ℝ≥0∞} {x₀ : Euc d} {ε : ℝ} (hε : 0 < ε) {M : ℝ≥0∞}
    (hle : ∀ y, ‖y - x₀‖ < ε → M ≤ G y) : M ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * G y := by
  calc M = ∫⁻ y, ENNReal.ofReal (mollTest ε x₀ y) * M := by
        rw [lintegral_mul_const _ (measurable_ofReal_mollTest_right x₀), lintegral_ofReal_mollTest hε, one_mul]
    _ ≤ _ := lintegral_mono fun y => by
        by_cases hy : ‖y - x₀‖ < ε
        · exact mul_le_mul' le_rfl (hle y hy)
        · rw [mollTest_eq_zero hε (not_lt.1 hy)]
          simp

/-- **The mollifier shift**: `∫_S ∫ k(y) ρ_ε(y − w) dy ν(dw) ≤ M` if `∫_S k(w + z) ν(dw) ≤ M` for all `|z| < ε`. -/
theorem lintegral_mollShift_le {ν : Measure (Euc d)} [SFinite ν] {k : Euc d → ℝ≥0∞} (hk : Measurable k)
    {S : Set (Euc d)} {ε : ℝ} (hε : 0 < ε) {M : ℝ≥0∞} (hM : ∀ z : Euc d, ‖z‖ < ε → ∫⁻ w in S, k (w + z) ∂ν ≤ M) :
    ∫⁻ w in S, (∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)) ∂ν ≤ M := by
  have hin : ∀ w : Euc d, ∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y) =
      ∫⁻ z, k (w + z) * ENNReal.ofReal (mollTest ε 0 z) := by
    intro w
    calc ∫⁻ y, k y * ENNReal.ofReal (mollTest ε w y)
        = ∫⁻ z, k (w + z) * ENNReal.ofReal (mollTest ε w (w + z)) :=
          (lintegral_add_left_eq_self (fun y => k y * ENNReal.ofReal (mollTest ε w y)) w).symm
      _ = _ := by simp_rw [mollTest_translate' hε]
  simp_rw [hin]
  have hm : Measurable fun p : Euc d × Euc d => k (p.1 + p.2) * ENNReal.ofReal (mollTest ε 0 p.2) :=
    (hk.comp measurable_add).mul ((measurable_ofReal_mollTest_right 0).comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ z, ∫⁻ w in S, k (w + z) * ENNReal.ofReal (mollTest ε 0 z) ∂ν
      = ∫⁻ z, ENNReal.ofReal (mollTest ε 0 z) * ∫⁻ w in S, k (w + z) ∂ν := by
        refine lintegral_congr fun z => ?_
        have hkz : Measurable fun w : Euc d => k (w + z) := hk.comp (measurable_id.add_const z)
        rw [lintegral_mul_const _ hkz, mul_comm]
    _ ≤ M := lintegral_mollTest_mul_le hε fun z hz => hM z (by simpa using hz)

theorem greenPot_mollMeas {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) (R : ℝ) (x : Euc d) :
    greenPot R (mollMeas ν ε) x = ∫⁻ w, greenMoll R ε x w ∂ν := by
  unfold greenPot mollMeas greenMoll
  have hD : Measurable fun y : Euc d => ENNReal.ofReal (mollDens ν ε y) :=
    (continuous_mollDens ν hε).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hD (measurable_greenBall_right R x)]
  simp only [Pi.mul_apply, ofReal_mollDens ν hε]
  have hm : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (mollTest ε p.2 p.1) * greenBall d R x p.1 :=
    ((measurable_ofReal_mollTest hε).comp measurable_swap).mul ((measurable_greenBall_right R x).comp measurable_fst)
  calc ∫⁻ y, (∫⁻ u, ENNReal.ofReal (mollTest ε u y) ∂ν) * greenBall d R x y
      = ∫⁻ y, ∫⁻ u, ENNReal.ofReal (mollTest ε u y) * greenBall d R x y ∂ν := by
        refine lintegral_congr fun y => ?_
        have hmy : Measurable fun u : Euc d => ENNReal.ofReal (mollTest ε u y) :=
          (measurable_ofReal_mollTest hε).comp (measurable_id.prodMk measurable_const)
        rw [lintegral_mul_const _ hmy]
    _ = ∫⁻ u, (∫⁻ y, ENNReal.ofReal (mollTest ε u y) * greenBall d R x y) ∂ν :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by simp_rw [mul_comm]

/-- `greenMoll R ε x w = 0` unless `w ∈ B̄(0, R+1)` (`ε ≤ 1`). -/
theorem greenMoll_eq_zero {R ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Euc d) {w : Euc d}
    (hw : w ∉ closedBall (0 : Euc d) (R + 1)) : greenMoll R ε x w = 0 := by
  unfold greenMoll
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y - w‖ < ε
  · have : y ∉ ball (0 : Euc d) R := by
      intro hyb
      rw [mem_closedBall, dist_zero_right] at hw
      rw [mem_ball, dist_zero_right] at hyb
      have : ‖w‖ ≤ ‖y‖ + ‖y - w‖ := by
        calc ‖w‖ = ‖y - (y - w)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - w‖ := norm_sub_le _ _
      linarith
    simp [greenBall_eq_zero_of_not_mem_right x this]
  · simp [mollTest_eq_zero hε (not_lt.1 hy)]

theorem volume_singleton_eq_zero (hd : 2 ≤ d) (x : Euc d) : (volume : Measure (Euc d)) {x} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  exact measure_singleton x

theorem greenPot_eq_zero {R : ℝ} {μ : Measure (Euc d)} {x : Euc d} (hx : x ∉ ball (0 : Euc d) R) : greenPot R μ x = 0 := by
  unfold greenPot
  simp [greenBall_eq_zero_of_not_mem_left hx]

/-- The common bound `∫_{B̄(0,R+1)} C_G φ_d(|x'−w|) ν(dw) ≤ M`, `x' ∈ B̄(0,R+1)`. -/
theorem exists_potBound (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R CG : ℝ} (hR : 0 < R) :
    ∃ M : ℝ≥0, ∀ x' ∈ closedBall (0 : Euc d) (R + 1),
      ∫⁻ w in closedBall (0 : Euc d) (R + 1), ENNReal.ofReal (CG * greenProfile d ‖x' - w‖) ∂ν ≤ M := by
  obtain ⟨hloc, a, hda, hpow⟩ := hν
  obtain ⟨C, hC0, hC⟩ := lintegral_ball_greenProfile_le hd hda hpow (R' := R + 1) (r₀ := 2 * R + 3)
    (by linarith) (by linarith)
  refine ⟨(max CG 0).toNNReal * (C * (2 * R + 3) ^ katoExp d a).toNNReal, fun x' hx' => ?_⟩
  have hsub : closedBall (0 : Euc d) (R + 1) ⊆ ball x' (2 * R + 3) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw hx'
    rw [mem_ball, dist_eq_norm]
    calc ‖w - x'‖ ≤ ‖w‖ + ‖x'‖ := norm_sub_le _ _
      _ < 2 * R + 3 := by linarith
  calc ∫⁻ w in closedBall (0 : Euc d) (R + 1), ENNReal.ofReal (CG * greenProfile d ‖x' - w‖) ∂ν
      ≤ ∫⁻ w in ball x' (2 * R + 3), ENNReal.ofReal (max CG 0) * ENNReal.ofReal (greenProfile d ‖x' - w‖) ∂ν := by
        refine (lintegral_mono fun w => ?_).trans (lintegral_mono_set hsub)
        rw [← ENNReal.ofReal_mul (le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (greenProfile_nonneg (norm_nonneg _)))
    _ = ENNReal.ofReal (max CG 0) * ∫⁻ w in ball x' (2 * R + 3), ENNReal.ofReal (greenProfile d ‖x' - w‖) ∂ν :=
        lintegral_const_mul _ (measurable_greenProfile.comp (measurable_const.sub measurable_id).norm).ennreal_ofReal
    _ ≤ ENNReal.ofReal (max CG 0) * ENNReal.ofReal (C * (2 * R + 3) ^ katoExp d a) := by
        gcongr
        exact hC x' hx' _ (by linarith) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_mul]

/-- **Lemmas L2.7(i), L2.9(a)**: `g_R[ν]` and `g_R[ν * ρ_ε]` (`ε ∈ (0,1]`) are bounded by one constant. -/
theorem exists_greenPot_le (hd : 2 ≤ d) (hG : GreenBallFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ}
    (hR : 0 < R) :
    ∃ M : ℝ≥0, (∀ x, greenPot R ν x ≤ M) ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ x, greenPot R (mollMeas ν ε) x ≤ M := by
  obtain ⟨CG, hCG⟩ := (hG R hR).2.1
  obtain ⟨M, hM⟩ := exists_potBound hd hν (CG := CG) hR
  obtain ⟨hloc, a, hda, hpow⟩ := hν
  have ha : 0 < a := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                        linarith
  refine ⟨M, fun x => ?_, fun ε hε hε1 x => ?_⟩
  · by_cases hx : x ∈ ball (0 : Euc d) R
    swap
    · rw [greenPot_eq_zero hx]; exact bot_le
    have hx' : x ∈ closedBall (0 : Euc d) (R + 1) := by
      rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_zero_right]; linarith
    unfold greenPot
    calc ∫⁻ y, greenBall d R x y ∂ν
        ≤ ∫⁻ y, (closedBall (0 : Euc d) (R + 1)).indicator
            (fun y => ENNReal.ofReal (CG * greenProfile d ‖x - y‖)) y ∂ν := by
          refine lintegral_mono_ae ?_
          have h0 : ν {x} = 0 := measure_singleton_eq_zero ha hpow x
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with y hy
          have hyx : x ≠ y := fun h => hy (h ▸ rfl)
          by_cases hyb : y ∈ ball (0 : Euc d) R
          · have : y ∈ closedBall (0 : Euc d) (R + 1) := by
              rw [mem_ball, dist_zero_right] at hyb; rw [mem_closedBall, dist_zero_right]; linarith
            rw [Set.indicator_of_mem this]
            exact hCG x y hyx
          · rw [greenBall_eq_zero_of_not_mem_right x hyb]; exact bot_le
      _ = ∫⁻ y in closedBall (0 : Euc d) (R + 1), ENNReal.ofReal (CG * greenProfile d ‖x - y‖) ∂ν :=
          lintegral_indicator measurableSet_closedBall _
      _ ≤ M := hM x hx'
  · by_cases hx : x ∈ ball (0 : Euc d) R
    swap
    · rw [greenPot_eq_zero hx]; exact bot_le
    rw [greenPot_mollMeas hε]
    have hk : Measurable fun y : Euc d => ENNReal.ofReal (CG * greenProfile d ‖x - y‖) :=
      ((measurable_greenProfile.comp (measurable_const.sub measurable_id).norm).const_mul CG).ennreal_ofReal
    calc ∫⁻ w, greenMoll R ε x w ∂ν = ∫⁻ w in closedBall (0 : Euc d) (R + 1), greenMoll R ε x w ∂ν := by
          rw [← lintegral_indicator measurableSet_closedBall]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ closedBall (0 : Euc d) (R + 1)
          · rw [Set.indicator_of_mem hw]
          · rw [Set.indicator_of_notMem hw, greenMoll_eq_zero hε hε1 x hw]
      _ ≤ ∫⁻ w in closedBall (0 : Euc d) (R + 1),
            (∫⁻ y, ENNReal.ofReal (CG * greenProfile d ‖x - y‖) * ENNReal.ofReal (mollTest ε w y)) ∂ν := by
          refine lintegral_mono fun w => lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_singleton_eq_zero hd x)] with y hy
          have hyx : x ≠ y := fun h => hy (h ▸ rfl)
          gcongr
          by_cases hyb : y ∈ ball (0 : Euc d) R
          · exact hCG x y hyx
          · rw [greenBall_eq_zero_of_not_mem_right x hyb]; exact bot_le
      _ ≤ M := by
          refine lintegral_mollShift_le hk hε fun z hz => ?_
          have hxz : x - z ∈ closedBall (0 : Euc d) (R + 1) := by
            rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_zero_right]
            calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
              _ ≤ R + 1 := by linarith
          have := hM (x - z) hxz
          refine le_of_eq_of_le ?_ this
          refine lintegral_congr fun w => ?_
          congr 3
          abel_nf

/-- `G_R(x,y) ≤ G_R(x,y') + L δ^{-d} |y − y'|` away from `x` (Lemma L2.6(c) in `ℝ≥0∞` form). -/
theorem greenBall_le_add_of_segment (hG : GreenBallFacts d) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x y y' : Euc d, (∀ z ∈ segment ℝ y y', δ ≤ ‖x - z‖) →
      greenBall d R x y ≤ greenBall d R x y' + ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ‖y - y'‖) := by
  obtain ⟨L, hL⟩ := (hG R hR).2.2
  have hfin := (hG R hR).1.1
  refine ⟨max L 0, le_max_right _ _, fun δ hδ hδ1 x y y' hseg => ?_⟩
  have hxy : x ≠ y := fun h => by
    have := hseg y (left_mem_segment ℝ y y'); rw [h, sub_self, norm_zero] at this; linarith
  have hxy' : x ≠ y' := fun h => by
    have := hseg y' (right_mem_segment ℝ y y'); rw [h, sub_self, norm_zero] at this; linarith
  have h1 := hL δ hδ hδ1 x y y' hseg
  have h2 : (greenBall d R x y).toReal ≤ (greenBall d R x y').toReal + max L 0 * δ ^ (-(d : ℝ)) * ‖y - y'‖ := by
    have := (abs_le.mp h1).2
    have hm : L * δ ^ (-(d : ℝ)) * ‖y - y'‖ ≤ max L 0 * δ ^ (-(d : ℝ)) * ‖y - y'‖ := by
      gcongr; exact le_max_left _ _
    linarith
  rw [← ENNReal.ofReal_toReal (hfin x y hxy), ← ENNReal.ofReal_toReal (hfin x y' hxy'),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

/-- The far part of Lemma L2.9(c): for `|w − x| ≥ 2δ`, `ε ≤ δ ≤ 1`, `greenMoll` and `G_R` differ by at most `L δ^{-d} ε`. -/
theorem greenMoll_far {R : ℝ} {L δ ε : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ x y y' : Euc d, (∀ z ∈ segment ℝ y y', δ ≤ ‖x - z‖) →
      greenBall d R x y ≤ greenBall d R x y' + ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ‖y - y'‖))
    (hε : 0 < ε) (hεδ : ε ≤ δ) {x w : Euc d} (hw : 2 * δ ≤ ‖w - x‖) :
    greenMoll R ε x w ≤ greenBall d R x w + ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ε) ∧
      greenBall d R x w ≤ greenMoll R ε x w + ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ε) := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have hseg : ∀ y : Euc d, ‖y - w‖ < ε → ∀ z ∈ segment ℝ w y, δ ≤ ‖x - z‖ := by
    intro y hy z hz
    have hzw : ‖z - w‖ ≤ ‖y - w‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have : a • w + b • y - w = b • (y - w) := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; module
      rw [this, norm_smul, Real.norm_of_nonneg hb]
      have : b ≤ 1 := by linarith
      nlinarith [norm_nonneg (y - w)]
    have : ‖w - x‖ ≤ ‖x - z‖ + ‖z - w‖ := by
      calc ‖w - x‖ = ‖(z - w) + (x - z)‖ := by rw [← norm_neg]; congr 1; abel
        _ ≤ ‖z - w‖ + ‖x - z‖ := norm_add_le _ _
        _ = _ := add_comm _ _
    linarith
  have hc : ∀ y : Euc d, ‖y - w‖ < ε → ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ‖y - w‖) ≤
      ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ε) := fun y hy =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy.le (by positivity))
  have hcomm : greenMoll R ε x w = ∫⁻ y, ENNReal.ofReal (mollTest ε w y) * greenBall d R x y := by
    unfold greenMoll; simp_rw [mul_comm]
  constructor
  · rw [hcomm]
    refine lintegral_mollTest_mul_le hε fun y hy => ?_
    have h1 := hLip x y w (fun z hz => hseg y hy z (segment_symm ℝ y w ▸ hz))
    exact h1.trans (add_le_add le_rfl (hc y hy))
  · rw [hcomm]
    have hm : Measurable fun y => greenBall d R x y := measurable_greenBall_right R x
    calc greenBall d R x w ≤ ∫⁻ y, ENNReal.ofReal (mollTest ε w y) *
          (greenBall d R x y + ENNReal.ofReal (L * δ ^ (-(d : ℝ)) * ε)) := by
          refine le_lintegral_mollTest_mul hε fun y hy => ?_
          have h1 := hLip x w y (hseg y hy)
          rw [← norm_neg, neg_sub] at h1
          exact h1.trans (add_le_add le_rfl (hc y hy))
      _ = _ := by
          simp_rw [mul_add]
          rw [lintegral_add_right _ ((measurable_ofReal_mollTest_right w).mul_const _),
            lintegral_mul_const _ (measurable_ofReal_mollTest_right w), lintegral_ofReal_mollTest hε, one_mul]

/-- The near part: `∫_{B(x,r)} C_G φ_d(|x'−w|) ν(dw) ≤ C_G⁺ C_K r^η` for `x' ∈ B̄(0,R+1)`, `r ≤ 3`. -/
theorem exists_nearBound (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 < R) (CG : ℝ) :
    ∃ (CK η : ℝ), 0 ≤ CK ∧ 0 < η ∧ (∃ a, (d : ℝ) - 2 < a ∧ η = katoExp d a) ∧
      ∀ x' ∈ closedBall (0 : Euc d) (R + 1), ∀ r : ℝ, 0 < r → r ≤ 3 →
        ∫⁻ w in ball x' r, ENNReal.ofReal (CG * greenProfile d ‖x' - w‖) ∂ν ≤
          ENNReal.ofReal (max CG 0 * (CK * r ^ η)) := by
  obtain ⟨hloc, a, hda, hpow⟩ := hν
  obtain ⟨C, hC0, hC⟩ := lintegral_ball_greenProfile_le hd hda hpow (R' := R + 1) (r₀ := 3) (by linarith) (by norm_num)
  refine ⟨C, katoExp d a, hC0, katoExp_pos hda, ⟨a, hda, rfl⟩, fun x' hx' r hr hr3 => ?_⟩
  calc ∫⁻ w in ball x' r, ENNReal.ofReal (CG * greenProfile d ‖x' - w‖) ∂ν
      ≤ ∫⁻ w in ball x' r, ENNReal.ofReal (max CG 0) * ENNReal.ofReal (greenProfile d ‖x' - w‖) ∂ν := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul (le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (greenProfile_nonneg (norm_nonneg _)))
    _ = ENNReal.ofReal (max CG 0) * ∫⁻ w in ball x' r, ENNReal.ofReal (greenProfile d ‖x' - w‖) ∂ν :=
        lintegral_const_mul _ (measurable_greenProfile.comp (measurable_const.sub measurable_id).norm).ennreal_ofReal
    _ ≤ ENNReal.ofReal (max CG 0) * ENNReal.ofReal (C * r ^ katoExp d a) := by
        gcongr; exact hC x' hx' r hr hr3
    _ = _ := (ENNReal.ofReal_mul (le_max_right _ _)).symm

/-- **Lemma L2.9(c)**: `g_R[ν * ρ_ε] ≤ g_R[ν] + C ε^c` and `g_R[ν] ≤ g_R[ν * ρ_ε] + C ε^c`, `ε ∈ (0,1]`, uniformly in `x`. -/
theorem exists_greenPot_moll_rate (hd : 2 ≤ d) (hG : GreenBallFacts d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    {R : ℝ} (hR : 0 < R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ x,
      greenPot R (mollMeas ν ε) x ≤ greenPot R ν x + ENNReal.ofReal (C * ε ^ c) ∧
        greenPot R ν x ≤ greenPot R (mollMeas ν ε) x + ENNReal.ofReal (C * ε ^ c) := by
  obtain ⟨CG, hCG⟩ := (hG R hR).2.1
  obtain ⟨L, hL0, hLip⟩ := greenBall_le_add_of_segment hG hR
  obtain ⟨CK, η, hCK0, hη, -, hnear⟩ := exists_nearBound hd hν hR CG
  obtain ⟨hloc, a, hda, hpow⟩ := hν
  have ha : 0 < a := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                        linarith
  set V : ℝ := (ν (closedBall (0 : Euc d) (R + 1))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVfin : ν (closedBall (0 : Euc d) (R + 1)) ≠ ⊤ := (isCompact_closedBall 0 (R + 1)).measure_lt_top.ne
  set κ : ℝ := min η 1 / ((d : ℝ) + 1) with hκ
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hκ0 : 0 < κ := div_pos (lt_min hη one_pos) hd1
  refine ⟨max CG 0 * (CK * 3 ^ η) + L * V, κ, by positivity, hκ0, fun ε hε hε1 x => ?_⟩
  by_cases hx : x ∈ ball (0 : Euc d) R
  swap
  · rw [greenPot_eq_zero hx, greenPot_eq_zero hx]; simp
  -- the splitting scale `δ = ε^{1/(d+1)}`
  set δ : ℝ := ε ^ (1 / ((d : ℝ) + 1)) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hε _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hεδ : ε ≤ δ := by
    have := Real.rpow_le_rpow_of_exponent_ge hε hε1 (show 1 / ((d : ℝ) + 1) ≤ 1 by
      rw [div_le_one hd1]; have : (0 : ℝ) ≤ d := by positivity
      linarith)
    rwa [Real.rpow_one] at this
  have hx' : x ∈ closedBall (0 : Euc d) (R + 1) := by
    rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_zero_right]; linarith
  set N : Set (Euc d) := ball x (2 * δ) with hN
  set c : ℝ := L * δ ^ (-(d : ℝ)) * ε with hc
  have hc0 : 0 ≤ c := by positivity
  set EN : ℝ≥0∞ := ENNReal.ofReal (max CG 0 * (CK * (3 * δ) ^ η)) with hEN
  have hk : Measurable fun y : Euc d => ENNReal.ofReal (CG * greenProfile d ‖x - y‖) :=
    ((measurable_greenProfile.comp (measurable_const.sub measurable_id).norm).const_mul CG).ennreal_ofReal
  have hGk : ∀ y, x ≠ y → greenBall d R x y ≤ ENNReal.ofReal (CG * greenProfile d ‖x - y‖) := by
    intro y hyx
    by_cases hyb : y ∈ ball (0 : Euc d) R
    · exact hCG x y hyx
    · rw [greenBall_eq_zero_of_not_mem_right x hyb]; exact bot_le
  -- near parts
  have hN1 : ∫⁻ w in N, greenMoll R ε x w ∂ν ≤ EN := by
    calc ∫⁻ w in N, greenMoll R ε x w ∂ν
        ≤ ∫⁻ w in N, (∫⁻ y, ENNReal.ofReal (CG * greenProfile d ‖x - y‖) * ENNReal.ofReal (mollTest ε w y)) ∂ν := by
          refine lintegral_mono fun w => lintegral_mono_ae ?_
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_singleton_eq_zero hd x)] with y hy
          gcongr
          exact hGk y fun h => hy (h ▸ rfl)
      _ ≤ EN := by
          refine lintegral_mollShift_le hk hε fun z hz => ?_
          have hxz : x - z ∈ closedBall (0 : Euc d) (R + 1) := by
            rw [mem_ball, dist_zero_right] at hx; rw [mem_closedBall, dist_zero_right]
            calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
              _ ≤ R + 1 := by linarith
          have hsub : N ⊆ ball (x - z) (3 * δ) := by
            intro w hw
            rw [hN, mem_ball, dist_eq_norm] at hw
            rw [mem_ball, dist_eq_norm]
            calc ‖w - (x - z)‖ = ‖(w - x) + z‖ := by congr 1; abel
              _ ≤ ‖w - x‖ + ‖z‖ := norm_add_le _ _
              _ < 3 * δ := by linarith
          calc ∫⁻ w in N, ENNReal.ofReal (CG * greenProfile d ‖x - (w + z)‖) ∂ν
              ≤ ∫⁻ w in ball (x - z) (3 * δ), ENNReal.ofReal (CG * greenProfile d ‖(x - z) - w‖) ∂ν := by
                refine (lintegral_mono fun w => le_of_eq ?_).trans (lintegral_mono_set hsub)
                congr 4; abel
            _ ≤ EN := hnear (x - z) hxz (3 * δ) (by positivity) (by linarith)
  have hN2 : ∫⁻ w in N, greenBall d R x w ∂ν ≤ EN := by
    have h0 : ν {x} = 0 := measure_singleton_eq_zero ha hpow x
    calc ∫⁻ w in N, greenBall d R x w ∂ν ≤ ∫⁻ w in ball x (3 * δ), ENNReal.ofReal (CG * greenProfile d ‖x - w‖) ∂ν := by
          refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (ball_subset_ball (by linarith)))
          filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0)] with w hw
          exact hGk w fun h => hw (h ▸ rfl)
      _ ≤ EN := hnear x hx' (3 * δ) (by positivity) (by linarith)
  -- far parts
  have hfar : ∀ w ∈ Nᶜ, greenMoll R ε x w ≤ greenBall d R x w + (closedBall (0 : Euc d) (R + 1)).indicator
        (fun _ => ENNReal.ofReal c) w ∧
      greenBall d R x w ≤ greenMoll R ε x w + (closedBall (0 : Euc d) (R + 1)).indicator (fun _ => ENNReal.ofReal c) w := by
    intro w hw
    have hw2 : 2 * δ ≤ ‖w - x‖ := by
      rw [hN, mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hw; exact hw
    by_cases hwB : w ∈ closedBall (0 : Euc d) (R + 1)
    · rw [Set.indicator_of_mem hwB]
      exact greenMoll_far hL0 (hLip δ hδ0 hδ1) hε hεδ hw2
    · rw [Set.indicator_of_notMem hwB, greenMoll_eq_zero hε hε1 x hwB]
      have : w ∉ ball (0 : Euc d) R := fun h => hwB (ball_subset_closedBall
        (ball_subset_ball (by linarith : R ≤ R + 1) h))
      rw [greenBall_eq_zero_of_not_mem_right x this]
      simp
  have hind : ∫⁻ w in Nᶜ, (closedBall (0 : Euc d) (R + 1)).indicator (fun _ => ENNReal.ofReal c) w ∂ν ≤
      ENNReal.ofReal (c * V) := by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, Measure.restrict_apply measurableSet_closedBall,
      ENNReal.ofReal_mul hc0, hV, ENNReal.ofReal_toReal hVfin]
    gcongr
    exact inter_subset_left
  have hindm : Measurable fun w => (closedBall (0 : Euc d) (R + 1)).indicator (fun _ : Euc d => ENNReal.ofReal c) w :=
    measurable_const.indicator measurableSet_closedBall
  have hmG : Measurable fun w => greenBall d R x w := measurable_greenBall_right R x
  have hmM : Measurable fun w => greenMoll R ε x w := measurable_greenMoll hε x
  -- the total error
  have hE : EN + ENNReal.ofReal (c * V) ≤ ENNReal.ofReal ((max CG 0 * (CK * 3 ^ η) + L * V) * ε ^ κ) := by
    rw [hEN, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (3 * δ) ^ η = 3 ^ η * ε ^ (η / ((d : ℝ) + 1)) := by
      rw [Real.mul_rpow (by norm_num) hδ0.le, hδdef, ← Real.rpow_mul hε.le]; congr 2; ring
    have e2 : δ ^ (-(d : ℝ)) * ε = ε ^ (1 / ((d : ℝ) + 1)) := by
      rw [hδdef, ← Real.rpow_mul hε.le, ← Real.rpow_add_one hε.ne']; congr 1; field_simp; ring
    have k1 : ε ^ (η / ((d : ℝ) + 1)) ≤ ε ^ κ :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (div_le_div_of_nonneg_right (min_le_left _ _) hd1.le)
    have k2 : ε ^ (1 / ((d : ℝ) + 1)) ≤ ε ^ κ :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (div_le_div_of_nonneg_right (min_le_right _ _) hd1.le)
    have hc' : c = L * ε ^ (1 / ((d : ℝ) + 1)) := by rw [hc, mul_assoc, e2]
    rw [e1, hc']
    have h3 : (0 : ℝ) ≤ 3 ^ η := by positivity
    have hm0 : 0 ≤ max CG 0 := le_max_right _ _
    have : max CG 0 * (CK * (3 ^ η * ε ^ (η / ((d : ℝ) + 1)))) ≤ max CG 0 * (CK * 3 ^ η) * ε ^ κ := by
      rw [show max CG 0 * (CK * 3 ^ η) * ε ^ κ = max CG 0 * (CK * (3 ^ η * ε ^ κ)) by ring]
      gcongr
    have : L * ε ^ (1 / ((d : ℝ) + 1)) * V ≤ L * V * ε ^ κ := by
      rw [show L * V * ε ^ κ = L * ε ^ κ * V by ring]
      gcongr
    nlinarith
  constructor
  · calc greenPot R (mollMeas ν ε) x = ∫⁻ w in N, greenMoll R ε x w ∂ν + ∫⁻ w in Nᶜ, greenMoll R ε x w ∂ν := by
          rw [greenPot_mollMeas hε, lintegral_add_compl _ measurableSet_ball]
      _ ≤ EN + ∫⁻ w in Nᶜ, (greenBall d R x w + (closedBall (0 : Euc d) (R + 1)).indicator
            (fun _ => ENNReal.ofReal c) w) ∂ν :=
          add_le_add hN1 (setLIntegral_mono (by exact hmG.add hindm) fun w hw => (hfar w hw).1)
      _ ≤ EN + (greenPot R ν x + ENNReal.ofReal (c * V)) := by
          rw [lintegral_add_left hmG]
          exact add_le_add le_rfl (add_le_add (setLIntegral_le_lintegral _ _) hind)
      _ ≤ greenPot R ν x + ENNReal.ofReal ((max CG 0 * (CK * 3 ^ η) + L * V) * ε ^ κ) := by
          rw [show EN + (greenPot R ν x + ENNReal.ofReal (c * V)) = greenPot R ν x + (EN + ENNReal.ofReal (c * V)) by ring]
          gcongr
  · calc greenPot R ν x = ∫⁻ w in N, greenBall d R x w ∂ν + ∫⁻ w in Nᶜ, greenBall d R x w ∂ν := by
          unfold greenPot; rw [lintegral_add_compl _ measurableSet_ball]
      _ ≤ EN + ∫⁻ w in Nᶜ, (greenMoll R ε x w + (closedBall (0 : Euc d) (R + 1)).indicator
            (fun _ => ENNReal.ofReal c) w) ∂ν :=
          add_le_add hN2 (setLIntegral_mono (by exact hmM.add hindm) fun w hw => (hfar w hw).2)
      _ ≤ EN + (greenPot R (mollMeas ν ε) x + ENNReal.ofReal (c * V)) := by
          rw [lintegral_add_left hmM, greenPot_mollMeas hε]
          exact add_le_add le_rfl (add_le_add (setLIntegral_le_lintegral _ _) hind)
      _ ≤ greenPot R (mollMeas ν ε) x + ENNReal.ofReal ((max CG 0 * (CK * 3 ^ η) + L * V) * ε ^ κ) := by
          rw [show EN + (greenPot R (mollMeas ν ε) x + ENNReal.ofReal (c * V)) =
            greenPot R (mollMeas ν ε) x + (EN + ENNReal.ofReal (c * V)) by ring]
          gcongr

end LBMHigherDim.PCAF
