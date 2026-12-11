import ParameterizedWalk.Brownian.ExitTimes
import ParameterizedWalk.Coupling.ChainConvergence
import ParameterizedWalk.Coupling.StepCount

/-!
# The number of steps of the continuous chain (Paper Lemma 7.C)

Blueprint W4 §7, Lemma 7.C.

* `lintegral_exitLaw_norm_sub_sq`: `E_x ‖B_T - a‖² = ‖x - a‖² + ρ² - ‖x - γ‖²` for the exit time `T` from `B_ρ(γ)`, by Dynkin's formula; this replaces the martingale in the blueprint's proof of (7.16);
* `ae_exitLaw_norm_sub_eq`: the exit position is on the sphere;
* `lintegral_stopIndex_bmChain_le`, `lintegral_iSup_stepCount_le`: Paper Lemma 7.C(a), (7.16);
* `measure_exists_small_clock_le`: Paper Lemma 7.C(b), (7.17); `exists_clock_small`: `p(r) → 0`, from blueprint (C5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Laplacian
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

lemma lintegral_exitLaw_fst {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {W : Set (Euc d)} (hW : IsOpen W)
    (x : Euc d) {g : Euc d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y.1 ∂exitLaw A W x = ∫⁻ ω, g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) ∂euclideanWienerLaw d := by
  have hgf : Measurable fun y : ChainState d => g y.1 := hg.comp measurable_fst
  rw [exitLaw, lintegral_map hgf (measurable_ballVal hA hW)]
  have hm : Measurable fun f : BrownianPath d => g (ballVal A W f).1 := hgf.comp (measurable_ballVal hA hW)
  rw [lintegral_bmLaw x hm]
  rfl

/-- The exit position from a ball, from an interior point, is on the sphere. -/
theorem ae_exitLaw_norm_sub_eq (hd : 1 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {γ x : Euc d} {ρ : ℝ}
    (hx : x ∈ ball γ ρ) : ∀ᵐ y ∂exitLaw A (ball γ ρ) x, ‖y.1 - γ‖ = ρ := by
  have hset : MeasurableSet {y : ChainState d | ‖y.1 - γ‖ = ρ} :=
    (measurableSet_singleton ρ).preimage ((measurable_fst.sub measurable_const).norm)
  refine (ae_map_iff (measurable_ballVal hA isOpen_ball).aemeasurable hset).mpr ?_
  have hset' : MeasurableSet {f : BrownianPath d | ‖(ballVal A (ball γ ρ) f).1 - γ‖ = ρ} := (measurable_ballVal hA isOpen_ball) hset
  refine (ae_map_iff (measurable_startAt x).aemeasurable hset').mpr ?_
  filter_upwards [ae_startAt_exit_mem_frontier hd isOpen_ball isBounded_ball hx] with ω hω
  have := frontier_ball_subset_sphere hω
  rw [mem_sphere, dist_eq_norm] at this
  exact this

/-- **The energy of the exit position**, by Dynkin's formula: `E_x ‖B_T - a‖² = ‖x - a‖² + ρ² - ‖x - γ‖²`, for `T` the exit time from `B_ρ(γ)`. -/
theorem lintegral_exitLaw_norm_sub_sq (hd : 1 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {γ x : Euc d} {ρ : ℝ}
    (hx : x ∈ ball γ ρ) (a : Euc d) :
    ∫⁻ y, ENNReal.ofReal (‖y.1 - a‖ ^ 2) ∂exitLaw A (ball γ ρ) x = ENNReal.ofReal (‖x - a‖ ^ 2 + ρ ^ 2 - ‖x - γ‖ ^ 2) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hg : Measurable fun z : Euc d => ENNReal.ofReal (‖z - a‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (((measurable_id.sub measurable_const).norm).pow_const 2)
  rw [lintegral_exitLaw_fst hA isOpen_ball x hg]
  have hC : ContDiff ℝ 2 fun z : Euc d => ‖z - a‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hdyn := dynkin_formula_exit_top (U := ball γ ρ) (W := univ) (φ := fun z : Euc d => ‖z - a‖ ^ 2) hd isOpen_ball isBounded_ball isOpen_univ
    (subset_univ _) hC.contDiffOn hx
  -- the time integral
  have hti : ∀ ω : BrownianPath d, timeIntegral (fun u => Δ (fun z : Euc d => ‖z - a‖ ^ 2) (startAt x ω u)) (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal =
      2 * d * (pathExitTime (ball γ ρ) (startAt x ω)).toReal := by
    intro ω
    have : (fun u => Δ (fun z : Euc d => ‖z - a‖ ^ 2) (startAt x ω u)) = fun _ => 2 * (d : ℝ) := by
      funext u
      exact laplacian_norm_sub_sq a _
    rw [this, timeIntegral_const]
    rfl
  simp only [hti] at hdyn
  rw [integral_const_mul, integral_toReal_pathExitTime_ball hd hx] at hdyn
  have hval : ∫ ω, ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - a‖ ^ 2 ∂euclideanWienerLaw d =
      ‖x - a‖ ^ 2 + ρ ^ 2 - ‖x - γ‖ ^ 2 := by
    rw [hdyn]
    field_simp
    ring
  -- integrability: on the sphere the function is bounded
  have hsphere := ae_startAt_exit_mem_frontier hd (U := ball γ ρ) isOpen_ball isBounded_ball hx
  have hbound : ∀ᵐ ω ∂euclideanWienerLaw d, ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - a‖ ^ 2 ≤ (ρ + ‖γ - a‖) ^ 2 := by
    filter_upwards [hsphere] with ω hω
    have hmem := frontier_ball_subset_sphere hω
    rw [mem_sphere, dist_eq_norm] at hmem
    have htri : ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - a‖ ≤ ρ + ‖γ - a‖ := by
      calc _ = ‖(startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - γ) + (γ - a)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - γ‖ + ‖γ - a‖ := norm_add_le _ _
        _ = _ := by rw [hmem]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hmeas : AEStronglyMeasurable (fun ω : BrownianPath d => ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - a‖ ^ 2) (euclideanWienerLaw d) := by
    have hτ := isStoppingTime_pathExitTime (U := ball γ ρ) isOpen_ball x
    have hB : Measurable fun ω : BrownianPath d => startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal :=
      (measurable_startAt_stopping hτ x).mono hτ.measurableSpace_le le_rfl
    exact (((hB.sub measurable_const).norm).pow_const 2).aestronglyMeasurable
  have hint : Integrable (fun ω : BrownianPath d => ‖startAt x ω (pathExitTime (ball γ ρ) (startAt x ω)).toNNReal - a‖ ^ 2) (euclideanWienerLaw d) := by
    refine (integrable_const ((ρ + ‖γ - a‖) ^ 2)).mono' hmeas ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg (by positivity)]
    exact hω
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by positivity)]

/-! ### The chain -/

section Chain

variable {A : BrownianPath d → ℝ≥0 → ℝ≥0} {h : ℝ} {U 𝔊 : Set (Euc d)}

/-- The setting of Paper Lemma 7.C: `𝔊` contains the grid points of `B_{12ρ}(U)`, and the first grid point is `γ = ϖ(z)`, `z ∈ U`. -/
structure ChainSetting (hh : 0 < h) (hd : 0 < d) (U 𝔊 : Set (Euc d)) (z : Euc d) : Prop where
  hz : z ∈ U
  measurable𝔊 : MeasurableSet 𝔊
  grid_mem : ∀ ω ∈ range (gridPoint (d := d) h), (∃ u ∈ U, ‖ω - u‖ < 12 * gridRadius d h) → ω ∈ 𝔊

variable {hh : 0 < h} {hd : 0 < d} {z : Euc d}

lemma ChainSetting.gridRound_mem_thickening (hs : ChainSetting hh hd U 𝔊 z) :
    gridRound h z ∈ Metric.thickening (gridRadius d h) U := by
  have hρ := gridRadius_pos hd hh
  rw [Metric.mem_thickening_iff]
  refine ⟨z, hs.hz, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have := norm_sub_gridRound_le hh z
  linarith

lemma exists_of_mem_thickening {ω : Euc d} {ρ : ℝ} (hω : ω ∈ Metric.thickening ρ U) : ∃ u ∈ U, ‖ω - u‖ < ρ := by
  obtain ⟨u, hu, hlt⟩ := Metric.mem_thickening_iff.mp hω
  exact ⟨u, hu, by rwa [← dist_eq_norm]⟩

lemma ChainSetting.mem_of_thickening (hs : ChainSetting hh hd U 𝔊 z) {ω : Euc d} (hω : ω ∈ range (gridPoint (d := d) h)) {c : ℝ} (hc : c ≤ 12 * gridRadius d h)
    (hclose : ∃ u ∈ U, ‖ω - u‖ < c) : ω ∈ 𝔊 := by
  obtain ⟨u, hu, hlt⟩ := hclose
  exact hs.grid_mem ω hω ⟨u, hu, hlt.trans_le hc⟩

lemma chainOmega_mem_range (γ : Euc d) (hγ : γ ∈ range (gridPoint (d := d) h)) {n : ℕ} (y : Fin n → ChainState d) {k : ℕ} (hk : k ≤ n) :
    chainOmega h γ y k ∈ range (gridPoint (d := d) h) := by
  cases k with
  | zero => exact hγ
  | succ k =>
    have hk' : k < n := by omega
    simp only [chainOmega, hk', ↓reduceDIte]
    exact gridRound_mem_range h _

lemma norm_chainPos_sub_chainOmega_le (hh : 0 < h) (x₀ γ : Euc d) {n : ℕ} (y : Fin n → ChainState d) {k : ℕ} (hk : k < n) :
    ‖chainPos x₀ y (k + 1) - chainOmega h γ y (k + 1)‖ ≤ gridRadius d h / 2 := by
  simp only [chainPos, chainOmega, hk, ↓reduceDIte]
  exact norm_sub_gridRound_le hh _

/-- Almost surely, the steps of the continuous chain stay in their balls. -/
theorem ae_stepOK_bmChain (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t) (hh : 0 < h) (hd : 0 < d) (h𝔊 : MeasurableSet 𝔊)
    {x₀ γ : Euc d} (hz : x₀ ∈ ball γ (gridRadius d h)) (m : ℕ) :
    haveI := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
    haveI := isProbabilityMeasure_exitLaw hA (W := ball γ (gridRadius d h)) isOpen_ball x₀
    ∀ᵐ y ∂chainLaw (exitLaw A (ball γ (gridRadius d h)) x₀) (bmStepKernel A h (gridRadius d h) 𝔊) m,
      ∀ k ≤ m, StepOK (gridRadius d h) h γ x₀ 𝔊 y k := by
  have := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
  have := isProbabilityMeasure_exitLaw hA (W := ball γ (gridRadius d h)) isOpen_ball x₀
  refine ae_stepOK h𝔊 (fun _ => ?_) (fun y hy => ?_) m
  · filter_upwards [ae_exitLaw_norm_sub_eq hd1 hA hz] with y hy
    exact hy.le
  · rw [bmStepKernel_apply_of_mem hA hy]
    have hmem : y.1 ∈ ball (gridRound h y.1) (gridRadius d h) := by
      have := norm_sub_gridRound_le hh y.1
      have hρ := gridRadius_pos hd hh
      rw [mem_ball, dist_eq_norm]
      linarith
    filter_upwards [ae_exitLaw_norm_sub_eq hd1 hA hmem] with y' hy'
    exact hy'.le

/-- **Paper Lemma 7.C(a), (7.16), for the first `m + 1` states of the chain**: `E_z[K ∧ (m + 1)] ≤ c_ρ = 4 (diam U + 2ρ)² / ρ²`. -/
theorem lintegral_stopIndex_bmChain_le (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t) (hs : ChainSetting hh hd U 𝔊 z) (hUb : Bornology.IsBounded U) (m : ℕ) :
    haveI := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
    haveI := isProbabilityMeasure_exitLaw hA (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball z
    ∫⁻ y, (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U) y : ℝ≥0∞)
        ∂chainLaw (exitLaw A (ball (gridRound h z) (gridRadius d h)) z) (bmStepKernel A h (gridRadius d h) 𝔊) m ≤
      ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) := by
  have := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
  have := isProbabilityMeasure_exitLaw hA (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball z
  set ρ := gridRadius d h with hρdef
  have hρ : 0 < ρ := gridRadius_pos hd hh
  set γ := gridRound h z with hγdef
  set S := Metric.thickening ρ U with hSdef
  have hSm : MeasurableSet S := Metric.isOpen_thickening.measurableSet
  have hγS : γ ∈ S := hs.gridRound_mem_thickening
  have hzclose : ‖z - γ‖ ≤ ρ / 2 := norm_sub_gridRound_le hh z
  have hzball : z ∈ ball γ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  let Ψ : Euc d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x - z‖ ^ 2)
  have hΨ : Measurable Ψ := ENNReal.measurable_ofReal.comp (((measurable_id.sub measurable_const).norm).pow_const 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (ρ ^ 2 / 4)
  have hexit : ∀ x γ', x ∈ ball γ' ρ → ‖x - γ'‖ ≤ ρ / 2 → Ψ x + c ≤ ∫⁻ y, Ψ y.1 ∂exitLaw A (ball γ' ρ) x := by
    intro x γ' hx hclose
    rw [lintegral_exitLaw_norm_sub_sq hd1 hA hx z, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ‖x - γ'‖ ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hclose 2
    nlinarith
  have hν : Ψ z + c ≤ ∫⁻ y, Ψ y.1 ∂exitLaw A (ball γ ρ) z := hexit z γ hzball hzclose
  have hP : ∀ y : ChainState d, gridRound h y.1 ∈ S → Ψ y.1 + c ≤ ∫⁻ y', Ψ y'.1 ∂bmStepKernel A h ρ 𝔊 y := by
    intro y hy
    have hmem𝔊 : gridRound h y.1 ∈ 𝔊 :=
      hs.mem_of_thickening (gridRound_mem_range h _) (by linarith) (exists_of_mem_thickening hy)
    rw [bmStepKernel_apply_of_mem hA hmem𝔊]
    have hclose := norm_sub_gridRound_le hh y.1
    exact hexit _ _ (by rw [mem_ball, dist_eq_norm]; linarith) hclose
  have hen := energy_add_mul_lintegral_stopIndex_le (h := h) (γ := γ) (x₀ := z) hSm hγS hΨ (c := c) ENNReal.ofReal_ne_top hν hP m
  -- the bound of the stopped position
  have hstop : ∀ᵐ y ∂chainLaw (exitLaw A (ball γ ρ) z) (bmStepKernel A h ρ 𝔊) m,
      Ψ (chainPos z y (stopIndex h γ S y)) ≤ ENNReal.ofReal ((Metric.diam U + 2 * ρ) ^ 2) := by
    filter_upwards [ae_stepOK_bmChain (x₀ := z) hd1 hA hh hd hs.measurable𝔊 hzball m] with y hy
    have hepos : 0 < stopIndex h γ S y := by
      by_contra hcon
      have h0 : stopIndex h γ S y = 0 := by omega
      have := firstIndex_spec (p := fun k => chainOmega h γ y k ∉ S) (N := m + 1) (by
        change stopIndex h γ S y < m + 1
        omega)
      apply this
      change chainOmega h γ y (stopIndex h γ S y) ∈ S
      rw [h0]
      exact hγS
    obtain ⟨e, he⟩ : ∃ e, stopIndex h γ S y = e + 1 := ⟨stopIndex h γ S y - 1, by omega⟩
    have hle : e ≤ m := by
      have := stopIndex_le h γ S y
      omega
    have hωS : chainOmega h γ y e ∈ S := by
      have hlt : e < firstIndex (fun k => chainOmega h γ y k ∉ S) (m + 1) := by
        change e < stopIndex h γ S y
        omega
      have := not_of_lt_firstIndex hlt
      simpa using this
    have hω𝔊 : chainOmega h γ y e ∈ 𝔊 :=
      hs.mem_of_thickening (chainOmega_mem_range γ (gridRound_mem_range h z) y (by omega)) (by linarith) (exists_of_mem_thickening hωS)
    have hstep := hy e hle hω𝔊
    obtain ⟨u, hu, hlt⟩ := exists_of_mem_thickening hωS
    have hdist : ‖u - z‖ ≤ Metric.diam U := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hUb hu hs.hz
    rw [he]
    have hbound : ‖chainPos z y (e + 1) - z‖ ≤ Metric.diam U + 2 * ρ := by
      calc ‖chainPos z y (e + 1) - z‖ = ‖(chainPos z y (e + 1) - chainOmega h γ y e) + (chainOmega h γ y e - u) + (u - z)‖ := by
            congr 1; abel
        _ ≤ ‖chainPos z y (e + 1) - chainOmega h γ y e‖ + ‖chainOmega h γ y e - u‖ + ‖u - z‖ := norm_add₃_le
        _ ≤ _ := by linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hbound 2)
  have hupper : ∫⁻ y, Ψ (chainPos z y (stopIndex h γ S y)) ∂chainLaw (exitLaw A (ball γ ρ) z) (bmStepKernel A h ρ 𝔊) m ≤
      ENNReal.ofReal ((Metric.diam U + 2 * ρ) ^ 2) := by
    refine (lintegral_mono_ae hstop).trans ?_
    simp
  have hcmul : c * ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw (exitLaw A (ball γ ρ) z) (bmStepKernel A h ρ 𝔊) m ≤
      ENNReal.ofReal ((Metric.diam U + 2 * ρ) ^ 2) :=
    (le_add_self).trans (hen.trans hupper)
  have hcpos : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hcne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ y, (stopIndex h γ S y : ℝ≥0∞) ∂chainLaw (exitLaw A (ball γ ρ) z) (bmStepKernel A h ρ 𝔊) m
      ≤ ENNReal.ofReal ((Metric.diam U + 2 * ρ) ^ 2) / c := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hcpos) (Or.inl hcne), mul_comm]
        exact hcmul
    _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp

/-- `K ≥ 1`. -/
lemma one_le_stopIndex {h : ℝ} {γ : Euc d} {S : Set (Euc d)} (hγ : γ ∈ S) {m : ℕ} (y : Fin (m + 1) → ChainState d) : 1 ≤ stopIndex h γ S y := by
  by_contra hcon
  have h0 : stopIndex h γ S y = 0 := by omega
  have := firstIndex_spec (p := fun k => chainOmega h γ y k ∉ S) (N := m + 1) (by
    change stopIndex h γ S y < m + 1
    omega)
  apply this
  change chainOmega h γ y (stopIndex h γ S y) ∈ S
  rw [h0]
  exact hγ

/-- **Paper Lemma 7.C(b), (7.17)**: if every exit from a grid ball, from the inner half ball, has clock at most `r` with probability at most `p`, then
`P_z[∃ k ≤ K + 1 : T_{k+1} - T_k ≤ r] ≤ (c_ρ + 2) p` (for the steps among the first `m + 1` states of the chain). -/
theorem measure_exists_small_clock_le (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t) (hs : ChainSetting hh hd U 𝔊 z) (hUb : Bornology.IsBounded U)
    {r : ℝ≥0} {p : ℝ≥0∞} (hp : ∀ γ ∈ 𝔊, ∀ x ∈ closedBall γ (gridRadius d h / 2), exitLaw A (ball γ (gridRadius d h)) x {y | y.2 ≤ r} ≤ p) (m : ℕ) :
    haveI := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
    haveI := isProbabilityMeasure_exitLaw hA (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball z
    chainLaw (exitLaw A (ball (gridRound h z) (gridRadius d h)) z) (bmStepKernel A h (gridRadius d h) 𝔊) m
        {y | ∃ k : Fin (m + 1), AllowedStep h (gridRound h z) (Metric.thickening (gridRadius d h) U) y k ∧ (y k).2 ≤ r} ≤
      p * (ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) + 2) := by
  have := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
  have := isProbabilityMeasure_exitLaw hA (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball z
  set ρ := gridRadius d h with hρdef
  have hρ : 0 < ρ := gridRadius_pos hd hh
  set γ := gridRound h z with hγdef
  set S := Metric.thickening ρ U with hSdef
  have hSm : MeasurableSet S := Metric.isOpen_thickening.measurableSet
  have hγS : γ ∈ S := hs.gridRound_mem_thickening
  have hγ𝔊 : γ ∈ 𝔊 := hs.mem_of_thickening (gridRound_mem_range h z) (by linarith) (exists_of_mem_thickening hγS)
  have hzclose : ‖z - γ‖ ≤ ρ / 2 := norm_sub_gridRound_le hh z
  have hzball : z ∈ ball γ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hν : exitLaw A (ball γ ρ) z {y | y.2 ≤ r} ≤ p :=
    hp γ hγ𝔊 z (by rw [mem_closedBall, dist_eq_norm]; exact hzclose)
  have hP : ∀ m, ∀ᵐ y ∂chainLaw (exitLaw A (ball γ ρ) z) (bmStepKernel A h ρ 𝔊) m, AllowedStep h γ S y (m + 1) →
      bmStepKernel A h ρ 𝔊 (y (Fin.last m)) {y' | y'.2 ≤ r} ≤ p := by
    intro m
    filter_upwards [ae_stepOK_bmChain (x₀ := z) hd1 hA hh hd hs.measurable𝔊 hzball m] with y hy hall
    -- the grid points up to `ω_{m+1}`
    have hrange : ∀ k ≤ m + 1, chainOmega h γ y k ∈ range (gridPoint (d := d) h) := fun k hk =>
      chainOmega_mem_range γ (gridRound_mem_range h z) y hk
    have hnext : ∀ k ≤ m, ∀ c : ℝ, c + 3 * ρ / 2 ≤ 12 * ρ → (∃ u ∈ U, ‖chainOmega h γ y k - u‖ < c) → c ≤ 12 * ρ →
        (∃ u ∈ U, ‖chainOmega h γ y (k + 1) - u‖ < c + 3 * ρ / 2) := by
      intro k hk c _ hclose hc
      have hmem : chainOmega h γ y k ∈ 𝔊 := hs.mem_of_thickening (hrange k (by omega)) hc hclose
      exact exists_norm_sub_lt_succ hclose (norm_omega_succ_sub_le (hy k hk hmem)
        (norm_chainPos_sub_chainOmega_le hh z γ y (by omega)))
    have hgood : ∃ u ∈ U, ‖chainOmega h γ y (m + 1) - u‖ < 4 * ρ := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · obtain ⟨u, hu, hlt⟩ := hnext 0 le_rfl ρ (by linarith) (exists_of_mem_thickening hγS) (by linarith)
        exact ⟨u, hu, by linarith⟩
      · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        have hl : chainOmega h γ y l ∈ S := hall l (by omega)
        have h₁ := hnext l (by omega) ρ (by linarith) (exists_of_mem_thickening hl) (by linarith)
        have h₂ := hnext (l + 1) le_rfl (ρ + 3 * ρ / 2) (by linarith) h₁ (by linarith)
        obtain ⟨u, hu, hlt⟩ := h₂
        exact ⟨u, hu, by linarith⟩
    have hmem : chainOmega h γ y (m + 1) ∈ 𝔊 := hs.mem_of_thickening (hrange _ le_rfl) (by linarith) hgood
    rw [chainOmega_last] at hmem
    rw [bmStepKernel_apply_of_mem hA hmem]
    exact hp _ hmem _ (by
      rw [mem_closedBall, dist_eq_norm]
      exact norm_sub_gridRound_le hh _)
  refine (measure_exists_small_le hSm hν hP m).trans ?_
  gcongr
  exact lintegral_stopIndex_bmChain_le hd1 hA hs hUb m

/-- Paper Lemma 7.C(b): `p(r) → 0` as `r → 0`, from blueprint (C5) (Paper Cor 9.13), as the grid is finite. -/
theorem exists_clock_small {𝔊 : Set (Euc d)} (h𝔊 : 𝔊.Finite) {ρ : ℝ}
    (hC5 : ∀ γ ∈ 𝔊, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ≥0, 0 < r ∧ ∀ x ∈ closedBall γ (ρ / 2), exitLaw A (ball γ ρ) x {y | y.2 ≤ r} ≤ ε)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ γ ∈ 𝔊, ∀ x ∈ closedBall γ (ρ / 2), exitLaw A (ball γ ρ) x {y | y.2 ≤ r} ≤ ε := by
  induction 𝔊, h𝔊 using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun γ hγ => absurd hγ (notMem_empty γ)⟩
  | @insert γ₀ s _ _ ih =>
    obtain ⟨r₁, hr₁, h₁⟩ := ih fun γ hγ => hC5 γ (mem_insert_of_mem _ hγ)
    obtain ⟨r₂, hr₂, h₂⟩ := hC5 γ₀ (mem_insert _ _) ε hε
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun γ hγ x hx => ?_⟩
    have hsub : ∀ r' : ℝ≥0, min r₁ r₂ ≤ r' → {y : ChainState d | y.2 ≤ min r₁ r₂} ⊆ {y | y.2 ≤ r'} :=
      fun r' hr y hy => le_trans hy hr
    rcases mem_insert_iff.mp hγ with rfl | hγs
    · exact (measure_mono (hsub _ (min_le_right _ _))).trans (h₂ x hx)
    · exact (measure_mono (hsub _ (min_le_left _ _))).trans (h₁ γ hγs x hx)

/-! ### The path-level statements -/

lemma firstIndex_le_succ (p : ℕ → Prop) (N : ℕ) : firstIndex p N ≤ firstIndex p (N + 1) := by
  rw [firstIndex]
  have := firstIndex_le p N
  split_ifs <;> omega

/-- The states of the chain do not depend on the length of the tuple. -/
lemma bmChainTuple_succ_castSucc (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (m : ℕ) (f : BrownianPath d)
    (i : Fin (m + 2)) : bmChainTuple A W h ρ 𝔊 (m + 1) f i.castSucc = bmChainTuple A W h ρ 𝔊 m f i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma chainOmega_bmChainTuple_succ (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (γ : Euc d) (m : ℕ) (f : BrownianPath d)
    {k : ℕ} (hk : k ≤ m + 2) :
    chainOmega h γ (bmChainTuple A W h ρ 𝔊 (m + 1) f) k = chainOmega h γ (bmChainTuple A W h ρ 𝔊 m f) k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h₁ : k < m + 3 := by omega
    have h₂ : k < m + 2 := by omega
    simp only [chainOmega, h₁, h₂, ↓reduceDIte]
    have : (⟨k, h₁⟩ : Fin (m + 3)) = (⟨k, h₂⟩ : Fin (m + 2)).castSucc := rfl
    rw [this, bmChainTuple_succ_castSucc]

lemma stopIndex_bmChainTuple_mono (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (h ρ : ℝ) (𝔊 S : Set (Euc d)) (γ : Euc d) (f : BrownianPath d) :
    Monotone fun m => stopIndex h γ S (bmChainTuple A W h ρ 𝔊 m f) := by
  refine monotone_nat_of_le_succ fun m => ?_
  have hcongr : stopIndex h γ S (bmChainTuple A W h ρ 𝔊 m f) =
      firstIndex (fun k => chainOmega h γ (bmChainTuple A W h ρ 𝔊 (m + 1) f) k ∉ S) (m + 2) :=
    firstIndex_congr fun k hk => by rw [chainOmega_bmChainTuple_succ A W h ρ 𝔊 γ m f (by omega)]
  rw [hcongr]
  exact firstIndex_le_succ _ _

/-- The chain variable `K ∧ (m + 1)` is at most `K ∧ (m + 2)`, the stop index of the first `m + 2` states. -/
lemma chainStepCount_le_stopIndex (h : ℝ) (γ : Euc d) (S : Set (Euc d)) {m : ℕ} (y : Fin (m + 2) → ChainState d) :
    chainStepCount h γ S y ≤ stopIndex h γ S y :=
  firstIndex_le_succ _ _

variable {hh : 0 < h} {hd : 0 < d} {z : Euc d}

/-- **Paper Lemma 7.C(a), (7.16), on path space**, truncated: `E_z[K ∧ (m + 2)] ≤ c_ρ`, under `P_z`. -/
theorem lintegral_stopIndex_bmLaw_le (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (hs : ChainSetting hh hd U 𝔊 z)
    (hUb : Bornology.IsBounded U) (m : ℕ) :
    ∫⁻ f, (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
        (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) : ℝ≥0∞) ∂bmLaw z ≤
      ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) := by
  have := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
  have := isProbabilityMeasure_exitLaw hA (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball z
  have htuple : Measurable (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m) :=
    measurable_chainCons.comp ((measurable_ballVal hA isOpen_ball).prodMk
      ((measurable_stepTuple (measurable_gridVal hA h _ 𝔊) (measurable_gridShift h _ 𝔊) m).comp (measurable_ballShift isOpen_ball)))
  have hg : Measurable fun y : Fin (m + 2) → ChainState d =>
      (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U) y : ℝ≥0∞) :=
    measurable_natCast_ennreal.comp (measurable_stopIndex h _ Metric.isOpen_thickening.measurableSet)
  have hmap := map_bmChain_eq_chainLaw hd1 hA hadapted (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball isBounded_ball h (gridRadius d h) 𝔊 z m
  have heq : ∫⁻ f, (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
      (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) : ℝ≥0∞) ∂bmLaw z =
      ∫⁻ y, (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U) y : ℝ≥0∞)
        ∂chainLaw (exitLaw A (ball (gridRound h z) (gridRadius d h)) z) (bmStepKernel A h (gridRadius d h) 𝔊) (m + 1) := by
    rw [exitLaw, ← hmap, lintegral_map hg htuple]
  rw [heq]
  exact lintegral_stopIndex_bmChain_le hd1 hA hs hUb (m + 1)

/-- **Paper Lemma 7.C(a), (7.16)**: for `K = ⨆_m K ∧ (m + 2)`, `1 ≤ K`, `E_z[K] ≤ c_ρ`, hence `K < ∞` almost surely. -/
theorem bmStepIndex_spec (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (hs : ChainSetting hh hd U 𝔊 z)
    (hUb : Bornology.IsBounded U) :
    let K := fun f : BrownianPath d => ⨆ m, (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
      (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) : ℝ≥0∞)
    (∀ f, 1 ≤ K f) ∧ ∫⁻ f, K f ∂bmLaw z ≤ ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) ∧
      ∀ᵐ f ∂bmLaw z, K f ≠ ⊤ := by
  intro K
  have hmeas : ∀ m, Measurable fun f : BrownianPath d => (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
      (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) : ℝ≥0∞) := fun m =>
    measurable_natCast_ennreal.comp ((measurable_stopIndex h _ Metric.isOpen_thickening.measurableSet).comp
      (measurable_chainCons.comp ((measurable_ballVal hA isOpen_ball).prodMk
        ((measurable_stepTuple (measurable_gridVal hA h _ 𝔊) (measurable_gridShift h _ 𝔊) m).comp (measurable_ballShift isOpen_ball)))))
  have hmono : Monotone fun m => fun f : BrownianPath d => (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
      (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) : ℝ≥0∞) := fun a b hab f =>
    Nat.mono_cast (stopIndex_bmChainTuple_mono A _ h _ 𝔊 _ _ f hab)
  have hint : ∫⁻ f, K f ∂bmLaw z ≤ ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) := by
    rw [lintegral_iSup hmeas hmono]
    exact iSup_le fun m => lintegral_stopIndex_bmLaw_le hd1 hA hadapted hs hUb m
  refine ⟨fun f => ?_, hint, ?_⟩
  · refine le_trans ?_ (le_iSup _ 0)
    exact_mod_cast one_le_stopIndex hs.gridRound_mem_thickening _
  · exact ae_lt_top' (AEMeasurable.iSup fun m => (hmeas m).aemeasurable) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hint) |>.mono fun f hf => hf.ne

/-- **`P_z[K > m] ≤ c_ρ / (m + 1)`**, in the form used in the proof of Theorem 7.1: the chain variable `K ∧ (m + 1)` equals `m + 1` with probability at most `c_ρ / (m + 1)`. -/
theorem mul_measure_chainStepCount_eq_le (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (hs : ChainSetting hh hd U 𝔊 z)
    (hUb : Bornology.IsBounded U) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ≥0∞) * bmLaw z {f | chainStepCount h (gridRound h z) (Metric.thickening (gridRadius d h) U)
        (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) = m + 1} ≤
      ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) := by
  have hmeas : Measurable fun f : BrownianPath d => (stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
      (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) : ℝ≥0∞) :=
    measurable_natCast_ennreal.comp ((measurable_stopIndex h _ Metric.isOpen_thickening.measurableSet).comp
      (measurable_chainCons.comp ((measurable_ballVal hA isOpen_ball).prodMk
        ((measurable_stepTuple (measurable_gridVal hA h _ 𝔊) (measurable_gridShift h _ 𝔊) m).comp (measurable_ballShift isOpen_ball)))))
  refine le_trans ?_ (lintegral_stopIndex_bmLaw_le hd1 hA hadapted hs hUb m)
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hmeas.aemeasurable ((m + 1 : ℕ) : ℝ≥0∞))
  refine mul_le_mul_right (measure_mono ?_) _
  intro f hf
  have hle := chainStepCount_le_stopIndex h (gridRound h z) (Metric.thickening (gridRadius d h) U)
    (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f)
  rw [show chainStepCount h (gridRound h z) (Metric.thickening (gridRadius d h) U)
    (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) = m + 1 from hf] at hle
  exact Nat.mono_cast (α := ℝ≥0∞) hle

/-- **Paper Lemma 7.C(b), (7.17), on path space**: under `P_z`, the probability that one of the steps `k ≤ K + 1` (among the first `m + 2` states) has a clock at most `r` is at most `(c_ρ + 2) p`. -/
theorem measure_exists_small_clock_bmLaw_le (hd1 : 1 ≤ d) (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (hs : ChainSetting hh hd U 𝔊 z)
    (hUb : Bornology.IsBounded U) {r : ℝ≥0} {p : ℝ≥0∞}
    (hp : ∀ γ ∈ 𝔊, ∀ x ∈ closedBall γ (gridRadius d h / 2), exitLaw A (ball γ (gridRadius d h)) x {y | y.2 ≤ r} ≤ p) (m : ℕ) :
    bmLaw z {f | ∃ k : Fin (m + 2), AllowedStep h (gridRound h z) (Metric.thickening (gridRadius d h) U)
        (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f) k ∧
        (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m f k).2 ≤ r} ≤
      p * (ENNReal.ofReal (4 * (Metric.diam U + 2 * gridRadius d h) ^ 2 / gridRadius d h ^ 2) + 2) := by
  have := isMarkovKernel_bmStepKernel hA h (gridRadius d h) 𝔊
  have := isProbabilityMeasure_exitLaw hA (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball z
  have htuple : Measurable (bmChainTuple A (ball (gridRound h z) (gridRadius d h)) h (gridRadius d h) 𝔊 m) :=
    measurable_chainCons.comp ((measurable_ballVal hA isOpen_ball).prodMk
      ((measurable_stepTuple (measurable_gridVal hA h _ 𝔊) (measurable_gridShift h _ 𝔊) m).comp (measurable_ballShift isOpen_ball)))
  have hset : MeasurableSet {y : Fin (m + 2) → ChainState d | ∃ k : Fin (m + 2), AllowedStep h (gridRound h z) (Metric.thickening (gridRadius d h) U) y k ∧ (y k).2 ≤ r} := by
    have : {y : Fin (m + 2) → ChainState d | ∃ k : Fin (m + 2), AllowedStep h (gridRound h z) (Metric.thickening (gridRadius d h) U) y k ∧ (y k).2 ≤ r} =
        ⋃ k : Fin (m + 2), {y | AllowedStep h (gridRound h z) (Metric.thickening (gridRadius d h) U) y k} ∩ {y | (y k).2 ≤ r} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iUnion fun k => (measurableSet_allowedStep h _ Metric.isOpen_thickening.measurableSet k).inter
      (measurableSet_le (measurable_snd.comp (measurable_pi_apply k)) measurable_const)
  have hmap := map_bmChain_eq_chainLaw hd1 hA hadapted (W := ball (gridRound h z) (gridRadius d h)) isOpen_ball isBounded_ball h (gridRadius d h) 𝔊 z m
  have := measure_exists_small_clock_le hd1 hA hs hUb hp (m + 1)
  rw [exitLaw, ← hmap, Measure.map_apply htuple hset] at this
  exact this

end Chain

end ParameterizedWalk
