import ParameterizedWalk.Brownian.SpeedTwo
import ParameterizedWalk.Coupling.ChainLimit
import ParameterizedWalk.Frozen.IsRevuzPCAF

/-!
# The first step of the continuous chain

Blueprint W4 §7, *The continuous chain* and *Kernels*. For an open set `W` and a clock `A` (a functional as in `IsRevuzPCAF`), `ballVal A W f` is the
position and the clock of the path `f` at its exit time from `W`, and `ballShift W f` the path after this time. We prove that the first step has the
Markov property (`firstStepMarkov_ball`) by the strong Markov property of `B`, for a clock which is only measurable and adapted.

Since the clock of a path is continuous only almost surely, we use the everywhere measurable version `clockAt` (a limit along dyadic times from the
left, so that it is measurable at the stopping time), which equals `A f t` when `A f` is continuous.

* `bmLaw`, `bmKernel`: the laws `P_x` of `B`;
* `dyadicFloor`, `clockAt`: `clockAt_eq_of_continuous`, `measurable_clockAt`;
* `measurable_clock_stopping`: the clock at a stopping time is measurable for the stopped σ-algebra;
* `gridVal`, `gridShift`: the step of the chain of the blueprint, with the ball determined by `ϖ` of the start;
* `map_bmChain_eq_chainLaw`: the chain `(x_k, T_k - T_{k-1})_{k ≥ 1}` is a Markov chain.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

/-! ### The laws of `B` -/

/-- The law `P_x` of `B` on path space. -/
noncomputable def bmLaw (x : Euc d) : Measure (BrownianPath d) := (euclideanWienerLaw d).map (startAt x)

instance (x : Euc d) : IsProbabilityMeasure (bmLaw x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_startAt x).aemeasurable).mpr inferInstance

lemma lintegral_bmLaw (x : Euc d) {g : BrownianPath d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ f, g f ∂bmLaw x = ∫⁻ ω, g (startAt x ω) ∂euclideanWienerLaw d :=
  lintegral_map hg (measurable_startAt x)

lemma ae_bmLaw_zero (x : Euc d) : ∀ᵐ f ∂bmLaw x, f 0 = x := by
  have hm : MeasurableSet {f : BrownianPath d | f 0 = x} :=
    (continuous_eval_const (0 : ℝ≥0)).measurable (measurableSet_singleton x)
  exact (ae_map_iff (measurable_startAt x).aemeasurable hm).mpr (ae_startAt_zero x)

/-- The laws of `B`, as a kernel on the states of the chain (the time coordinate is ignored). -/
noncomputable def bmKernel (d : ℕ) : Kernel (ChainState d) (BrownianPath d) where
  toFun y := bmLaw y.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have : ∀ y : ChainState d, bmLaw y.1 s = euclideanWienerLaw d {ω | startAt y.1 ω ∈ s} := fun y =>
      Measure.map_apply (measurable_startAt _) hs
    simp only [this]
    have hjoint : Measurable fun p : ChainState d × BrownianPath d => startAt p.1.1 p.2 :=
      measurable_startAt_uncurry.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact measurable_measure_prodMk_left (hjoint hs)

@[simp] lemma bmKernel_apply (y : ChainState d) : bmKernel d y = bmLaw y.1 := rfl

instance : IsMarkovKernel (bmKernel d) := ⟨fun y => by rw [bmKernel_apply]; infer_instance⟩

/-! ### A measurable version of the clock -/

/-- The dyadic approximation from the left of a time. -/
noncomputable def dyadicFloor (k : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊2 ^ k * t⌋₊ : ℝ≥0) / 2 ^ k

lemma dyadicFloor_le (k : ℕ) (t : ℝ≥0) : dyadicFloor k t ≤ t := by
  rw [dyadicFloor, div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (zero_le)

lemma tendsto_dyadicFloor (t : ℝ≥0) : Tendsto (fun k => dyadicFloor k t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hup : ∀ k : ℕ, (t : ℝ) ≤ (dyadicFloor k t : ℝ) + (1 / 2) ^ k := by
    intro k
    have hlt := Nat.lt_floor_add_one (2 ^ k * t)
    have h2 : (0 : ℝ≥0) < 2 ^ k := by positivity
    have hlt' : ((2 : ℝ) ^ k) * t ≤ (⌊2 ^ k * t⌋₊ : ℝ) + 1 := by exact_mod_cast hlt.le
    have h2' : (0 : ℝ) < 2 ^ k := by positivity
    have heq : (dyadicFloor k t : ℝ) = (⌊2 ^ k * t⌋₊ : ℝ) / 2 ^ k := by
      simp [dyadicFloor]
    rw [heq]
    calc (t : ℝ) = (2 ^ k * t) / 2 ^ k := by field_simp
      _ ≤ ((⌊2 ^ k * t⌋₊ : ℝ) + 1) / 2 ^ k := by gcongr
      _ = _ := by rw [add_div, one_div, one_div, inv_pow]
  have hlim : Tendsto (fun k : ℕ => (t : ℝ) - (1 / 2) ^ k) atTop (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k => ?_) (fun k => ?_)
  · have := hup k
    simp only
    linarith
  · exact_mod_cast dyadicFloor_le k t

/-- The everywhere measurable version of `t ↦ A f t`, a limit along dyadic times from the left. -/
noncomputable def clockAt (A : BrownianPath d → ℝ≥0 → ℝ≥0) (f : BrownianPath d) (t : ℝ≥0) : ℝ≥0 :=
  (limsup (fun k => ((A f (dyadicFloor k t) : ℝ≥0) : ℝ≥0∞)) atTop).toNNReal

lemma clockAt_eq_of_continuous {A : BrownianPath d → ℝ≥0 → ℝ≥0} {f : BrownianPath d} (hc : Continuous (A f)) (t : ℝ≥0) :
    clockAt A f t = A f t := by
  have h : Tendsto (fun k => ((A f (dyadicFloor k t) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (A f t)) :=
    ENNReal.tendsto_coe.mpr ((hc.tendsto t).comp (tendsto_dyadicFloor t))
  rw [clockAt, h.limsup_eq, ENNReal.toNNReal_coe]

lemma measurable_clockAt {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) :
    Measurable fun p : BrownianPath d × ℝ≥0 => clockAt A p.1 p.2 := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.limsup fun k => ?_)
  refine measurable_coe_nnreal_ennreal.comp ?_
  -- a function of `f` and of the integer `⌊2^k t⌋`
  have hN : Measurable fun t : ℝ≥0 => ⌊2 ^ k * t⌋₊ := Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have hΦ : Measurable fun q : BrownianPath d × ℕ => A q.1 ((q.2 : ℝ≥0) / 2 ^ k) :=
    measurable_from_prod_countable_left fun j => hA ((j : ℝ≥0) / 2 ^ k)
  exact hΦ.comp (measurable_fst.prodMk (hN.comp measurable_snd))

/-! ### Measurability at a stopping time -/

/-- The path `f` frozen at time `r`. -/
def freezePath (r : ℝ≥0) (f : BrownianPath d) : BrownianPath d := f.comp ⟨fun t => min t r, by fun_prop⟩

/-- The clock is adapted to the filtration of `B`. -/
lemma measurable_clock_filtration {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (x : Euc d) (r : ℝ≥0) :
    Measurable[speedTwoFiltration d r] fun ω => A (startAt x ω) r := by
  have hstop : Measurable[speedTwoFiltration d r] fun ω : BrownianPath d => freezePath r (startAt x ω) := by
    refine (@ContinuousMap.measurable_iff_eval ℝ≥0 (Euc d) _ _ _ _ _ _ _ _ (BrownianPath d) (speedTwoFiltration d r)
      _).mpr fun t => ?_
    exact measurable_startAt_apply x (min_le_right t r)
  have hcomp := (hA r).comp hstop
  have heq : (fun ω : BrownianPath d => A (startAt x ω) r) = fun ω => A (freezePath r (startAt x ω)) r := by
    funext ω
    refine hadapted r _ _ fun s hs => ?_
    simp [freezePath, min_eq_left hs]
  rw [heq]
  exact hcomp

/-- The clock at the dyadic approximation of a stopping time is measurable for the stopped σ-algebra. -/
lemma measurable_clock_dyadic_stopping {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (x : Euc d)
    {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (speedTwoFiltration d) τ) (k : ℕ) :
    Measurable[hτ.measurableSpace] fun ω => A (startAt x ω) (dyadicFloor k (τ ω).toNNReal) := by
  intro s hs
  rw [IsStoppingTime.measurableSet hτ]
  have hτm : Measurable[hτ.measurableSpace] τ := hτ.measurable
  let N : BrownianPath d → ℕ := fun ω => ⌊2 ^ k * (τ ω).toNNReal⌋₊
  have hNτ : Measurable[hτ.measurableSpace] N :=
    Nat.measurable_floor.comp (measurable_const.mul (ENNReal.measurable_toNNReal.comp hτm))
  refine ⟨?_, fun t => ?_⟩
  · have hset : (fun ω => A (startAt x ω) (dyadicFloor k (τ ω).toNNReal)) ⁻¹' s =
        ⋃ j : ℕ, {ω | N ω = j} ∩ {ω | A (startAt x ω) ((j : ℝ≥0) / 2 ^ k) ∈ s} := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h₁
        exact ⟨N ω, rfl, h₁⟩
      · rintro ⟨j, rfl, h₃⟩
        exact h₃
    rw [hset]
    refine MeasurableSet.iUnion fun j => ?_
    refine MeasurableSet.inter ?_ ?_
    · exact ((IsStoppingTime.measurableSet hτ _).mp (hNτ (measurableSet_singleton j))).1
    · exact le_iSup (⇑(speedTwoFiltration d)) ((j : ℝ≥0) / 2 ^ k) _ (measurable_clock_filtration hA hadapted x _ hs)
  have hNm : ∀ j, MeasurableSet[speedTwoFiltration d t] ({ω | N ω = j} ∩ {ω | τ ω ≤ t}) := by
    intro j
    exact ((IsStoppingTime.measurableSet hτ _).mp (hNτ (measurableSet_singleton j))).2 t
  have hset : ((fun ω => A (startAt x ω) (dyadicFloor k (τ ω).toNNReal)) ⁻¹' s) ∩ {ω | τ ω ≤ t} =
      ⋃ j : ℕ, ({ω | N ω = j} ∩ {ω | τ ω ≤ t}) ∩ {ω | A (startAt x ω) ((j : ℝ≥0) / 2 ^ k) ∈ s} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨N ω, ⟨rfl, h₂⟩, h₁⟩
    · rintro ⟨j, ⟨rfl, h₂⟩, h₃⟩
      exact ⟨h₃, h₂⟩
  suffices hfinal : MeasurableSet[speedTwoFiltration d t]
      (⋃ j : ℕ, ({ω | N ω = j} ∩ {ω | τ ω ≤ t}) ∩ {ω | A (startAt x ω) ((j : ℝ≥0) / 2 ^ k) ∈ s}) by
    rw [← hset] at hfinal
    exact hfinal
  refine MeasurableSet.iUnion fun j => ?_
  by_cases hj : (j : ℝ≥0) / 2 ^ k ≤ t
  · refine (hNm j).inter ?_
    exact (speedTwoFiltration d).mono hj _ (measurable_clock_filtration hA hadapted x _ hs)
  · have hempty : ({ω | N ω = j} ∩ {ω | τ ω ≤ t}) = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      rintro rfl hτt
      apply hj
      have hfin : (τ ω).toNNReal ≤ t := by
        simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (show τ ω ≤ (t : ℝ≥0∞) from hτt)
      calc ((N ω : ℕ) : ℝ≥0) / 2 ^ k = dyadicFloor k (τ ω).toNNReal := rfl
        _ ≤ (τ ω).toNNReal := dyadicFloor_le _ _
        _ ≤ t := hfin
    rw [hempty, empty_inter]
    exact @MeasurableSet.empty _ (speedTwoFiltration d t)

/-- The clock at a stopping time is measurable for the stopped σ-algebra. -/
theorem measurable_clock_stopping {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (x : Euc d)
    {τ : BrownianPath d → ℝ≥0∞} (hτ : IsStoppingTime (speedTwoFiltration d) τ) :
    Measurable[hτ.measurableSpace] fun ω => clockAt A (startAt x ω) (τ ω).toNNReal := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.limsup fun k => ?_)
  exact measurable_coe_nnreal_ennreal.comp (measurable_clock_dyadic_stopping hA hadapted x hτ k)

/-! ### The first step -/

/-- The exit time from `W`, as a finite number (`0` if the path never exits). -/
noncomputable def exitNN (W : Set (Euc d)) (f : BrownianPath d) : ℝ≥0 := (pathExitTime W f).toNNReal

/-- The position and the clock at the exit time from `W`. -/
noncomputable def ballVal (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (f : BrownianPath d) : ChainState d :=
  (f (exitNN W f), clockAt A f (exitNN W f))

/-- The path after the exit time from `W`. -/
noncomputable def ballShift (W : Set (Euc d)) (f : BrownianPath d) : BrownianPath d := shiftPath (exitNN W f) f

lemma measurable_exitNN {W : Set (Euc d)} (hW : IsOpen W) : Measurable (exitNN W) := by
  have h := (isStoppingTime_continuousExitTime (d := d) hW 0).measurable'
  exact ENNReal.measurable_toNNReal.comp h

lemma measurable_eval_joint : Measurable fun p : BrownianPath d × ℝ≥0 => p.1 p.2 := by fun_prop

lemma measurable_shiftPath_joint : Measurable fun p : ℝ≥0 × BrownianPath d => shiftPath p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact measurable_eval_joint.comp (measurable_snd.prodMk (measurable_fst.add measurable_const))

lemma measurable_ballVal {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {W : Set (Euc d)}
    (hW : IsOpen W) : Measurable (ballVal A W) := by
  have he : Measurable (exitNN W) := measurable_exitNN hW
  have hp : Measurable fun f : BrownianPath d => (f, exitNN W f) := measurable_id.prodMk he
  have h₁ : Measurable fun f : BrownianPath d => f (exitNN W f) :=
    Measurable.comp (g := fun p : BrownianPath d × ℝ≥0 => p.1 p.2) measurable_eval_joint hp
  have h₂ : Measurable fun f : BrownianPath d => clockAt A f (exitNN W f) := by
    have h := (measurable_clockAt hA).comp hp
    simpa only [Function.comp_def] using h
  exact Measurable.prodMk h₁ h₂

lemma measurable_ballShift {W : Set (Euc d)} (hW : IsOpen W) : Measurable (ballShift W) :=
  measurable_shiftPath_joint.comp ((measurable_exitNN hW).prodMk measurable_id)

/-- **The first-step Markov property** at the exit time from a bounded open set. -/
theorem firstStepMarkov_ball (hd : 1 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) {W : Set (Euc d)}
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) (x : Euc d) :
    FirstStepMarkov (bmLaw x) (ballVal A W) (ballShift W) (bmKernel d) := by
  intro G hG
  have hτ := isStoppingTime_pathExitTime hW x
  have hτ2 := isStoppingTime_two_mul hτ
  have hms := measurableSpace_two_mul hτ
  have hfin : ∀ᵐ ω ∂euclideanWienerLaw d, pathExitTime W (startAt x ω) ≠ ⊤ := ae_pathExitTime_ne_top hd hWb x
  have hfin2 : ∀ᵐ ω ∂euclideanWienerLaw d, 2 * pathExitTime W (startAt x ω) ≠ ⊤ := by
    filter_upwards [hfin] with ω hω
    exact ENNReal.mul_ne_top (by norm_num) hω
  have hhist : Measurable[hτ2.measurableSpace] fun ω =>
      (ballVal A W (startAt x ω), startAt x ω (exitNN W (startAt x ω))) := by
    rw [← hms]
    have hB := measurable_startAt_stopping hτ x
    exact (hB.prodMk (measurable_clock_stopping hA hadapted x hτ)).prodMk hB
  have hGm : Measurable fun p : (ChainState d × Euc d) × BrownianPath d => G (p.1.1, startAt p.1.2 p.2) :=
    hG.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_startAt_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h := lintegral_history_future hτ2 hfin2 hhist hGm
  simp only [toNNReal_two_mul] at h
  have hLm : Measurable fun f => G (ballVal A W f, ballShift W f) :=
    hG.comp ((measurable_ballVal hA hW).prodMk (measurable_ballShift hW))
  have hinner : ∀ y : ChainState d, ∫⁻ f', G (y, f') ∂bmKernel d y = ∫⁻ ω', G (y, startAt y.1 ω') ∂euclideanWienerLaw d :=
    fun y => lintegral_bmLaw y.1 (hG.comp measurable_prodMk_left)
  have hRm : Measurable fun f => ∫⁻ f', G (ballVal A W f, f') ∂bmKernel d (ballVal A W f) := by
    have := (hG.lintegral_kernel_prod_right' (κ := bmKernel d))
    exact this.comp (measurable_ballVal hA hW)
  rw [lintegral_bmLaw x hLm, lintegral_bmLaw x hRm]
  simp only [hinner]
  simp only [ballShift, shiftPath_startAt]
  exact h

/-! ### The step of the chain -/

/-- The step of the continuous chain: the position and the clock at the exit from the ball `B_ρ(ϖ(f 0))` if `ϖ(f 0)` is in the grid `𝔊`, and the point
`(f 0, 0)` otherwise. -/
noncomputable def gridVal (A : BrownianPath d → ℝ≥0 → ℝ≥0) (h ρ : ℝ) (𝔊 : Set (Euc d)) (f : BrownianPath d) : ChainState d :=
  open Classical in
  if gridRound h (f 0) ∈ 𝔊 then ballVal A (Metric.ball (gridRound h (f 0)) ρ) f else (f 0, 0)

/-- The path after the step of the continuous chain. -/
noncomputable def gridShift (h ρ : ℝ) (𝔊 : Set (Euc d)) (f : BrownianPath d) : BrownianPath d :=
  open Classical in
  if gridRound h (f 0) ∈ 𝔊 then ballShift (Metric.ball (gridRound h (f 0)) ρ) f else f

lemma measurable_eval_const (t : ℝ≥0) : Measurable fun f : BrownianPath d => f t :=
  (continuous_eval_const t).measurable

/-- Measurability of a choice among a countable family, indexed by the grid point. -/
lemma measurable_grid_cases {α : Type*} [MeasurableSpace α] {h : ℝ} {𝔊 : Set (Euc d)} {F : Euc d → BrownianPath d → α}
    (hF : ∀ γ, Measurable (F γ)) {g : BrownianPath d → α} (hg : Measurable g) :
    Measurable fun f => open Classical in if gridRound h (f 0) ∈ 𝔊 then F (gridRound h (f 0)) f else g f := by
  classical
  have hzi : Measurable fun f : BrownianPath d => gridIndex h (f 0) := (measurable_gridIndex h).comp (measurable_eval_const 0)
  have hΦ : Measurable fun q : BrownianPath d × (Fin d → ℤ) =>
      if gridPoint h q.2 ∈ 𝔊 then F (gridPoint h q.2) q.1 else g q.1 :=
    measurable_from_prod_countable_left fun z => by
      by_cases hz : gridPoint h z ∈ 𝔊
      · simpa [hz] using hF _
      · simpa [hz] using hg
  exact hΦ.comp (measurable_id.prodMk hzi)

lemma measurable_gridVal {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) (h ρ : ℝ)
    (𝔊 : Set (Euc d)) : Measurable (gridVal A h ρ 𝔊) := by
  have hg : Measurable fun f : BrownianPath d => ((f 0, 0) : ChainState d) :=
    (measurable_eval_const 0).prodMk measurable_const
  exact measurable_grid_cases (F := fun γ => ballVal A (Metric.ball γ ρ)) (fun _ => measurable_ballVal hA Metric.isOpen_ball) hg

lemma measurable_gridShift (h ρ : ℝ) (𝔊 : Set (Euc d)) : Measurable (gridShift h ρ 𝔊) :=
  measurable_grid_cases (F := fun γ => ballShift (Metric.ball γ ρ)) (fun _ => measurable_ballShift Metric.isOpen_ball)
    measurable_id

/-- The first-step Markov property for the step of the continuous chain, from every start. -/
theorem firstStepMarkov_grid (hd : 1 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) (h ρ : ℝ) (𝔊 : Set (Euc d)) (x : Euc d) :
    FirstStepMarkov (bmLaw x) (gridVal A h ρ 𝔊) (gridShift h ρ 𝔊) (bmKernel d) := by
  classical
  intro G hG
  have hx := ae_bmLaw_zero x
  by_cases hγ : gridRound h x ∈ 𝔊
  · have hae₁ : ∀ᵐ f ∂bmLaw x, gridVal A h ρ 𝔊 f = ballVal A (Metric.ball (gridRound h x) ρ) f := by
      filter_upwards [hx] with f hf
      simp [gridVal, hf, hγ]
    have hae₂ : ∀ᵐ f ∂bmLaw x, gridShift h ρ 𝔊 f = ballShift (Metric.ball (gridRound h x) ρ) f := by
      filter_upwards [hx] with f hf
      simp [gridShift, hf, hγ]
    have hM := firstStepMarkov_ball hd hA hadapted (W := Metric.ball (gridRound h x) ρ) Metric.isOpen_ball
      Metric.isBounded_ball x G hG
    calc ∫⁻ f, G (gridVal A h ρ 𝔊 f, gridShift h ρ 𝔊 f) ∂bmLaw x
        = ∫⁻ f, G (ballVal A (Metric.ball (gridRound h x) ρ) f, ballShift (Metric.ball (gridRound h x) ρ) f) ∂bmLaw x :=
          lintegral_congr_ae (by filter_upwards [hae₁, hae₂] with f h₁ h₂; rw [h₁, h₂])
      _ = _ := hM
      _ = _ := lintegral_congr_ae (by filter_upwards [hae₁] with f h₁; rw [h₁])
  · have hae₁ : ∀ᵐ f ∂bmLaw x, gridVal A h ρ 𝔊 f = (x, 0) := by
      filter_upwards [hx] with f hf
      simp [gridVal, hf, hγ]
    have hae₂ : ∀ᵐ f ∂bmLaw x, gridShift h ρ 𝔊 f = f := by
      filter_upwards [hx] with f hf
      simp [gridShift, hf, hγ]
    calc ∫⁻ f, G (gridVal A h ρ 𝔊 f, gridShift h ρ 𝔊 f) ∂bmLaw x
        = ∫⁻ f, G ((x, 0), f) ∂bmLaw x :=
          lintegral_congr_ae (by filter_upwards [hae₁, hae₂] with f h₁ h₂; rw [h₁, h₂])
      _ = ∫⁻ _, ∫⁻ f', G ((x, 0), f') ∂bmLaw x ∂bmLaw x := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = _ := lintegral_congr_ae (by filter_upwards [hae₁] with f h₁; rw [h₁]; rfl)

/-- The kernel `P` of the continuous chain: `P((x, s), ·)` is the law of the position and clock at the exit from `B_ρ(ϖ(x))` under `P_x` if `ϖ(x)` is in the grid,
and the point mass at `(x, 0)` otherwise. -/
noncomputable def bmStepKernel (A : BrownianPath d → ℝ≥0 → ℝ≥0) (h ρ : ℝ) (𝔊 : Set (Euc d)) :
    Kernel (ChainState d) (ChainState d) :=
  (bmKernel d).map (gridVal A h ρ 𝔊)

lemma isMarkovKernel_bmStepKernel {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) (h ρ : ℝ)
    (𝔊 : Set (Euc d)) : IsMarkovKernel (bmStepKernel A h ρ 𝔊) :=
  Kernel.IsMarkovKernel.map _ (measurable_gridVal hA h ρ 𝔊)

lemma bmStepKernel_apply {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) (h ρ : ℝ) (𝔊 : Set (Euc d))
    (y : ChainState d) : bmStepKernel A h ρ 𝔊 y = (bmLaw y.1).map (gridVal A h ρ 𝔊) :=
  Kernel.map_apply _ (measurable_gridVal hA h ρ 𝔊) y

/-- The tuple of the first `m + 2` states of the continuous chain from `z`, whose first ball is `W`: `(x_k, T_k - T_{k-1})_{1 ≤ k ≤ m + 2}`. -/
noncomputable def bmChainTuple (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (h ρ : ℝ) (𝔊 : Set (Euc d)) (m : ℕ)
    (f : BrownianPath d) : Fin (m + 2) → ChainState d :=
  chainCons (ballVal A W f, stepTuple (gridVal A h ρ 𝔊) (gridShift h ρ 𝔊) m (ballShift W f))

/-- The chain of the blueprint is a Markov chain: the law under `P_z` of the first `m + 2` states of the continuous chain whose first ball is `W` is the chain law with
the kernel `P`. -/
theorem map_bmChain_eq_chainLaw (hd : 1 ≤ d) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) {W : Set (Euc d)} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (h ρ : ℝ) (𝔊 : Set (Euc d)) (z : Euc d) (m : ℕ) :
    (bmLaw z).map (bmChainTuple A W h ρ 𝔊 m) =
      chainLaw ((bmLaw z).map (ballVal A W)) (bmStepKernel A h ρ 𝔊) (m + 1) :=
  map_firstStepTuple_eq_chainLaw (measurable_gridVal hA h ρ 𝔊) (measurable_gridShift h ρ 𝔊)
    (measurable_ballVal hA hW) (measurable_ballShift hW) (firstStepMarkov_ball hd hA hadapted hW hWb z)
    (fun y => firstStepMarkov_grid hd hA hadapted h ρ 𝔊 y.1) m

end ParameterizedWalk
