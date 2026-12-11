import ParameterizedWalk.Coupling.BrownianStep
import ParameterizedWalk.Coupling.WalkStep

/-!
# Convergence of the chains (Paper Lemma 7.B)

Blueprint W4 §7, Lemma 7.B with the reading SA#01 of the audit PW-SA: the start selections need only satisfy `sup_{z ∈ U} ‖z^n - z‖ → 0`.

The walks are given by `WalkChainData`: on countable state spaces, with the sets `inV n γ` (`V_n[B_ρ(γ)]`) and `bd n γ` (`∂V_n[B_ρ(γ)]`) and the time meshes `δ n`.

The inputs of the other parts of the project are named hypotheses:
* `ExitLawConvergence`: Paper Prop 6.2, (6.1);
* `BallExitContinuous`: blueprint (C4), Paper Cor 9.12;
* `BallExitAvoidsCuts`: the Poisson kernel argument in the proof of Lemma 7.B (the exit law from an interior point does not charge the cuts `H`).

* `bmStepKernel_apply_of_mem`, `bmStepKernel_apply_of_notMem`, `walkStepKernel_apply_of_active`, `walkStepKernel_apply_of_not_active`: the kernels `P`, `P_n`;
* `forall_eventually_levyProkhorovEDist_chainVariable_le`: Paper Lemma 7.B.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

/-- The law of the position and the clock at the exit from `W`, from `z`: the measure `μ_{W,z}` of blueprint (C4), with the coordinates reordered. -/
noncomputable def exitLaw (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (z : Euc d) : Measure (ChainState d) :=
  (bmLaw z).map (ballVal A W)

lemma isProbabilityMeasure_exitLaw {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {W : Set (Euc d)}
    (hW : IsOpen W) (z : Euc d) : IsProbabilityMeasure (exitLaw A W z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_ballVal hA hW).aemeasurable).mpr inferInstance

/-- Blueprint (C4), Paper Cor 9.12: the exit law from a ball is weakly continuous on the closed ball. -/
def BallExitContinuous (A : BrownianPath d → ℝ≥0 → ℝ≥0) (𝔊 : Set (Euc d)) (ρ : ℝ) : Prop :=
  ∀ γ ∈ 𝔊, ∀ (zs : ℕ → Euc d) (z : Euc d), (∀ᶠ k in atTop, zs k ∈ closedBall γ ρ) → Tendsto zs atTop (𝓝 z) →
    WeakTendsto atTop (fun k => exitLaw A (ball γ ρ) (zs k)) (exitLaw A (ball γ ρ) z)

/-- The exit law from a ball, from an interior point, does not charge the cuts `H` (the Poisson kernel, in the proof of Paper Lemma 7.B). -/
def BallExitAvoidsCuts (A : BrownianPath d → ℝ≥0 → ℝ≥0) (𝔊 : Set (Euc d)) (ρ h : ℝ) : Prop :=
  ∀ γ ∈ 𝔊, ∀ z ∈ ball γ ρ, exitLaw A (ball γ ρ) z (Prod.fst ⁻¹' gridCuts h) = 0

/-! ### The kernel of the continuous chain -/

lemma bmStepKernel_apply_of_mem {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {h ρ : ℝ}
    {𝔊 : Set (Euc d)} {y : ChainState d} (hy : gridRound h y.1 ∈ 𝔊) :
    bmStepKernel A h ρ 𝔊 y = exitLaw A (ball (gridRound h y.1) ρ) y.1 := by
  rw [bmStepKernel_apply hA, exitLaw]
  refine Measure.map_congr ?_
  filter_upwards [ae_bmLaw_zero y.1] with f hf
  simp [gridVal, hf, hy]

lemma bmStepKernel_apply_of_notMem {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {h ρ : ℝ}
    {𝔊 : Set (Euc d)} {y : ChainState d} (hy : gridRound h y.1 ∉ 𝔊) :
    bmStepKernel A h ρ 𝔊 y = Measure.dirac (y.1, 0) := by
  rw [bmStepKernel_apply hA]
  have hae : gridVal A h ρ 𝔊 =ᵐ[bmLaw y.1] fun _ => (y.1, 0) := by
    filter_upwards [ae_bmLaw_zero y.1] with f hf
    simp [gridVal, hf, hy]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

lemma weakTendsto_dirac {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {xs : ℕ → X} {x : X}
    (hx : Tendsto xs atTop (𝓝 x)) : WeakTendsto atTop (fun k => Measure.dirac (xs k)) (Measure.dirac x) := by
  intro g
  simp only [integral_dirac' _ _ g.continuous.stronglyMeasurable]
  exact (g.continuous.tendsto x).comp hx

/-- Near a point off the cuts, `ϖ` is eventually constant along a sequence. -/
lemma eventually_gridRound_eq_of_tendsto {h : ℝ} {x : Euc d} (hx : x ∉ gridCuts h) {ι : Type*} {F : Filter ι} {xs : ι → Euc d}
    (hxs : Tendsto xs F (𝓝 x)) : ∀ᶠ k in F, gridRound h (xs k) = gridRound h x :=
  hxs.eventually (eventually_gridRound_eq hx)

/-- The kernel `P` is weakly continuous off `H × [0, ∞)`. -/
theorem weakTendsto_bmStepKernel {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {h : ℝ} (hh : 0 < h)
    {𝔊 : Set (Euc d)} (hC4 : BallExitContinuous A 𝔊 (gridRadius d h)) {y : ChainState d} (hy : y.1 ∉ gridCuts h)
    {yk : ℕ → ChainState d} (hyk : Tendsto yk atTop (𝓝 y)) :
    WeakTendsto atTop (fun k => bmStepKernel A h (gridRadius d h) 𝔊 (yk k)) (bmStepKernel A h (gridRadius d h) 𝔊 y) := by
  have hpos : Tendsto (fun k => (yk k).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hyk
  have hev := eventually_gridRound_eq_of_tendsto hy hpos
  intro g
  by_cases hγ : gridRound h y.1 ∈ 𝔊
  · rw [bmStepKernel_apply_of_mem hA hγ]
    have hcl : ∀ᶠ k in atTop, (yk k).1 ∈ closedBall (gridRound h y.1) (gridRadius d h) := by
      filter_upwards [hev] with k hk
      rw [mem_closedBall, dist_eq_norm, ← hk]
      have hd : 0 ≤ gridRadius d h := by
        have := (norm_nonneg _).trans (norm_sub_gridRound_le hh (yk k).1)
        linarith
      exact (norm_sub_gridRound_le hh _).trans (by linarith)
    refine ((hC4 _ hγ _ _ hcl hpos) g).congr' ?_
    filter_upwards [hev] with k hk
    rw [bmStepKernel_apply_of_mem hA (by rw [hk]; exact hγ), hk]
  · rw [bmStepKernel_apply_of_notMem hA hγ]
    have hpair : Tendsto (fun k => (((yk k).1, 0) : ChainState d)) atTop (𝓝 (y.1, 0)) :=
      hpos.prodMk_nhds tendsto_const_nhds
    refine ((weakTendsto_dirac hpair) g).congr' ?_
    filter_upwards [hev] with k hk
    rw [bmStepKernel_apply_of_notMem hA (by rw [hk]; exact hγ)]

/-- The kernel `P` does not charge `H × [0, ∞)` from off `H`. -/
theorem bmStepKernel_cuts_eq_zero {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {h : ℝ} (hh : 0 < h)
    (hd : 0 < d) {𝔊 : Set (Euc d)} (hcut : BallExitAvoidsCuts A 𝔊 (gridRadius d h) h) {y : ChainState d} (hy : y.1 ∉ gridCuts h) :
    bmStepKernel A h (gridRadius d h) 𝔊 y (Prod.fst ⁻¹' gridCuts h) = 0 := by
  by_cases hγ : gridRound h y.1 ∈ 𝔊
  · rw [bmStepKernel_apply_of_mem hA hγ]
    refine hcut _ hγ _ ?_
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_gridRound_le hh y.1
    have hρ := gridRadius_pos hd hh
    linarith
  · rw [bmStepKernel_apply_of_notMem hA hγ, Measure.dirac_apply' _
      ((isClosed_gridCuts h).measurableSet.preimage measurable_fst)]
    simp [hy]

/-! ### The walks -/

/-- The walks of the chains. All the conditions are for all `n`; in applications they hold for large `n`, and the index is shifted. -/
structure WalkChainData (d : ℕ) where
  /-- The state spaces. -/
  V : ℕ → Type
  countable : ∀ n, Countable (V n)
  /-- The conductance graphs. -/
  G : ∀ n, ConductanceGraph (V n)
  /-- The rates. -/
  w : ∀ n, V n → ℝ
  hmin : ∀ n, (G n).EnergyMinimizer
  /-- The walks. -/
  𝓧 : ∀ n, ProcessFamily (V n)
  reflected : ∀ n, IsReflectedWalk (G n) (w n) (hmin n) (𝓧 n)
  /-- The positions of the vertices. -/
  pos : ∀ n, V n → Euc d
  pos_injective : ∀ n, Function.Injective (pos n)
  /-- A default vertex. -/
  base : ∀ n, V n
  /-- The time mesh. -/
  δ : ℕ → ℝ≥0
  δ_pos : ∀ n, 0 < δ n
  /-- The sets `V_n[B_ρ(γ)]`. -/
  inV : ∀ n, Euc d → Set (V n)
  /-- The sets `∂V_n[B_ρ(γ)]`. -/
  bd : ∀ n, Euc d → Set (V n)

namespace WalkChainData

variable (D : WalkChainData d)

instance (n : ℕ) : Countable (D.V n) := D.countable n

/-- The vertices with an active step: `ϖ(v)` is in the grid. -/
def active (h : ℝ) (𝔊 : Set (Euc d)) (n : ℕ) (v : D.V n) : Prop := gridRound h (D.pos n v) ∈ 𝔊

/-- The set to sample from the vertex `v`: `∂V_n[B_ρ(ϖ(v))]`. -/
def nextSet (h : ℝ) (n : ℕ) (v : D.V n) : Set (D.V n) := D.bd n (gridRound h (D.pos n v))

/-- The kernel `P_n` of the walk chain. -/
noncomputable def stepKernel (h : ℝ) (𝔊 : Set (Euc d)) (n : ℕ) : Kernel (ChainState d) (ChainState d) :=
  walkStepKernel (D.𝓧 n) (D.pos_injective n) (D.base n) (D.active h 𝔊 n) (D.nextSet h n) (D.δ n)

instance (h : ℝ) (𝔊 : Set (Euc d)) (n : ℕ) : IsMarkovKernel (D.stepKernel h 𝔊 n) :=
  isMarkovKernel_walkStepKernel _ _ _ _ _

/-- The walk from `v`, as a probability measure on trajectories. -/
instance (n : ℕ) (v : D.V n) : IsProbabilityMeasure ((D.𝓧 n).law v) := by
  rw [ProcessFamily.law]
  exact (Measure.isProbabilityMeasure_map_iff (D.𝓧 n).measurable_trajectory.aemeasurable).mpr inferInstance

/-- The law of the sampled position and time. -/
noncomputable def sampleLaw (n : ℕ) (A : Set (D.V n)) (v : D.V n) : Measure (ChainState d) :=
  ((D.𝓧 n).law v).map (walkVal (D.pos n) A (D.δ n))

instance (n : ℕ) (A : Set (D.V n)) (v : D.V n) : IsProbabilityMeasure (D.sampleLaw n A v) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_walkVal _ _ _).aemeasurable).mpr inferInstance

lemma stepKernel_apply_of_active {h : ℝ} {𝔊 : Set (Euc d)} {n : ℕ} {v : D.V n} (hv : gridRound h (D.pos n v) ∈ 𝔊) (s : ℝ≥0) :
    D.stepKernel h 𝔊 n (D.pos n v, s) = D.sampleLaw n (D.bd n (gridRound h (D.pos n v))) v := by
  rw [stepKernel, walkStepKernel_apply, sampleLaw]
  refine Measure.map_congr ?_
  filter_upwards [ae_law_zero (D.reflected n) v] with γ hγ
  have hact : D.active h 𝔊 n v := hv
  simp [walkGridVal, hγ, hact, nextSet]

lemma stepKernel_apply_of_not_active {h : ℝ} {𝔊 : Set (Euc d)} {n : ℕ} {v : D.V n} (hv : gridRound h (D.pos n v) ∉ 𝔊) (s : ℝ≥0) :
    D.stepKernel h 𝔊 n (D.pos n v, s) = Measure.dirac (D.pos n v, 0) := by
  rw [stepKernel, walkStepKernel_apply]
  have hact : ¬ D.active h 𝔊 n v := hv
  have hae : walkGridVal (D.pos n) (D.active h 𝔊 n) (D.nextSet h n) (D.δ n) =ᵐ[(D.𝓧 n).law v] fun _ => (D.pos n v, 0) := by
    filter_upwards [ae_law_zero (D.reflected n) v] with γ hγ
    simp [walkGridVal, hγ, hact]
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- Paper Prop 6.2, (6.1): for every grid point, the law of the sampled position and time of the walk from `v ∈ V_n[B_ρ(γ)]` is close to the exit law from `v`,
uniformly in `v`. -/
def ExitLawConvergence (A : BrownianPath d → ℝ≥0 → ℝ≥0) (𝔊 : Set (Euc d)) (ρ : ℝ) : Prop :=
  ∀ γ ∈ 𝔊, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ D.inV n γ,
    levyProkhorovEDist (D.sampleLaw n (D.bd n γ) v) (exitLaw A (ball γ ρ) (D.pos n v)) ≤ ENNReal.ofReal η

/-- The tuple of the walk chain from `v` with first grid point `γ`. -/
noncomputable def chainTuple (h : ℝ) (𝔊 : Set (Euc d)) (n : ℕ) (γ : Euc d) (m : ℕ) : Trajectory (D.V n) → Fin (m + 2) → ChainState d :=
  walkChainTuple (D.pos n) (D.bd n γ) (D.active h 𝔊 n) (D.nextSet h n) (D.δ n) m

/-- The random variable `𝒴^{n,z}`: for a start `v` with first grid point `γ`. -/
noncomputable def walkVariable (h : ℝ) (𝔊 S : Set (Euc d)) (n : ℕ) (γ : Euc d) (v : D.V n) (m : ℕ) (τ : Trajectory (D.V n)) :
    ℕ × (Fin (m + 3) → ChainState d) :=
  chainVariable h γ S (D.pos n v) (D.chainTuple h 𝔊 n γ m τ)

end WalkChainData

/-- The random variable `𝒴^z`. -/
noncomputable def bmVariable (A : BrownianPath d → ℝ≥0 → ℝ≥0) (h ρ : ℝ) (𝔊 S : Set (Euc d)) (γ z : Euc d) (m : ℕ) (f : BrownianPath d) :
    ℕ × (Fin (m + 3) → ChainState d) :=
  chainVariable h γ S z (bmChainTuple A (ball γ ρ) h ρ 𝔊 m f)

/-- The hypotheses and the chain limit along a sequence: the core of Paper Lemma 7.B. -/
theorem tendsto_levyProkhorovEDist_variables (D : WalkChainData d) (hd : 0 < d) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) {h : ℝ} (hh : 0 < h)
    {𝔊 S : Set (Euc d)} (hS : MeasurableSet S) (hbd : ∀ n, ∀ γ ∈ 𝔊, (D.bd n γ).Nonempty)
    (hinV : ∀ n γ (v : D.V n), D.pos n v ∈ ball γ (gridRadius d h) → v ∈ D.inV n γ)
    (h61 : D.ExitLawConvergence A 𝔊 (gridRadius d h)) (hC4 : BallExitContinuous A 𝔊 (gridRadius d h))
    (hcut : BallExitAvoidsCuts A 𝔊 (gridRadius d h) h) {γ : Euc d} (hγ : γ ∈ 𝔊) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {vs : ∀ j, D.V (φ j)} {zs : ℕ → Euc d} {z : Euc d} (hz : Tendsto zs atTop (𝓝 z)) (hvz : Tendsto (fun j => D.pos (φ j) (vs j)) atTop (𝓝 z))
    (hzb : z ∈ ball γ (gridRadius d h)) (m : ℕ) :
    Tendsto (fun j => levyProkhorovEDist (((D.𝓧 (φ j)).law (vs j)).map (D.walkVariable h 𝔊 S (φ j) γ (vs j) m))
      ((bmLaw (zs j)).map (bmVariable A h (gridRadius d h) 𝔊 S γ (zs j) m))) atTop (𝓝 0) := by
  set ρ := gridRadius d h with hρdef
  have hρ : 0 < ρ := gridRadius_pos hd hh
  have hd1 : 1 ≤ d := hd
  have hMarkov : IsMarkovKernel (bmStepKernel A h ρ 𝔊) := isMarkovKernel_bmStepKernel hA h ρ 𝔊
  have hexit : ∀ (W : Set (Euc d)) (_ : IsOpen W) (x : Euc d), IsProbabilityMeasure (exitLaw A W x) :=
    fun W hW x => isProbabilityMeasure_exitLaw hA hW x
  have hexitball : ∀ (γ' x : Euc d), IsProbabilityMeasure (exitLaw A (ball γ' ρ) x) := fun γ' x => hexit _ isOpen_ball x
  -- the eventually-in-the-ball facts
  have hball : ∀ᶠ j in atTop, zs j ∈ closedBall γ ρ := by
    filter_upwards [hz.eventually (isOpen_ball.mem_nhds hzb)] with j hj
    exact ball_subset_closedBall hj
  have hvball : ∀ᶠ j in atTop, D.pos (φ j) (vs j) ∈ ball γ ρ := hvz.eventually (isOpen_ball.mem_nhds hzb)
  -- the identification of the laws
  have hlawW : ∀ j, ((D.𝓧 (φ j)).law (vs j)).map (D.walkVariable h 𝔊 S (φ j) γ (vs j) m) =
      (chainLaw (D.sampleLaw (φ j) (D.bd (φ j) γ) (vs j)) (D.stepKernel h 𝔊 (φ j)) (m + 1)).map
        (chainVariable h γ S (D.pos (φ j) (vs j))) := by
    intro j
    have hm := map_walkChain_eq_chainLaw (D.reflected (φ j)) (D.pos_injective (φ j)) (D.base (φ j)) (hbd (φ j) γ hγ)
      (active := D.active h 𝔊 (φ j)) (S := D.nextSet h (φ j)) (fun v hv => hbd (φ j) _ hv) (D.δ_pos (φ j)) (vs j) m
    have hvar : Measurable (chainVariable (m := m) h γ S (D.pos (φ j) (vs j))) :=
      Measurable.comp (g := fun p : Euc d × (Fin (m + 2) → ChainState d) => chainVariable h γ S p.1 p.2)
        (f := fun y => (D.pos (φ j) (vs j), y)) (measurable_chainVariable h γ hS) (measurable_const.prodMk measurable_id)
    have htuple : Measurable (D.chainTuple h 𝔊 (φ j) γ m) :=
      measurable_chainCons.comp ((measurable_walkVal _ _ _).prodMk
        ((measurable_stepTuple (measurable_walkGridVal _ _ _ _) (measurable_walkGridShift _ _ _) m).comp (measurable_walkShift _ _)))
    rw [WalkChainData.sampleLaw, WalkChainData.stepKernel, ← hm]
    exact (Measure.map_map hvar htuple).symm
  have hlawB : ∀ j, (bmLaw (zs j)).map (bmVariable A h ρ 𝔊 S γ (zs j) m) =
      (chainLaw (exitLaw A (ball γ ρ) (zs j)) (bmStepKernel A h ρ 𝔊) (m + 1)).map (chainVariable h γ S (zs j)) := by
    intro j
    have hm := map_bmChain_eq_chainLaw hd1 hA hadapted (W := ball γ ρ) isOpen_ball isBounded_ball h ρ 𝔊 (zs j) m
    have hvar : Measurable (chainVariable (m := m) h γ S (zs j)) :=
      Measurable.comp (g := fun p : Euc d × (Fin (m + 2) → ChainState d) => chainVariable h γ S p.1 p.2)
        (f := fun y => (zs j, y)) (measurable_chainVariable h γ hS) (measurable_const.prodMk measurable_id)
    have htuple : Measurable (bmChainTuple A (ball γ ρ) h ρ 𝔊 m) :=
      measurable_chainCons.comp ((measurable_ballVal hA isOpen_ball).prodMk
        ((measurable_stepTuple (measurable_gridVal hA h ρ 𝔊) (measurable_gridShift h ρ 𝔊) m).comp (measurable_ballShift isOpen_ball)))
    rw [exitLaw, ← hm]
    exact (Measure.map_map hvar htuple).symm
  simp only [hlawW, hlawB]
  -- the state spaces
  let Es : ℕ → Set (ChainState d) := fun j => range (D.pos (φ j)) ×ˢ univ
  have hEs : ∀ j, MeasurableSet (Es j) := fun j => ((countable_range _).measurableSet).prod MeasurableSet.univ
  have hstay : ∀ j, ∀ y ∈ Es j, D.stepKernel h 𝔊 (φ j) y (Es j)ᶜ = 0 := by
    rintro j ⟨x, s⟩ ⟨⟨v, rfl⟩, -⟩
    rw [WalkChainData.stepKernel, walkStepKernel_apply,
      Measure.map_apply (measurable_walkGridVal _ _ _ _) (hEs j).compl]
    have hae := ae_walkGridVal_mem (pos := D.pos (φ j)) (D.reflected (φ j)) (active := D.active h 𝔊 (φ j))
      (S := D.nextSet h (φ j)) (fun v hv => hbd (φ j) _ hv) (D.δ_pos (φ j)) v
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro τ hτ hmem
    exact hτ ⟨hmem, mem_univ _⟩
  -- the first-step law
  have hν : WeakTendsto atTop (fun j => D.sampleLaw (φ j) (D.bd (φ j) γ) (vs j)) (exitLaw A (ball γ ρ) z) := by
    refine weakTendsto_of_tendsto_levyProkhorovEDist ?_
    have hprox : Tendsto (fun j => levyProkhorovEDist (D.sampleLaw (φ j) (D.bd (φ j) γ) (vs j))
        (exitLaw A (ball γ ρ) (D.pos (φ j) (vs j)))) atTop (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
      obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
        rcases eq_or_ne ε ⊤ with rfl | hne
        · exact ⟨1, one_pos, le_top⟩
        · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
      filter_upwards [hφ.eventually (h61 γ hγ η hη), hvball] with j hj hjb
      exact (hj _ (hinV _ _ _ hjb)).trans hηε
    have hcont : Tendsto (fun j => levyProkhorovEDist (exitLaw A (ball γ ρ) (D.pos (φ j) (vs j))) (exitLaw A (ball γ ρ) z)) atTop (𝓝 0) :=
      (hC4 γ hγ _ _ (hvball.mono fun j hj => ball_subset_closedBall hj) hvz).tendsto_levyProkhorovEDist
    have hsum := hprox.add hcont
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      fun j => levyProkhorovEDist_triangle _ _ _
  have hν' : WeakTendsto atTop (fun j => exitLaw A (ball γ ρ) (zs j)) (exitLaw A (ball γ ρ) z) := hC4 γ hγ _ _ hball hz
  have hνE : ∀ j, D.sampleLaw (φ j) (D.bd (φ j) γ) (vs j) (Es j)ᶜ = 0 := by
    intro j
    rw [WalkChainData.sampleLaw, Measure.map_apply (measurable_walkVal _ _ _) (hEs j).compl]
    have hae := ae_walkVal_mem (pos := D.pos (φ j)) (D.reflected (φ j)) (hbd (φ j) γ hγ) (D.δ_pos (φ j)) (vs j)
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro τ hτ hmem
    exact hτ ⟨hmem, mem_univ _⟩
  -- the kernels
  have ha : ∀ y : ChainState d, y.1 ∉ gridCuts h → ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ yk : ℕ → ChainState d,
      (∀ k, yk k ∈ Es (u k)) → Tendsto yk atTop (𝓝 y) →
      WeakTendsto atTop (fun k => D.stepKernel h 𝔊 (φ (u k)) (yk k)) (bmStepKernel A h ρ 𝔊 y) := by
    intro y hy u hu yk hykE hyk
    have hpos : Tendsto (fun k => (yk k).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hyk
    have hev := eventually_gridRound_eq_of_tendsto hy hpos
    have hrep : ∀ k, ∃ v : D.V (φ (u k)), yk k = (D.pos (φ (u k)) v, (yk k).2) := fun k => by
      obtain ⟨⟨v, hv⟩, -⟩ := hykE k
      exact ⟨v, Prod.ext hv.symm rfl⟩
    choose vk hvk using hrep
    by_cases hγ' : gridRound h y.1 ∈ 𝔊
    · rw [bmStepKernel_apply_of_mem hA hγ']
      have : ∀ k, IsProbabilityMeasure (D.stepKernel h 𝔊 (φ (u k)) (yk k)) := fun k => inferInstance
      refine weakTendsto_of_tendsto_levyProkhorovEDist ?_
      have hprox : Tendsto (fun k => levyProkhorovEDist (D.stepKernel h 𝔊 (φ (u k)) (yk k))
          (exitLaw A (ball (gridRound h y.1) ρ) (yk k).1)) atTop (𝓝 0) := by
        refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
        obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
          rcases eq_or_ne ε ⊤ with rfl | hne
          · exact ⟨1, one_pos, le_top⟩
          · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
        filter_upwards [(hφ.comp hu).eventually (h61 _ hγ' η hη), hev] with k hk hke
        have hx : (yk k).1 = D.pos (φ (u k)) (vk k) := by rw [hvk k]
        have hroundv : gridRound h (D.pos (φ (u k)) (vk k)) = gridRound h y.1 := by rw [← hx]; exact hke
        have hmemball : D.pos (φ (u k)) (vk k) ∈ ball (gridRound h y.1) ρ := by
          rw [mem_ball, dist_eq_norm, ← hroundv]
          have := norm_sub_gridRound_le hh (D.pos (φ (u k)) (vk k))
          linarith
        rw [hvk k, D.stepKernel_apply_of_active (by rw [hroundv]; exact hγ'), hroundv]
        exact (hk _ (hinV _ _ _ hmemball)).trans hηε
      have hcl : ∀ᶠ k in atTop, (yk k).1 ∈ closedBall (gridRound h y.1) ρ := by
        filter_upwards [hev] with k hk
        rw [mem_closedBall, dist_eq_norm, ← hk]
        exact (norm_sub_gridRound_le hh _).trans (by linarith)
      have hcont := (hC4 _ hγ' _ _ hcl hpos).tendsto_levyProkhorovEDist
      have hsum := hprox.add hcont
      rw [add_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
        fun j => levyProkhorovEDist_triangle _ _ _
    · rw [bmStepKernel_apply_of_notMem hA hγ']
      have hpair : Tendsto (fun k => (((yk k).1, 0) : ChainState d)) atTop (𝓝 (y.1, 0)) :=
        hpos.prodMk_nhds tendsto_const_nhds
      intro g
      refine ((weakTendsto_dirac hpair) g).congr' ?_
      filter_upwards [hev] with k hke
      have hx : (yk k).1 = D.pos (φ (u k)) (vk k) := by rw [hvk k]
      have hroundv : gridRound h (D.pos (φ (u k)) (vk k)) = gridRound h y.1 := by rw [← hx]; exact hke
      rw [hvk k, D.stepKernel_apply_of_not_active (by rw [hroundv]; exact hγ')]
  have hnull : exitLaw A (ball γ ρ) z (Prod.fst ⁻¹' gridCuts h) = 0 := hcut γ hγ z hzb
  exact tendsto_levyProkhorovEDist_chainVariable hS hEs hstay ha
    (fun y hy yk hyk => weakTendsto_bmStepKernel hA hh hC4 hy hyk)
    (fun y hy => bmStepKernel_cuts_eq_zero hA hh hd hcut hy) hν hν' hνE hnull hvz hz

/-- **Paper Lemma 7.B**: for fixed `h` and `m`, `lim_{n → ∞} sup_{z ∈ U} d^Pr(𝒴^{n,z}, 𝒴^z) = 0`. Here `𝒴^{n,z}` is the chain variable of the walk from `s n z`, with first grid point `ϖ(z)`, under
`sup_{z ∈ U} ‖s n z - z‖ → 0` (reading SA#01 of the audit PW-SA), and `𝒴^z` the chain variable of the Brownian motion from `z`. -/
theorem forall_eventually_levyProkhorovEDist_chainVariable_le (D : WalkChainData d) (hd : 0 < d) {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : ∀ t, Measurable fun f => A f t)
    (hadapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t) {h : ℝ} (hh : 0 < h)
    {𝔊 S U : Set (Euc d)} (hS : MeasurableSet S) (hUb : Bornology.IsBounded U) (h𝔊 : 𝔊.Finite) (hU𝔊 : ∀ z ∈ U, gridRound h z ∈ 𝔊)
    (hbd : ∀ n, ∀ γ ∈ 𝔊, (D.bd n γ).Nonempty)
    (hinV : ∀ n γ (v : D.V n), D.pos n v ∈ ball γ (gridRadius d h) → v ∈ D.inV n γ)
    (h61 : D.ExitLawConvergence A 𝔊 (gridRadius d h)) (hC4 : BallExitContinuous A 𝔊 (gridRadius d h))
    (hcut : BallExitAvoidsCuts A 𝔊 (gridRadius d h) h) (s : ∀ n, Euc d → D.V n)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ U, ‖D.pos n (s n z) - z‖ ≤ ε) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ U, levyProkhorovEDist
      (((D.𝓧 n).law (s n z)).map (D.walkVariable h 𝔊 S n (gridRound h z) (s n z) m))
      ((bmLaw z).map (bmVariable A h (gridRadius d h) 𝔊 S (gridRound h z) z m)) ≤ ENNReal.ofReal η := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  simp only [not_forall, not_le] at hφP
  choose zs hzU hzs using hφP
  -- a convergent subsequence
  have hcompact : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨z, -, ψ₁, hψ₁, hz⟩ := hcompact.tendsto_subseq (x := zs) fun k => subset_closure (hzU k)
  obtain ⟨γ, hγ, ψ₂, hψ₂, hγlim⟩ := h𝔊.isCompact.tendsto_subseq (x := fun k => gridRound h (zs (ψ₁ k))) fun k => hU𝔊 _ (hzU _)
  have hev : ∀ᶠ k in atTop, gridRound h (zs (ψ₁ (ψ₂ k))) = γ := by
    have hT : (𝔊 \ {γ}).Finite := h𝔊.subset diff_subset
    have hnh : (𝔊 \ {γ})ᶜ ∈ 𝓝 γ := hT.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hγlim.eventually hnh] with k hk
    by_contra hne
    exact hk ⟨hU𝔊 _ (hzU _), hne⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
  let σ : ℕ → ℕ := fun j => ψ₁ (ψ₂ (j + k₀))
  have hσ : Tendsto σ atTop atTop :=
    hψ₁.tendsto_atTop.comp (hψ₂.tendsto_atTop.comp (tendsto_add_atTop_nat k₀))
  have hzσ : Tendsto (fun j => zs (σ j)) atTop (𝓝 z) :=
    hz.comp (hψ₂.tendsto_atTop.comp (tendsto_add_atTop_nat k₀))
  have hγσ : ∀ j, gridRound h (zs (σ j)) = γ := fun j => hk₀ _ (Nat.le_add_left _ _)
  have hρ := gridRadius_pos hd hh
  have hzb : z ∈ ball γ (gridRadius d h) := by
    have hcl : z ∈ closedBall γ (gridRadius d h / 2) := by
      refine isClosed_closedBall.mem_of_tendsto hzσ (Eventually.of_forall fun j => ?_)
      rw [mem_closedBall, dist_eq_norm, ← hγσ j]
      exact norm_sub_gridRound_le hh _
    exact closedBall_subset_ball (by linarith) hcl
  let n' : ℕ → ℕ := fun j => φ (σ j)
  have hn' : Tendsto n' atTop atTop := hφ.tendsto_atTop.comp hσ
  have hvz : Tendsto (fun j => D.pos (n' j) (s (n' j) (zs (σ j)))) atTop (𝓝 z) := by
    have hzσ' := tendsto_iff_norm_sub_tendsto_zero.mp hzσ
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hclose : Tendsto (fun j => ‖D.pos (n' j) (s (n' j) (zs (σ j))) - zs (σ j)‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hn'.eventually (hs (ε / 2) (half_pos hε)))
      refine ⟨N, fun j hj => ?_⟩
      have := hN j hj (zs (σ j)) (hzU (σ j))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      linarith
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using hclose.add hzσ')
    calc ‖D.pos (n' j) (s (n' j) (zs (σ j))) - z‖
        = ‖(D.pos (n' j) (s (n' j) (zs (σ j))) - zs (σ j)) + (zs (σ j) - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hlim := tendsto_levyProkhorovEDist_variables D hd hA hadapted hh hS hbd hinV h61 hC4 hcut hγ hn'
    (vs := fun j => s (n' j) (zs (σ j))) hzσ hvz hzb m
  have hηpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hηpos)).exists
  have hbad := hzs (σ j)
  have hrw : gridRound h (zs (σ j)) = γ := hγσ j
  rw [hrw] at hbad
  exact absurd (hbad.trans hj) (lt_irrefl _)

end ParameterizedWalk
