import GMCTilings.Environment.WalkMarkov

/-!
# The laws `Q_cell` and `Q_jump` of the environment seen from the walk (T5 (6.1), (6.9); T6 §7.1)

For the cone `h` and its unit-intensity Poisson process `N`:

* `rootState`: the state `(ν_h, N, o)` at the root `o` (W5's nearest nucleus `enum 0`, which is `rootNucleus` on `goodSet`);
* `cellLaw = Q_cell`: the law of its class; `jumpLaw = Q_jump = Z⁻¹ (π(o)/ν(P_o)) Q_cell` ((6.9));
* `speedObs = g = ν(P_v)/π(v)` (T6 §7.1) and `jumpWeight = 1/g` on good states;
* the two inputs of this file's consumers, T5 Proposition 6.3 (`JumpStationaryInput`: `Q_jump` is `K`-invariant) and T5
  Proposition 6.6(a) (`JumpErgodicInput`: bounded `K`-harmonic functions are `Q_jump`-a.s. constant), stated for every realization of
  the cone and its process.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-! ### Observables of a state -/

open Classical in
/-- `g(s) = ν(P_v)/π(v)` on good states (T6 §7.1), `0` elsewhere. -/
noncomputable def speedObs (s : WState d) : ℝ≥0∞ :=
  if s ∈ goodState d then speedRatio s.1 (nuclei s.2.1) s.2.2 else 0

open Classical in
/-- `π(v)/ν(P_v) = 1/g(s)` on good states, `0` elsewhere: the density of `Q_jump` with respect to `Q_cell`, up to `Z`. -/
noncomputable def jumpWeight (s : WState d) : ℝ≥0∞ :=
  if s ∈ goodState d then (speedRatio s.1 (nuclei s.2.1) s.2.2)⁻¹ else 0

lemma speedObs_eq_speedF (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) : speedObs s = speedF s.1 s.2.1 s.2.2 := by
  simp only [speedObs, hs, ↓reduceIte]
  exact speedRatio_eq_speedF hd hs.1 hs.2.2 hs.2.1

lemma measurable_speedF_state : Measurable fun s : WState d => speedF s.1 s.2.1 s.2.2 :=
  measurable_speedF measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

lemma measurable_speedObs (hd : 1 ≤ d) : Measurable (speedObs (d := d)) := by
  classical
  have : speedObs (d := d) = (goodState d).piecewise (fun s => speedF s.1 s.2.1 s.2.2) (fun _ => 0) := by
    funext s
    by_cases hs : s ∈ goodState d
    · rw [piecewise_eq_of_mem _ _ _ hs, speedObs_eq_speedF hd hs]
    · rw [piecewise_eq_of_notMem _ _ _ hs]; simp [speedObs, hs]
  rw [this]
  exact Measurable.piecewise measurableSet_goodState measurable_speedF_state measurable_const

lemma measurable_jumpWeight (hd : 1 ≤ d) : Measurable (jumpWeight (d := d)) := by
  classical
  have : jumpWeight (d := d) = (goodState d).piecewise (fun s => (speedF s.1 s.2.1 s.2.2)⁻¹) (fun _ => 0) := by
    funext s
    by_cases hs : s ∈ goodState d
    · rw [piecewise_eq_of_mem _ _ _ hs]
      have := speedObs_eq_speedF hd hs
      simp only [speedObs, hs, ↓reduceIte] at this
      simp [jumpWeight, hs, this]
    · rw [piecewise_eq_of_notMem _ _ _ hs]; simp [jumpWeight, hs]
  rw [this]
  exact Measurable.piecewise measurableSet_goodState measurable_speedF_state.inv measurable_const

lemma simState_mem_goodState_nuclei {s : WState d} (_hs : s ∈ goodState d) {z : Euc d} {r : ℝ} (hr : 0 < r) :
    nuclei (simState z r s).2.1 = simPt z r '' nuclei s.2.1 :=
  nuclei_map_simPt hr.ne' s.2.1

lemma speedObs_simState (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) {z : Euc d} {r : ℝ} (hr : 0 < r)
    (hs' : simState z r s ∈ goodState d) : speedObs (simState z r s) = speedObs s := by
  simp only [speedObs, hs, hs', ↓reduceIte]
  rw [simState_mem_goodState_nuclei hs hr]
  exact speedRatio_simMeasure hd hr s.1 (nuclei s.2.1) s.2.2

lemma jumpWeight_simState (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) {z : Euc d} {r : ℝ} (hr : 0 < r)
    (hs' : simState z r s ∈ goodState d) : jumpWeight (simState z r s) = jumpWeight s := by
  simp only [jumpWeight, hs, hs', ↓reduceIte]
  rw [simState_mem_goodState_nuclei hs hr]
  exact congrArg (·⁻¹) (speedRatio_simMeasure hd hr s.1 (nuclei s.2.1) s.2.2)

/-- `g` as a function of the class. -/
lemma measurable_speedObs_class (hd : 1 ≤ d) : Measurable fun c : WClass d => speedObs (c : WState d) :=
  measurable_ofClass (measurable_speedObs hd) fun _ hs _ _ hr hs' => speedObs_simState hd hs hr hs'

lemma measurable_jumpWeight_class (hd : 1 ≤ d) : Measurable fun c : WClass d => jumpWeight (c : WState d) :=
  measurable_ofClass (measurable_jumpWeight hd) fun _ hs _ _ hr hs' => jumpWeight_simState hd hs hr hs'

lemma one_le_of_inRange {γ : ℝ} (hγ : InRange d γ) : 1 ≤ d := by
  have := hγ.three_le; omega

/-! ### The cone, its Poisson process and the walk -/

section Cone

variable {Ω : Type} [MeasurableSpace Ω]

/-- The state at the root `o` (W5's nearest nucleus to `0`, which is `rootNucleus` on `goodSet`). -/
noncomputable def rootState (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (ω : Ω) : WState d :=
  (gmc (alpha d γ) (h ω), N ω, enum d 0 (N ω))

/-- `Q_cell`: the law of the class of the environment at the root (T5 "The laws"). -/
noncomputable def cellLaw (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Measure (WClass d) :=
  P.map fun ω => toClass (rootState γ h N ω)

/-- `Q_jump = Z⁻¹ (π(o)/ν(P_o)) Q_cell`, T5 (6.9), with `Z` the normalizer (1.3). -/
noncomputable def jumpLaw (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Measure (WClass d) :=
  (cellLaw γ P h N).withDensity fun c => jumpWeight (c : WState d) / normalizer d γ (P.map h)

/-- The walk on the nuclei of `N ω` from the root, as a kernel (W5's `walkKernel`). -/
noncomputable def walkOf (hd : 1 ≤ d) (N : Ω → Config (Euc d)) (hN : Measurable N) : Kernel Ω (ℕ → Euc d) :=
  (Voronoi.walkKernel hd).comap N hN

instance (hd : 1 ≤ d) (N : Ω → Config (Euc d)) (hN : Measurable N) : IsMarkovKernel (walkOf hd N hN) := by
  unfold walkOf; infer_instance

/-- The annealed law of the environment and the walk. -/
noncomputable def annealed (hd : 1 ≤ d) (P : Measure Ω) (N : Ω → Config (Euc d)) (hN : Measurable N) :
    Measure (Ω × (ℕ → Euc d)) :=
  P ⊗ₘ walkOf hd N hN

/-- The state seen from the walk at time `j`, in position form. -/
noncomputable def envState (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (j : ℕ) (z : Ω × (ℕ → Euc d)) : WState d :=
  (gmc (alpha d γ) (h z.1), N z.1, z.2 j)

/-- The environment seen from the walk at time `j`: the class of `envState`. -/
noncomputable def envAt (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (j : ℕ) (z : Ω × (ℕ → Euc d)) : WClass d :=
  toClass (envState γ h N j z)

/-- The annealed law with the jump bias of the root: the walk started from `Q_jump`. -/
noncomputable def jumpAnnealed (hd : 1 ≤ d) (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d))
    (hN : Measurable N) : Measure (Ω × (ℕ → Euc d)) :=
  (annealed hd P N hN).withDensity fun z => jumpWeight (envState γ h N 0 z) / normalizer d γ (P.map h)

lemma walkOf_apply (hd : 1 ≤ d) {N : Ω → Config (Euc d)} (hN : Measurable N) (ω : Ω) :
    walkOf hd N hN ω = walkK (N ω) := rfl

lemma walkOf_of_good (hd : 1 ≤ d) {N : Ω → Config (Euc d)} (hN : Measurable N) {ω : Ω} (hω : N ω ∈ goodSet d) :
    walkOf hd N hN ω = walkTrajLaw (nuclei (N ω)) := by
  rw [walkOf_apply, walkK, if_pos hω]

lemma measurable_envState {γ : ℝ} {h : Ω → DistRd d} (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) {N : Ω → Config (Euc d)} (hN : Measurable N) (j : ℕ) :
    Measurable (envState γ h N j) :=
  (hgmc.comp (hh.comp measurable_fst)).prodMk ((hN.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))

lemma measurable_envAt {γ : ℝ} {h : Ω → DistRd d} (hh : Measurable h) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    {N : Ω → Config (Euc d)} (hN : Measurable N) (j : ℕ) : Measurable (envAt γ h N j) :=
  measurable_toClass.comp (measurable_envState hh hgmc hN j)

/-- At a good environment the walk stays on good states. -/
lemma ae_good_of_good (hd : 1 ≤ d) {γ : ℝ} {f : DistRd d} {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) :
    ∀ᵐ x ∂walkTrajLaw (nuclei N₀), x 0 = enum d 0 N₀ ∧ ∀ j, ((gmc (alpha d γ) f, N₀, x j) : WState d) ∈ goodState d := by
  have hL := isWalkLaw_of_mem_goodSet hd hN₀
  filter_upwards [hL.ae_start, ae_mem_of_mem_goodSet hd hN₀] with x hx0 hx
  exact ⟨hx0, fun j => ⟨hN₀, hx j, fun R => gmc_closedBall_ne_top _ f R⟩⟩

/-- The Markov operator at a good state is the step law. -/
lemma markovOp_walkKernel_of_good (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) {ψ : WClass d → ℝ} (hψ : Measurable ψ) :
    markovOp (walkKernel hd) ψ (toClass s) =
      ∫ w, ψ (toClass ((s.1, s.2.1, w) : WState d)) ∂(stepLaw (nuclei s.2.1) s.2.2) := by
  simp only [markovOp, walkKernel_apply]
  change ∫ y, ψ y ∂(walkKernelFun s) = _
  simp only [walkKernelFun, hs, ↓reduceIte]
  rw [integral_map (measurable_mkState _ _).aemeasurable hψ.aestronglyMeasurable]

/-- **The Markov property of the environment seen from the walk, at a fixed good environment.** -/
lemma integral_markov_env (hd : 1 ≤ d) {γ : ℝ} (f : DistRd d) {N₀ : Config (Euc d)} (hN₀ : N₀ ∈ goodSet d) (k : ℕ)
    {F : (ℕ → Euc d) → ℝ} (hF : Measurable F) {CF : ℝ} (hFb : ∀ x, |F x| ≤ CF)
    (hFk : ∀ x y, (∀ i ≤ k, x i = y i) → F x = F y) {ψ : WClass d → ℝ} (hψ : Measurable ψ) {Cψ : ℝ} (hψb : ∀ c, |ψ c| ≤ Cψ) :
    ∫ x, F x * ψ (toClass ((gmc (alpha d γ) f, N₀, x (k + 1)) : WState d)) ∂(walkTrajLaw (nuclei N₀)) =
      ∫ x, F x * markovOp (walkKernel hd) ψ (toClass ((gmc (alpha d γ) f, N₀, x k) : WState d))
        ∂(walkTrajLaw (nuclei N₀)) := by
  have hL := isWalkLaw_of_mem_goodSet hd hN₀
  have hS : (nuclei N₀).Countable := LocFin.countable (locFin_of_mem_goodSet hN₀)
  have hχ : Measurable fun w : Euc d => ψ (toClass ((gmc (alpha d γ) f, N₀, w) : WState d)) :=
    hψ.comp (measurable_mkState _ _)
  rw [walkLaw_integral_markov hL hS (enum_spec hd hN₀ 0).1 (hpi_of_mem_goodSet hd hN₀) k hF hFb hFk hχ (fun w => hψb _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_good_of_good hd (γ := γ) (f := f) hN₀] with x hx
  rw [markovOp_walkKernel_of_good hd (hx.2 k) hψ]

end Cone

/-! ### The two inputs from Section 6 of T5 -/

/-- **Input (T5 Proposition 6.3): stationarity of the jump environment.** `Q_jump` is invariant for the jump kernel `K`, for every
realization of the cone and its unit-intensity Poisson process. Block I proves it from `RerootingInput` through the root exchange
(Lemma 6.I), the homogeneous mass transport (Lemma 6.2) and the vertex mass transport (6.8), with the symmetric resolvent of Lemma 6.1. -/
def JumpStationaryInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ) (hγ : InRange d γ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P →
      (walkKernel (one_le_of_inRange hγ)).Invariant (jumpLaw γ P h N)

/-- **Input (T5 Proposition 6.6(a)): ergodicity of the jump environment.** Every bounded measurable `K`-harmonic function of the
class is `Q_jump`-a.s. constant. Block I proves it from Theorem 6.5 (translation triviality), which uses `RerootingInput` and
`ExteriorTailInput`. -/
def JumpErgodicInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ) (hγ : InRange d γ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P →
      HarmonicConst (walkKernel (one_le_of_inRange hγ)) (jumpLaw γ P h N)

/-! ### The walk started from `Q_jump` is a stationary chain -/

section Chain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)}

lemma measurable_rootState (hh : Measurable h) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hN : Measurable N) : Measurable (rootState γ h N) :=
  (hgmc.comp hh).prodMk (hN.prodMk ((measurable_enum 0).comp hN))

/-- `envState 0 = rootState` along the walk, at good environments. -/
lemma ae_envState_zero (hd : 1 ≤ d) (hN : Measurable N) {ω : Ω} (hω : N ω ∈ goodSet d) :
    ∀ᵐ x ∂walkOf hd N hN ω, envState γ h N 0 (ω, x) = rootState γ h N ω := by
  rw [walkOf_of_good hd hN hω]
  filter_upwards [ae_good_of_good hd (γ := γ) (f := h ω) hω] with x hx
  simp only [envState, rootState, hx.1]

lemma lintegral_jumpWeight_annealed (hd : 1 ≤ d) (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hgood : ∀ᵐ ω ∂P, N ω ∈ goodSet d) {G : WState d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G (envState γ h N 0 z) ∂(annealed hd P N hN) = ∫⁻ ω, G (rootState γ h N ω) ∂P := by
  have hm : Measurable fun z => G (envState γ h N 0 z) := hG.comp (measurable_envState hh hgmc hN 0)
  rw [annealed, Measure.lintegral_compProd hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  rw [lintegral_congr_ae ((ae_envState_zero hd hN hω).mono fun x hx => by rw [hx]), lintegral_const, measure_univ, mul_one]

end Chain

lemma abs_markovOp_le {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K] {ψ : E → ℝ} {C : ℝ}
    (hψ : ∀ c, |ψ c| ≤ C) (c : E) : |markovOp K ψ c| ≤ C := by
  calc |markovOp K ψ c| = ‖∫ y, ψ y ∂(K c)‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hψ y) |>.trans (by simp)

lemma abs_mul_le_of_le {a b CF Cψ : ℝ} (ha : |a| ≤ CF) (hb : |b| ≤ Cψ) : |a * b| ≤ CF * Cψ := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma jumpLaw_apply {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {h : Ω → DistRd d}
    {N : Ω → Config (Euc d)} (hd : 1 ≤ d) (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N) {A : Set (WClass d)}
    (hA : MeasurableSet A) :
    jumpLaw γ P h N A = ∫⁻ ω, A.indicator (fun c : WClass d => jumpWeight (c : WState d) / normalizer d γ (P.map h))
      (toClass (rootState γ h N ω)) ∂P := by
  have hm : Measurable fun ω => toClass (rootState γ h N ω) := measurable_toClass.comp (measurable_rootState hh hgmc hN)
  rw [jumpLaw, withDensity_apply _ hA, ← lintegral_indicator hA, cellLaw,
    lintegral_map (((measurable_jumpWeight_class hd).div_const _).indicator hA) hm]

section ChainLaw

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)} (hd : 1 ≤ d) (hh : Measurable h)
  (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
  (hgood : ∀ᵐ ω ∂P, N ω ∈ goodSet d)
  (hZ : ∫⁻ ω, jumpWeight (rootState γ h N ω) ∂P = normalizer d γ (P.map h))
  (hZ0 : normalizer d γ (P.map h) ≠ 0) (hZt : normalizer d γ (P.map h) ≠ ⊤)

include hd hh hgmc hN hgood hZ hZ0 hZt

lemma lintegral_jumpDensity :
    ∫⁻ z, jumpWeight (envState γ h N 0 z) / normalizer d γ (P.map h) ∂(annealed hd P N hN) = 1 := by
  rw [lintegral_jumpWeight_annealed hd hh hgmc hN hgood ((measurable_jumpWeight hd).div_const _)]
  simp_rw [div_eq_mul_inv]
  have hm : Measurable fun ω => jumpWeight (rootState γ h N ω) :=
    (measurable_jumpWeight hd).comp (measurable_rootState hh hgmc hN)
  rw [lintegral_mul_const _ hm, hZ, ENNReal.mul_inv_cancel hZ0 hZt]

/-- Integrals under the walk started from `Q_jump`, through the environment at the root. -/
lemma integral_jumpAnnealed {G : Ω × (ℕ → Euc d) → ℝ} (hG : Measurable G) {C : ℝ} (hGb : ∀ z, |G z| ≤ C) :
    ∫ z, G z ∂(jumpAnnealed hd γ P h N hN) =
      ∫ ω, (jumpWeight (rootState γ h N ω) / normalizer d γ (P.map h)).toReal * ∫ x, G (ω, x) ∂(walkOf hd N hN ω) ∂P := by
  set Z := normalizer d γ (P.map h)
  set D : Ω × (ℕ → Euc d) → ℝ≥0∞ := fun z => jumpWeight (envState γ h N 0 z) / Z with hDdef
  have hDm : Measurable D := ((measurable_jumpWeight hd).comp (measurable_envState hh hgmc hN 0)).div_const _
  have hD1 : ∫⁻ z, D z ∂(annealed hd P N hN) = 1 := lintegral_jumpDensity hd hh hgmc hN hgood hZ hZ0 hZt
  have hDlt : ∀ᵐ z ∂(annealed hd P N hN), D z < ⊤ := ae_lt_top hDm (by rw [hD1]; exact ENNReal.one_ne_top)
  have hDi : Integrable (fun z => (D z).toReal) (annealed hd P N hN) :=
    integrable_toReal_of_lintegral_ne_top hDm.aemeasurable (by rw [hD1]; exact ENNReal.one_ne_top)
  have hint : Integrable (fun z => (D z).toReal * G z) (annealed hd P N hN) := by
    refine hDi.mul_bdd (c := C) hG.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hGb z
  rw [jumpAnnealed, integral_withDensity_eq_integral_toReal_smul hDm hDlt]
  simp_rw [smul_eq_mul]
  rw [annealed, Measure.integral_compProd hint]
  refine integral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_envState_zero hd hN (γ := γ) (h := h) hω] with x hx
  simp only [hDdef, hx]

/-- **The Markov property of the environment seen from the walk, under `Q_jump`.** -/
lemma integral_jumpAnnealed_markov (k : ℕ) {F : Ω × (ℕ → Euc d) → ℝ} (hF : Measurable F) {CF : ℝ} (hFb : ∀ z, |F z| ≤ CF)
    (hFk : ∀ ω x y, (∀ i ≤ k, x i = y i) → F (ω, x) = F (ω, y)) {ψ : WClass d → ℝ} (hψ : Measurable ψ) {Cψ : ℝ}
    (hψb : ∀ c, |ψ c| ≤ Cψ) :
    ∫ z, F z * ψ (envAt γ h N (k + 1) z) ∂(jumpAnnealed hd γ P h N hN) =
      ∫ z, F z * markovOp (walkKernel hd) ψ (envAt γ h N k z) ∂(jumpAnnealed hd γ P h N hN) := by
  have hK : Measurable (markovOp (walkKernel hd) ψ) := measurable_markovOp _ hψ
  have hKb : ∀ c, |markovOp (walkKernel hd) ψ c| ≤ Cψ := abs_markovOp_le _ hψb
  rw [integral_jumpAnnealed hd hh hgmc hN hgood hZ hZ0 hZt (G := fun z => F z * ψ (envAt γ h N (k + 1) z))
      (hF.mul (hψ.comp (measurable_envAt hh hgmc hN (k + 1))))
      (C := CF * Cψ) (fun z => abs_mul_le_of_le (hFb z) (hψb _)),
    integral_jumpAnnealed hd hh hgmc hN hgood hZ hZ0 hZt (G := fun z => F z * markovOp (walkKernel hd) ψ (envAt γ h N k z))
      (hF.mul (hK.comp (measurable_envAt hh hgmc hN k)))
      (C := CF * Cψ) (fun z => abs_mul_le_of_le (hFb z) (hKb _))]
  refine integral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  congr 1
  rw [walkOf_of_good hd hN hω]
  exact integral_markov_env hd (γ := γ) (h ω) hω k (hF.comp measurable_prodMk_left) (fun x => hFb _)
    (fun x y hxy => hFk ω x y hxy) hψ hψb

lemma isProbabilityMeasure_jumpAnnealed : IsProbabilityMeasure (jumpAnnealed hd γ P h N hN) := by
  constructor
  rw [jumpAnnealed, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_jumpDensity hd hh hgmc hN hgood hZ hZ0 hZt

omit hZ hZ0 hZt in
lemma map_envAt_zero : (jumpAnnealed hd γ P h N hN).map (envAt γ h N 0) = jumpLaw γ P h N := by
  ext A hA
  rw [Measure.map_apply (measurable_envAt hh hgmc hN 0) hA, jumpLaw_apply hd hh hgmc hN hA,
    jumpAnnealed, withDensity_apply _ (measurable_envAt hh hgmc hN 0 hA), ← lintegral_indicator (measurable_envAt hh hgmc hN 0 hA)]
  have hG : Measurable fun s : WState d => A.indicator (fun c : WClass d => jumpWeight (c : WState d) /
      normalizer d γ (P.map h)) (toClass s) :=
    (((measurable_jumpWeight_class hd).div_const _).indicator hA).comp measurable_toClass
  have := lintegral_jumpWeight_annealed hd hh hgmc hN hgood hG
  convert this using 2 with z
  simp only [indicator, mem_preimage, envAt]
  rfl

lemma isProbabilityMeasure_jumpLaw : IsProbabilityMeasure (jumpLaw γ P h N) := by
  have := isProbabilityMeasure_jumpAnnealed hd hh hgmc hN hgood hZ hZ0 hZt
  rw [← map_envAt_zero hd hh hgmc hN hgood]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_envAt hh hgmc hN 0).aemeasurable).2 inferInstance

/-- **The walk started from `Q_jump` is a stationary chain** for `K`, when `Q_jump` is `K`-invariant (T5 Proposition 6.3): the
two-time correlations along the walk are those of the Markov operator (T6, Claim (7.1) at unit intensity). -/
theorem isStationaryChain_jumpAnnealed (hinv : (walkKernel hd).Invariant (jumpLaw γ P h N)) :
    IsStationaryChain (walkKernel hd) (jumpLaw γ P h N) (jumpAnnealed hd γ P h N hN) (envAt γ h N) := by
  have hPj := isProbabilityMeasure_jumpAnnealed hd hh hgmc hN hgood hZ hZ0 hZt
  have hQj := isProbabilityMeasure_jumpLaw hd hh hgmc hN hgood hZ hZ0 hZt
  have hm := measurable_envAt (γ := γ) hh hgmc hN
  -- the one-time laws
  have hmap : ∀ j, (jumpAnnealed hd γ P h N hN).map (envAt γ h N j) = jumpLaw γ P h N := by
    intro j
    induction j with
    | zero => exact map_envAt_zero hd hh hgmc hN hgood
    | succ j ih =>
      have hfin1 : IsProbabilityMeasure ((jumpAnnealed hd γ P h N hN).map (envAt γ h N (j + 1))) :=
        (Measure.isProbabilityMeasure_map_iff (hm (j + 1)).aemeasurable).2 inferInstance
      ext A hA
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      have hind : Measurable (A.indicator (1 : WClass d → ℝ)) := measurable_one.indicator hA
      have hindb : ∀ c, |A.indicator (1 : WClass d → ℝ) c| ≤ 1 := fun c => by
        by_cases hc : c ∈ A <;> simp [hc]
      have step := integral_jumpAnnealed_markov hd hh hgmc hN hgood hZ hZ0 hZt j (F := fun _ => 1) measurable_const
        (CF := 1) (fun _ => by simp) (fun _ _ _ _ => rfl) hind hindb
      simp only [one_mul] at step
      have hK : ∀ c : WClass d, markovOp (walkKernel hd) (A.indicator 1) c = ((walkKernel hd c) A).toReal := by
        intro c
        rw [markovOp, integral_indicator_one hA, measureReal_def]
      calc ((jumpAnnealed hd γ P h N hN).map (envAt γ h N (j + 1)) A).toReal
          = ∫ z, A.indicator (1 : WClass d → ℝ) (envAt γ h N (j + 1) z) ∂(jumpAnnealed hd γ P h N hN) := by
            rw [Measure.map_apply (hm (j + 1)) hA, ← measureReal_def, ← integral_indicator_one (hm (j + 1) hA)]
            rfl
        _ = ∫ z, markovOp (walkKernel hd) (A.indicator 1) (envAt γ h N j z) ∂(jumpAnnealed hd γ P h N hN) := step
        _ = ∫ c, markovOp (walkKernel hd) (A.indicator 1) c ∂(jumpLaw γ P h N) := by
            rw [← ih, integral_map (hm j).aemeasurable (measurable_markovOp _ hind).aestronglyMeasurable]
        _ = ∫ c, ((walkKernel hd c) A).toReal ∂(jumpLaw γ P h N) := by simp_rw [hK]
        _ = (∫⁻ c, walkKernel hd c A ∂(jumpLaw γ P h N)).toReal := by
            rw [integral_toReal ((walkKernel hd).measurable_coe hA).aemeasurable
              (Filter.Eventually.of_forall fun c => measure_lt_top _ _)]
        _ = (jumpLaw γ P h N A).toReal := by
            rw [← Measure.bind_apply hA (walkKernel hd).aemeasurable]
            congr 1
            exact congrFun (congrArg DFunLike.coe hinv.def) A
  refine ⟨hm, hmap, ?_⟩
  -- the two-time correlations
  intro i m φ ψ hφ hψ ⟨Cφ, hCφ⟩ hψb
  induction m generalizing ψ with
  | zero =>
    simp only [add_zero, Function.iterate_zero, id]
    have hφψ : Measurable fun c : WClass d => φ c * ψ c := hφ.mul hψ
    rw [← hmap i, integral_map (hm i).aemeasurable hφψ.aestronglyMeasurable]
  | succ m ih =>
    obtain ⟨Cψ, hCψ⟩ := hψb
    have step := integral_jumpAnnealed_markov hd hh hgmc hN hgood hZ hZ0 hZt (i + m)
      (F := fun z => φ (envAt γ h N i z)) (hφ.comp (hm i)) (CF := Cφ) (fun z => hCφ _)
      (fun ω x y hxy => by
        simp only [envAt, envState]
        rw [hxy i (by omega)]) hψ hCψ
    rw [show i + (m + 1) = i + m + 1 by omega, step, Function.iterate_succ_apply]
    exact ih (markovOp (walkKernel hd) ψ) (measurable_markovOp _ hψ) ⟨Cψ, abs_markovOp_le _ hCψ⟩

end ChainLaw

end GMCTilings.Environment
