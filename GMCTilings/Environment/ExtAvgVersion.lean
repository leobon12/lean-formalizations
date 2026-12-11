import GMCTilings.Environment.ExtAvgPath
import GMCTilings.Environment.TransCanon

/-!
# T5 Theorem 6.5, Steps 4 and 5: the exterior average is measurable for `𝒜_R ⊗ σ(W)` modulo null sets

For a cone `h` with its process `N` on `Ω`, the Wiener path `w`, the LBM `X` of `ν = ν_h` along `w` and its clock `F`:

* `occB x s`: the occupation measure of `χ_R(X_u) du` up to the LBM time `F(s)` (Brownian time `s`);
* `extMassB x s = occB x s (ℝ^d)`, the exterior clock `C^B_R(s)`, and `sStar T x = inf{s : C^B_R(s) ≥ T}` (rational form);
* `btrue g T x = T⁻¹ ∫ g(𝐋_k(θ_z ωᵉ)) occB x (s*)(dz)`: the exterior average `A^{ext,R}_T G` of Step 5, with the local data computed
  from the exterior part `ωᵉ` of the environment;
* `measurable_btrue`: `btrue g T` is measurable for the completion of `𝒜_R ⊗ σ(W)` (the integrals of `occB` against `C_c` functions
  are the exterior clocks `extClock`, a.s.; Step 4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk
open GMCTilings.Forgetting (aeSigma le_aeSigma)

variable {d : ℕ}

section Defs

variable {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) (R k : ℕ)

/-- The cutoff `χ_R` of `ω`, from the exterior points. -/
noncomputable def chiR (ω : Ω) : Euc d → ℝ := cutN R k ((N ω).restrict (exteriorSet R))

/-- The clock `F` of `ν_h` along `w`. -/
noncomputable def clockOf (x : Ω × BrownianPath d) (s : ℝ≥0) : ℝ≥0 := clock (gmc (alpha d γ) (h x.1)) x.2 s

/-- `∫_0^t χ_R(X_u) f(X_u) du`. -/
noncomputable def occR (f : Euc d → ℝ) (x : Ω × BrownianPath d) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, chiR N R k x.1 ((lbmOf γ h x).path u.toNNReal) * f ((lbmOf γ h x).path u.toNNReal)

/-- The occupation measure of `χ_R(X_u) du` up to the LBM time `F(s)`. -/
noncomputable def occB (x : Ω × BrownianPath d) (s : ℝ≥0) : Measure (Euc d) :=
  occM (lbmOf γ h x).path (chiR N R k x.1) (clockOf γ h x s)

/-- The exterior clock `C^B_R(s)`. -/
noncomputable def extMassB (x : Ω × BrownianPath d) (s : ℝ≥0) : ℝ≥0∞ := occB γ h N R k x s univ

/-- `s_R(T) = inf{s : C^B_R(s) ≥ T}`. -/
noncomputable def sStar (T : ℝ) (x : Ω × BrownianPath d) : ℝ≥0∞ := ratInf (extMassB γ h N R k x) T

/-- The integrand `z ↦ g(𝐋_k(θ_z q))`. -/
noncomputable def psiG (g : (Fin (k + 1) → EnvPair d) → ℝ) (q : EnvPair d) (z : Euc d) : ℝ := g (locs k (shiftEnv z q))

/-- **The exterior average** `A^{ext,R}_T G` of Step 5. -/
noncomputable def btrue (g : (Fin (k + 1) → EnvPair d) → ℝ) (T : ℝ) (x : Ω × BrownianPath d) : ℝ :=
  T⁻¹ * ∫ z, psiG k g (extPart R (envOf γ h N x.1)) z ∂occB γ h N R k x (sStar γ h N R k T x).toNNReal

end Defs

section Measurability

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} {R k : ℕ}

lemma chiR_nonneg (ω : Ω) (z : Euc d) : 0 ≤ chiR N R k ω z := cutN_nonneg _ _ _ _

lemma chiR_le_one (ω : Ω) (z : Euc d) : chiR N R k ω z ≤ 1 := cutN_le_one _ _ _ _

lemma measurable_chiR (ω : Ω) : Measurable (chiR N R k ω) := measurable_cutN_left R k _

lemma measurable_chiR_uncurry (hN : Measurable N) : Measurable fun q : Ω × Euc d => chiR N R k q.1 q.2 :=
  Measurable.comp (g := fun p : Config (Euc d) × Euc d => cutN R k p.1 p.2)
    (f := fun q : Ω × Euc d => ((N q.1).restrict (exteriorSet R), q.2)) (measurable_cutN R k)
    (((measurable_restrict_exterior R).comp (hN.comp measurable_fst)).prodMk measurable_snd)

lemma measurable_path_uncurry (hh : Measurable h) :
    Measurable fun q : (Ω × BrownianPath d) × ℝ => (lbmOf γ h q.1).path q.2.toNNReal := by
  have hX : Measurable fun q : ℝ≥0 × (Ω × BrownianPath d) => (lbmOf γ h q.2).path q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (x : Ω × BrownianPath d) => (lbmOf γ h x).path t)
      (fun x => (lbmOf γ h x).path.continuous) fun t => (PathSpace.measurable_eval t).comp (measurable_lbmOf hh)
  exact Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => (lbmOf γ h q.2).path q.1)
    (f := fun q : (Ω × BrownianPath d) × ℝ => (q.2.toNNReal, q.1)) hX
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

lemma measurable_clockOf (hh : Measurable h) (s : ℝ≥0) : Measurable fun x : Ω × BrownianPath d => (clockOf γ h x s : ℝ) :=
  (Measurable.comp (g := fun p : DistRd d × BrownianPath d => clock (gmc (alpha d γ) p.1) p.2 s)
    (f := fun x : Ω × BrownianPath d => (h x.1, x.2)) (measurable_clock_gmc (alpha d γ) s)
    ((hh.comp measurable_fst).prodMk measurable_snd)).coe_nnreal_real

lemma continuous_clockOf (x : Ω × BrownianPath d) : Continuous fun s : ℝ≥0 => (clockOf γ h x s : ℝ) :=
  NNReal.continuous_coe.comp (continuous_clock_gmc (alpha d γ) (h x.1) x.2)

/-- The integrand of `occR`, jointly measurable. -/
lemma measurable_occIntegrand (hh : Measurable h) (hN : Measurable N) {f : Euc d → ℝ} (hf : Measurable f) :
    Measurable fun q : (Ω × BrownianPath d) × ℝ =>
      chiR N R k q.1.1 ((lbmOf γ h q.1).path q.2.toNNReal) * f ((lbmOf γ h q.1).path q.2.toNNReal) := by
  have hX := measurable_path_uncurry (γ := γ) hh
  refine Measurable.mul ?_ (hf.comp hX)
  exact Measurable.comp (g := fun q : Ω × Euc d => chiR N R k q.1 q.2)
    (f := fun q : (Ω × BrownianPath d) × ℝ => (q.1.1, (lbmOf γ h q.1).path q.2.toNNReal)) (measurable_chiR_uncurry hN)
    ((measurable_fst.comp measurable_fst).prodMk hX)

lemma abs_occIntegrand_le {f : Euc d → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : Ω × BrownianPath d) (u : ℝ) :
    |chiR N R k x.1 ((lbmOf γ h x).path u.toNNReal) * f ((lbmOf γ h x).path u.toNNReal)| ≤ M := by
  rw [abs_mul, abs_of_nonneg (chiR_nonneg _ _)]
  calc chiR N R k x.1 _ * |f _| ≤ 1 * M :=
        mul_le_mul (chiR_le_one _ _) (hfM _) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

lemma intervalIntegrable_occIntegrand {f : Euc d → ℝ} (hf : Measurable f) {M : ℝ} (hfM : ∀ y, |f y| ≤ M)
    (x : Ω × BrownianPath d) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => chiR N R k x.1 ((lbmOf γ h x).path u.toNNReal) * f ((lbmOf γ h x).path u.toNNReal))
      volume a b :=
  intervalIntegrable_of_bound (((measurable_chiR x.1).comp (measurable_pathEval _)).mul (hf.comp (measurable_pathEval _)))
    (abs_occIntegrand_le hfM x) a b

lemma continuous_occR {f : Euc d → ℝ} (hf : Measurable f) {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : Ω × BrownianPath d) :
    Continuous (occR γ h N R k f x) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_occIntegrand hf hfM x) 0

/-- `occR` at a measurable time is measurable. -/
lemma measurable_occR_at (hh : Measurable h) (hN : Measurable N) {f : Euc d → ℝ} (hf : Measurable f) {τ : Ω × BrownianPath d → ℝ} (hτ : Measurable τ) (hτ0 : ∀ x, 0 ≤ τ x) :
    Measurable fun x => occR γ h N R k f x (τ x) := by
  have hI := measurable_occIntegrand (γ := γ) (R := R) (k := k) hh hN hf
  have hS : MeasurableSet {q : (Ω × BrownianPath d) × ℝ | q.2 ∈ Ioc (0 : ℝ) (τ q.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (hτ.comp measurable_fst))
  have hJ : Measurable fun q : (Ω × BrownianPath d) × ℝ => {q : (Ω × BrownianPath d) × ℝ | q.2 ∈ Ioc (0 : ℝ) (τ q.1)}.indicator
      (fun q => chiR N R k q.1.1 ((lbmOf γ h q.1).path q.2.toNNReal) * f ((lbmOf γ h q.1).path q.2.toNNReal)) q :=
    hI.indicator hS
  have e : ∀ x, occR γ h N R k f x (τ x) = ∫ u, {q : (Ω × BrownianPath d) × ℝ | q.2 ∈ Ioc (0 : ℝ) (τ q.1)}.indicator
      (fun q => chiR N R k q.1.1 ((lbmOf γ h q.1).path q.2.toNNReal) * f ((lbmOf γ h q.1).path q.2.toNNReal)) (x, u) := by
    intro x
    rw [occR, intervalIntegral.integral_of_le (hτ0 x), ← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [e]
  exact (hJ.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `∫ f d occB = occR f` at the clock's value. -/
lemma lintegral_occB (x : Ω × BrownianPath d) (s : ℝ≥0) {f : Euc d → ℝ≥0} (hf : Measurable f) {M : ℝ}
    (hfM : ∀ y, |(f y : ℝ)| ≤ M) :
    ∫⁻ y, (f y : ℝ≥0∞) ∂occB γ h N R k x s = ENNReal.ofReal (occR γ h N R k (fun y => (f y : ℝ)) x (clockOf γ h x s)) := by
  rw [occB, lintegral_occM _ (measurable_chiR x.1) _ hf.coe_nnreal_ennreal, occR,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_occIntegrand hf.coe_nnreal_real hfM x 0 _).1
      (ae_of_all _ fun u => mul_nonneg (chiR_nonneg _ _) (NNReal.coe_nonneg _))]
  refine lintegral_congr fun u => ?_
  rw [ENNReal.ofReal_mul (chiR_nonneg _ _), ENNReal.ofReal_coe_nnreal]

lemma isFiniteMeasure_occB (x : Ω × BrownianPath d) (s : ℝ≥0) : IsFiniteMeasure (occB γ h N R k x s) :=
  isFiniteMeasure_occM _ (measurable_chiR x.1) (chiR_le_one x.1) _

end Measurability

/-! ### Measurability for the completed exterior σ-algebra -/

section Exterior

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)} {R k : ℕ}

/-- The completion of `𝒜_R ⊗ σ(W)` for `P ⊗ P_0`. -/
noncomputable abbrev extH (P : Measure Ω) (R : ℕ) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) :
    MeasurableSpace (Ω × BrownianPath d) :=
  aeSigma (ae (P.prod (euclideanWienerLaw d))) ((extSigmaU R h N).prod inferInstance)

/-- **The exterior part of the environment is `𝒜_R`-measurable modulo null sets** (locality of the chaos, GST-W3). -/
lemma measurable_extPart_aeP (hd : 3 ≤ d) (hh : Measurable h) (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (R : ℕ) :
    Measurable[aeSigma (ae P) (extSigmaU R h N)] fun ω => extPart R (envOf γ h N ω) := by
  have hE : ∀ᵐ f ∂(P.map h), ∃ ν, IsGMCLimit (alpha d γ) f ν := by
    have h1 : ∀ᵐ f ∂(P.map h), f ∈ fullFields d (alpha d γ) :=
      (ae_map_iff hh.aemeasurable (measurableSet_fullFields hd _)).2 hfull
    filter_upwards [h1] with f hf
    exact ⟨_, gmc_isGMCLimit hf.1.1⟩
  have h1 := Forgetting.measurable_gmc_restrict (μ := P.map h) hE R
  have h2 := measurable_aeSigma_comp_map hh.aemeasurable h1
  have h3 : Measurable[aeSigma (ae P) (extSigmaU R h N)] fun ω => (gmc (alpha d γ) (h ω)).restrict (exteriorSet R) :=
    measurable_aeSigma_mono (comap_sigR_le_extSigmaU R h N) h2
  have h4 : Measurable[aeSigma (ae P) (extSigmaU R h N)] fun ω => (N ω).restrict (exteriorSet R) :=
    (measurable_restrict_extSigmaU R h).mono (le_aeSigma _ _) le_rfl
  exact h3.prodMk h4

lemma measurable_extPart_H (hd : 3 ≤ d) (hh : Measurable h) (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) :
    Measurable[extH P R h N] fun x : Ω × BrownianPath d => extPart R (envOf γ h N x.1) :=
  measurable_aeSigma_fst (Q := euclideanWienerLaw d) (measurable_extPart_aeP hd hh hfull R)

lemma measurable_snd_H : Measurable[extH P R h N] (Prod.snd : Ω × BrownianPath d → BrownianPath d) :=
  measurable_aeSigma_snd

/-- **Step 4 along one path**: the occupation integral of `f` is the exterior clock. -/
lemma occR_eq_extClock (hd : 3 ≤ d) {ω : Ω} (hω1 : h ω ∈ fullFields d (alpha d γ)) (hω2 : envOf γ h N ω ∈ goodPair d)
    {f : Euc d → ℝ≥0} (hfc : Continuous f) (hfs : HasCompactSupport f) (s : ℝ≥0) :
    ∀ᵐ w ∂euclideanWienerLaw d, occR γ h N R k (fun y => (f y : ℝ)) (ω, w) (clockOf γ h (ω, w) s) =
      (extClock R k f (extPart R (envOf γ h N ω)) w s : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hlf, hdec, hfull, -⟩ := fullFields_props hd hω1
  have hreg := regPair_of_mem_goodPair hd1 hω2
  have hNe1 : LocFinite ((N ω).restrict (exteriorSet R)) := hreg.2.1.restrict _
  have hNe2 : (N ω).restrict (exteriorSet R) univ = ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_exteriorSet_eq_top hreg.2.1 hreg.2.2.2 R
  have hφc := continuous_wt R k hfc hNe1 hNe2
  have hφs := hasCompactSupport_wt R k hfs ((N ω).restrict (exteriorSet R))
  obtain ⟨δ', hδ', hdec'⟩ := exists_isLocallyDecaying_wMeas hd1 hdec hφc hφs
  have := isFiniteMeasure_wMeas (gmc (alpha d γ) (h ω)) hφc hφs
  have hex : ∀ᵐ w ∂euclideanWienerLaw d,
      ClockExists (wMeas (gmc (alpha d γ) (h ω)) (wt R k f ((N ω).restrict (exteriorSet R)))) w := by
    filter_upwards [ae_clockExists hd2 hδ' hdec' 0] with w hw
    rwa [pathFrom_zero] at hw
  obtain ⟨M, hM⟩ := (NNReal.continuous_coe.comp hfc).bounded_above_of_compact_support (hfs.comp_left NNReal.coe_zero)
  have hM' : ∀ y, |(f y : ℝ)| ≤ M := fun y => by
    have := hM y
    rwa [Real.norm_eq_abs] at this
  filter_upwards [hfull, hex] with w hw1 hw2
  have e1 := extClock_eq_lintegral_occM (ν := gmc (alpha d γ) (h ω)) hreg.2.1 hreg.2.2.2 R k hfc hfs hw1.1 hw1.2 hw2 s
  have e2 := lintegral_occB (γ := γ) (h := h) (N := N) (R := R) (k := k) (ω, w) s hfc.measurable hM'
  have e3 : (extClock R k f (extPart R (envOf γ h N ω)) w s : ℝ≥0∞) =
      ENNReal.ofReal (occR γ h N R k (fun y => (f y : ℝ)) (ω, w) (clockOf γ h (ω, w) s)) := e1.trans e2
  have hnn : 0 ≤ occR γ h N R k (fun y => (f y : ℝ)) (ω, w) (clockOf γ h (ω, w) s) :=
    intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun u _ => mul_nonneg (chiR_nonneg _ _) (NNReal.coe_nonneg _)
  have := congrArg ENNReal.toReal e3
  rw [ENNReal.toReal_ofReal hnn, ENNReal.coe_toReal] at this
  exact this.symm

/-- **The occupation integrals at Brownian time `s` are measurable for the completed exterior σ-algebra.** -/
lemma measurable_occR_H (hd : 3 ≤ d) (hh : Measurable h) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d)
    {f : Euc d → ℝ≥0} (hfc : Continuous f) (hfs : HasCompactSupport f) (s : ℝ≥0) :
    Measurable[extH P R h N] fun x => occR γ h N R k (fun y => (f y : ℝ)) x (clockOf γ h x s) := by
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hE := measurable_extClock R k hfc.measurable s
  have hv : Measurable[extH P R h N] fun x : Ω × BrownianPath d => (extClock R k f (extPart R (envOf γ h N x.1)) x.2 s : ℝ) :=
    (Measurable.comp (g := fun p : EnvPair d × BrownianPath d => extClock R k f p.1 p.2 s)
      (f := fun x : Ω × BrownianPath d => (extPart R (envOf γ h N x.1), x.2)) hE
      ((measurable_extPart_H hd hh hfull).prodMk measurable_snd_H)).coe_nnreal_real
  have hvf : Measurable fun x : Ω × BrownianPath d => (extClock R k f (extPart R (envOf γ h N x.1)) x.2 s : ℝ) :=
    (Measurable.comp (g := fun p : EnvPair d × BrownianPath d => extClock R k f p.1 p.2 s)
      (f := fun x : Ω × BrownianPath d => (extPart R (envOf γ h N x.1), x.2)) hE
      (((measurable_extPart R).comp ((measurable_envOf hh hgα hN).comp measurable_fst)).prodMk measurable_snd)).coe_nnreal_real
  have huf : Measurable fun x => occR γ h N R k (fun y => (f y : ℝ)) x (clockOf γ h x s) :=
    measurable_occR_at hh hN hfc.measurable.coe_nnreal_real (measurable_clockOf hh s) fun x => NNReal.coe_nonneg _
  have hS : MeasurableSet {x : Ω × BrownianPath d | occR γ h N R k (fun y => (f y : ℝ)) x (clockOf γ h x s) =
      (extClock R k f (extPart R (envOf γ h N x.1)) x.2 s : ℝ)} := measurableSet_eq_fun huf hvf
  have hae : (fun x => occR γ h N R k (fun y => (f y : ℝ)) x (clockOf γ h x s)) =ᶠ[ae (P.prod (euclideanWienerLaw d))]
      fun x => (extClock R k f (extPart R (envOf γ h N x.1)) x.2 s : ℝ) := by
    refine (Measure.ae_prod_iff_ae_ae hS).2 ?_
    filter_upwards [hfull, hgood] with ω hω1 hω2
    exact occR_eq_extClock hd hω1 hω2 hfc hfs s
  exact Forgetting.Measurable.aeSigma_congr hv hae

lemma bound_of_Cc {f : Euc d → ℝ≥0} (hfc : Continuous f) (hfs : HasCompactSupport f) : ∃ M : ℝ, ∀ y, |(f y : ℝ)| ≤ M := by
  obtain ⟨M, hM⟩ := (NNReal.continuous_coe.comp hfc).bounded_above_of_compact_support (hfs.comp_left NNReal.coe_zero)
  exact ⟨M, fun y => by have := hM y; rwa [Real.norm_eq_abs] at this⟩

/-- Joint measurability in the Brownian time. -/
lemma measurable_occR_H_uncurry (hd : 3 ≤ d) (hh : Measurable h) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d)
    {f : Euc d → ℝ≥0} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (extH P R h N)]
      fun q : ℝ≥0 × (Ω × BrownianPath d) => occR γ h N R k (fun y => (f y : ℝ)) q.2 (clockOf γ h q.2 q.1) := by
  obtain ⟨M, hM⟩ := bound_of_Cc hfc hfs
  exact measurable_uncurry_of_continuous_of_measurable (m := extH P R h N)
    (u := fun (s : ℝ≥0) (x : Ω × BrownianPath d) => occR γ h N R k (fun y => (f y : ℝ)) x (clockOf γ h x s))
    (fun x => (continuous_occR hfc.measurable.coe_nnreal_real hM x).comp (continuous_clockOf x))
    (fun s => measurable_occR_H hd hh hN hfull hgood hfc hfs s)

lemma massB_eq_iSup (x : Ω × BrownianPath d) (s : ℝ≥0) :
    extMassB γ h N R k x s = ⨆ n : ℕ, ENNReal.ofReal (occR γ h N R k (fun y => (bumpN n y : ℝ)) x (clockOf γ h x s)) := by
  have hb : ∀ n : ℕ, ∀ y : Euc d, |(bumpN n y : ℝ)| ≤ 1 := fun n y => by
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast bumpN_le_one n y
  simp_rw [← lintegral_occB x s (continuous_bumpN _).measurable (hb _)]
  rw [← lintegral_iSup (fun n => (continuous_bumpN n).measurable.coe_nnreal_ennreal)
    (fun i j hij y => ENNReal.coe_le_coe.2 (bumpN_mono y hij))]
  simp_rw [iSup_bumpN]
  rw [lintegral_one]
  rfl

lemma measurable_massB_H_uncurry (hd : 3 ≤ d) (hh : Measurable h) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (extH P R h N)]
      fun q : ℝ≥0 × (Ω × BrownianPath d) => extMassB γ h N R k q.2 q.1 := by
  simp_rw [massB_eq_iSup]
  exact Measurable.iSup fun n =>
    (measurable_occR_H_uncurry hd hh hN hfull hgood (continuous_bumpN n) (hasCompactSupport_bumpN n)).ennreal_ofReal

lemma measurable_sStar_H (hd : 3 ≤ d) (hh : Measurable h) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) (T : ℝ) :
    Measurable[extH P R h N] (sStar γ h N R k T) := by
  have hm := measurable_massB_H_uncurry (R := R) (k := k) hd hh hN hfull hgood
  unfold sStar ratInf
  refine Measurable.iInf fun q => Measurable.ite ?_ (@measurable_const _ _ _ (extH P R h N) _)
    (@measurable_const _ _ _ (extH P R h N) _)
  have hq : Measurable[extH P R h N] fun x : Ω × BrownianPath d => extMassB γ h N R k x (Real.toNNReal q) :=
    Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => extMassB γ h N R k q.2 q.1)
      (f := fun x : Ω × BrownianPath d => (Real.toNNReal q, x)) hm (measurable_const.prodMk measurable_id)
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const hq)

lemma measurable_occB_sStar_H (hd : 3 ≤ d) (hh : Measurable h) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d) (T : ℝ) :
    Measurable[extH P R h N] fun x => occB γ h N R k x (sStar γ h N R k T x).toNNReal := by
  refine measurable_measure_of_lintegral_Cc (mα := extH P R h N) (fun x => isFiniteMeasure_occB x _) fun f hfc hfs => ?_
  obtain ⟨M, hM⟩ := bound_of_Cc hfc hfs
  simp_rw [lintegral_occB _ _ hfc.measurable hM]
  have hj := measurable_occR_H_uncurry (R := R) (k := k) hd hh hN hfull hgood hfc hfs
  have hs := (measurable_sStar_H (R := R) (k := k) hd hh hN hfull hgood T).ennreal_toNNReal
  exact (Measurable.comp (g := fun q : ℝ≥0 × (Ω × BrownianPath d) => occR γ h N R k (fun y => (f y : ℝ)) q.2 (clockOf γ h q.2 q.1))
    (f := fun x : Ω × BrownianPath d => ((sStar γ h N R k T x).toNNReal, x)) hj (hs.prodMk measurable_id)).ennreal_ofReal

lemma measurable_psiG {g : (Fin (k + 1) → EnvPair d) → ℝ} (hgm : Measurable g) :
    Measurable fun p : EnvPair d × Euc d => psiG k g p.1 p.2 :=
  (hgm.comp (measurable_locs k)).comp (Measurable.comp (g := fun q : Euc d × EnvPair d => shiftEnv q.1 q.2)
    (f := fun p : EnvPair d × Euc d => (p.2, p.1)) measurable_shiftEnv (measurable_snd.prodMk measurable_fst))

/-- **The exterior average is measurable for the completion of `𝒜_R ⊗ σ(W)`.** -/
theorem measurable_btrue_H (hd : 3 ≤ d) (hh : Measurable h) (hN : Measurable N)
    (hfull : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ)) (hgood : ∀ᵐ ω ∂P, envOf γ h N ω ∈ goodPair d)
    {g : (Fin (k + 1) → EnvPair d) → ℝ} (hgm : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (T : ℝ) :
    Measurable[extH P R h N] (btrue γ h N R k g T) := by
  have hμ := measurable_occB_sStar_H (R := R) (k := k) hd hh hN hfull hgood T
  have hf : Measurable[(extH P R h N).prod inferInstance]
      fun p : (Ω × BrownianPath d) × Euc d => psiG k g (extPart R (envOf γ h N p.1.1)) p.2 :=
    Measurable.comp (g := fun p : EnvPair d × Euc d => psiG k g p.1 p.2)
      (f := fun p : (Ω × BrownianPath d) × Euc d => (extPart R (envOf γ h N p.1.1), p.2)) (measurable_psiG hgm)
      (((measurable_extPart_H hd hh hfull).comp (@measurable_fst _ _ (extH P R h N) _)).prodMk
        (@measurable_snd _ _ (extH P R h N) _))
  have hI := measurable_integral_of_finite (mα := extH P R h N) hμ (fun x => isFiniteMeasure_occB x _) hf
    (C := C) fun p => hC _
  unfold btrue
  exact hI.const_mul _

end Exterior

end GMCTilings.Environment
