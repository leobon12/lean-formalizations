import GMCTilings.Environment.TransCanon
import GMCTilings.Environment.RootExchange
import GMCTilings.Environment.LBMFinal
import GMCTilings.Rerooting.Polar
import GMCTilings.Voronoi.Inputs

/-!
# Step 2 of T5 Theorem 6.5: the environment seen from the LBM is stationary (`LBMStationarityInput`)

T5 Lemma 6.0 through the rerooting (6.D) (`Rerooting.rerootingInput`), with the Poisson decoration done *before* rerooting, as in
`Decoration.lean`: for a functional `Θ` of the decorated environment and of the continuous two-sided path, `decorL Θ` averages `Θ`
over the Poisson process of the intensity in the data of `RerootingInput`. The rerooting at time `t` preserves the law of these data,
and the mapping theorem at the (random but fixed) similarity turns the rerooted average into the average of `Θ` at the rerooted
decorated environment (`decorL_rerooted`). For `Θ` built from a dilation-invariant `Φ`, the random scale `R_t` drops out.

* (a) `lintegral_envLBM_eq`: at every fixed time, `θ_{X_t} ω` has the law of `ω` on dilation-invariant functions;
* (b) `map_seqShift_blockAvg`: the integer-time blocks of a dilation-invariant `G` are a stationary sequence;
* **`lbmStationarityInput : LBMStationarityInput`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk

variable {d : ℕ}

/-! ### Algebra of translations and dilations -/

lemma shiftEnv_simPair {p : EnvPair d} (hp : RegPair p) (z w : Euc d) {R : ℝ} (hR : 0 < R) :
    shiftEnv w (simPair z R p) = simPair 0 R (simPair (z + R • w) 1 p) := by
  have hq := hp.simPair z hR
  rw [shiftEnv_eq hq.1 hq.2.1, simPair_simPair z w hR one_pos, simPair_simPair (z + R • w) 0 one_pos hR, smul_zero,
    add_zero, mul_one, one_mul]

lemma DilInv.apply_shiftEnv_simPair {β : Type*} {Φ : EnvPair d → β} (hΦ : DilInv Φ) {p : EnvPair d} (hp : RegPair p)
    (z w : Euc d) {R : ℝ} (hR : 0 < R) : Φ (shiftEnv w (simPair z R p)) = Φ (shiftEnv (z + R • w) p) := by
  rw [shiftEnv_simPair hp z w hR, hΦ _ (hp.simPair _ one_pos) R hR, shiftEnv_eq hp.1 hp.2.1]

lemma shiftEnv_zero {p : EnvPair d} (h1 : LocFinite p.1) (h2 : LocFinite p.2) : shiftEnv 0 p = p := by
  rw [shiftEnv_eq h1 h2, simPair_zero_one]

/-! ### The Poisson average of a functional of the decorated environment and the path -/

/-- `Θ̄(f, M, ν, X) = ∫ Θ((ν, N), X) Π_M(dN)`, with `X` read through its rational values. -/
noncomputable def decorL (Θ : EnvPair d × GMCTilings.Rerooting.PathR d → ℝ≥0∞)
    (q : DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d)) : ℝ≥0∞ :=
  ∫⁻ n, Θ ((q.2.2.1, n), GMCTilings.Rerooting.extR fun r : ℚ => q.2.2.2 r) ∂(pppLaw (lfCut q.2.1))

lemma measurable_decorL {Θ : EnvPair d × GMCTilings.Rerooting.PathR d → ℝ≥0∞} (hΘ : Measurable Θ) : Measurable (decorL Θ) := by
  let κ : Kernel (DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d)) (Config (Euc d)) :=
    ⟨fun q => pppLaw (lfCut q.2.1), (measurable_pppLaw_lfCut Voronoi.poissonInput).comp (measurable_fst.comp measurable_snd)⟩
  have : IsMarkovKernel κ := ⟨fun q => (Voronoi.poissonInput.spec (lfCut q.2.1)).1.prob⟩
  have hrat : Measurable fun q : DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d) => fun r : ℚ => q.2.2.2 r :=
    measurable_pi_iff.2 fun r => (measurable_pi_apply (r : ℝ)).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hint : Measurable fun p : (DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d)) × Config (Euc d) =>
      Θ ((p.1.2.2.1, p.2), GMCTilings.Rerooting.extR fun r : ℚ => p.1.2.2.2 r) :=
    hΘ.comp (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd).prodMk
      (GMCTilings.Rerooting.measurable_extR.comp (hrat.comp measurable_fst)))
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) hint

/-- The original side: for a continuous path, the average over the Poisson process of the field's intensity. -/
lemma decorL_orig {Θ : EnvPair d × GMCTilings.Rerooting.PathR d → ℝ≥0∞} (γ : ℝ) (f : DistRd d) {X : ℝ → Euc d} (hX : Continuous X) :
    decorL Θ (f, gmc γ f, gmc (alpha d γ) f, X) = ∫⁻ n, Θ ((gmc (alpha d γ) f, n), ⟨X, hX⟩) ∂(pppLaw (gmc γ f)) := by
  have := Spec.isLocallyFiniteMeasure_gmc γ f
  simp only [decorL, lfCut_of_locallyFinite, GMCTilings.Rerooting.extR_of_continuous hX]

/-- **The rerooted side**: the mapping theorem at the similarity `S_{X_t, R}`. -/
lemma decorL_rerooted {Θ : EnvPair d × GMCTilings.Rerooting.PathR d → ℝ≥0∞} (hΘ : Measurable Θ) (γ t : ℝ) (f : DistRd d) {X : ℝ → Euc d}
    (hX : Continuous X) {R : ℝ} (hR : 0 < R) :
    decorL Θ (rerootedEnv γ t R f X) =
      ∫⁻ n, Θ (simPair (X t) R (gmc (alpha d γ) f, n), ⟨fun s => R⁻¹ • (X (t + s) - X t), by fun_prop⟩)
        ∂(pppLaw (gmc γ f)) := by
  have := Spec.isLocallyFiniteMeasure_gmc γ f
  have hlf : IsLocallyFiniteMeasure ((gmc γ f).map (simPt (X t) R)) := isLocallyFiniteMeasure_map_simPt hR
  have hcont : Continuous fun s => R⁻¹ • (X (t + s) - X t) := by fun_prop
  have hmap : Measurable fun n : Config (Euc d) => n.map (simPt (X t) R) := Measure.measurable_map _ (measurable_simPt _ _)
  have hppp := pppLaw_map_of_spec Voronoi.poissonInput (M := gmc γ f) (measurable_simPt (X t) R)
  have e1 : (gmc γ f).map (fun y => R⁻¹ • (y - X t)) = (gmc γ f).map (simPt (X t) R) := rfl
  simp only [decorL, rerootedEnv]
  rw [e1, lfCut_of_locallyFinite, hppp, lintegral_map _ hmap, GMCTilings.Rerooting.extR_of_continuous hcont]
  · rfl
  · exact hΘ.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

/-! ### The rerooting identity for decorated functionals -/

lemma locFinite_gmc (β : ℝ) (f : DistRd d) : LocFinite (gmc β f) := fun _ => by
  have := Spec.isLocallyFiniteMeasure_gmc β f
  exact measure_closedBall_lt_top.ne

lemma regPair_gmc (hd : 1 ≤ d) (β : ℝ) (f : DistRd d) {n : Config (Euc d)} (hn : n ∈ goodSet d) : RegPair (gmc β f, n) :=
  regPair_of_mem_goodPair hd ⟨hn, locFinite_gmc β f⟩

section Cone

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d}

/-- **The rerooting identity**, for a functional of the decorated environment and the path. -/
lemma exists_lintegral_decorL_reroot (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) (t : ℝ)
    {Θ : EnvPair d × GMCTilings.Rerooting.PathR d → ℝ≥0∞} (hΘ : Measurable Θ) :
    ∃ Rt : DistRd d × (ℝ → Euc d) × ℝ → ℝ, (∀ y, 0 < Rt y) ∧
      ∫⁻ x, decorL Θ (rerootedEnv γ t (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) ∂(rerootQ P h) =
        ∫⁻ x, decorL Θ (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) ∂(rerootQ P h) := by
  have hL := lbmInput
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hgγ : Measurable (gmc γ : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d γ
  have := isProbabilityMeasure_rerootQ (P := P) hc.measurable.aemeasurable
  have hXm := measurable_rerootX (d := d) hL hγ
  obtain ⟨Rt, hRm, hRpos, hlaw⟩ := GMCTilings.Rerooting.rerootingInput d γ hγ Ω inferInstance P inferInstance h hc t
  change (rerootQ P h).map (fun x => rerootedEnv γ t (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) =
    (rerootQ P h).map (fun x => (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x)) at hlaw
  refine ⟨Rt, hRpos, ?_⟩
  have hOm : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ =>
      (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) :=
    measurable_fst.prodMk ((hgγ.comp measurable_fst).prodMk ((hgα.comp measurable_fst).prodMk hXm))
  have hLm : Measurable (fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ =>
      rerootedEnv γ t (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) := by
    have hZ : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => rerootX γ x t :=
      measurable_rerootX_apply hL hγ t
    have hRx : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => Rt (x.1, rerootX γ x, x.2.2.2) :=
      hRm.comp (measurable_fst.prodMk (hXm.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    unfold rerootedEnv
    refine (measurable_coneMove_comp _ _ hZ hRx (fun x => hRpos _) measurable_fst).prodMk
      ((measurable_gmc_map_simPt hgγ measurable_fst hZ hRx).prodMk ?_)
    refine (measurable_simMeasure_gmc hgα measurable_fst hZ hRx).prodMk ?_
    refine measurable_pi_iff.2 fun s => ?_
    exact (hRx.inv).smul ((measurable_rerootX_apply hL hγ (t + s)).sub hZ)
  rw [← lintegral_map' (measurable_decorL hΘ).aemeasurable hLm.aemeasurable, hlaw, lintegral_map (measurable_decorL hΘ) hOm]

/-- The second branch starts at `0`, `rerootQ`-a.s. -/
lemma ae_rerootQ_start_snd (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ x ∂(rerootQ P h), (lbmPath (gmc (alpha d γ) x.1) x.2.2.1).path 0 = 0 := by
  set S : Set (DistRd d × BrownianPath d) := {p | (lbmPath (gmc (alpha d γ) p.1) p.2).path 0 = 0} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_lbm_eval lbmInput hγ measurable_fst measurable_snd measurable_const) measurable_const
  have hI : Measurable (Sᶜ.indicator (1 : DistRd d × BrownianPath d → ℝ≥0∞)) := measurable_one.indicator hS.compl
  have h1 : ∫⁻ x, Sᶜ.indicator (1 : DistRd d × BrownianPath d → ℝ≥0∞) (x.1, x.2.2.1) ∂(rerootQ P h) = 0 := by
    rw [lintegral_rerootQ_snd hI]
    have hz : ∀ᵐ f ∂(P.map h), ∫⁻ w, Sᶜ.indicator (1 : DistRd d × BrownianPath d → ℝ≥0∞) (f, w) ∂euclideanWienerLaw d = 0 := by
      filter_upwards [lbmInput.start d γ hγ Ω inferInstance P inferInstance h hc] with f hf
      rw [lintegral_congr_ae (hf.mono fun w hw => indicator_of_notMem (by simpa [hSdef] using hw) _)]
      simp
    rw [lintegral_congr_ae hz]
    simp
  have hm : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ =>
      Sᶜ.indicator (1 : DistRd d × BrownianPath d → ℝ≥0∞) (x.1, x.2.2.1) :=
    hI.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  filter_upwards [(lintegral_eq_zero_iff hm).1 h1] with x hx
  by_contra hne
  have : Sᶜ.indicator (1 : DistRd d × BrownianPath d → ℝ≥0∞) (x.1, x.2.2.1) = 1 :=
    indicator_of_mem (show (x.1, x.2.2.1) ∈ Sᶜ from hne) 1
  rw [Pi.zero_apply] at hx
  rw [hx] at this
  exact zero_ne_one this

/-- The good event of `rerootQ`: a continuous two-sided path from `0`, and a good Poisson process. -/
lemma ae_rerootQ_good (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ x ∂(rerootQ P h), Continuous (rerootX γ x) ∧ rerootX γ x 0 = 0 ∧ pppLaw (gmc γ x.1) (goodSet d)ᶜ = 0 := by
  have hgγ : Measurable (gmc γ : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d γ
  have hset : MeasurableSet {f : DistRd d | pppLaw (gmc γ f) (goodSet d)ᶜ = 0} :=
    (GMCTilings.Poisson.measurable_pppLaw_apply measurableSet_goodSet.compl hgγ (Spec.sigmaFinite_gmc γ))
      (measurableSet_singleton 0)
  have hgood : ∀ᵐ f ∂(P.map h), pppLaw (gmc γ f) (goodSet d)ᶜ = 0 :=
    (ae_map_iff hc.measurable.aemeasurable hset).2
      (ae_pppLaw_goodSet_compl massBoundsInput (ConeMass.coneMassInput_of_gmcInput gmcInput massBoundsInput) hγ hc)
  filter_upwards [ae_rerootQ_start lbmInput hγ hc, ae_rerootQ_start_snd hγ hc, ae_rerootQ_of_ae hgood] with x h1 h2 h3
  have h0 : rerootX γ x 0 = 0 := by
    simp only [rerootX, twoSidedLBM, le_refl, ↓reduceIte, Real.toNNReal_zero]
    exact h1
  exact ⟨GMCTilings.Rerooting.continuous_twoSidedLBM (h1.trans h2.symm), h0, h3⟩

lemma rerootX_of_nonneg (x : DistRd d × BrownianPath d × BrownianPath d × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    rerootX γ x s = (lbmPath (gmc (alpha d γ) x.1) x.2.1).path s.toNNReal := by
  simp only [rerootX, twoSidedLBM, hs, ↓reduceIte]

/-! ### From `P ⊗ Wiener` with the process to the decorated `rerootQ` -/

/-- **Transfer**: an integral over the cone, its process and the Wiener path is the Poisson average under `rerootQ`. -/
lemma lintegral_prod_eq_rerootQ (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {N : Ω → Config (Euc d)}
    (hcox : IsCoxGiven h N (gmc γ) P) {g₀ : (DistRd d × Config (Euc d)) × BrownianPath d → ℝ≥0∞} (hg₀ : Measurable g₀) :
    ∫⁻ y, g₀ ((h y.1, N y.1), y.2) ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ x, ∫⁻ n, g₀ ((x.1, n), x.2.1) ∂(pppLaw (gmc γ x.1)) ∂(rerootQ P h) := by
  have hh := hc.measurable
  have hgγ : Measurable (gmc γ : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d γ
  set κ := GMCTilings.Poisson.pppKernel hgγ (Spec.sigmaFinite_gmc γ) with hκ
  have hker : Measurable fun f : DistRd d => pppLaw (gmc γ f) := κ.measurable
  have hprob : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (gmc γ f)) := fun f =>
    (have := Spec.sigmaFinite_gmc γ f; (GMCTilings.Poisson.pppLaw_spec (gmc γ f)).1.prob)
  have hH : Measurable fun p : DistRd d × BrownianPath d => ∫⁻ n, g₀ ((p.1, n), p.2) ∂(pppLaw (gmc γ p.1)) := by
    have := Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
      (f := fun q : (DistRd d × BrownianPath d) × Config (Euc d) => g₀ ((q.1.1, q.2), q.1.2))
      (hg₀.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd |>.prodMk (measurable_snd.comp measurable_fst)))
    exact this
  have hg₁ : Measurable fun y : Ω × BrownianPath d => g₀ ((h y.1, N y.1), y.2) :=
    hg₀.comp (((hh.comp measurable_fst).prodMk (hcox.measurable.comp measurable_fst)).prodMk measurable_snd)
  rw [lintegral_rerootQ_fst hH, lintegral_map (hH.lintegral_prod_right') hh, lintegral_prod _ hg₁.aemeasurable]
  have hq : Measurable fun q : DistRd d × Config (Euc d) => ∫⁻ w, g₀ (q, w) ∂euclideanWienerLaw d :=
    hg₀.lintegral_prod_right'
  rw [hcox.lintegral_eq hh hker hprob hq]
  refine lintegral_congr fun ω => ?_
  have := hprob (h ω)
  exact lintegral_lintegral_swap ((hg₀.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)

end Cone

/-! ### (a): the environment seen from the LBM at a fixed time -/

lemma ae_pppLaw_mem_goodSet {M : Measure (Euc d)} (hM : pppLaw M (goodSet d)ᶜ = 0) : ∀ᵐ n ∂(pppLaw M), n ∈ goodSet d :=
  (measure_eq_zero_iff_ae_notMem.1 hM).mono fun n hn => by simpa using hn

lemma locFinite_of_mem_goodSet {n : Config (Euc d)} (hn : n ∈ goodSet d) : LocFinite n :=
  fun R => measure_closedBall_ne_top_of_mem hn R

/-- The functional of (a): `Θ(p, Y) = Φ(θ_{Y_0} p)`. -/
noncomputable def thetaA (Φ : EnvPair d → ℝ≥0∞) (q : EnvPair d × GMCTilings.Rerooting.PathR d) : ℝ≥0∞ :=
  Φ (shiftEnv (q.2 0) q.1)

lemma measurable_thetaA {Φ : EnvPair d → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (thetaA Φ) := by
  have h0 : Measurable fun q : EnvPair d × GMCTilings.Rerooting.PathR d => q.2 0 :=
    (GMCTilings.Rerooting.measurable_evalR 0).comp measurable_snd
  have h1 : Measurable fun q : EnvPair d × GMCTilings.Rerooting.PathR d => shiftEnv (q.2 0) q.1 :=
    Measurable.comp (g := fun q : Euc d × EnvPair d => shiftEnv q.1 q.2)
      (f := fun q : EnvPair d × GMCTilings.Rerooting.PathR d => (q.2 0, q.1)) measurable_shiftEnv (h0.prodMk measurable_fst)
  unfold thetaA
  exact hΦ.comp h1

/-- The functional of (b): `Θ(p, Y) = Φ̂((∫_j^{j+1} G(θ_{Y_s} p) ds)_j)`. -/
noncomputable def thetaB (G : EnvPair d → ℝ) (Φ : (ℕ → ℝ) → ℝ≥0∞) (q : EnvPair d × GMCTilings.Rerooting.PathR d) : ℝ≥0∞ :=
  Φ fun j : ℕ => ∫ s in (j : ℝ)..((j : ℝ) + 1), G (shiftEnv (q.2 s) q.1)

lemma measurable_thetaB {G : EnvPair d → ℝ} (hG : Measurable G) {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (thetaB G Φ) := by
  have hev : Measurable fun r : (EnvPair d × GMCTilings.Rerooting.PathR d) × ℝ => r.1.2 r.2 := by
    have hu := measurable_uncurry_of_continuous_of_measurable
      (u := fun (s : ℝ) (Y : GMCTilings.Rerooting.PathR d) => Y s) (fun Y => Y.continuous)
      fun s => GMCTilings.Rerooting.measurable_evalR s
    exact hu.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hjoint : Measurable fun r : (EnvPair d × GMCTilings.Rerooting.PathR d) × ℝ => G (shiftEnv (r.1.2 r.2) r.1.1) :=
    hG.comp (Measurable.comp (g := fun q : Euc d × EnvPair d => shiftEnv q.1 q.2)
      (f := fun r : (EnvPair d × GMCTilings.Rerooting.PathR d) × ℝ => (r.1.2 r.2, r.1.1)) measurable_shiftEnv
      (hev.prodMk (measurable_fst.comp measurable_fst)))
  have hj : ∀ j : ℕ, Measurable fun q : EnvPair d × GMCTilings.Rerooting.PathR d =>
      ∫ s in (j : ℝ)..((j : ℝ) + 1), G (shiftEnv (q.2 s) q.1) := by
    intro j
    have e : ∀ q : EnvPair d × GMCTilings.Rerooting.PathR d, (∫ s in (j : ℝ)..((j : ℝ) + 1), G (shiftEnv (q.2 s) q.1)) =
        ∫ s in Ioc (j : ℝ) ((j : ℝ) + 1), G (shiftEnv (q.2 s) q.1) := fun q => intervalIntegral.integral_of_le (by linarith)
    simp_rw [e]
    exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (j : ℝ) ((j : ℝ) + 1)))).measurable
  unfold thetaB
  exact hΦ.comp (measurable_pi_iff.2 hj)

section Props

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d}
  {N : Ω → Config (Euc d)}

/-- **(a)** At every fixed time `t`, `θ_{X_t} ω` has the law of `ω` on dilation-invariant functions. -/
theorem lintegral_envLBM_eq (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hcox : IsCoxGiven h N (gmc γ) P) (t : ℝ≥0) {Φ : EnvPair d → ℝ≥0∞} (hΦ : Measurable Φ) (hinv : DilInv Φ) :
    ∫⁻ y, Φ (envLBM γ h N t y) ∂(P.prod (euclideanWienerLaw d)) = ∫⁻ ω, Φ (envOf γ h N ω) ∂P := by
  have hd : 1 ≤ d := one_le_of_inRange hγ
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hΘ := measurable_thetaA hΦ
  obtain ⟨Rt, hRpos, hDR⟩ := exists_lintegral_decorL_reroot hγ hc (t : ℝ) hΘ
  have hL : ∫⁻ y, Φ (envLBM γ h N t y) ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ x, ∫⁻ n, Φ (envLBM γ Prod.fst Prod.snd t ((x.1, n), x.2.1))
        ∂(pppLaw (gmc γ x.1)) ∂(rerootQ P h) :=
    lintegral_prod_eq_rerootQ hc hcox (g₀ := fun q => Φ (envLBM γ Prod.fst Prod.snd t q))
      (hΦ.comp (measurable_envLBM measurable_fst hgα measurable_snd t))
  have hR : ∫⁻ ω, Φ (envOf γ h N ω) ∂P =
      ∫⁻ x, ∫⁻ n, Φ (gmc (alpha d γ) x.1, n) ∂(pppLaw (gmc γ x.1)) ∂(rerootQ P h) := by
    have h1 : ∫⁻ ω, Φ (envOf γ h N ω) ∂P = ∫⁻ y, Φ (envOf γ h N y.1) ∂(P.prod (euclideanWienerLaw d)) := by
      have hm : Measurable fun y : Ω × BrownianPath d => Φ (envOf γ h N y.1) :=
        hΦ.comp ((measurable_envOf hc.measurable hgα hcox.measurable).comp measurable_fst)
      rw [lintegral_prod (fun y : Ω × BrownianPath d => Φ (envOf γ h N y.1)) hm.aemeasurable]
      simp
    rw [h1]
    exact lintegral_prod_eq_rerootQ hc hcox (g₀ := fun q => Φ (gmc (alpha d γ) q.1.1, q.1.2))
      (hΦ.comp ((hgα.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)))
  rw [hL, hR]
  have hgood := ae_rerootQ_good hγ hc (P := P)
  have e1 : ∀ᵐ x ∂(rerootQ P h), decorL (thetaA Φ) (rerootedEnv γ t (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) =
      ∫⁻ n, Φ (envLBM γ Prod.fst Prod.snd t ((x.1, n), x.2.1)) ∂(pppLaw (gmc γ x.1)) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hX, -, hgs⟩ := hx
    have hE : ∀ n : Config (Euc d), envLBM γ Prod.fst Prod.snd t ((x.1, n), x.2.1) =
        shiftEnv ((lbmPath (gmc (alpha d γ) x.1) x.2.1).path t) (gmc (alpha d γ) x.1, n) := fun n => rfl
    simp_rw [hE]
    rw [decorL_rerooted hΘ γ t x.1 hX (hRpos _)]
    refine lintegral_congr_ae ((ae_pppLaw_mem_goodSet hgs).mono fun n hn => ?_)
    have hR0 := hRpos (x.1, rerootX γ x, x.2.2.2)
    simp only [thetaA, ContinuousMap.coe_mk, add_zero, sub_self, smul_zero]
    rw [hinv.apply_shiftEnv_simPair (regPair_gmc hd _ _ hn) _ 0 hR0, smul_zero, add_zero,
      rerootX_of_nonneg x (NNReal.coe_nonneg t), Real.toNNReal_coe]
  have e2 : ∀ᵐ x ∂(rerootQ P h), decorL (thetaA Φ) (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) =
      ∫⁻ n, Φ (gmc (alpha d γ) x.1, n) ∂(pppLaw (gmc γ x.1)) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hX, hX0, hgs⟩ := hx
    rw [decorL_orig γ x.1 hX]
    refine lintegral_congr_ae ((ae_pppLaw_mem_goodSet hgs).mono fun n hn => ?_)
    simp only [thetaA, ContinuousMap.coe_mk, hX0]
    rw [shiftEnv_zero (locFinite_gmc _ _) (locFinite_of_mem_goodSet hn)]
  rw [← lintegral_congr_ae e1, ← lintegral_congr_ae e2]
  exact hDR

/-- **(b)**, integrated form: the shifted block sequence has the law of the block sequence. -/
theorem lintegral_seqShift_blockAvg (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hcox : IsCoxGiven h N (gmc γ) P) {G : EnvPair d → ℝ} (hG : Measurable G) (hinv : DilInv G) {Φ : (ℕ → ℝ) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ y, Φ (seqShift (blockAvg γ h N G y)) ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ y, Φ (blockAvg γ h N G y) ∂(P.prod (euclideanWienerLaw d)) := by
  have hd : 1 ≤ d := one_le_of_inRange hγ
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hB0 : Measurable (blockAvg γ (Prod.fst : DistRd d × Config (Euc d) → DistRd d) Prod.snd G) :=
    measurable_pi_iff.2 fun j => measurable_blockAvg measurable_fst hgα measurable_snd hG j
  have hΘ := measurable_thetaB hG hΦ
  obtain ⟨Rt, hRpos, hDR⟩ := exists_lintegral_decorL_reroot hγ hc 1 hΘ
  have hL : ∫⁻ y, Φ (seqShift (blockAvg γ h N G y)) ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ x, ∫⁻ n, Φ (seqShift (blockAvg γ Prod.fst Prod.snd G ((x.1, n), x.2.1)))
        ∂(pppLaw (gmc γ x.1)) ∂(rerootQ P h) :=
    lintegral_prod_eq_rerootQ hc hcox (g₀ := fun q => Φ (seqShift (blockAvg γ Prod.fst Prod.snd G q)))
      (hΦ.comp (measurable_seqShift.comp hB0))
  have hR : ∫⁻ y, Φ (blockAvg γ h N G y) ∂(P.prod (euclideanWienerLaw d)) =
      ∫⁻ x, ∫⁻ n, Φ (blockAvg γ Prod.fst Prod.snd G ((x.1, n), x.2.1)) ∂(pppLaw (gmc γ x.1)) ∂(rerootQ P h) :=
    lintegral_prod_eq_rerootQ hc hcox (g₀ := fun q => Φ (blockAvg γ Prod.fst Prod.snd G q)) (hΦ.comp hB0)
  rw [hL, hR]
  have hgood := ae_rerootQ_good hγ hc (P := P)
  -- the blocks of the decorated environment along the path
  have hblock : ∀ (x : DistRd d × BrownianPath d × BrownianPath d × ℝ) (n : Config (Euc d)) (j : ℕ),
      (∫ s in (j : ℝ)..((j : ℝ) + 1), G (shiftEnv (rerootX γ x s) (gmc (alpha d γ) x.1, n))) =
        blockAvg γ Prod.fst Prod.snd G ((x.1, n), x.2.1) j := by
    intro x n j
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 ≤ u := by
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact (Nat.cast_nonneg j).trans hu.1
    show G (shiftEnv (rerootX γ x u) (gmc (alpha d γ) x.1, n)) =
      G (shiftEnv ((lbmPath (gmc (alpha d γ) x.1) x.2.1).path u.toNNReal) (gmc (alpha d γ) x.1, n))
    rw [rerootX_of_nonneg x hu0]
  have e1 : ∀ᵐ x ∂(rerootQ P h), decorL (thetaB G Φ) (rerootedEnv γ 1 (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) =
      ∫⁻ n, Φ (seqShift (blockAvg γ Prod.fst Prod.snd G ((x.1, n), x.2.1))) ∂(pppLaw (gmc γ x.1)) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hX, -, hgs⟩ := hx
    have hR0 := hRpos (x.1, rerootX γ x, x.2.2.2)
    rw [decorL_rerooted hΘ γ 1 x.1 hX hR0]
    refine lintegral_congr_ae ((ae_pppLaw_mem_goodSet hgs).mono fun n hn => ?_)
    simp only [thetaB, ContinuousMap.coe_mk]
    congr 1
    funext j
    have hpt : ∀ s : ℝ, G (shiftEnv ((Rt (x.1, rerootX γ x, x.2.2.2))⁻¹ • (rerootX γ x (1 + s) - rerootX γ x 1))
        (simPair (rerootX γ x 1) (Rt (x.1, rerootX γ x, x.2.2.2)) (gmc (alpha d γ) x.1, n))) =
        G (shiftEnv (rerootX γ x (1 + s)) (gmc (alpha d γ) x.1, n)) := by
      intro s
      rw [hinv.apply_shiftEnv_simPair (regPair_gmc hd _ _ hn) _ _ hR0, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul,
        add_sub_cancel]
    simp only [hpt]
    rw [intervalIntegral.integral_comp_add_left (fun u => G (shiftEnv (rerootX γ x u) (gmc (alpha d γ) x.1, n))) 1]
    have e3 : (1 : ℝ) + j = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have e4 : (1 : ℝ) + ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e3, e4, hblock]
    rfl
  have e2 : ∀ᵐ x ∂(rerootQ P h), decorL (thetaB G Φ) (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) =
      ∫⁻ n, Φ (blockAvg γ Prod.fst Prod.snd G ((x.1, n), x.2.1)) ∂(pppLaw (gmc γ x.1)) := by
    filter_upwards [hgood] with x hx
    obtain ⟨hX, -, -⟩ := hx
    rw [decorL_orig γ x.1 hX]
    refine lintegral_congr fun n => ?_
    simp only [thetaB, ContinuousMap.coe_mk]
    congr 1
    funext j
    exact hblock x n j
  rw [← lintegral_congr_ae e1, ← lintegral_congr_ae e2]
  exact hDR

/-- **(b)** The integer-time blocks of a dilation-invariant `G` form a stationary sequence. -/
theorem map_seqShift_blockAvg (hγ : InRange d γ) (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hcox : IsCoxGiven h N (gmc γ) P) {G : EnvPair d → ℝ} (hG : Measurable G) (hinv : DilInv G) :
    ((P.prod (euclideanWienerLaw d)).map (blockAvg γ h N G)).map seqShift =
      (P.prod (euclideanWienerLaw d)).map (blockAvg γ h N G) := by
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hB : Measurable (blockAvg γ h N G) :=
    measurable_pi_iff.2 fun j => measurable_blockAvg hc.measurable hgα hcox.measurable hG j
  ext S hS
  rw [Measure.map_apply measurable_seqShift hS, Measure.map_apply hB (measurable_seqShift hS), Measure.map_apply hB hS]
  have key := lintegral_seqShift_blockAvg hγ hc hcox hG hinv (Φ := S.indicator 1) (measurable_one.indicator hS)
  have e1 : ∀ y, S.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (seqShift (blockAvg γ h N G y)) =
      (blockAvg γ h N G ⁻¹' (seqShift ⁻¹' S)).indicator 1 y := fun y => by
    by_cases hy : seqShift (blockAvg γ h N G y) ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ blockAvg γ h N G ⁻¹' (seqShift ⁻¹' S) from hy)]; rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ blockAvg γ h N G ⁻¹' (seqShift ⁻¹' S) from hy)]
  have e2 : ∀ y, S.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (blockAvg γ h N G y) = (blockAvg γ h N G ⁻¹' S).indicator 1 y :=
    fun y => by
      by_cases hy : blockAvg γ h N G y ∈ S
      · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ blockAvg γ h N G ⁻¹' S from hy)]; rfl
      · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ blockAvg γ h N G ⁻¹' S from hy)]
  simp_rw [e1, e2] at key
  rwa [lintegral_indicator_one (hB (measurable_seqShift hS)), lintegral_indicator_one (hB hS)] at key

end Props

/-- **`LBMStationarityInput`** (T5 Lemma 6.0, as used in Theorem 6.5), from `Rerooting.rerootingInput` and `lbmInput`. -/
theorem lbmStationarityInput : LBMStationarityInput := by
  intro d γ hγ Ω _ P _ h hc N hcox
  exact ⟨fun t Φ hΦ hinv => lintegral_envLBM_eq hγ hc hcox t hΦ hinv,
    fun G hG _ hinv => map_seqShift_blockAvg hγ hc hcox hG hinv⟩

/-- **T5 Theorem 6.5 modulo the exterior averages** (Steps 4–5). -/
theorem translationTrivialityInput_of_exteriorAverages (hE : ExteriorAveragesInput) : TranslationTrivialityInput :=
  translationTrivialityInput_of_lbm lbmStationarityInput hE

end GMCTilings.Environment
