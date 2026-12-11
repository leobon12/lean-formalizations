import GMCTilings.Environment.Decoration
import ParameterizedWalk.Path.PathSpaceTopology
import ParameterizedWalk.Coupling.BrownianStep
import GMCTilings.GMC.Moll

/-!
# The root exchange (T5 Lemma 6.0, Lemma 6.I) and Lemma 6.2 from the rerooting

* `LBMInput`: what is used of the LBM (block E): on the cone's speed measures it is a Borel functional of the field and the Brownian
  path (T5 Lemma 6.F; the composite form, ruling G25), it starts at `0`, and its occupation measure from `0` has a symmetric density
  with respect to `ν`, covariant of degree `d - 2` (T5 Lemma 6.1 with (6.2), (6.3), **without killing**, i.e. at `λ = 0`; G25, GST-W11:
  in `d ≥ 3` the density is the Brownian Green kernel, `Environment/LBMFinal.lean`).
* `root_exchange`: for `Ψ` covariant of degree `0`, `E Ψ(ω, 0, X_t) = E Ψ(ω, X_t, 0)` for every `t > 0`: `RerootingInput` at time
  `-t` and the covariance give `E Ψ(ω, X_{-t}, 0) = E Ψ(ω, 0, X_t)`, and the two branches have the same law given the field.
  No normal form is needed: `Ψ` is applied directly to the rerooted environment (T5 Lemma 6.0's flow is not used).
* `intensityMassTransport_of_rerooting`: **T5 Lemma 6.2** in intensity form, with `Ψ_n = min(n, Φ/r)`. The root exchange is integrated
  against `dt` on `(0, ∞)` instead of `e^{-t} dt` (GST-W11).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi GMCTilings.Limit BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk

/-- **Inputs from block E (the LBM), used by Lemma 6.2.** -/
structure LBMInput : Prop where
  /-- T5 Lemma 6.F on the cone's speed measures: `(f, w) ↦ lbmPath (gmc α f) w` is Borel (the composite form, ruling G25). -/
  measurable_lbmPath : ∀ (d : ℕ) (γ : ℝ), InRange d γ →
    Measurable (fun p : DistRd d × BrownianPath d => lbmPath (gmc (alpha d γ) p.1) p.2)
  /-- The LBM of the cone's speed measure starts at `0`. -/
  start : ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ᵐ f ∂(P.map h), ∀ᵐ w ∂euclideanWienerLaw d, (lbmPath (gmc (alpha d γ) f) w).path 0 = 0
  /-- T5 Lemma 6.1 with (6.2) and (6.3), at `λ = 0` (ruling G25): a measurable, symmetric density, covariant of degree `d - 2`,
  positive and finite off the diagonal, giving the occupation measure of the LBM from `0` without killing. -/
  resolvent : ∀ d : ℕ, 3 ≤ d → ∃ r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞,
    Measurable (fun q : Measure (Euc d) × Euc d × Euc d => r q.1 q.2.1 q.2.2) ∧
    (∀ ν x y, r ν x y = r ν y x) ∧
    (∀ (ν : Measure (Euc d)) (z : Euc d) (ρ : ℝ), 0 < ρ → ∀ x y,
      r (simMeasure z ρ ν) (simPt z ρ x) (simPt z ρ y) = ENNReal.ofReal (ρ ^ ((d : ℝ) - 2)) * r ν x y) ∧
    ∀ γ : ℝ, InRange d γ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P → ∀ᵐ f ∂(P.map h),
        (∀ x y, x ≠ y → 0 < r (gmc (alpha d γ) f) x y ∧ r (gmc (alpha d γ) f) x y < ⊤) ∧
        ∀ G : Euc d → ℝ≥0∞, Measurable G →
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w, G ((lbmPath (gmc (alpha d γ) f) w).path t.toNNReal) ∂euclideanWienerLaw d =
            ∫⁻ y, r (gmc (alpha d γ) f) 0 y * G y ∂(gmc (alpha d γ) f)

variable {d : ℕ}

/-- The measure of `RerootingInput`: the field, two Brownian paths and a uniform variable. -/
noncomputable def rerootQ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistRd d) :
    Measure (DistRd d × BrownianPath d × BrownianPath d × ℝ) :=
  (P.map h).prod ((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Ioo 0 1))))

/-- The two-sided LBM of `RerootingInput`. -/
noncomputable def rerootX (γ : ℝ) (x : DistRd d × BrownianPath d × BrownianPath d × ℝ) : ℝ → Euc d :=
  twoSidedLBM (gmc (alpha d γ) x.1) x.2.1 x.2.2.1

lemma measurable_lbm_comp (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ)
    {Y : Type*} [MeasurableSpace Y] {F : Y → DistRd d} {W : Y → BrownianPath d} (hF : Measurable F) (hW : Measurable W) :
    Measurable fun y => lbmPath (gmc (alpha d γ) (F y)) (W y) := by
  have h := Measurable.comp (g := fun p : DistRd d × BrownianPath d => lbmPath (gmc (alpha d γ) p.1) p.2)
    (hL.measurable_lbmPath d γ hγ) (hF.prodMk hW)
  exact h

lemma measurable_lbm_eval (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ)
    {Y : Type*} [MeasurableSpace Y] {F : Y → DistRd d} {W : Y → BrownianPath d} (hF : Measurable F) (hW : Measurable W)
    {T : Y → ℝ≥0} (hT : Measurable T) : Measurable fun y => (lbmPath (gmc (alpha d γ) (F y)) (W y)).path (T y) :=
  measurable_eval_joint.comp ((PathSpace.measurable_path.comp (measurable_lbm_comp hL hγ hF hW)).prodMk hT)

lemma measurable_rerootX_apply (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ) (s : ℝ) : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => rerootX γ x s := by
  classical
  unfold rerootX twoSidedLBM
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    exact measurable_lbm_eval hL hγ measurable_fst (measurable_fst.comp measurable_snd) measurable_const
  · simp only [hs, ↓reduceIte]
    exact measurable_lbm_eval hL hγ measurable_fst (measurable_fst.comp (measurable_snd.comp measurable_snd))
      measurable_const

lemma measurable_rerootX (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ) :
    Measurable (rerootX (d := d) γ) :=
  measurable_pi_iff.2 fun s => measurable_rerootX_apply hL hγ s

instance isProbabilityMeasure_unifIoo : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

lemma isProbabilityMeasure_rerootQ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : AEMeasurable h P) : IsProbabilityMeasure (rerootQ P h) := by
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh).2 inferInstance
  unfold rerootQ; infer_instance

/-- Integrals of the first branch. -/
lemma lintegral_rerootQ_fst {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    {H : DistRd d × BrownianPath d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H (x.1, x.2.1) ∂(rerootQ P h) = ∫⁻ f, ∫⁻ w, H (f, w) ∂euclideanWienerLaw d ∂(P.map h) := by
  have hm : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => H (x.1, x.2.1) :=
    hH.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [rerootQ, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun f => ?_
  have hm2 : Measurable fun y : BrownianPath d × BrownianPath d × ℝ => H (f, y.1) :=
    hH.comp (measurable_const.prodMk measurable_fst)
  rw [lintegral_prod _ hm2.aemeasurable]
  simp

/-- Integrals of the second branch. -/
lemma lintegral_rerootQ_snd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    {H : DistRd d × BrownianPath d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H (x.1, x.2.2.1) ∂(rerootQ P h) = ∫⁻ f, ∫⁻ w, H (f, w) ∂euclideanWienerLaw d ∂(P.map h) := by
  have hm : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => H (x.1, x.2.2.1) :=
    hH.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  rw [rerootQ, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun f => ?_
  have hm2 : Measurable fun y : BrownianPath d × BrownianPath d × ℝ => H (f, y.2.1) :=
    hH.comp (measurable_const.prodMk (measurable_fst.comp measurable_snd))
  rw [lintegral_prod _ hm2.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  have hm3 : Measurable fun y : BrownianPath d × ℝ => H (f, y.1) := hH.comp (measurable_const.prodMk measurable_fst)
  rw [lintegral_prod _ hm3.aemeasurable]
  simp

/-! ### Measurability of the rerooting map -/

/-- `(r, z, g) ↦ g(z + r ·)` is jointly Borel for `r > 0` (W4's continuity of `testAffinePull` into `𝓓`). -/
theorem measurable_affineComp_uncurry₂ :
    Measurable fun p : (Ioi (0 : ℝ) × Euc d) × DistRd d => affineComp (p.1.1 : ℝ) p.1.2 p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [affineComp_apply]
  refine ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).pow_const d).inv.mul ?_
  have hu : Measurable (Function.uncurry fun (q : Ioi (0 : ℝ) × Euc d) (g : DistRd d) =>
      g (testAffinePull (q.1 : ℝ) q.2 φ)) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun g => ?_) fun q => measurable_distOn_apply _
    have hc := GMCTilings.continuousOn_testAffinePull (d := d) φ
    have hcont : Continuous fun q : Ioi (0 : ℝ) × Euc d => testAffinePull (q.1 : ℝ) q.2 φ :=
      hc.comp_continuous (continuous_subtype_val.prodMap continuous_id) fun q => ⟨q.1.2, trivial⟩
    exact g.continuous.comp hcont
  exact hu

/-- The moved field `coneMove Q z r b f` is measurable in `(z, r, f)` for `r > 0`. -/
lemma measurable_coneMove_comp {Y : Type*} [MeasurableSpace Y] (Qc b : ℝ) {Z : Y → Euc d} {R : Y → ℝ} {F : Y → DistRd d}
    (hZ : Measurable Z) (hR : Measurable R) (hRpos : ∀ y, 0 < R y) (hF : Measurable F) :
    Measurable fun y => coneMove Qc (Z y) (R y) b (F y) := by
  unfold coneMove
  have h1 : Measurable fun y => affineComp (R y) (Z y) (F y) :=
    (measurable_affineComp_uncurry₂ (d := d)).comp (((hR.subtype_mk (h := fun y => hRpos y)).prodMk hZ).prodMk hF)
  exact h1.addConst ((measurable_const.mul (Real.measurable_log.comp hR)).add measurable_const)

/-- The image of `gmc β f` under the similarity is measurable in `(f, z, r)`. -/
lemma measurable_gmc_map_simPt {Y : Type*} [MeasurableSpace Y] {β : ℝ} (hgmc : Measurable (gmc β : DistRd d → Measure (Euc d)))
    {F : Y → DistRd d} {Z : Y → Euc d} {R : Y → ℝ} (hF : Measurable F) (hZ : Measurable Z) (hR : Measurable R) :
    Measurable fun y => (gmc β (F y)).map (simPt (Z y) (R y)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun y => (gmc β (F y)).map (simPt (Z y) (R y)) A) =
      fun y => ∫⁻ x, A.indicator 1 (simPt (Z y) (R y) x) ∂(locKernel.comap (fun y => gmc β (F y)) (hgmc.comp hF) y) := by
    funext y
    rw [Measure.map_apply (measurable_simPt _ _) hA, Kernel.comap_apply, locKernel_apply,
      locPart_eq fun R => gmc_closedBall_ne_top _ _ R, ← lintegral_indicator_one ((measurable_simPt _ _) hA)]
    rfl
  rw [e]
  have hint : Measurable fun p : Y × Euc d => A.indicator (1 : Euc d → ℝ≥0∞) (simPt (Z p.1) (R p.1) p.2) := by
    refine (measurable_one.indicator hA).comp ?_
    simp only [simPt]
    exact ((hR.comp measurable_fst).inv).smul (measurable_snd.sub (hZ.comp measurable_fst))
  exact Measurable.lintegral_kernel_prod_right' hint

lemma measurable_simMeasure_gmc {Y : Type*} [MeasurableSpace Y] {β : ℝ} (hgmc : Measurable (gmc β : DistRd d → Measure (Euc d)))
    {F : Y → DistRd d} {Z : Y → Euc d} {R : Y → ℝ} (hF : Measurable F) (hZ : Measurable Z) (hR : Measurable R) :
    Measurable fun y => simMeasure (Z y) (R y) (gmc β (F y)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [simMeasure, Measure.smul_apply, smul_eq_mul, simFactor]
  exact (ENNReal.measurable_ofReal.comp (hR.pow_const _)).mul
    ((Measure.measurable_coe hA).comp (measurable_gmc_map_simPt hgmc hF hZ hR))

/-- The first marginal of `rerootQ`. -/
lemma ae_rerootQ_of_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    {p : DistRd d → Prop} (hp : ∀ᵐ f ∂(P.map h), p f) : ∀ᵐ x ∂(rerootQ P h), p x.1 := by
  have hmap : (rerootQ P h).map Prod.fst = P.map h := by
    rw [rerootQ, Measure.map_fst_prod]
    simp
  rw [← hmap] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

/-- The first branch starts at `0`, `rerootQ`-a.s. -/
lemma ae_rerootQ_start (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ x ∂(rerootQ P h), (lbmPath (gmc (alpha d γ) x.1) x.2.1).path 0 = 0 := by
  have hS : MeasurableSet {x : DistRd d × BrownianPath d × BrownianPath d × ℝ |
      (lbmPath (gmc (alpha d γ) x.1) x.2.1).path 0 = 0} :=
    measurableSet_eq_fun (measurable_lbm_eval hL hγ measurable_fst (measurable_fst.comp measurable_snd) measurable_const)
      measurable_const
  show ∀ᵐ x ∂(rerootQ P h), x ∈ {x : DistRd d × BrownianPath d × BrownianPath d × ℝ |
    (lbmPath (gmc (alpha d γ) x.1) x.2.1).path 0 = 0}
  rw [rerootQ, Measure.ae_prod_mem_iff_ae_ae_mem hS]
  filter_upwards [hL.start d γ hγ Ω inferInstance P inferInstance h hc] with f hf
  have hS2 : MeasurableSet {y : BrownianPath d × BrownianPath d × ℝ | (lbmPath (gmc (alpha d γ) f) y.1).path 0 = 0} :=
    measurableSet_eq_fun (measurable_lbm_eval hL hγ measurable_const measurable_fst measurable_const) measurable_const
  show ∀ᵐ y ∂_, y ∈ {y : BrownianPath d × BrownianPath d × ℝ | (lbmPath (gmc (alpha d γ) f) y.1).path 0 = 0}
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hS2]
  filter_upwards [hf] with w hw
  exact Filter.Eventually.of_forall fun _ => hw

/-- Almost-sure statements about a *measurable* set under `rerootQ`, from almost-sure statements under `P` (no measurability of the
field's good set is needed). -/
lemma ae_rerootQ_of_ae_comp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : Measurable h) {S : Set (DistRd d × BrownianPath d × BrownianPath d × ℝ)} (hS : MeasurableSet S)
    (hP : ∀ᵐ ω ∂P, ∀ᵐ y ∂((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Ioo (0 : ℝ) 1)))),
      (h ω, y) ∈ S) :
    ∀ᵐ x ∂(rerootQ P h), x ∈ S := by
  rw [rerootQ, Measure.ae_prod_mem_iff_ae_ae_mem hS]
  have hm := measurable_measure_prodMk_left
    (ν := (euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Ioo (0 : ℝ) 1)))) hS.compl
  have hset : MeasurableSet {f : DistRd d | ∀ᵐ y ∂((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod
      (volume.restrict (Ioo (0 : ℝ) 1)))), (f, y) ∈ S} := by
    have e : {f : DistRd d | ∀ᵐ y ∂((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod
        (volume.restrict (Ioo (0 : ℝ) 1)))), (f, y) ∈ S} =
        (fun f => ((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Ioo (0 : ℝ) 1))))
          (Prod.mk f ⁻¹' Sᶜ)) ⁻¹' {0} := by
      ext f
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff]
      rfl
    rw [e]
    exact hm (measurableSet_singleton 0)
  exact (ae_map_iff hh.aemeasurable hset).2 hP

/-- **T5 Lemma 6.I, the root exchange**, at a fixed time `t > 0`: `E Ψ(ω, 0, X_t) = E Ψ(ω, X_t, 0)` for `Ψ` covariant of degree `0`. -/
lemma root_exchange (hR : RerootingInput) (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hgmcα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hgmcγ : Measurable (gmc γ : DistRd d → Measure (Euc d)))
    (hgoodInt : ∀ᵐ ω ∂P, ((gmc (alpha d γ) (h ω), gmc γ (h ω)) : IntPair d) ∈ intGood d)
    {Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞} (hΨm : Measurable (fun q : IntPair d × Euc d × Euc d => Ψ q.1 q.2.1 q.2.2))
    (hΨ : IsCovariantInt 0 Ψ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ f, ∫⁻ w, Ψ (gmc (alpha d γ) f, gmc γ f) 0 ((lbmPath (gmc (alpha d γ) f) w).path t.toNNReal)
        ∂euclideanWienerLaw d ∂(P.map h) =
      ∫⁻ f, ∫⁻ w, Ψ (gmc (alpha d γ) f, gmc γ f) ((lbmPath (gmc (alpha d γ) f) w).path t.toNNReal) 0
        ∂euclideanWienerLaw d ∂(P.map h) := by
  have hh : Measurable h := hc.measurable
  have := isProbabilityMeasure_rerootQ (P := P) hh.aemeasurable
  have hXm := measurable_rerootX (d := d) hL hγ
  obtain ⟨Rt, hRm, hRpos, hlaw⟩ := hR d γ hγ Ω inferInstance P inferInstance h hc (-t)
  change (rerootQ P h).map (fun x => rerootedEnv γ (-t) (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) =
    (rerootQ P h).map (fun x => (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x)) at hlaw
  have hRmapm : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ =>
      (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) :=
    measurable_fst.prodMk ((hgmcγ.comp measurable_fst).prodMk ((hgmcα.comp measurable_fst).prodMk hXm))
  have hLm : Measurable (fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ =>
      rerootedEnv γ (-t) (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) := by
    have hZ : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => rerootX γ x (-t) :=
      measurable_rerootX_apply hL hγ (-t)
    have hRx : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ => Rt (x.1, rerootX γ x, x.2.2.2) :=
      hRm.comp (measurable_fst.prodMk (hXm.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    unfold rerootedEnv
    refine (measurable_coneMove_comp _ _ hZ hRx (fun x => hRpos _) measurable_fst).prodMk
      ((measurable_gmc_map_simPt hgmcγ measurable_fst hZ hRx).prodMk ?_)
    refine (measurable_simMeasure_gmc hgmcα measurable_fst hZ hRx).prodMk ?_
    refine measurable_pi_iff.2 fun s => ?_
    exact (hRx.inv).smul ((measurable_rerootX_apply hL hγ (-t + s)).sub hZ)
  set G : DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d) → ℝ≥0∞ :=
    fun e => Ψ (e.2.2.1, e.2.1) 0 (e.2.2.2 t) with hGdef
  have hGm : Measurable G := hΨm.comp (((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)).prodMk (measurable_const.prodMk
      ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have e1 : ∫⁻ x, G (rerootedEnv γ (-t) (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) ∂(rerootQ P h) =
      ∫⁻ x, G (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) ∂(rerootQ P h) := by
    rw [← lintegral_map' hGm.aemeasurable hLm.aemeasurable, hlaw, lintegral_map hGm hRmapm]
  have hH2 : Measurable fun x : DistRd d × BrownianPath d × BrownianPath d × ℝ =>
      Ψ (gmc (alpha d γ) x.1, gmc γ x.1) ((lbmPath (gmc (alpha d γ) x.1) x.2.2.1).path t.toNNReal) 0 :=
    hΨm.comp (((hgmcα.comp measurable_fst).prodMk (hgmcγ.comp measurable_fst)).prodMk
      ((measurable_lbm_eval hL hγ measurable_fst (measurable_fst.comp (measurable_snd.comp measurable_snd))
        measurable_const).prodMk measurable_const))
  -- the rerooted side, through the covariance and the start at `0`, for a good field and a first branch from `0`
  have key : ∀ x : DistRd d × BrownianPath d × BrownianPath d × ℝ,
      ((gmc (alpha d γ) x.1, gmc γ x.1) : IntPair d) ∈ intGood d → (lbmPath (gmc (alpha d γ) x.1) x.2.1).path 0 = 0 →
      G (rerootedEnv γ (-t) (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) =
        Ψ (gmc (alpha d γ) x.1, gmc γ x.1) ((lbmPath (gmc (alpha d γ) x.1) x.2.2.1).path t.toNNReal) 0 := by
    intro x hx hx0
    set z := rerootX γ x (-t)
    set R := Rt (x.1, rerootX γ x, x.2.2.2)
    have hR0 : 0 < R := hRpos _
    have hz : (0 : Euc d) = simPt z R z := by simp [simPt]
    have hX0 : rerootX γ x 0 = 0 := by
      simp only [rerootX, twoSidedLBM, le_refl, ↓reduceIte, Real.toNNReal_zero]
      exact hx0
    have hXt : R⁻¹ • (rerootX γ x (-t + t) - z) = simPt z R (rerootX γ x 0) := by
      rw [neg_add_cancel]; rfl
    have hcov := hΨ _ hx z R hR0 z (rerootX γ x 0)
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hcov
    have hneg : rerootX γ x (-t) = (lbmPath (gmc (alpha d γ) x.1) x.2.2.1).path t.toNNReal := by
      simp only [rerootX, twoSidedLBM, neg_nonneg, not_le.2 ht, ↓reduceIte, neg_neg]
    have h0 : Ψ (simInt z R (gmc (alpha d γ) x.1, gmc γ x.1)) 0 (simPt z R (rerootX γ x 0)) =
        Ψ (simInt z R (gmc (alpha d γ) x.1, gmc γ x.1)) (simPt z R z) (simPt z R (rerootX γ x 0)) := by
      rw [← hz]
    show Ψ (simInt z R (gmc (alpha d γ) x.1, gmc γ x.1)) 0 (R⁻¹ • (rerootX γ x (-t + t) - z)) = _
    rw [hXt, h0, hcov, hX0, ← hneg]
  have e2 : ∫⁻ x, G (rerootedEnv γ (-t) (Rt (x.1, rerootX γ x, x.2.2.2)) x.1 (rerootX γ x)) ∂(rerootQ P h) =
      ∫⁻ x, Ψ (gmc (alpha d γ) x.1, gmc γ x.1) ((lbmPath (gmc (alpha d γ) x.1) x.2.2.1).path t.toNNReal) 0
        ∂(rerootQ P h) := by
    refine lintegral_congr_ae (ae_rerootQ_of_ae_comp hh (measurableSet_eq_fun (hGm.comp hLm) hH2) ?_)
    have hstart : ∀ᵐ ω ∂P, ∀ᵐ w ∂euclideanWienerLaw d, (lbmPath (gmc (alpha d γ) (h ω)) w).path 0 = 0 :=
      ae_of_ae_map hh.aemeasurable (hL.start d γ hγ Ω inferInstance P inferInstance h hc)
    filter_upwards [hgoodInt, hstart] with ω hω hω0
    have hfst : ((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Ioo (0 : ℝ) 1)))).map
        Prod.fst = euclideanWienerLaw d := by
      rw [Measure.map_fst_prod]; simp
    rw [← hfst] at hω0
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hω0] with y hy
    exact key (h ω, y) hω hy
  have e3 : ∫⁻ x, G (x.1, gmc γ x.1, gmc (alpha d γ) x.1, rerootX γ x) ∂(rerootQ P h) =
      ∫⁻ x, Ψ (gmc (alpha d γ) x.1, gmc γ x.1) 0 ((lbmPath (gmc (alpha d γ) x.1) x.2.1).path t.toNNReal) ∂(rerootQ P h) := by
    refine lintegral_congr fun x => ?_
    simp only [hGdef, rerootX, twoSidedLBM, ht.le, ↓reduceIte]
  have hH : Measurable fun p : DistRd d × BrownianPath d =>
      Ψ (gmc (alpha d γ) p.1, gmc γ p.1) 0 ((lbmPath (gmc (alpha d γ) p.1) p.2).path t.toNNReal) :=
    hΨm.comp (((hgmcα.comp measurable_fst).prodMk (hgmcγ.comp measurable_fst)).prodMk (measurable_const.prodMk
      (measurable_lbm_eval hL hγ measurable_fst measurable_snd measurable_const)))
  have hH' : Measurable fun p : DistRd d × BrownianPath d =>
      Ψ (gmc (alpha d γ) p.1, gmc γ p.1) ((lbmPath (gmc (alpha d γ) p.1) p.2).path t.toNNReal) 0 :=
    hΨm.comp (((hgmcα.comp measurable_fst).prodMk (hgmcγ.comp measurable_fst)).prodMk
      ((measurable_lbm_eval hL hγ measurable_fst measurable_snd measurable_const).prodMk measurable_const))
  rw [← lintegral_rerootQ_fst hH, ← lintegral_rerootQ_snd hH', ← e3, ← e1, e2]

/-! ### Lemma 6.2 -/

open Classical in
/-- `Ψ_n = min(n, Ψ/r)` off the diagonal (proof of T5 Lemma 6.2). -/
noncomputable def truncRatio (r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞) (Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞) (n : ℕ)
    (q : IntPair d) (x y : Euc d) : ℝ≥0∞ :=
  if x = y then 0 else min (n : ℝ≥0∞) (Ψ q x y / r q.1 x y)

lemma measurable_truncRatio {r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞}
    (hrm : Measurable (fun q : Measure (Euc d) × Euc d × Euc d => r q.1 q.2.1 q.2.2)) {Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞}
    (hΨm : Measurable (fun q : IntPair d × Euc d × Euc d => Ψ q.1 q.2.1 q.2.2)) (n : ℕ) :
    Measurable (fun q : IntPair d × Euc d × Euc d => truncRatio r Ψ n q.1 q.2.1 q.2.2) := by
  classical
  unfold truncRatio
  refine Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
    measurable_const (measurable_const.min (hΨm.div ?_))
  exact hrm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

lemma isCovariantInt_truncRatio {r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞}
    (hrcov : ∀ (ν : Measure (Euc d)) (z : Euc d) (ρ : ℝ), 0 < ρ → ∀ x y,
      r (simMeasure z ρ ν) (simPt z ρ x) (simPt z ρ y) = ENNReal.ofReal (ρ ^ ((d : ℝ) - 2)) * r ν x y)
    {Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞} (hΨ : IsCovariantInt ((d : ℝ) - 2) Ψ) (n : ℕ) :
    IsCovariantInt 0 (truncRatio r Ψ n) := by
  classical
  intro q hq z ρ hρ x y
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simp only [truncRatio, (simPt_injective hρ.ne').eq_iff]
  split_ifs with hxy
  · rfl
  · rw [hΨ q hq z ρ hρ x y]
    have hc0 : ENNReal.ofReal (ρ ^ ((d : ℝ) - 2)) ≠ 0 := by
      simp [Real.rpow_pos_of_pos hρ]
    have hct : ENNReal.ofReal (ρ ^ ((d : ℝ) - 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hr := hrcov q.1 z ρ hρ x y
    simp only [simInt]
    rw [hr, ENNReal.mul_div_mul_left _ _ hc0 hct]

lemma monotone_truncRatio (r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞) (Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞)
    (q : IntPair d) (x y : Euc d) : Monotone fun n : ℕ => truncRatio r Ψ n q x y := by
  classical
  intro m n hmn
  simp only [truncRatio]
  split_ifs
  · exact le_rfl
  · exact min_le_min (Nat.cast_le.2 hmn) le_rfl

/-- `⨆ n, a · min(n, b/a) = b` for `0 < a < ∞`. -/
lemma iSup_mul_min_div {a : ℝ≥0∞} (b : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    ⨆ n : ℕ, a * min (n : ℝ≥0∞) (b / a) = b := by
  rw [← ENNReal.mul_iSup]
  have h1 : ⨆ n : ℕ, min (n : ℝ≥0∞) (b / a) = b / a := by
    have := iSup_inf_eq (fun n : ℕ => (n : ℝ≥0∞)) (b / a)
    rw [ENNReal.iSup_natCast, top_inf_eq] at this
    exact this.symm
  rw [h1, ENNReal.mul_div_cancel ha0 hat]

/-- Monotone convergence for `r(0,y) Ψ_n(a y, b y) ↑ Ψ(a y, b y)` off the diagonal. -/
lemma lintegral_eq_iSup_truncRatio {r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞}
    (hrm : Measurable (fun q : Measure (Euc d) × Euc d × Euc d => r q.1 q.2.1 q.2.2))
    {Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞} (hΨm : Measurable (fun q : IntPair d × Euc d × Euc d => Ψ q.1 q.2.1 q.2.2))
    (q : IntPair d) (hq0 : q.1 {0} = 0) (hr : ∀ x y, x ≠ y → 0 < r q.1 x y ∧ r q.1 x y < ⊤)
    (a b : Euc d → Euc d) (ha : Measurable a) (hb : Measurable b) (hab : ∀ y, y ≠ 0 → a y ≠ b y)
    (hr0 : ∀ y, r q.1 0 y = r q.1 (a y) (b y)) :
    ∫⁻ y, Ψ q (a y) (b y) ∂q.1 = ⨆ n : ℕ, ∫⁻ y, r q.1 0 y * truncRatio r Ψ n q (a y) (b y) ∂q.1 := by
  classical
  have hmeas : ∀ n : ℕ, Measurable fun y => r q.1 0 y * truncRatio r Ψ n q (a y) (b y) := fun n =>
    (hrm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
      ((measurable_truncRatio hrm hΨm n).comp (measurable_const.prodMk (ha.prodMk hb)))
  rw [← lintegral_iSup hmeas (fun m n hmn y => mul_le_mul_right (monotone_truncRatio r Ψ q (a y) (b y) hmn) _)]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ y ∂q.1, y ≠ 0 := (measure_eq_zero_iff_ae_notMem.1 hq0).mono fun y hy => hy
  filter_upwards [hne] with y hy
  have hxy := hab y hy
  simp only [truncRatio, hxy, ↓reduceIte]
  rw [hr0 y]
  obtain ⟨h0, ht⟩ := hr (a y) (b y) hxy
  exact (iSup_mul_min_div _ h0.ne' ht.ne).symm

/-- The speed measure as an s-finite kernel of the field alone. -/
noncomputable def fieldSpeedKernel (γ : ℝ) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) :
    Kernel (DistRd d) (Euc d) :=
  locKernel.comap (gmc (alpha d γ)) hgmc

instance (γ : ℝ) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) :
    IsSFiniteKernel (fieldSpeedKernel γ hgmc) := by
  unfold fieldSpeedKernel; infer_instance

lemma fieldSpeedKernel_apply (γ : ℝ) (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (f : DistRd d) : fieldSpeedKernel γ hgmc f = gmc (alpha d γ) f := by
  rw [fieldSpeedKernel, Kernel.comap_apply, locKernel_apply, locPart_eq fun R => gmc_closedBall_ne_top _ _ R]

lemma measurable_lintegral_gmc {γ : ℝ} (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    {F : DistRd d × Euc d → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun f : DistRd d => ∫⁻ y, F (f, y) ∂(gmc (alpha d γ) f) := by
  have := Measurable.lintegral_kernel_prod_right' (κ := fieldSpeedKernel γ hgmc) hF
  simpa only [fieldSpeedKernel_apply] using this

/-- **Step 1 of T5 Lemma 6.2**: integrating the root exchange against `dt` on `(0, ∞)` and using the occupation density (Lemma 6.1
at `λ = 0`; the paper uses `e^{-t} dt`),
`E ∫ r(0,y) Ψ(0,y) ν(dy) = E ∫ r(0,y) Ψ(y,0) ν(dy)` for `Ψ` covariant of degree `0`. -/
lemma resolvent_exchange (hR : RerootingInput) (hL : LBMInput) {γ : ℝ} (hγ : InRange d γ) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hgmcα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)))
    (hgmcγ : Measurable (gmc γ : DistRd d → Measure (Euc d)))
    (hgoodInt : ∀ᵐ ω ∂P, ((gmc (alpha d γ) (h ω), gmc γ (h ω)) : IntPair d) ∈ intGood d)
    {r : Measure (Euc d) → Euc d → Euc d → ℝ≥0∞}
    (hocc : ∀ᵐ f ∂(P.map h), ∀ G : Euc d → ℝ≥0∞, Measurable G →
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w, G ((lbmPath (gmc (alpha d γ) f) w).path t.toNNReal) ∂euclideanWienerLaw d =
        ∫⁻ y, r (gmc (alpha d γ) f) 0 y * G y ∂(gmc (alpha d γ) f))
    {Ψ : IntPair d → Euc d → Euc d → ℝ≥0∞} (hΨm : Measurable (fun q : IntPair d × Euc d × Euc d => Ψ q.1 q.2.1 q.2.2))
    (hΨ : IsCovariantInt 0 Ψ) :
    ∫⁻ f, ∫⁻ y, r (gmc (alpha d γ) f) 0 y * Ψ (gmc (alpha d γ) f, gmc γ f) 0 y ∂(gmc (alpha d γ) f) ∂(P.map h) =
      ∫⁻ f, ∫⁻ y, r (gmc (alpha d γ) f) 0 y * Ψ (gmc (alpha d γ) f, gmc γ f) y 0 ∂(gmc (alpha d γ) f) ∂(P.map h) := by
  set A : ℝ → DistRd d → ℝ≥0∞ := fun t f => ∫⁻ w, Ψ (gmc (alpha d γ) f, gmc γ f) 0
      ((lbmPath (gmc (alpha d γ) f) w).path t.toNNReal) ∂euclideanWienerLaw d with hAdef
  set B : ℝ → DistRd d → ℝ≥0∞ := fun t f => ∫⁻ w, Ψ (gmc (alpha d γ) f, gmc γ f)
      ((lbmPath (gmc (alpha d γ) f) w).path t.toNNReal) 0 ∂euclideanWienerLaw d with hBdef
  have hX : Measurable fun p : (ℝ × DistRd d) × BrownianPath d =>
      (lbmPath (gmc (alpha d γ) p.1.2) p.2).path p.1.1.toNNReal :=
    measurable_lbm_eval hL hγ (measurable_snd.comp measurable_fst) measurable_snd
      (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst))
  have hq : Measurable fun p : (ℝ × DistRd d) × BrownianPath d => ((gmc (alpha d γ) p.1.2, gmc γ p.1.2) : IntPair d) :=
    (hgmcα.comp (measurable_snd.comp measurable_fst)).prodMk (hgmcγ.comp (measurable_snd.comp measurable_fst))
  have hAm : Measurable fun p : ℝ × DistRd d => A p.1 p.2 :=
    (hΨm.comp (hq.prodMk (measurable_const.prodMk hX))).lintegral_prod_right'
  have hBm : Measurable fun p : ℝ × DistRd d => B p.1 p.2 :=
    (hΨm.comp (hq.prodMk (hX.prodMk measurable_const))).lintegral_prod_right'
  have hAB : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ f, A t f ∂(P.map h) = ∫⁻ f, B t f ∂(P.map h) := fun t ht =>
    root_exchange hR hL hγ hc hgmcα hgmcγ hgoodInt hΨm hΨ ht
  have hI := setLIntegral_congr_fun (μ := volume) measurableSet_Ioi hAB
  have hswap : ∀ F : ℝ → DistRd d → ℝ≥0∞, Measurable (fun p : ℝ × DistRd d => F p.1 p.2) →
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ f, F t f ∂(P.map h) = ∫⁻ f, (∫⁻ t in Ioi (0 : ℝ), F t f) ∂(P.map h) := fun F hF =>
    lintegral_lintegral_swap hF.aemeasurable
  rw [hswap A hAm, hswap B hBm] at hI
  have h1 : ∀ᵐ f ∂(P.map h), ∫⁻ t in Ioi (0 : ℝ), A t f =
      ∫⁻ y, r (gmc (alpha d γ) f) 0 y * Ψ (gmc (alpha d γ) f, gmc γ f) 0 y ∂(gmc (alpha d γ) f) := by
    filter_upwards [hocc] with f hf
    exact hf _ (hΨm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have h2 : ∀ᵐ f ∂(P.map h), ∫⁻ t in Ioi (0 : ℝ), B t f =
      ∫⁻ y, r (gmc (alpha d γ) f) 0 y * Ψ (gmc (alpha d γ) f, gmc γ f) y 0 ∂(gmc (alpha d γ) f) := by
    filter_upwards [hocc] with f hf
    exact hf _ (hΨm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2] at hI
  exact hI

/-- **T5 Lemma 6.2 in intensity form**, from `RerootingInput` (through the root exchange) and the LBM's resolvent (Lemma 6.1):
apply `resolvent_exchange` to `Ψ_n = min(n, Ψ/r)` (covariant of degree `0`) and let `n → ∞` (monotone convergence; `r(0,y) Ψ_n ↑ Ψ`
off the diagonal, which is `ν`-null, by the positivity, finiteness and symmetry of `r`). -/
theorem intensityMassTransport_of_rerooting (hR : RerootingInput) (hL : LBMInput) (hgmcI : GMCInput) {γ : ℝ}
    (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)
    (hgoodInt : ∀ᵐ ω ∂P, ((gmc (alpha d γ) (h ω), gmc γ (h ω)) : IntPair d) ∈ intGood d) :
    IntensityMassTransport γ P h := by
  intro Ψ hΨm hΨ
  have hh : Measurable h := hc.measurable
  have hgmcα := hgmcI.measurable_gmc d (alpha d γ)
  have hgmcγ := hgmcI.measurable_gmc d γ
  obtain ⟨r, hrm, hrsym, hrcov, hrcone⟩ := hL.resolvent d hγ.three_le
  have hrc := hrcone γ hγ Ω inferInstance P inferInstance h hc
  -- the truncated integrals, as measurable functions of the field
  have hmeasf : ∀ (a b : Euc d → Euc d), Measurable a → Measurable b → ∀ n : ℕ,
      Measurable fun f : DistRd d => ∫⁻ y, r (gmc (alpha d γ) f) 0 y *
        truncRatio r Ψ n (gmc (alpha d γ) f, gmc γ f) (a y) (b y) ∂(gmc (alpha d γ) f) := by
    intro a b ha hb n
    refine measurable_lintegral_gmc hgmcα (F := fun p : DistRd d × Euc d => r (gmc (alpha d γ) p.1) 0 p.2 *
      truncRatio r Ψ n (gmc (alpha d γ) p.1, gmc γ p.1) (a p.2) (b p.2)) ?_
    exact (hrm.comp ((hgmcα.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))).mul
      ((measurable_truncRatio hrm hΨm n).comp (((hgmcα.comp measurable_fst).prodMk (hgmcγ.comp measurable_fst)).prodMk
        ((ha.comp measurable_snd).prodMk (hb.comp measurable_snd))))
  have hn : ∀ n : ℕ, ∫⁻ ω, ∫⁻ y, r (gmc (alpha d γ) (h ω)) 0 y *
        truncRatio r Ψ n (gmc (alpha d γ) (h ω), gmc γ (h ω)) 0 y ∂(gmc (alpha d γ) (h ω)) ∂P =
      ∫⁻ ω, ∫⁻ y, r (gmc (alpha d γ) (h ω)) 0 y *
        truncRatio r Ψ n (gmc (alpha d γ) (h ω), gmc γ (h ω)) y 0 ∂(gmc (alpha d γ) (h ω)) ∂P := by
    intro n
    have e := resolvent_exchange hR hL hγ hc hgmcα hgmcγ hgoodInt (hrc.mono fun f hf => hf.2)
      (measurable_truncRatio hrm hΨm n) (isCovariantInt_truncRatio hrcov hΨ n)
    have m0 : Measurable fun f : DistRd d => ∫⁻ y, r (gmc (alpha d γ) f) 0 y *
        truncRatio r Ψ n (gmc (alpha d γ) f, gmc γ f) 0 y ∂(gmc (alpha d γ) f) :=
      hmeasf (fun _ => 0) (fun y => y) measurable_const measurable_id n
    have m1 : Measurable fun f : DistRd d => ∫⁻ y, r (gmc (alpha d γ) f) 0 y *
        truncRatio r Ψ n (gmc (alpha d γ) f, gmc γ f) y 0 ∂(gmc (alpha d γ) f) :=
      hmeasf (fun y => y) (fun _ => 0) measurable_id measurable_const n
    rw [lintegral_map m0 hh, lintegral_map m1 hh] at e
    exact e
  have hgoodr : ∀ᵐ ω ∂P, (gmc (alpha d γ) (h ω)) {0} = 0 ∧
      ∀ x y, x ≠ y → 0 < r (gmc (alpha d γ) (h ω)) x y ∧ r (gmc (alpha d γ) (h ω)) x y < ⊤ := by
    filter_upwards [hgoodInt, ae_of_ae_map hh.aemeasurable hrc] with ω hω hrω
    exact ⟨hω.2.1 0, hrω.1⟩
  have hI : ∀ (a b : Euc d → Euc d), Measurable a → Measurable b → (∀ y, y ≠ 0 → a y ≠ b y) →
      (∀ ν y, r ν 0 y = r ν (a y) (b y)) →
      ∫⁻ ω, ∫⁻ y, Ψ (gmc (alpha d γ) (h ω), gmc γ (h ω)) (a y) (b y) ∂(gmc (alpha d γ) (h ω)) ∂P =
        ⨆ n : ℕ, ∫⁻ ω, ∫⁻ y, r (gmc (alpha d γ) (h ω)) 0 y *
          truncRatio r Ψ n (gmc (alpha d γ) (h ω), gmc γ (h ω)) (a y) (b y) ∂(gmc (alpha d γ) (h ω)) ∂P := by
    intro a b ha hb hab hr0
    have hmω : ∀ n : ℕ, Measurable fun ω => ∫⁻ y, r (gmc (alpha d γ) (h ω)) 0 y *
        truncRatio r Ψ n (gmc (alpha d γ) (h ω), gmc γ (h ω)) (a y) (b y) ∂(gmc (alpha d γ) (h ω)) :=
      fun n => (hmeasf a b ha hb n).comp hh
    rw [← lintegral_iSup hmω (fun m n hmn ω => lintegral_mono fun y =>
      mul_le_mul_right (monotone_truncRatio r Ψ _ (a y) (b y) hmn) _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgoodr] with ω hω
    exact lintegral_eq_iSup_truncRatio hrm hΨm (gmc (alpha d γ) (h ω), gmc γ (h ω)) hω.1 hω.2 a b ha hb hab (hr0 _)
  have e1 := hI (fun _ => 0) id measurable_const measurable_id (fun y hy => Ne.symm hy) (fun ν y => rfl)
  have e2 := hI id (fun _ => 0) measurable_id measurable_const (fun y hy => hy) (fun ν y => hrsym ν 0 y)
  simp only [id_eq] at e1 e2
  rw [e1, e2]
  exact iSup_congr hn

end GMCTilings.Environment
