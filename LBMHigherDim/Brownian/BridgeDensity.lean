import LBMHigherDim.Brownian.Bridge
import BouRabeeGwynne.BrownianWeakMarkov

/-!
# Bridges: disintegration (Br0) and absolute continuity (Br1) (blueprint L3, Lemma L3.0a)

* `bridgeNoise t W = (W_{s∧t} − ((s∧t)/t) W_t)_s` (`= Γ_{0,0,t}(W)`), `bridgeOf`: `Γ_{x,y,t}(W) = bridgeOf x y t (bridgeNoise t W)`;
* `indepFun_bridgeNoise`: the bridge noise is independent of `W_t` (Gaussian, uncorrelated coordinates);
* `lintegral_bm_eq_lintegral_bridge`: **(Br0)**, `E_x[Φ] = ∫ E_{x,y,t}[Φ] p_t(x,y) dy` for `𝓕⁰_t`-measurable `Φ ≥ 0`;
* `bridge_eq_withDensity'`: **(Br1)**, prototype `bridge_eq_withDensity`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The bridge noise `Z_s = W_{s∧t} − ((s∧t)/t) W_t`. -/
noncomputable def bridgeNoise (t : ℝ≥0) (w : BrownianPath d) : BrownianPath d := bridgePath 0 0 t w

/-- `Γ_{x,y,t}` as a function of the noise: `s ↦ x + ((s∧t)/t)(y − x) + z_s`. -/
noncomputable def bridgeOf (x y : Euc d) (t : ℝ≥0) (z : BrownianPath d) : BrownianPath d where
  toFun s := x + (((min s t : ℝ≥0) : ℝ) / t) • (y - x) + z s
  continuous_toFun := by
    have hc : Continuous fun s : ℝ≥0 => ((min s t : ℝ≥0) : ℝ) / (t : ℝ) :=
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _
    exact (continuous_const.add (hc.smul continuous_const)).add z.continuous

@[simp] theorem bridgeOf_apply (x y : Euc d) (t : ℝ≥0) (z : BrownianPath d) (s : ℝ≥0) :
    bridgeOf x y t z s = x + (((min s t : ℝ≥0) : ℝ) / t) • (y - x) + z s := rfl

theorem bridgePath_eq_bridgeOf (x y : Euc d) (t : ℝ≥0) (w : BrownianPath d) :
    bridgePath x y t w = bridgeOf x y t (bridgeNoise t w) := by
  refine ContinuousMap.ext fun s => ?_
  simp only [bridgeOf_apply, bridgeNoise, bridgePath_apply, sub_self, smul_zero, add_zero, zero_add]
  abel

theorem measurable_bridgeNoise (t : ℝ≥0) : Measurable (bridgeNoise (d := d) t) := measurable_bridgePath 0 0 t

theorem measurable_bridgeOf_uncurry (x : Euc d) (t : ℝ≥0) :
    Measurable fun p : BrownianPath d × Euc d => bridgeOf x p.2 t p.1 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  change Measurable fun p : BrownianPath d × Euc d => x + (((min s t : ℝ≥0) : ℝ) / t) • (p.2 - x) + p.1 s
  exact (measurable_const.add ((continuous_const_smul _).measurable.comp (measurable_snd.sub measurable_const))).add
    ((measurable_eval_path s).comp measurable_fst)

theorem measurable_bridgeOf (x y : Euc d) (t : ℝ≥0) : Measurable (bridgeOf x y t) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  change Measurable fun z : BrownianPath d => x + (((min s t : ℝ≥0) : ℝ) / t) • (y - x) + z s
  exact measurable_const.add (measurable_eval_path s)

/-- Under `P_x = Law(x + W)`, the path frozen at `t` is the bridge from `x` to `x + W_t`. -/
theorem stopPath_pathFrom_eq_bridgePath (x : Euc d) (t : ℝ≥0) (w : BrownianPath d) :
    stopPath t (GMCTilings.pathFrom x w) = bridgePath x (x + w t) t w := by
  refine ContinuousMap.ext fun s => ?_
  simp only [stopPath_apply, GMCTilings.pathFrom_apply, bridgePath_apply, add_sub_cancel_left]
  abel

/-! ### Independence of the bridge noise and `W_t` -/

/-- One coordinate: `(W_{s∧t} − ((s∧t)/t) W_t)_s` is independent of `W_t`. -/
theorem indepFun_bridgeNoise_coord {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal X P) {t : ℝ≥0} (ht : 0 < t) :
    IndepFun (fun ω (s : ℝ≥0) => X (min s t) ω - (((min s t : ℝ≥0) : ℝ) / t) * X t ω) (X t) P := by
  have hG := hB.isGaussianProcess
  have := hG.isProbabilityMeasure
  have hL2 : ∀ u, MemLp (X u) 2 P := fun u => (hG.hasGaussianLaw_eval u).memLp_two
  let Y : Unit → Ω → ℝ := fun _ => X t
  let Z : ℝ≥0 → Ω → ℝ := fun s ω => X (min s t) ω - (((min s t : ℝ≥0) : ℝ) / t) * X t ω
  have hZY : IsGaussianProcess (Sum.elim Z Y) P := by
    refine hG.of_isGaussianProcess fun u => ?_
    rcases u with s | _
    · exact ⟨{min s t, t},
        { toFun v := v ⟨min s t, by simp⟩ - (((min s t : ℝ≥0) : ℝ) / t) * v ⟨t, by simp⟩
          map_add' v w := by simp; ring
          map_smul' c v := by simp; ring }, fun ω => by simp [Z]⟩
    · exact ⟨{t}, { toFun v := v ⟨t, by simp⟩, map_add' v w := by simp, map_smul' c v := by simp },
        fun ω => by simp [Y]⟩
  have hind := hZY.indepFun_of_covariance_eq_zero (X := Z) (Y := Y)
    (fun s => ((hB.aemeasurable _).sub ((hB.aemeasurable _).const_mul _)))
    (fun _ => hB.aemeasurable _) (fun s _ => by
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      simp only [Z, Y]
      rw [covariance_fun_sub_left (hL2 _) ((hL2 _).const_mul _) (hL2 _), covariance_const_mul_left,
        hB.covariance_eval, hB.covariance_eval, min_eq_left (min_le_right s t), min_self]
      field_simp
      ring)
  exact hind.comp (φ := id) (ψ := fun f : Unit → ℝ => f ()) measurable_id (measurable_pi_apply ())

/-- The bridge noise is independent of `W_t` under the Wiener law (Lemma L3.0a, "Covariances"). -/
theorem indepFun_bridgeNoise {t : ℝ≥0} (ht : 0 < t) :
    IndepFun (bridgeNoise (d := d) t) (fun w : BrownianPath d => w t) (euclideanWienerLaw d) := by
  have hμ := isStandardBrownianLaw_euclideanWienerLaw d
  let a : ℝ≥0 → ℝ := fun s => ((min s t : ℝ≥0) : ℝ) / t
  let f : Fin d → BrownianPath d → (ℝ≥0 → ℝ) := fun i w s => w (min s t) i - a s * w t i
  let g : Fin d → BrownianPath d → ℝ := fun i w => w t i
  have hf : ∀ i, Measurable (f i) := fun i => measurable_pi_iff.mpr fun s =>
    ((by fun_prop : Continuous fun w : BrownianPath d => w (min s t) i).measurable).sub
      (((by fun_prop : Continuous fun w : BrownianPath d => w t i).measurable).const_mul _)
  have hg : ∀ i, Measurable (g i) := fun i => (by fun_prop : Continuous fun w : BrownianPath d => w t i).measurable
  have hpairs : iIndepFun (fun i w => (f i w, g i w)) (euclideanWienerLaw d) :=
    hμ.2.2.comp (fun _ (b : ℝ≥0 → ℝ) => ((fun s => b (min s t) - a s * b t), b t)) (by intro i; fun_prop)
  have hwithin : ∀ i, IndepFun (f i) (g i) (euclideanWienerLaw d) := fun i =>
    indepFun_bridgeNoise_coord (hμ.2.1 i).toIsPreBrownianReal ht
  have hvec := indepFun_vectors_of_independent_coordinate_pairs hf hg hpairs hwithin
  let assembleF : (Fin d → ℝ≥0 → ℝ) → (ℝ≥0 → Euc d) := fun b s => WithLp.toLp 2 (fun i => b i s)
  let assembleP : (Fin d → ℝ) → Euc d := fun b => WithLp.toLp 2 b
  have hmF : Measurable assembleF := measurable_pi_iff.mpr fun s =>
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply s).comp (measurable_pi_apply i))
  have hmP : Measurable assembleP := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hvec2 : IndepFun (fun w (s : ℝ≥0) => bridgeNoise t w s) (fun w : BrownianPath d => w t)
      (euclideanWienerLaw d) := by
    have h := hvec.comp hmF hmP
    convert h using 1
    · funext w s
      ext i
      simp [assembleF, f, a, bridgeNoise]
    · funext w
      ext i
      simp [assembleP, g]
  have hgen : brownianPathMeasurableSpace d =
      MeasurableSpace.comap (fun (ω : BrownianPath d) (s : ℝ≥0) ↦ ω s) inferInstance :=
    ContinuousMap.measurableSpace_eq_iSup_comap_eval.trans
      (MeasurableSpace.comap_process_pi (fun s (ω : BrownianPath d) ↦ ω s)).symm
  apply (IndepFun_iff _ _ _).mpr
  intro S A hS hA
  have hS' : MeasurableSet[MeasurableSpace.comap (fun w (s : ℝ≥0) => bridgeNoise t w s) inferInstance] S := by
    rw [hgen, MeasurableSpace.comap_comp] at hS
    exact hS
  exact hvec2.meas_inter hS' hA

/-! ### (Br0) disintegration -/

/-- An `𝓕⁰_t`-measurable functional only sees the path up to time `t`. -/
theorem eq_comp_stopPath {t : ℝ≥0} {Φ : BrownianPath d → ℝ≥0∞} (hΦ : Measurable[pathSigma d t] Φ)
    (ω : BrownianPath d) : Φ (stopPath t ω) = Φ ω := by
  have hfac := Measurable.factorsThrough (mY := MeasurableSpace.pi)
    (f := fun (ω : BrownianPath d) (s : Set.Iic t) => ω s) hΦ
  refine hfac ?_
  funext s
  simp [min_eq_left (Set.mem_Iic.mp s.2)]

/-- **(Br0)** (Lemma L3.0a): for `t > 0` and `𝓕⁰_t`-measurable `Φ ≥ 0`, `E_x[Φ] = ∫ E_{x,y,t}[Φ] p_t(x,y) dy`. -/
theorem lintegral_bm_eq_lintegral_bridge (x : Euc d) {t : ℝ≥0} (ht : 0 < t) {Φ : BrownianPath d → ℝ≥0∞}
    (hΦ : Measurable[pathSigma d t] Φ) :
    ∫⁻ ω, Φ ω ∂(bm x) = ∫⁻ y, (∫⁻ ω, Φ ω ∂(bridge x y t)) * ENNReal.ofReal (heat t x y) := by
  have hΦm : Measurable Φ := hΦ.mono (pathSigma_le d t) le_rfl
  have h1 : Measurable fun p : BrownianPath d × Euc d => (p.1, x + p.2) :=
    measurable_fst.prodMk (measurable_const.add measurable_snd)
  have h2 := (measurable_bridgeOf_uncurry x t).comp h1
  have h3 := hΦm.comp h2
  have hHm : Measurable fun p : BrownianPath d × Euc d => Φ (bridgeOf x (x + p.2) t p.1) := h3
  have hev : Measurable fun w : BrownianPath d => w t := measurable_eval_path t
  have hZ := measurable_bridgeNoise (d := d) t
  have hjoint : (euclideanWienerLaw d).map (fun w => (bridgeNoise t w, w t)) =
      ((euclideanWienerLaw d).map (bridgeNoise t)).prod ((euclideanWienerLaw d).map fun w => w t) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hev.aemeasurable).mp (indepFun_bridgeNoise ht)
  have hgm : Measurable fun y : Euc d => ∫⁻ ω, Φ ω ∂(bridge x y t) := measurable_lintegral_bridge_right x t hΦm
  have hpair : Measurable fun w : BrownianPath d => (bridgeNoise t w, w t) := hZ.prodMk hev
  have hHv : ∀ v : Euc d, Measurable fun z : BrownianPath d => Φ (bridgeOf x (x + v) t z) := fun v =>
    hΦm.comp (measurable_bridgeOf x (x + v) t)
  have hgx : Measurable fun v : Euc d => ∫⁻ ω, Φ ω ∂(bridge x (x + v) t) := by
    have h5 : Measurable fun v : Euc d => x + v := measurable_const.add measurable_id
    exact hgm.comp h5
  calc ∫⁻ ω, Φ ω ∂(bm x)
      = ∫⁻ w, Φ (bridgeOf x (x + (bridgeNoise t w, w t).2) t (bridgeNoise t w, w t).1) ∂(euclideanWienerLaw d) := by
        rw [lintegral_bm x hΦm]
        refine lintegral_congr fun w => ?_
        rw [← eq_comp_stopPath hΦ, stopPath_pathFrom_eq_bridgePath, bridgePath_eq_bridgeOf]
    _ = ∫⁻ p, Φ (bridgeOf x (x + p.2) t p.1) ∂(((euclideanWienerLaw d).map (bridgeNoise t)).prod
          ((euclideanWienerLaw d).map fun w => w t)) := by
        rw [← hjoint, lintegral_map hHm hpair]
    _ = ∫⁻ v, ∫⁻ z, Φ (bridgeOf x (x + v) t z) ∂((euclideanWienerLaw d).map (bridgeNoise t))
          ∂((euclideanWienerLaw d).map fun w => w t) :=
        lintegral_prod_symm _ hHm.aemeasurable
    _ = ∫⁻ v, ∫⁻ ω, Φ ω ∂(bridge x (x + v) t) ∂((euclideanWienerLaw d).map fun w => w t) := by
        refine lintegral_congr fun v => ?_
        rw [lintegral_map (hHv v) hZ, lintegral_bridge _ _ _ hΦm]
        simp only [bridgePath_eq_bridgeOf]
    _ = ∫⁻ w, ∫⁻ ω, Φ ω ∂(bridge x (x + w t) t) ∂(euclideanWienerLaw d) := lintegral_map hgx hev
    _ = ∫⁻ y, (∫⁻ ω, Φ ω ∂(bridge x y t)) * ENNReal.ofReal (heat t x y) := by
        rw [GMCTilings.lintegral_eval_eq_heat x ht.ne' hgm]
        rfl

/-! ### (Br1) absolute continuity -/

theorem heat_le {u : ℝ} (hu : 0 < u) (z y : Euc d) : heat u z y ≤ (2 * Real.pi * u) ^ (-(d : ℝ) / 2) := by
  unfold heat Copy.heatK
  have h1 : Real.exp (-‖z - y‖ ^ 2 / (2 * u)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖z - y‖ ^ 2 / (2 * u) := by positivity
    rw [neg_div]
    linarith
  have h0 : 0 ≤ (2 * Real.pi * u) ^ (-(d : ℝ) / 2) := by positivity
  calc (2 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * u))
      ≤ (2 * Real.pi * u) ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

theorem heat_pos {u : ℝ} (hu : 0 < u) (z y : Euc d) : 0 < heat u z y := by
  unfold heat Copy.heatK
  have : 0 < 2 * Real.pi * u := by positivity
  exact mul_pos (Real.rpow_pos_of_pos this _) (Real.exp_pos _)

theorem continuous_heat_right (u : ℝ) (z : Euc d) : Continuous fun y : Euc d => heat u z y := by
  unfold heat Copy.heatK
  fun_prop

theorem measurable_heat_uncurry (u : ℝ) : Measurable fun p : Euc d × Euc d => heat u p.1 p.2 := by
  unfold heat
  rw [Copy.heatK_eq]
  exact (GMCTilings.measurable_heatK u).comp (measurable_fst.sub measurable_snd)

theorem measurable_eval_pathSigma {u t : ℝ≥0} (hut : u ≤ t) :
    Measurable[pathSigma d t] fun ω : BrownianPath d => ω u := by
  have h : Measurable[pathSigma d t] (fun (ω : BrownianPath d) (s : Set.Iic t) => ω s) := comap_measurable _
  exact (measurable_pi_apply (⟨u, hut⟩ : Set.Iic t)).comp h

/-- An event of `𝓕⁺_s` is an event of the constant stopping time `s`. -/
theorem measurableSet_const_stoppingTime {s : ℝ≥0}
    (hτ : IsStoppingTime (pathFiltPlus d) (fun _ : BrownianPath d => ((s : ℝ≥0) : ℝ≥0∞)))
    {A : Set (BrownianPath d)} (hA : MeasurableSet[pathSigmaPlus d s] A) : MeasurableSet[hτ.measurableSpace] A := by
  rw [measurableSet_of_pathFiltPlus]
  refine ⟨pathSigmaPlus_le d s _ hA, fun u => ?_⟩
  by_cases hsu : s ≤ u
  · convert pathSigmaPlus_mono hsu _ hA using 1
    ext ω
    simp [hsu]
  · convert @MeasurableSet.empty _ (pathSigmaPlus d u) using 1
    ext ω
    simp [hsu]

/-- The path frozen at `s ≤ t` is `𝓕⁰_t`-measurable. -/
theorem measurable_stopPath_pathSigma {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pathSigma d t] (stopPath (d := d) s) := by
  rw [measurable_iff_comap_le]
  have hgen := ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := ℝ≥0) (Y := Euc d)
  refine (MeasurableSpace.comap_mono hgen.le).trans ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_eval_pathSigma (le_trans (min_le_right u s) hst))

/-- Step 1 of (Br1): for Borel `G ≥ 0` and Borel `S`,
`∫_S E_{x,y,t}[G(B^{s})] p_t(x,y) dy = ∫_S E_x[G(B^{s}) p_{t−s}(B_s,y)] dy` (`B^{s}`: the path frozen at `s`). -/
theorem setLIntegral_bridge_stopPath (x : Euc d) {s t : ℝ≥0} (hst : s < t) {G : BrownianPath d → ℝ≥0∞}
    (hG : Measurable G) {S : Set (Euc d)} (hS : MeasurableSet S) :
    ∫⁻ y in S, (∫⁻ ω, G (stopPath s ω) ∂(bridge x y t)) * ENNReal.ofReal (heat t x y) =
      ∫⁻ y in S, ∫⁻ ω, G (stopPath s ω) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) ∂(bm x) := by
  have ht : 0 < t := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hst
  have hts : 0 < t - s := tsub_pos_of_lt hst
  have hGs : Measurable fun ω : BrownianPath d => G (stopPath s ω) := hG.comp (measurable_stopPath s)
  have hind : Measurable (S.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hS
  -- the functional `Φ = G(B^s) 1_S(B_t)` is `𝓕⁰_t`-measurable
  have hΦ : Measurable[pathSigma d t] fun ω : BrownianPath d => G (stopPath s ω) * S.indicator 1 (ω t) :=
    (hG.comp (measurable_stopPath_pathSigma hst.le)).mul (hind.comp (measurable_eval_pathSigma le_rfl))
  have hΦm : Measurable fun ω : BrownianPath d => G (stopPath s ω) * S.indicator 1 (ω t) :=
    hGs.mul (hind.comp (measurable_eval_path t))
  -- (Br0)
  have h0 := lintegral_bm_eq_lintegral_bridge x ht hΦ
  have hbr : ∀ y, ∫⁻ ω, G (stopPath s ω) * S.indicator 1 (ω t) ∂(bridge x y t) =
      (∫⁻ ω, G (stopPath s ω) ∂(bridge x y t)) * S.indicator 1 y := by
    intro y
    have hne : S.indicator (1 : Euc d → ℝ≥0∞) y ≠ ⊤ := by
      by_cases hy : y ∈ S <;> simp [hy]
    rw [lintegral_bridge _ _ _ hΦm, lintegral_bridge _ _ _ hGs,
      ← lintegral_mul_const' _ (fun w => G (stopPath s (bridgePath x y t w))) hne]
    refine lintegral_congr fun w => ?_
    rw [bridgePath_apply_of_le x y ht w le_rfl]
  simp only [hbr] at h0
  -- the Markov property at the fixed time `s`
  have hτ : IsStoppingTime (pathFiltPlus d) (fun _ : BrownianPath d => ((s : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (pathFiltPlus d) s
  have hhist : Measurable[hτ.measurableSpace] (stopPath (d := d) s) := fun B hB =>
    measurableSet_const_stoppingTime hτ (pathSigma_le_pathSigmaPlus d s _
      (measurable_stopPath_pathSigma (d := d) (le_refl s) hB))
  have hG2 : Measurable fun p : BrownianPath d × BrownianPath d => G p.1 * S.indicator 1 (p.2 (t - s)) :=
    (hG.comp measurable_fst).mul (hind.comp ((measurable_eval_path (t - s)).comp measurable_snd))
  have hM := lintegral_bm_strongMarkov x hτ hhist hG2
  have huniv : {ω : BrownianPath d | ((s : ℝ≥0) : ℝ≥0∞) < ⊤} = Set.univ := by
    ext ω; simp
  simp only [huniv, Measure.restrict_univ, ENNReal.toNNReal_coe] at hM
  have hshift : ∀ ω : BrownianPath d, shiftPath s ω (t - s) = ω t := fun ω => by
    simp [shiftPath, add_tsub_cancel_of_le hst.le]
  simp only [hshift] at hM
  have hinner : ∀ z : Euc d, ∫⁻ ω', S.indicator 1 (ω' (t - s)) ∂(bm z) =
      ∫⁻ y in S, ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) z y) := by
    intro z
    rw [← lintegral_map hind (measurable_eval_path (t - s)), bm_map_eval_eq z hts, lintegral_indicator_one hS,
      withDensity_apply _ hS]
  have hM2 : ∫⁻ ω, G (stopPath s ω) * S.indicator 1 (ω t) ∂(bm x) =
      ∫⁻ ω, G (stopPath s ω) * (∫⁻ y in S, ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y)) ∂(bm x) := by
    rw [hM]
    refine lintegral_congr fun ω => ?_
    have hm : Measurable fun ω' : BrownianPath d => S.indicator (1 : Euc d → ℝ≥0∞) (ω' (t - s)) :=
      hind.comp (measurable_eval_path (t - s))
    rw [lintegral_const_mul _ hm, hinner]
  -- assemble
  have hjm : Measurable fun p : Euc d × BrownianPath d =>
      G (stopPath s p.2) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (p.2 s) p.1) :=
    (hGs.comp measurable_snd).mul ((measurable_heat_uncurry _).comp
      (((measurable_eval_path s).comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
  calc ∫⁻ y in S, (∫⁻ ω, G (stopPath s ω) ∂(bridge x y t)) * ENNReal.ofReal (heat t x y)
      = ∫⁻ y, (∫⁻ ω, G (stopPath s ω) ∂(bridge x y t)) * S.indicator 1 y * ENNReal.ofReal (heat t x y) := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ S <;> simp [hy]
    _ = ∫⁻ ω, G (stopPath s ω) * S.indicator 1 (ω t) ∂(bm x) := h0.symm
    _ = ∫⁻ ω, (∫⁻ y in S, G (stopPath s ω) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y)) ∂(bm x) := by
        rw [hM2]
        refine lintegral_congr fun ω => ?_
        have hm : Measurable fun y : Euc d => ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) :=
          ((measurable_heat_uncurry _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_const_mul _ hm]
    _ = ∫⁻ y in S, ∫⁻ ω, G (stopPath s ω) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) ∂(bm x) :=
        lintegral_lintegral_swap (hjm.comp measurable_swap).aemeasurable

/-- Step 2 of (Br1): for bounded continuous `G ≥ 0`, the identity of step 1 holds at **every** `y` (both sides are
continuous in `y`). -/
theorem lintegral_bridge_stopPath_mul_heat (x : Euc d) {s t : ℝ≥0} (hst : s < t) (G : BrownianPath d →ᵇ ℝ≥0)
    (y : Euc d) :
    (∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) ∂(bridge x y t)) * ENNReal.ofReal (heat t x y) =
      ∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) ∂(bm x) := by
  have ht : 0 < t := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hst
  have hts : (0 : ℝ) < ((t - s : ℝ≥0) : ℝ) := by exact_mod_cast tsub_pos_of_lt hst
  have hGm : Measurable fun ω : BrownianPath d => (G ω : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp G.continuous.measurable
  have hGs : Measurable fun ω : BrownianPath d => (G (stopPath s ω) : ℝ≥0∞) := hGm.comp (measurable_stopPath s)
  have hGsR : Measurable fun ω : BrownianPath d => (G (stopPath s ω) : ℝ) :=
    NNReal.continuous_coe.measurable.comp (G.continuous.measurable.comp (measurable_stopPath s))
  have hcontStop : Continuous (stopPath (d := d) s) :=
    ContinuousMap.continuous_precomp ⟨fun u => min u s, continuous_id.min continuous_const⟩
  -- the two sides as functions of `y`
  set a : Euc d → ℝ≥0∞ := fun y => (∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) ∂(bridge x y t)) * ENNReal.ofReal (heat t x y)
    with ha
  set b : Euc d → ℝ≥0∞ := fun y =>
    ∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) ∂(bm x) with hb
  have ham : Measurable a :=
    (measurable_lintegral_bridge_right x t hGs).mul
      ((measurable_heat_uncurry (t : ℝ)).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hbm : Measurable b := by
    have hj : Measurable fun p : Euc d × BrownianPath d =>
        (G (stopPath s p.2) : ℝ≥0∞) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (p.2 s) p.1) :=
      (hGs.comp measurable_snd).mul ((measurable_heat_uncurry _).comp
        (((measurable_eval_path s).comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
    exact hj.lintegral_prod_right' (ν := bm x)
  have hae : a =ᵐ[volume] b :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ ham.aemeasurable hbm.aemeasurable fun S hS _ =>
      setLIntegral_bridge_stopPath x hst hGm hS
  -- both sides are continuous in `y`
  have hGle : ∀ z, (G z : ℝ) ≤ (nndist G 0 : ℝ) := fun z => by
    exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound G z
  set C : ℝ := (nndist G 0 : ℝ) with hC
  have hC0 : 0 ≤ C := NNReal.coe_nonneg _
  have hnorm : ∀ z, ‖(G z : ℝ)‖ ≤ C := fun z => by
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact hGle z
  set K : ℝ := (2 * Real.pi * ((t - s : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmA : ∀ y, Measurable fun w : BrownianPath d => (G (stopPath s (bridgePath x y t w)) : ℝ) := fun y => by
    have h1 := hGsR.comp (measurable_bridgePath x y t)
    exact h1
  have hint : ∀ y, Integrable (fun w => (G (stopPath s (bridgePath x y t w)) : ℝ)) (euclideanWienerLaw d) :=
    fun y => Integrable.of_bound (hmA y).aestronglyMeasurable C (Eventually.of_forall fun w => hnorm _)
  have hmR : ∀ y, Measurable fun ω : BrownianPath d => (G (stopPath s ω) : ℝ) * heat ((t - s : ℝ≥0) : ℝ) (ω s) y :=
    fun y => by
      have h1 : Measurable fun ω : BrownianPath d => (ω s, y) := (measurable_eval_path s).prodMk measurable_const
      have h2 := (measurable_heat_uncurry (d := d) ((t - s : ℝ≥0) : ℝ)).comp h1
      have h3 : Measurable fun ω : BrownianPath d => heat ((t - s : ℝ≥0) : ℝ) (ω s) y := h2
      exact hGsR.mul h3
  have hbound2 : ∀ y ω, ‖(G (stopPath s ω) : ℝ) * heat ((t - s : ℝ≥0) : ℝ) (ω s) y‖ ≤ C * K := by
    intro y ω
    rw [norm_mul, Real.norm_of_nonneg (heat_pos hts _ _).le]
    exact mul_le_mul (hnorm _) (heat_le hts _ _) (heat_pos hts _ _).le hC0
  have hint2 : ∀ y, Integrable (fun ω : BrownianPath d => (G (stopPath s ω) : ℝ) * heat ((t - s : ℝ≥0) : ℝ) (ω s) y)
      (bm x) := fun y =>
    Integrable.of_bound (hmR y).aestronglyMeasurable (C * K) (Eventually.of_forall (hbound2 y))
  have haA : a = fun y => ENNReal.ofReal
      ((∫ w, (G (stopPath s (bridgePath x y t w)) : ℝ) ∂(euclideanWienerLaw d)) * heat t x y) := by
    funext y
    simp only [ha]
    rw [lintegral_bridge _ _ _ hGs, lintegral_coe_eq_integral _ (hint y),
      ← ENNReal.ofReal_mul (integral_nonneg fun w => NNReal.coe_nonneg _)]
  have hbB : b = fun y => ENNReal.ofReal
      (∫ ω, (G (stopPath s ω) : ℝ) * heat ((t - s : ℝ≥0) : ℝ) (ω s) y ∂(bm x)) := by
    funext y
    simp only [hb]
    rw [ofReal_integral_eq_lintegral_ofReal (hint2 y)
      (Eventually.of_forall fun ω => mul_nonneg (NNReal.coe_nonneg _) (heat_pos hts _ _).le)]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hAc : Continuous fun y =>
      (∫ w, (G (stopPath s (bridgePath x y t w)) : ℝ) ∂(euclideanWienerLaw d)) * heat t x y := by
    refine Continuous.mul ?_ (continuous_heat_right _ x)
    refine continuous_of_dominated (bound := fun _ => C)
      (fun y => (hmA y).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun w => hnorm _) (integrable_const C) (Eventually.of_forall fun w => ?_)
    have h1 := hcontStop.comp (continuous_bridgePath_right x ht w)
    have h2 := G.continuous.comp h1
    have h3 := NNReal.continuous_coe.comp h2
    exact h3
  have hBc : Continuous fun y => ∫ ω, (G (stopPath s ω) : ℝ) * heat ((t - s : ℝ≥0) : ℝ) (ω s) y ∂(bm x) := by
    refine continuous_of_dominated (bound := fun _ => C * K) (fun y => (hmR y).aestronglyMeasurable)
      (fun y => Eventually.of_forall (hbound2 y)) (integrable_const _) (Eventually.of_forall fun ω => ?_)
    exact continuous_const.mul (continuous_heat_right _ _)
  have hac : Continuous a := by rw [haA]; exact ENNReal.continuous_ofReal.comp hAc
  have hbc : Continuous b := by rw [hbB]; exact ENNReal.continuous_ofReal.comp hBc
  exact congrFun ((Continuous.ae_eq_iff_eq volume hac hbc).mp hae) y

/-- **(Br1)** (Lemma L3.0a; prototype `bridge_eq_withDensity`): for `s < t` and every `y`, the restriction of `P_{x,y,t}`
to `𝓕⁰_s` has density `p_{t−s}(B_s, y)/p_t(x,y)` with respect to `P_x`. -/
theorem bridge_eq_withDensity' (x y : Euc d) {s t : ℝ≥0} (hst : s < t) {A : Set (BrownianPath d)}
    (hA : MeasurableSet[pathSigma d s] A) :
    bridge x y t A = ∫⁻ ω in A, ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) ∂(bm x) := by
  have ht : 0 < t := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hst
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hp : 0 < heat t x y := heat_pos htR x y
  have hAm : MeasurableSet A := pathSigma_le d s _ hA
  have hc0 : ENNReal.ofReal (heat t x y) ≠ 0 := by simpa using hp
  have hct : ENNReal.ofReal (heat t x y) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcoe : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - s := NNReal.coe_sub hst.le
  set ρ : BrownianPath d → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) * (ENNReal.ofReal (heat t x y))⁻¹ with hρ
  have hρ_eq : ∀ ω : BrownianPath d, ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) = ρ ω := fun ω => by
    rw [ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv, hρ, hcoe]
  have hρm : Measurable ρ := by
    have h1 : Measurable fun ω : BrownianPath d => (ω s, y) := (measurable_eval_path s).prodMk measurable_const
    have h2 := (measurable_heat_uncurry (d := d) ((t - s : ℝ≥0) : ℝ)).comp h1
    have h3 : Measurable fun ω : BrownianPath d => heat ((t - s : ℝ≥0) : ℝ) (ω s) y := h2
    exact h3.ennreal_ofReal.mul_const _
  have hmeq : (bridge x y t).map (stopPath s) = ((bm x).withDensity ρ).map (stopPath s) := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun G => ?_
    have hGm : Measurable fun ω : BrownianPath d => (G ω : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp G.continuous.measurable
    have hGs : Measurable fun ω : BrownianPath d => (G (stopPath s ω) : ℝ≥0∞) := by
      have h1 := hGm.comp (measurable_stopPath (d := d) s)
      exact h1
    rw [lintegral_map hGm (measurable_stopPath s), lintegral_map hGm (measurable_stopPath s),
      lintegral_withDensity_eq_lintegral_mul _ hρm hGs]
    have key := lintegral_bridge_stopPath_mul_heat x hst G y
    calc ∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) ∂(bridge x y t)
        = (∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) ∂(bridge x y t)) * ENNReal.ofReal (heat t x y) *
            (ENNReal.ofReal (heat t x y))⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]
      _ = (∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) ∂(bm x)) *
            (ENNReal.ofReal (heat t x y))⁻¹ := by rw [key]
      _ = ∫⁻ ω, (G (stopPath s ω) : ℝ≥0∞) * ENNReal.ofReal (heat ((t - s : ℝ≥0) : ℝ) (ω s) y) *
            (ENNReal.ofReal (heat t x y))⁻¹ ∂(bm x) :=
          (lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hc0)).symm
      _ = ∫⁻ ω, (ρ * fun ω => (G (stopPath s ω) : ℝ≥0∞)) ω ∂(bm x) := by
          refine lintegral_congr fun ω => ?_
          simp only [Pi.mul_apply, hρ]
          ring
  have hApre : stopPath s ⁻¹' A = A := by
    ext ω
    have hind : Measurable[pathSigma d s] (A.indicator (1 : BrownianPath d → ℝ≥0∞)) :=
      Measurable.indicator (m := pathSigma d s) measurable_const hA
    have h := eq_comp_stopPath hind ω
    simp only [Set.mem_preimage]
    by_cases h1 : ω ∈ A <;> by_cases h2 : stopPath s ω ∈ A <;> simp_all
  calc bridge x y t A = (bridge x y t).map (stopPath s) A := by
        rw [Measure.map_apply (measurable_stopPath s) hAm, hApre]
    _ = ((bm x).withDensity ρ).map (stopPath s) A := by rw [hmeq]
    _ = ∫⁻ ω in A, ρ ω ∂(bm x) := by
        rw [Measure.map_apply (measurable_stopPath s) hAm, hApre, withDensity_apply _ hAm]
    _ = ∫⁻ ω in A, ENNReal.ofReal (heat (t - s) (ω s) y / heat t x y) ∂(bm x) :=
        setLIntegral_congr_fun hAm fun ω _ => (hρ_eq ω).symm

end LBMHigherDim
