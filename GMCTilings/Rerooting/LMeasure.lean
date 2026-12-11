import GMCTilings.Rerooting.Discharge
import GMCTilings.GMC.Insertion

/-!
# The measure `𝔏` and its translation invariance (block F)

`𝔏 = e^{αc} dc ⊗ Law(H)`, with fields `H + αℓ + c`. With `ℒ = dc ⊗ Law(H)`, fields `H + c`:
* `lintegral_lMeasure_formula`: under `ℒ(dg) ν_g(dz)`, the pair `(g + α log|· - z|, z)` has the law `𝔏 ⊗ dz` (W4's Lemma 4.D, (D2), and the cancellation `q(z) e^{-α b_z} = 1`);
* `map_lgfFlat_affineComp`: `ℒ` is translation invariant: the additive constant absorbs the normalization, by Fubini;
* `map_lMeasure_affineComp`: so `𝔏` is translation invariant, with no further Gaussian computation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A section of a measurable map. -/
theorem meas_sec {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {f : X × Y → Z} (hf : Measurable f) (x : X) :
    Measurable fun y => f (x, y) := hf.comp measurable_prodMk_left

set_option maxHeartbeats 1000000 in
/-- `(4.b)` on the whole space. -/
theorem lintegral_insertion_univ (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) {F : DistRd d → Rd d → ℝ≥0∞}
    (hF : Measurable fun p : DistRd d × Rd d => F p.1 p.2) :
    ∫⁻ g, ∫⁻ z, F g z ∂gmc β g ∂normLGFLaw d =
      ∫⁻ z, ENNReal.ofReal (Normalizer.qDens β z) * ∫⁻ g, F (g + Normalizer.insF β z) z ∂normLGFLaw d := by
  have hd2 : 2 ≤ d := by omega
  have hQ : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  set G : ℕ → DistRd d → Rd d → ℝ≥0∞ := fun n g z => (ball (0 : Rd d) n).indicator (F g) z with hG
  have hmono : ∀ g z, Monotone fun n => G n g z := fun g z a b hab =>
    indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hab)) (fun _ => zero_le) z
  have hsup : ∀ g z, ⨆ n, G n g z = F g z := by
    intro g z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    have hmem : ∀ m, n ≤ m → z ∈ ball (0 : Rd d) m := fun m hm => by
      rw [mem_ball_zero_iff]
      exact hn.trans_le (by exact_mod_cast hm)
    apply le_antisymm
    · exact iSup_le fun m => indicator_le_self _ _ _
    · refine le_iSup_of_le n ?_
      simp only [hG, indicator_of_mem (hmem n le_rfl), le_refl]
  have hGm : ∀ n, Measurable fun p : DistRd d × Rd d => G n p.1 p.2 := fun n => by
    have : (fun p : DistRd d × Rd d => G n p.1 p.2) = (univ ×ˢ ball (0 : Rd d) n).indicator fun p => F p.1 p.2 := by
      funext p
      simp [hG, indicator, mem_prod]
    rw [this]
    exact hF.indicator (MeasurableSet.univ.prod isOpen_ball.measurableSet)
  have hone : ∀ n, ∫⁻ g, ∫⁻ z, G n g z ∂gmc β g ∂normLGFLaw d =
      ∫⁻ z, ENNReal.ofReal (Normalizer.qDens β z) * ∫⁻ g, G n (g + Normalizer.insF β z) z ∂normLGFLaw d := by
    intro n
    have h := lintegral_insertion_one hd hQ hβ isOpen_ball isBounded_ball (T := ball (0 : Rd d) n) (F := F) hF
    have e1 : ∀ g : DistRd d, ∫⁻ z, G n g z ∂gmc β g = ∫⁻ z in ball (0 : Rd d) n, F g z ∂gmc β g := fun g =>
      lintegral_indicator isOpen_ball.measurableSet _
    simp_rw [e1, h]
    rw [← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ball (0 : Rd d) n
    · simp [hG, indicator_of_mem hz]
    · simp [hG, indicator_of_notMem hz]
  have hL : ∀ g : DistRd d, ∫⁻ z, F g z ∂gmc β g = ⨆ n, ∫⁻ z, G n g z ∂gmc β g := by
    intro g
    simp_rw [← hsup g]
    exact lintegral_iSup (fun n => meas_sec (hGm n) g) fun a b hab z => hmono g z hab
  have hmL : ∀ n, Measurable fun g : DistRd d => ∫⁻ z, G n g z ∂gmc β g := fun n => by
    have hk := (hGm n).lintegral_kernel_prod_right' (κ := gmcKer (d := d) β)
    simpa [gmcKer_apply] using hk
  have hLeft : ∫⁻ g, ∫⁻ z, F g z ∂gmc β g ∂normLGFLaw d = ⨆ n, ∫⁻ g, ∫⁻ z, G n g z ∂gmc β g ∂normLGFLaw d := by
    simp_rw [hL]
    exact lintegral_iSup hmL fun a b hab g => lintegral_mono fun z => hmono g z hab
  have hS : Measurable fun q : Rd d × DistRd d => q.2 + Normalizer.insF β q.1 :=
    Normalizer.measurable_add_insF hd2 β measurable_snd measurable_fst
  have hmS : ∀ n, Measurable fun q : Rd d × DistRd d => G n (q.2 + Normalizer.insF β q.1) q.1 := fun n =>
    Measurable.comp (g := fun p : DistRd d × Rd d => G n p.1 p.2) (f := fun q : Rd d × DistRd d => (q.2 + Normalizer.insF β q.1, q.1))
      (hGm n) (hS.prodMk measurable_fst)
  have hq : Measurable fun z : Rd d => ENNReal.ofReal (Normalizer.qDens β z) := by
    unfold Normalizer.qDens
    exact (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_sphPot hd2)))).measurable.ennreal_ofReal
  have hRight : ∫⁻ z, ENNReal.ofReal (Normalizer.qDens β z) * ∫⁻ g, F (g + Normalizer.insF β z) z ∂normLGFLaw d ∂volume =
      ⨆ n, ∫⁻ z, ENNReal.ofReal (Normalizer.qDens β z) * ∫⁻ g, G n (g + Normalizer.insF β z) z ∂normLGFLaw d ∂volume := by
    have := isProbabilityMeasure_normLGFLaw (d := d) hd2
    have hin : ∀ n, Measurable fun z : Rd d => ∫⁻ g, G n (g + Normalizer.insF β z) z ∂normLGFLaw d := fun n => (hmS n).lintegral_prod_right'
    have hmf : ∀ n, Measurable fun z : Rd d => ENNReal.ofReal (Normalizer.qDens β z) * ∫⁻ g, G n (g + Normalizer.insF β z) z ∂normLGFLaw d := fun n => hq.mul (hin n)
    rw [← lintegral_iSup hmf fun a b hab z => mul_le_mul' le_rfl (lintegral_mono fun g => hmono _ z hab)]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.mul_iSup]
    congr 1
    rw [← lintegral_iSup (fun n => meas_sec (hmS n) z) fun a b hab g => hmono _ z hab]
    simp_rw [hsup]
  rw [hLeft, hRight]
  exact iSup_congr hone

/-! ### The measures -/

variable {α : ℝ}

/-- `αℓ = -α sphPot`, as a distribution. -/
noncomputable def ellD (d : ℕ) (α : ℝ) : DistRd d := distOfFun fun y => -(α * sphPot d y)

/-- `e^{αc} dc`. -/
noncomputable def expW (α : ℝ) : Measure ℝ := volume.withDensity fun c => ENNReal.ofReal (Real.exp (α * c))

instance : SFinite (expW α) := by unfold expW; infer_instance

/-- `𝔏`: fields `H + αℓ + c` under `e^{αc} dc ⊗ Law(H)`. -/
noncomputable def lMeasure (d : ℕ) (α : ℝ) : Measure (DistRd d) :=
  ((expW α).prod (normLGFLaw d)).map fun p => addConst (p.2 + ellD d α) p.1

/-- `ℒ`: fields `H + c` under `dc ⊗ Law(H)`. -/
noncomputable def lgfFlat (d : ℕ) : Measure (DistRd d) :=
  ((volume : Measure ℝ).prod (normLGFLaw d)).map fun p => addConst p.2 p.1

theorem measurable_addConst_left : Measurable fun p : ℝ × DistRd d => addConst p.2 p.1 :=
  Measurable.addConst measurable_snd measurable_fst

/-- The Campbell shift in terms of the insertion: `H + α C(z,·) = H + αℓ - α log|· - z| + b_z`. -/
theorem add_insF_eq (hd : 2 ≤ d) (α : ℝ) (z : Euc d) (H : DistRd d) :
    H + Normalizer.insF α z = addConst (H + ellD d α + logD α z) (α * (kappaSphere d - sphPot d z)) := by
  have hd1 : 1 ≤ d := by omega
  ext φ
  rw [addConst_apply]
  show H φ + Normalizer.insF α z φ = H φ + ellD d α φ + logD α z φ + _
  have hc := continuous_sphPot (d := d) hd
  have hφ : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [insF_apply hd α z φ]
  have e1 : ellD d α φ = -(α * sphA φ) := by
    unfold ellD
    rw [distOfFun_apply (by exact (hc.const_mul α).neg.locallyIntegrable), sphA_eq_integral hd, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  have e2 : logD α z φ = α * markovLogPot φ z := by
    unfold logD markovLogPot
    rw [distOfFun_apply (locallyIntegrable_logIns hd1 α z), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [logIns]
    rw [norm_sub_rev]
    ring
  rw [e1, e2]
  simp only [covLim]
  ring

theorem addConst_add_logD (g : DistRd d) (c α : ℝ) (z : Euc d) : addConst g c + logD α z = addConst (g + logD α z) c := by
  ext φ
  show addConst g c φ + logD α z φ = addConst (g + logD α z) c φ
  rw [addConst_apply, addConst_apply]
  show _ = g φ + logD α z φ + _
  ring

theorem measurable_add_logD_comp (hd : 1 ≤ d) (α : ℝ) {X : Type*} [MeasurableSpace X] {G : X → DistRd d} {Z : X → Euc d} (hG : Measurable G) (hZ : Measurable Z) :
    Measurable fun x => G x + logD α (Z x) :=
  Measurable.comp (g := fun p : DistRd d × Euc d => p.1 + logD α p.2) (f := fun x => (G x, Z x)) (measurable_add_logD hd α) (hG.prodMk hZ)

/-- The GMC of `g + c`. -/
theorem gmc_addConst {g : DistRd d} (hg : ∃ μ, IsGMCLimit α g μ) (c : ℝ) : gmc α (addConst g c) = ENNReal.ofReal (Real.exp (α * c)) • gmc α g := by
  have h := isGMCLimit_coneMove (β := α) (Q := 0) (0 : Euc d) one_pos c g hg
  have e1 : GMCTilings.coneMove 0 0 1 c g = addConst g c := by
    simp [GMCTilings.coneMove, affineComp_one_zero]
  have e2 : (fun x : Euc d => (1 : ℝ)⁻¹ • (x - 0)) = id := by
    funext x
    simp
  rw [e1, e2, Measure.map_id] at h
  rw [gmc_eq_of_isGMCLimit h]
  simp

theorem measurable_add_ellD : Measurable fun g : DistRd d => g + ellD d α := by
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun g : DistRd d => g φ + ellD d α φ
  exact (measurable_distOn_apply φ).add_const _

theorem lintegral_lgfFlat (hd : 2 ≤ d) {F : DistRd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂lgfFlat d = ∫⁻ c, ∫⁻ H, F (addConst H c) ∂normLGFLaw d ∂(volume : Measure ℝ) := by
  have := isProbabilityMeasure_normLGFLaw (d := d) hd
  rw [lgfFlat, lintegral_map hF measurable_addConst_left,
    lintegral_prod (fun a : ℝ × DistRd d => F (addConst a.2 a.1)) (hF.comp measurable_addConst_left).aemeasurable]

theorem lintegral_lMeasure (hd : 2 ≤ d) {F : DistRd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂lMeasure d α = ∫⁻ c, ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ H, F (addConst (H + ellD d α) c) ∂normLGFLaw d ∂(volume : Measure ℝ) := by
  have := isProbabilityMeasure_normLGFLaw (d := d) hd
  have hm : Measurable fun p : ℝ × DistRd d => addConst (p.2 + ellD d α) p.1 :=
    Measurable.addConst (measurable_add_ellD.comp measurable_snd) measurable_fst
  have hin : Measurable fun c : ℝ => ∫⁻ H, F (addConst (H + ellD d α) c) ∂normLGFLaw d := (hF.comp hm).lintegral_prod_right'
  rw [lMeasure, lintegral_map hF hm, lintegral_prod (fun a : ℝ × DistRd d => F (addConst (a.2 + ellD d α) a.1)) (hF.comp hm).aemeasurable, expW,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hin]
  rfl

/-- **Under `ℒ(dg) ν_g(dz)`, the pair `(g + α log|· - z|, z)` has the law `𝔏 ⊗ dz`.** -/
theorem lintegral_lMeasure_formula (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) {Φ : DistRd d × Euc d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ g, ∫⁻ z, Φ (g, z) ∂gmc α g ∂lgfFlat d = ∫⁻ z, ∫⁻ g₁, Φ (g₁ + logD α z, z) ∂lMeasure d α ∂(volume : Measure (Euc d)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hQ : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  have hex : ∀ᵐ H ∂normLGFLaw d, ∃ μ, IsGMCLimit α H μ := hQ.ae_exists_isGMCLimit hd hα
  have hmΦk : Measurable fun g : DistRd d => ∫⁻ z, Φ (g, z) ∂gmc α g := by
    have hk := hΦ.lintegral_kernel_prod_right' (κ := gmcKer (d := d) α)
    simpa [gmcKer_apply] using hk
  -- the joint integrand
  have hJ0 : Measurable fun q : (ℝ × Euc d) × DistRd d => addConst (q.2 + ellD d α + logD α q.1.2) q.1.1 :=
    Measurable.addConst (measurable_add_logD_comp hd1 α (measurable_add_ellD.comp measurable_snd) (measurable_snd.comp measurable_fst))
      (measurable_fst.comp measurable_fst)
  have hA : Measurable fun q : (ℝ × Euc d) × DistRd d => Φ (addConst (q.2 + ellD d α + logD α q.1.2) q.1.1, q.1.2) :=
    hΦ.comp (hJ0.prodMk (measurable_snd.comp measurable_fst))
  set A : ℝ → Euc d → ℝ≥0∞ := fun c z => ∫⁻ H, Φ (addConst (H + ellD d α + logD α z) c, z) ∂normLGFLaw d with hAdef
  have hAm : Measurable fun p : ℝ × Euc d => A p.1 p.2 := hA.lintegral_prod_right'
  set b : Euc d → ℝ := fun z => α * (kappaSphere d - sphPot d z) with hb
  have hbm : Measurable b := (continuous_const.mul (continuous_const.sub (continuous_sphPot hd2))).measurable
  -- the left side at a fixed `c`
  have hL : ∀ c : ℝ, ∫⁻ H, ∫⁻ z, Φ (addConst H c, z) ∂gmc α (addConst H c) ∂normLGFLaw d =
      ∫⁻ z, ENNReal.ofReal (Real.exp (α * (c + b z))) * A (c + b z) z := by
    intro c
    have h1 : ∫⁻ H, ∫⁻ z, Φ (addConst H c, z) ∂gmc α (addConst H c) ∂normLGFLaw d =
        ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ H, ∫⁻ z, Φ (addConst H c, z) ∂gmc α H ∂normLGFLaw d := by
      have hmk : Measurable fun H : DistRd d => ∫⁻ z, Φ (addConst H c, z) ∂gmc α H := by
        have hm1 : Measurable fun p : DistRd d × Euc d => Φ (addConst p.1 c, p.2) :=
          hΦ.comp ((Measurable.addConst measurable_fst measurable_const).prodMk measurable_snd)
        have hk := hm1.lintegral_kernel_prod_right' (κ := gmcKer (d := d) α)
        simpa [gmcKer_apply] using hk
      rw [← lintegral_const_mul _ hmk]
      refine lintegral_congr_ae ?_
      filter_upwards [hex] with H hH
      rw [gmc_addConst hH, lintegral_smul_measure, smul_eq_mul]
    have hF' : Measurable fun p : DistRd d × Euc d => (fun g z => Φ (addConst g c, z)) p.1 p.2 :=
      hΦ.comp ((Measurable.addConst measurable_fst measurable_const).prodMk measurable_snd)
    rw [h1, lintegral_insertion_univ hd hα hF', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have e1 : ∀ H : DistRd d, addConst (H + Normalizer.insF α z) c = addConst (H + ellD d α + logD α z) (c + b z) := fun H => by
      rw [add_insF_eq hd2, addConst_addConst, add_comm (b z) c]
    simp_rw [e1]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Normalizer.qDens, ← Real.exp_add]
    congr 3
    simp only [hb]
    ring
  rw [lintegral_lgfFlat hd2 hmΦk]
  simp_rw [hL]
  have hG : Measurable fun p : ℝ × Euc d => ENNReal.ofReal (Real.exp (α * (p.1 + b p.2))) * A (p.1 + b p.2) p.2 := by
    have hmv : Measurable fun p : ℝ × Euc d => (p.1 + b p.2, p.2) := (measurable_fst.add (hbm.comp measurable_snd)).prodMk measurable_snd
    exact (by fun_prop : Measurable fun p : ℝ × Euc d => ENNReal.ofReal (Real.exp (α * (p.1 + b p.2)))) |>.mul (hAm.comp hmv)
  rw [lintegral_lintegral_swap (f := fun (c : ℝ) (z : Euc d) => ENNReal.ofReal (Real.exp (α * (c + b z))) * A (c + b z) z) hG.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hF1 : Measurable fun g : DistRd d => Φ (g + logD α z, z) :=
    hΦ.comp ((measurable_add_logD_comp hd1 α measurable_id measurable_const).prodMk measurable_const)
  rw [lintegral_lMeasure hd2 hF1]
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun c' : ℝ => ENNReal.ofReal (Real.exp (α * c')) * A c' z) (b z)
  rw [hshift]
  refine lintegral_congr fun c => ?_
  simp only [hAdef]
  simp_rw [addConst_add_logD]

/-- `ℒ` is translation invariant. -/
theorem map_lgfFlat_affineComp (hd : 2 ≤ d) (y : Euc d) : (lgfFlat d).map (affineComp 1 y) = lgfFlat d := by
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  have hτ : Measurable (affineComp (d := d) 1 y) := measurable_affineComp 1 y
  refine Measure.ext fun E hE => ?_
  have hind : Measurable (E.indicator (1 : DistRd d → ℝ≥0∞)) := measurable_one.indicator hE
  have hind2 : Measurable ((affineComp (d := d) 1 y ⁻¹' E).indicator (1 : DistRd d → ℝ≥0∞)) := measurable_one.indicator (hτ hE)
  rw [Measure.map_apply hτ hE, ← lintegral_indicator_one (hτ hE), ← lintegral_indicator_one hE, lintegral_lgfFlat hd hind2, lintegral_lgfFlat hd hind]
  have hN : Measurable fun H : DistRd d => sphereAvg H 1 y := measurable_sphereAvg_left 1 y
  have e : ∀ (c : ℝ) (H : DistRd d), (affineComp (d := d) 1 y ⁻¹' E).indicator (1 : DistRd d → ℝ≥0∞) (addConst H c) =
      E.indicator (1 : DistRd d → ℝ≥0∞) (addConst (transl y H) (c + sphereAvg H 1 y)) := by
    intro c H
    have h1 : affineComp 1 y (addConst H c) = addConst (transl y H) (c + sphereAvg H 1 y) := by
      rw [affineComp_addConst one_pos, transl, addConst_addConst]
      congr 1
      ring
    rw [← h1]
    rfl
  simp_rw [e]
  have hmT := measurable_transl (d := d) y
  have hJ : Measurable fun p : ℝ × DistRd d => E.indicator (1 : DistRd d → ℝ≥0∞) (addConst (transl y p.2) (p.1 + sphereAvg p.2 1 y)) :=
    hind.comp (Measurable.addConst (hmT.comp measurable_snd) (measurable_fst.add (hN.comp measurable_snd)))
  rw [lintegral_lintegral_swap (f := fun (c : ℝ) (H : DistRd d) => E.indicator (1 : DistRd d → ℝ≥0∞) (addConst (transl y H) (c + sphereAvg H 1 y))) hJ.aemeasurable]
  have h2 : ∀ H : DistRd d, ∫⁻ c, E.indicator (1 : DistRd d → ℝ≥0∞) (addConst (transl y H) (c + sphereAvg H 1 y)) =
      ∫⁻ c, E.indicator (1 : DistRd d → ℝ≥0∞) (addConst (transl y H) c) := fun H =>
    lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun c => E.indicator (1 : DistRd d → ℝ≥0∞) (addConst (transl y H) c)) _
  simp_rw [h2]
  have hK : Measurable fun H : DistRd d => ∫⁻ c, E.indicator (1 : DistRd d → ℝ≥0∞) (addConst H c) :=
    (hind.comp (Measurable.addConst measurable_snd measurable_fst : Measurable fun p : ℝ × DistRd d => addConst p.2 p.1) |>.comp measurable_swap).lintegral_prod_right'
  have h3 := lintegral_map (μ := normLGFLaw d) hK hmT
  rw [map_transl hd y] at h3
  rw [← h3]
  have hJ2 : Measurable fun p : ℝ × DistRd d => E.indicator (1 : DistRd d → ℝ≥0∞) (addConst p.2 p.1) :=
    hind.comp (Measurable.addConst measurable_snd measurable_fst)
  exact lintegral_lintegral_swap (f := fun (H : DistRd d) (c : ℝ) => E.indicator (1 : DistRd d → ℝ≥0∞) (addConst H c)) (hJ2.comp measurable_swap).aemeasurable

theorem exists_gmc_addConst {g : DistRd d} (hg : ∃ μ, IsGMCLimit α g μ) (c : ℝ) : ∃ μ, IsGMCLimit α (addConst g c) μ := by
  have h := isGMCLimit_coneMove (β := α) (Q := 0) (0 : Euc d) one_pos c g hg
  have e1 : GMCTilings.coneMove 0 0 1 c g = addConst g c := by
    simp [GMCTilings.coneMove, affineComp_one_zero]
  rw [e1] at h
  exact ⟨_, h⟩

/-- `g - logD α z`. -/
noncomputable def subD (α : ℝ) (g : DistRd d) (z : Euc d) : DistRd d := g + -logD α z

theorem measurable_subD (hd : 1 ≤ d) (α : ℝ) : Measurable fun p : DistRd d × Euc d => subD α p.1 p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun p : DistRd d × Euc d => p.1 φ + -(logD α p.2 φ)
  exact ((measurable_distOn_apply φ).comp measurable_fst).add ((continuous_logD_apply hd α φ).measurable.comp measurable_snd).neg

theorem subD_add_logD (α : ℝ) (g : DistRd d) (z : Euc d) : subD α (g + logD α z) z = g := by
  ext φ
  show g φ + logD α z φ + -(logD α z φ) = g φ
  ring

theorem affineComp_subD (hd : 1 ≤ d) (α : ℝ) (g : DistRd d) (y z : Euc d) : affineComp 1 y (subD α g z) = subD α (affineComp 1 y g) (z - y) := by
  ext φ
  have e : affineComp 1 y (logD α z) φ = logD α (z - y) φ := by rw [affineComp_logD hd α z y]
  show affineComp 1 y (g + -logD α z) φ = affineComp 1 y g φ + -(logD α (z - y) φ)
  rw [← e, affineComp_one_apply, affineComp_one_apply, affineComp_one_apply]
  rfl

/-- **`𝔏` is translation invariant.** -/
theorem map_lMeasure_affineComp (hd : 3 ≤ d) (hα : α ^ 2 + 2 < d) (y : Euc d) : (lMeasure d α).map (affineComp 1 y) = lMeasure d α := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hQ : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  have hτ : Measurable (affineComp (d := d) 1 y) := measurable_affineComp 1 y
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hτ hE]
  set B : Set (Euc d) := ball 0 1 with hB
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  have hindB : Measurable (B.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hBm
  have hindE : Measurable (E.indicator (1 : DistRd d → ℝ≥0∞)) := measurable_one.indicator hE
  have hS := measurable_subD (d := d) hd1 α
  set Φ₁ : DistRd d × Euc d → ℝ≥0∞ := fun p => B.indicator 1 p.2 * E.indicator 1 (affineComp 1 y (subD α p.1 p.2)) with hΦ₁
  set Φ₂ : DistRd d × Euc d → ℝ≥0∞ := fun p => B.indicator 1 (p.2 + y) * E.indicator 1 (subD α p.1 p.2) with hΦ₂
  have hΦ₁m : Measurable Φ₁ := (hindB.comp measurable_snd).mul (hindE.comp (hτ.comp hS))
  have hΦ₂m : Measurable Φ₂ := (hindB.comp (measurable_snd.add_const y)).mul (hindE.comp hS)
  -- the right sides
  have hR1 : ∫⁻ z, ∫⁻ g₁, Φ₁ (g₁ + logD α z, z) ∂lMeasure d α ∂(volume : Measure (Euc d)) = volume B * lMeasure d α (affineComp 1 y ⁻¹' E) := by
    have e : ∀ z : Euc d, ∫⁻ g₁, Φ₁ (g₁ + logD α z, z) ∂lMeasure d α = B.indicator 1 z * lMeasure d α (affineComp 1 y ⁻¹' E) := by
      intro z
      simp only [hΦ₁, subD_add_logD]
      rw [lintegral_const_mul' _ _ (by by_cases hz : z ∈ B <;> simp [hz]), ← lintegral_indicator_one (hτ hE)]
      rfl
    simp_rw [e]
    rw [lintegral_mul_const _ hindB, lintegral_indicator_one hBm]
  have hR2 : ∫⁻ z, ∫⁻ g₁, Φ₂ (g₁ + logD α z, z) ∂lMeasure d α ∂(volume : Measure (Euc d)) = volume B * lMeasure d α E := by
    have e : ∀ z : Euc d, ∫⁻ g₁, Φ₂ (g₁ + logD α z, z) ∂lMeasure d α = B.indicator 1 (z + y) * lMeasure d α E := by
      intro z
      simp only [hΦ₂, subD_add_logD]
      rw [lintegral_const_mul' _ _ (by by_cases hz : z + y ∈ B <;> simp [hz]), lintegral_indicator_one hE]
    simp_rw [e]
    have hm3 : Measurable fun z : Euc d => B.indicator (1 : Euc d → ℝ≥0∞) (z + y) := hindB.comp (measurable_id.add_const y)
    rw [lintegral_mul_const _ hm3, lintegral_add_right_eq_self (μ := (volume : Measure (Euc d))) (B.indicator 1) y, lintegral_indicator_one hBm]
  -- the left sides agree, by the invariance of `ℒ`
  have hk₂ : Measurable fun g : DistRd d => ∫⁻ z, Φ₂ (g, z) ∂gmc α g := by
    have hk := hΦ₂m.lintegral_kernel_prod_right' (κ := gmcKer (d := d) α)
    simpa [gmcKer_apply] using hk
  have hLeft : ∫⁻ g, ∫⁻ z, Φ₂ (g, z) ∂gmc α g ∂lgfFlat d = ∫⁻ g, ∫⁻ z, Φ₁ (g, z) ∂gmc α g ∂lgfFlat d := by
    conv_lhs => rw [← map_lgfFlat_affineComp hd2 y]
    rw [lintegral_map hk₂ hτ]
    refine lintegral_congr_ae ?_
    have hexF : ∀ᵐ g ∂lgfFlat d, ∃ μ, IsGMCLimit α g μ := by
      have hH : ∀ᵐ p ∂((volume : Measure ℝ).prod (normLGFLaw d)), ∃ μ, IsGMCLimit α p.2 μ :=
        Measure.quasiMeasurePreserving_snd.ae (hQ.ae_exists_isGMCLimit hd hα)
      rw [lgfFlat, ae_map_iff measurable_addConst_left.aemeasurable (measurableSet_gmcExists α)]
      filter_upwards [hH] with p hp using exists_gmc_addConst hp p.1
    filter_upwards [hexF] with g hg
    have hν : gmc α (affineComp 1 y g) = transR y (gmc α g) := gmc_eq_of_isGMCLimit (gmc_affineComp_one hg y)
    have hsec : Measurable fun z : Euc d => Φ₂ (affineComp 1 y g, z) := meas_sec hΦ₂m _
    rw [hν, transR, lintegral_map hsec (by fun_prop : Measurable fun z : Euc d => z - y)]
    refine lintegral_congr fun z => ?_
    simp only [hΦ₁, hΦ₂, sub_add_cancel]
    rw [affineComp_subD hd1]
  have hmass := (lintegral_lMeasure_formula hd hα hΦ₂m).symm.trans (hLeft.trans (lintegral_lMeasure_formula hd hα hΦ₁m))
  rw [hR1, hR2] at hmass
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  exact ((ENNReal.mul_right_inj hB0 hBt).1 hmass).symm

/-- `𝔏` is s-finite. -/
theorem sFinite_lMeasure (hd : 2 ≤ d) : SFinite (lMeasure d α) := by
  have := isProbabilityMeasure_normLGFLaw (d := d) hd
  unfold lMeasure
  infer_instance

end Rerooting
end GMCTilings
