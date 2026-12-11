import GMCTilings.Rerooting.PathMeasure
import GMCTilings.Clock.JointMeasurable

/-!
# `RootedCampbellInput` (block F)

* `rootedMeasure_eq_map`: `𝕄` in the coordinates `(c, H, w)`: fields `H - α log|·| + c`;
* `ae_pathEnergy_all`: the energy of a two-sided Brownian path is finite on every interval, for `κ < 1`;
* `rootedCampbellInput`: the Campbell formula, integrating `mOne_eq_mTwo` over the additive constant.

The one input not available in the libraries is that points are polar for the two-sided Brownian motion, `BMPolarInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ} {α : ℝ}

/-- **Points are polar for Brownian motion in dimension `d ≥ 3`** (T4, proof of Prop 5.B(e)): almost surely `w_s ≠ 0` for `s ≠ 0`. -/
def BMPolarInput : Prop := ∀ d : ℕ, 3 ≤ d → ∀ᵐ w ∂bmR d, ∀ s : ℝ, s ≠ 0 → w s ≠ 0

/-- `𝕄` in the coordinates `(c, H, w)`. -/
theorem rootedMeasure_eq_map (hd : 3 ≤ d) {W : Type*} [MeasurableSpace W] (Λ : Measure W) [SFinite Λ] :
    rootedMeasure d α Λ = (((volume : Measure ℝ).prod (normLGFLaw d)).prod Λ).map fun y => (gField α y.1.1 y.1.2, y.2) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hP := isProbabilityMeasure_lgfRadialLaw (d := d) hd2
  have hS := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have hN := isProbabilityMeasure_normLGFLaw (d := d) hd2
  obtain ⟨T, hT, hTe⟩ := exists_measurable_radialPath (d := d)
  have hmf : Measurable fun H : DistRd d => (T H, sphericalPart H) := hT.prodMk measurable_sphericalPart
  have hpair : (normLGFLaw d).map (fun H : DistRd d => (T H, sphericalPart H)) = (lgfRadialLaw d).prod (sphericalLaw d) := by
    rw [← map_radialPath_sphericalPart_eq_prod hd]
    refine Measure.map_congr ?_
    filter_upwards [ae_isRegularField_normLGFLaw hd2] with f hf
    rw [hTe f hf.continuous]
  have hm2 : Measurable fun y : (ℝ × DistRd d) × W => ((gField α y.1.1 y.1.2, y.2) : DistRd d × W) := by
    refine Measurable.prodMk (Measurable.addConst ?_ (measurable_fst.comp measurable_fst)) measurable_snd
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun y : (ℝ × DistRd d) × W => y.1.2 φ + logD α 0 φ
    exact ((measurable_distOn_apply φ).comp (measurable_snd.comp measurable_fst)).add_const _
  have hgood := ae_isGoodLGF (d := d) hd
  refine Measure.ext fun E hE => ?_
  have hindE : Measurable (E.indicator (1 : DistRd d × W → ℝ≥0∞)) := measurable_one.indicator hE
  rw [Measure.map_apply hm2 hE, rootedMeasure, Measure.map_apply (measurable_rootedOf α) hE, Measure.prod_apply (measurable_rootedOf α hE),
    Measure.prod_apply (hm2 hE), lintegral_prod _ (measurable_measure_prodMk_left (measurable_rootedOf α hE)).aemeasurable,
    lintegral_prod _ (measurable_measure_prodMk_left (hm2 hE)).aemeasurable]
  refine lintegral_congr fun c => ?_
  -- at fixed `c`: the function of `(S, g')`
  set Φ : C(ℝ, ℝ) × DistRd d → ℝ≥0∞ := fun p => Λ {w | ((addConst (coneMap α p) c, w) : DistRd d × W) ∈ E} with hΦ
  have hΦm : Measurable Φ := by
    have h0 : Measurable fun p : C(ℝ, ℝ) × DistRd d => addConst (coneMap α p) c := Measurable.addConst (measurable_coneMap α) measurable_const
    have h1 : Measurable fun q : (C(ℝ, ℝ) × DistRd d) × W => ((addConst (coneMap α q.1) c, q.2) : DistRd d × W) := (h0.comp measurable_fst).prodMk measurable_snd
    exact measurable_measure_prodMk_left (h1 hE)
  have hL : ∫⁻ S, ((sphericalLaw d).prod Λ) (Prod.mk ((c, S) : ℝ × C(ℝ, ℝ)) ⁻¹' (rootedOf α ⁻¹' E)) ∂lgfRadialLaw d =
      ∫⁻ p, Φ p ∂((lgfRadialLaw d).prod (sphericalLaw d)) := by
    rw [lintegral_prod _ hΦm.aemeasurable]
    refine lintegral_congr fun S => ?_
    have hsec : MeasurableSet (Prod.mk ((c, S) : ℝ × C(ℝ, ℝ)) ⁻¹' (rootedOf (d := d) (W := W) α ⁻¹' E)) := measurable_prodMk_left (measurable_rootedOf α hE)
    rw [Measure.prod_apply hsec]
    rfl
  rw [hL, ← hpair, lintegral_map hΦm hmf]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with H hH
  have hTH : T H = radialPath H := hTe H hH.regular.continuous
  have e : gField α c H = addConst (coneMap α (T H, sphericalPart H)) c := by
    rw [hTH, ← add_logIns_eq_coneMap hd1 hH]
    rfl
  show Φ (T H, sphericalPart H) = Λ {w | ((gField α c H, w) : DistRd d × W) ∈ E}
  rw [e]

/-- The translation of a set integral. -/
theorem setLIntegral_Ioc_shift {h : ℝ → ℝ≥0∞} (a b : ℝ) : ∫⁻ s in Ioc 0 (b - a), h (a + s) = ∫⁻ s in Ioc a b, h s := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) ((Ioc a b).indicator h) a]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioc 0 (b - a)
  · have h1 : a + s ∈ Ioc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [indicator_of_mem h1, indicator_of_mem hs]
  · have h1 : a + s ∉ Ioc a b := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem h1, indicator_of_notMem hs]

theorem pathEnergy_zOf (κ : ℝ) (w : PathR d) {a b : ℝ} (hab : a ≤ b) :
    pathEnergy κ (zOf w a) (b - a).toNNReal = ∫⁻ u in Ioc a b, ∫⁻ s in Ioc a b, rzE κ (w s - w u) := by
  have hQ : ((b - a).toNNReal : ℝ) = b - a := Real.coe_toNNReal _ (by linarith)
  unfold pathEnergy
  rw [hQ, ← setLIntegral_Ioc_shift (h := fun u => ∫⁻ s in Ioc a b, rzE κ (w s - w u)) a b]
  refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  rw [← setLIntegral_Ioc_shift (h := fun s => rzE κ (w s - w (a + u))) a b]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  show rzE κ (w (a + (s.toNNReal : ℝ)) - w (a + (u.toNNReal : ℝ))) = _
  rw [Real.coe_toNNReal _ hs.1.le, Real.coe_toNNReal _ hu.1.le]

/-- The energy of a two-sided Brownian path is finite on every interval. -/
theorem ae_pathEnergy_all (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) :
    ∀ᵐ w ∂bmR d, ∀ a b : ℝ, a ≤ b → pathEnergy κ (zOf w a) (b - a).toNNReal < ⊤ := by
  have hn : ∀ n : ℕ, ∀ᵐ w ∂bmR d, ∫⁻ u in Ioc (-(n : ℝ)) n, ∫⁻ s in Ioc (-(n : ℝ)) n, rzE κ (w s - w u) < ⊤ := by
    intro n
    set a : ℝ := -(n : ℝ) with ha
    have hab : a ≤ n := by rw [ha]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    set Q : ℝ≥0 := ((n : ℝ) - a).toNNReal with hQ
    have h1 : ∀ᵐ ω ∂euclideanWienerLaw d, pathEnergy κ ω Q < ⊤ := by
      have := ae_pathEnergy_lt_top (d := d) hd hκ0 hκ (0 : Euc d) Q
      simpa only [pathFrom_zero] using this
    have h2 := ae_branches h1
    have h3 : ∀ᵐ w ∂(bmR d).map (shiftR a), pathEnergy κ (posR w) Q < ⊤ := by
      rw [map_shiftR_bmR]
      filter_upwards [h2] with w hw using hw.1
    have hm : Measurable (shiftR (d := d) a) := measurable_toPathR fun t => (measurable_evalR _).sub (measurable_evalR _)
    have h4 := ae_of_ae_map hm.aemeasurable h3
    filter_upwards [h4] with w hw
    rw [← pathEnergy_zOf κ w hab]
    have e : pathEnergy κ (posR (shiftR a w)) Q = pathEnergy κ (zOf w a) Q := by
      unfold pathEnergy
      refine lintegral_congr fun u => lintegral_congr fun s => ?_
      congr 1
      show (w (a + (s.toNNReal : ℝ)) - w a) - (w (a + (u.toNNReal : ℝ)) - w a) = w (a + (s.toNNReal : ℝ)) - w (a + (u.toNNReal : ℝ))
      abel
    rwa [← e]
  filter_upwards [ae_all_iff.2 hn] with w hw a b hab
  obtain ⟨n, hn1⟩ := exists_nat_ge (max |a| |b|)
  have ha := abs_le.1 ((le_max_left _ _).trans hn1)
  have hb := abs_le.1 ((le_max_right _ _).trans hn1)
  have hsub : Ioc a b ⊆ Ioc (-(n : ℝ)) n := Ioc_subset_Ioc ha.1 hb.2
  rw [pathEnergy_zOf κ w hab]
  refine lt_of_le_of_lt ?_ (hw n)
  calc ∫⁻ u in Ioc a b, ∫⁻ s in Ioc a b, rzE κ (w s - w u)
      ≤ ∫⁻ u in Ioc a b, ∫⁻ s in Ioc (-(n : ℝ)) n, rzE κ (w s - w u) := lintegral_mono fun u => lintegral_mono_set hsub
    _ ≤ _ := lintegral_mono_set hsub

/-- The additive constant, at a fixed point: the cancellation `e^{αc} q(z) = e^{α(c + b_z)}`. -/
theorem lintegral_wPath_c (hd : 2 ≤ d) (α : ℝ) {w : PathR d} {s : ℝ} (hz : w s ≠ 0) {Ψ₁ : DistRd d → ℝ≥0∞} (hΨ₁ : Measurable Ψ₁) :
    ∫⁻ c, wPath α c w s * ∫⁻ H, Ψ₁ (gField α c (H + Normalizer.insF α (w s))) ∂normLGFLaw d =
      rzE (α ^ 2) (w s) * ∫⁻ g₁, Ψ₁ (twoIns α g₁ (w s)) ∂lMeasure d α := by
  have hd1 : 1 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd
  set z := w s with hzdef
  set b := α * (kappaSphere d - sphPot d z) with hb
  have hT : Measurable fun g₁ : DistRd d => twoIns α g₁ z :=
    Measurable.comp (g := fun p : DistRd d × Euc d => twoIns α p.1 p.2) (f := fun g₁ : DistRd d => (g₁, z)) (measurable_twoIns hd1 α) (measurable_id.prodMk measurable_const)
  have hrz : wIns α z = rzE (α ^ 2) z := by
    rw [rzE_of_ne hz, wIns, logIns, sub_zero, Real.rpow_def_of_pos (norm_pos_iff.2 hz)]
    congr 2
    ring
  have e1 : ∀ (c : ℝ) (H : DistRd d), gField α c (H + Normalizer.insF α z) = twoIns α (addConst (H + ellD d α) (c + b)) z := by
    intro c H
    ext φ
    simp only [gField, twoIns]
    rw [add_insF_eq hd]
    show addConst (addConst (H + ellD d α + logD α z) b + logD α 0) c φ = addConst (H + ellD d α) (c + b) φ + logD α z φ + logD α 0 φ
    rw [addConst_apply]
    show addConst (H + ellD d α + logD α z) b φ + logD α 0 φ + _ = _
    rw [addConst_apply, addConst_apply]
    show H φ + ellD d α φ + logD α z φ + _ + logD α 0 φ + _ = H φ + ellD d α φ + _ + logD α z φ + logD α 0 φ
    ring
  have hLM : ∫⁻ g₁, Ψ₁ (twoIns α g₁ z) ∂lMeasure d α =
      ∫⁻ c, ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ H, Ψ₁ (twoIns α (addConst (H + ellD d α) c) z) ∂normLGFLaw d :=
    lintegral_lMeasure hd (F := fun g₁ => Ψ₁ (twoIns α g₁ z)) (hΨ₁.comp hT)
  have hfin : rzE (α ^ 2) z ≠ ⊤ := by
    rw [← hrz]
    exact ENNReal.ofReal_ne_top
  set F : ℝ → ℝ≥0∞ := fun c => ENNReal.ofReal (Real.exp (α * c)) * ∫⁻ H, Ψ₁ (twoIns α (addConst (H + ellD d α) c) z) ∂normLGFLaw d with hF
  rw [hLM, ← lintegral_const_mul' _ _ hfin, ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun c => rzE (α ^ 2) z * F c) b]
  refine lintegral_congr fun c => ?_
  simp_rw [e1]
  simp only [wPath, hF]
  rw [← hrz]
  have e2 : ENNReal.ofReal (Real.exp (α * c)) * wIns α z * ENNReal.ofReal (Normalizer.qDens α z) = wIns α z * ENNReal.ofReal (Real.exp (α * (c + b))) := by
    rw [mul_comm (ENNReal.ofReal _) (wIns α z), mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Normalizer.qDens, ← Real.exp_add]
    congr 3
    rw [hb]
    ring
  rw [e2, mul_assoc]

/-- `𝕄` is carried by the good pairs. -/
theorem ae_rootedMeasure_goodE {γ : ℝ} (hγ : InRange d γ) (hG : GMCInput) (hM : MassBoundsInput) (hC : ClockInput) :
    ∀ᵐ x ∂rootedMeasure d (alpha d γ) (bmR d), x ∈ goodE (alpha d γ) := by
  have hd := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  set α := alpha d γ with hα
  set Q := coupling d γ with hQdef
  set κ := kappa d γ with hκdef
  have hκ : 0 < κ := hγ.kappa_pos
  have hQ : Q = κ + α := by rw [hκdef, hα, hQdef]; unfold kappa; ring
  obtain ⟨Ω, _, P, _, h, hcone⟩ := exists_isAlphaQuantumCone' hd (radialInput_lgfRadialLaw hd) α hκ
  have hlaw : P.map h = coneFieldLaw d α κ := map_eq_coneFieldLaw hd1 hcone
  have hprobF : IsProbabilityMeasure (coneFieldLaw d α κ) := by rw [← hlaw]; infer_instance
  have hprobW : IsProbabilityMeasure (coneW d α κ (bmR d)) := by unfold coneW; infer_instance
  have hsus : rootedMeasure d α (bmR d) = suspension (ENNReal.ofReal κ) (coneW d α κ (bmR d)) (flowW Q scaleR) :=
    rootedMeasure_eq_suspension (d := d) (α := α) (κ := κ) (Q := Q) hd hκ hQ (dilationLaw_bmR (d := d))
  have hflowm := measurable_flowW_scaleR (d := d) Q
  have hbad : MeasurableSet (goodE (d := d) α)ᶜ := (measurableSet_goodE α).compl
  have hae := fun τ => ae_ae_flow_pair (d := d) hγ hG hM hC hcone τ
  rw [ae_iff]
  have e : {x | ¬ x ∈ goodE (d := d) α} = (goodE α)ᶜ := rfl
  rw [e, hsus, suspension_apply hflowm hbad]
  have hΦ : Measurable fun p : ℝ × (DistRd d × PathR d) => (goodE (d := d) α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR p.1 p.2) :=
    (measurable_one.indicator hbad).comp hflowm
  have h1 : ∀ ξ, volume {τ : ℝ | flowW Q scaleR τ ξ ∈ (goodE (d := d) α)ᶜ} = ∫⁻ τ, (goodE (d := d) α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ) := by
    intro ξ
    have hmt : MeasurableSet {τ : ℝ | flowW Q scaleR τ ξ ∈ (goodE (d := d) α)ᶜ} := (hflowm.comp (measurable_id.prodMk measurable_const)) hbad
    rw [← lintegral_indicator_one hmt]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun (ξ : DistRd d × PathR d) (τ : ℝ) => (goodE (d := d) α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ))
    ((hΦ.comp measurable_swap).aemeasurable)]
  have hz : ∀ τ : ℝ, ∫⁻ ξ, (goodE (d := d) α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ) ∂(coneW d α κ (bmR d)) = 0 := by
    intro τ
    have hτ : Measurable fun ξ : DistRd d × PathR d => (goodE (d := d) α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ) :=
      Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => (goodE (d := d) α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR p.1 p.2))
        (f := fun ξ : DistRd d × PathR d => (τ, ξ)) hΦ (measurable_const.prodMk measurable_id)
    rw [coneW, lintegral_prod _ hτ.aemeasurable, ← hlaw, lintegral_map hτ.lintegral_prod_right' hcone.measurable]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hae τ] with ω hω
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [hω] with w hw
    exact indicator_of_notMem (by simpa using hw.2.1) _
  simp_rw [hz]
  simp

/-- The parameters of `(1.1)`, in the form the Campbell formula uses. -/
theorem alpha_bounds {γ : ℝ} (hγ : InRange d γ) : alpha d γ ^ 2 + 2 < d ∧ alpha d γ ^ 2 + alpha d γ * alpha d γ < 1 ∧ alpha d γ ^ 2 < 1 := by
  have h0 := hγ.alpha_pos
  have h1 := hγ.alpha_lt_gamma
  have h2 := hγ.lt_quarter
  have h3 : alpha d γ < 1 / 4 := h1.trans h2
  have hd : (3 : ℝ) ≤ d := hγ.three_le_real
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **`RootedCampbellInput`.** -/
theorem rootedCampbellInput (hG : GMCInput) (hM : MassBoundsInput) (hC : ClockInput) (hP : BMPolarInput) : RootedCampbellInput := by
  intro d γ hγ
  have hd := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hprob := isProbabilityMeasure_normLGFLaw (d := d) hd2
  obtain ⟨hα, hα0, hα1⟩ := alpha_bounds hγ
  set α := alpha d γ with hαdef
  refine ⟨lMeasure d α, sFinite_lMeasure hd2, map_lMeasure_affineComp hd hα, fun Ψ hΨ => ?_⟩
  have hmap : Measurable fun y : (ℝ × DistRd d) × PathR d => ((gField α y.1.1 y.1.2, y.2) : DistRd d × PathR d) := by
    refine Measurable.prodMk (Measurable.addConst ?_ (measurable_fst.comp measurable_fst)) measurable_snd
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun y : (ℝ × DistRd d) × PathR d => y.1.2 φ + logD α 0 φ
    exact ((measurable_distOn_apply φ).comp (measurable_snd.comp measurable_fst)).add_const _
  have hGm : Measurable fun x : DistRd d × PathR d => ∫⁻ U, Ψ (x, invE α x U) := by
    have h1 : Measurable fun q : (DistRd d × PathR d) × ℝ => Ψ (q.1, invE α q.1 q.2) := hΨ.comp (measurable_fst.prodMk (measurable_invE α))
    exact h1.lintegral_prod_right'
  -- the good paths
  have hgoodM := ae_rootedMeasure_goodE hγ hG hM hC
  rw [rootedMeasure_eq_map hd (bmR d)] at hgoodM
  have hgoodM' : ∀ᵐ y ∂(((volume : Measure ℝ).prod (normLGFLaw d)).prod (bmR d)), (gField α y.1.1 y.1.2, y.2) ∈ goodE (d := d) α := ae_of_ae_map hmap.aemeasurable hgoodM
  have hgoodW : ∀ᵐ w ∂bmR d, ∀ᵐ c : ℝ, ∀ᵐ H ∂normLGFLaw d, (gField α c H, w) ∈ goodE (d := d) α := by
    have hswap : ∀ᵐ y ∂((bmR d).prod ((volume : Measure ℝ).prod (normLGFLaw d))), (gField α y.2.1 y.2.2, y.1) ∈ goodE (d := d) α := by
      have hs : ((bmR d).prod ((volume : Measure ℝ).prod (normLGFLaw d))).map Prod.swap = ((volume : Measure ℝ).prod (normLGFLaw d)).prod (bmR d) := Measure.prod_swap
      rw [← hs] at hgoodM'
      exact ae_of_ae_map measurable_swap.aemeasurable hgoodM'
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with w hw
    exact Measure.ae_ae_of_ae_prod hw
  have hEn := ae_pathEnergy_all (d := d) hd1 (κ := α ^ 2) (sq_nonneg α) hα1
  have hA : ∫⁻ x, ∫⁻ U, Ψ (x, invE α x U) ∂(volume : Measure ℝ) ∂rootedMeasure d α (bmR d)
      = ∫⁻ w, ∫⁻ c, ∫⁻ H, ∫⁻ U, Ψ ((gField α c H, w), invE α (gField α c H, w) U) ∂(volume : Measure ℝ) ∂normLGFLaw d ∂(volume : Measure ℝ) ∂bmR d := by
    have hm1 : Measurable fun y : (ℝ × DistRd d) × PathR d => ∫⁻ U, Ψ ((gField α y.1.1 y.1.2, y.2), invE α (gField α y.1.1 y.1.2, y.2) U) ∂(volume : Measure ℝ) :=
      Measurable.comp (g := fun x : DistRd d × PathR d => ∫⁻ U, Ψ (x, invE α x U) ∂(volume : Measure ℝ)) (f := fun y : (ℝ × DistRd d) × PathR d => ((gField α y.1.1 y.1.2, y.2) : DistRd d × PathR d)) hGm hmap
    rw [rootedMeasure_eq_map hd (bmR d), lintegral_map hGm hmap, lintegral_prod_symm (f := fun y : (ℝ × DistRd d) × PathR d => ∫⁻ U, Ψ ((gField α y.1.1 y.1.2, y.2), invE α (gField α y.1.1 y.1.2, y.2) U) ∂(volume : Measure ℝ)) hm1.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hm2 : Measurable fun y : ℝ × DistRd d => ∫⁻ U, Ψ ((gField α y.1 y.2, w), invE α (gField α y.1 y.2, w) U) ∂(volume : Measure ℝ) :=
      Measurable.comp (g := fun y : (ℝ × DistRd d) × PathR d => ∫⁻ U, Ψ ((gField α y.1.1 y.1.2, y.2), invE α (gField α y.1.1 y.1.2, y.2) U) ∂(volume : Measure ℝ)) (f := fun y : ℝ × DistRd d => (y, w)) hm1 (measurable_id.prodMk measurable_const)
    exact lintegral_prod (f := fun y : ℝ × DistRd d => ∫⁻ U, Ψ ((gField α y.1 y.2, w), invE α (gField α y.1 y.2, w) U) ∂(volume : Measure ℝ)) hm2.aemeasurable
  rw [hA, twoPointLint]
  refine lintegral_congr_ae ?_
  filter_upwards [hgoodW, hEn, hP d hd] with w hw hE hpol
  have hB : ∀ᵐ c : ℝ, ∫⁻ H, ∫⁻ U, Ψ ((gField α c H, w), invE α (gField α c H, w) U) ∂(volume : Measure ℝ) ∂normLGFLaw d
      = ∫⁻ s, wPath α c w s * ∫⁻ H, Ψ ((gField α c (H + Normalizer.insF α (w s)), w), s) ∂normLGFLaw d := by
    filter_upwards [hw] with c hc
    have hΨ₀ : Measurable fun q : DistRd d × ℝ => Ψ ((gField α c q.1, w), q.2) :=
      hΨ.comp ((((measurable_gField α c).comp measurable_fst).prodMk measurable_const).prodMk measurable_snd)
    have hg : ∀ᵐ H ∂normLGFLaw d, IsGoodClock (gmc α (gField α c H)) w :=
      hc.mono fun H hH => goodE.isGoodClock (x := (gField α c H, w)) hH
    have h := mOne_eq_mTwo hd hα hα0 hα1 (c := c) (w := w) hpol hE hg
    have h1 := lintegral_mOne hd2 α c w hΨ₀
    have h2 := lintegral_mTwo hd2 α c w hΨ₀
    rw [h] at h1
    exact h1.symm.trans h2
  rw [lintegral_congr_ae hB]
  have hmeasH : Measurable fun q : (ℝ × ℝ) × DistRd d => ((gField α q.1.1 (q.2 + Normalizer.insF α (w q.1.2))) : DistRd d) := by
    refine Measurable.addConst ?_ (measurable_fst.comp measurable_fst)
    have h1 : Measurable fun q : (ℝ × ℝ) × DistRd d => q.2 + Normalizer.insF α (w q.1.2) :=
      Normalizer.measurable_add_insF hd2 α measurable_snd (w.continuous.measurable.comp (measurable_snd.comp measurable_fst))
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun q : (ℝ × ℝ) × DistRd d => (q.2 + Normalizer.insF α (w q.1.2)) φ + logD α 0 φ
    exact ((measurable_distOn_apply φ).comp h1).add_const _
  have hint : Measurable fun q : (ℝ × ℝ) × DistRd d => Ψ ((gField α q.1.1 (q.2 + Normalizer.insF α (w q.1.2)), w), q.1.2) :=
    hΨ.comp ((hmeasH.prodMk measurable_const).prodMk (measurable_snd.comp measurable_fst))
  have hmeas : Measurable fun p : ℝ × ℝ => wPath α p.1 w p.2 * ∫⁻ H, Ψ ((gField α p.1 (H + Normalizer.insF α (w p.2)), w), p.2) ∂normLGFLaw d := by
    refine Measurable.mul ?_ hint.lintegral_prod_right'
    have hq : Measurable fun z : ℝ => wIns α (w z) * ENNReal.ofReal (Normalizer.qDens α (w z)) := by
      have := (measurable_wPath hd2 α 0 w)
      unfold wPath at this
      simpa [mul_assoc] using this
    have : (fun p : ℝ × ℝ => wPath α p.1 w p.2) = fun p => ENNReal.ofReal (Real.exp (α * p.1)) * (wIns α (w p.2) * ENNReal.ofReal (Normalizer.qDens α (w p.2))) := by
      funext p; simp only [wPath, mul_assoc]
    rw [this]
    exact ((Real.measurable_exp.comp (measurable_fst.const_mul α)).ennreal_ofReal).mul (hq.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with s hs
  exact lintegral_wPath_c hd2 α (hpol s hs) (hΨ.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))

/-- GST-W9's joint measurability of the LBM. -/
theorem measurableLBMInput : MeasurableLBMInput := fun _ β => measurable_lbmPath_gmc β

/-- **Theorem 5.8, form `(6.D)`**, with polarity of two-sided Brownian motion as the remaining named input beyond the project's `GMCInput`, `MassBoundsInput`, `ClockInput`. -/
theorem rerootingInput_of_field_inputs (hG : GMCInput) (hM : MassBoundsInput) (hC : ClockInput) (hP : BMPolarInput) : RerootingInput :=
  rerootingInput_of_inputs hG hM hC measurableLBMInput (rootedCampbellInput hG hM hC hP)

end Rerooting
end GMCTilings
