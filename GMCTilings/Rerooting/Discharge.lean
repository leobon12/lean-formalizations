import GMCTilings.Rerooting.Scale

/-!
# `RerootInvariantInput` from the Campbell formula, and `rerootingInput_of_inputs` (block F)

* `ae_ae_flow_pair`: at a fixed flow time, for a.e. cone field and a.e. two-sided path: the pair and its flow are good, and the image commutes with the flow;
* `map_piR_rootedMeasure`: the image of `𝕄` is the suspension of `Law(h, X)`;
* `rerootInvariantInput_of_campbell`, `rerootingInput_of_inputs`.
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

/-- The decay condition, unrestricted, from the bounds of Lemma 3.1. -/
theorem isLocallyDecaying_of_isMassBounded {M ν : Measure (Euc d)} (h : IsMassBounded M ν) : IsLocallyDecaying (3 / 4) ν := by
  intro R
  obtain ⟨C, c, hC, -, hb⟩ := h.bounds R
  refine ⟨C, by norm_num, by norm_num, hC, fun z hz r hr0 hr1 => ?_⟩
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp
  · have hz' : z ∈ closedBall (0 : Euc d) R := ball_subset_closedBall hz
    exact le_add_self.trans (hb z hz' r hrpos hr1.le).1

theorem ae_bmR_zero : ∀ᵐ w ∂bmR d, w 0 = 0 := by
  have h1 : ∀ᵐ x ∂bm2 d, glueR x 0 = 0 := Eventually.of_forall fun x => by simp [glueR]
  rw [← map_glueR_bm2]
  have hm : MeasurableSet {w : PathR d | w 0 = 0} := measurableSet_eq_fun (measurable_evalR 0) measurable_const
  rw [ae_map_iff measurable_glueR.aemeasurable hm]
  exact h1

section Pair

variable {γ : ℝ}

/-- (D1) on the flow: the GMC of the moved field is the scaled measure. -/
theorem isGMCLimit_flowF (hγ : InRange d γ) {g : DistRd d} (hg : ∃ μ, IsGMCLimit (alpha d γ) g μ) (r : Ioi (0 : ℝ)) :
    IsGMCLimit (alpha d γ) (GMCTilings.coneMove (coupling d γ) 0 (r : ℝ) 0 g) (scaleMeasure 0 (r : ℝ) (gmc (alpha d γ) g)) := by
  have h := isGMCLimit_coneMove (β := alpha d γ) (Q := coupling d γ) (0 : Euc d) r.2 0 g hg
  have e : alpha d γ * coupling d γ - alpha d γ ^ 2 / 2 - (d : ℝ) = 2 - (d : ℝ) := by rw [hγ.alpha_identity]
  rw [e] at h
  simpa [scaleMeasure] using h

/-- **At a fixed flow time**, deterministic in the pair: the good data on both branches give the conclusion. -/
theorem flow_pair_of_branches (hγ : InRange d γ) {f : DistRd d} (hf : ∃ μ, IsGMCLimit (alpha d γ) f μ) {w : PathR d} (hw : w 0 = 0) (τ : ℝ)
    (hp : BranchData (gmc (alpha d γ) f) (Real.exp (-τ)) (posR w)) (hn : BranchData (gmc (alpha d γ) f) (Real.exp (-τ)) (negR w)) :
    (f, w) ∈ goodE (alpha d γ) ∧ flowW (coupling d γ) scaleR τ (f, w) ∈ goodE (alpha d γ) ∧
      piR (alpha d γ) (flowW (coupling d γ) scaleR τ (f, w)) = flowX (coupling d γ) τ (piR (alpha d γ) (f, w)) := by
  set α := alpha d γ with hα
  set Q := coupling d γ with hQ
  have hlf := isLocallyFiniteMeasure_gmc α f
  set r : Ioi (0 : ℝ) := ⟨Real.exp (-τ), Real.exp_pos _⟩ with hr
  have hr0 : (0 : ℝ) < r := r.2
  have hlim := isGMCLimit_flowF hγ hf r
  have hS : gmc α (GMCTilings.coneMove Q 0 (r : ℝ) 0 f) = scaleMeasure 0 (r : ℝ) (gmc α f) := gmc_eq_of_isGMCLimit hlim
  have hlfS : IsLocallyFiniteMeasure (scaleMeasure 0 (r : ℝ) (gmc α f)) := hlim.1
  obtain ⟨hg, hg', hclk⟩ := good_and_scale (ν := gmc α f) (w := w) (r := r) hp hn
  have hg'' : IsGoodClock (gmc α (flowW Q scaleR τ (f, w)).1) (flowW Q scaleR τ (f, w)).2 := by
    have e : gmc α (flowW Q scaleR τ (f, w)).1 = scaleMeasure 0 (r : ℝ) (gmc α f) := hS
    rw [e]
    exact hg'
  have hlf' := isLocallyFiniteMeasure_gmc α (flowW Q scaleR τ (f, w)).1
  refine ⟨⟨hf, hw, hg.goodQ⟩, ⟨⟨_, hlim⟩, ?_, hg''.goodQ⟩, ?_⟩
  · show scaleR r w 0 = 0
    simp [hw]
  · rw [piR_eq (x := flowW Q scaleR τ (f, w)) hg'', piR_eq (x := (f, w)) hg]
    refine Prod.ext rfl ?_
    ext1 t
    show scaleR r w (invR (gmc α (flowW Q scaleR τ (f, w)).1) (scaleR r w) t) = ((r : ℝ)⁻¹) • w (invR (gmc α f) w t)
    have e : gmc α (flowW Q scaleR τ (f, w)).1 = scaleMeasure 0 (r : ℝ) (gmc α f) := hS
    rw [e, invR_scale hr0 hg hg' hclk t, scaleR_apply, mul_inv_cancel_left₀ (by positivity)]

/-- **The a.e. form on a realized cone.** -/
theorem ae_ae_flow_pair (hγ : InRange d γ) (hG : GMCInput) (hM : MassBoundsInput) (hC : ClockInput) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hcone : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) (τ : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ w ∂bmR d, (h ω, w) ∈ goodE (alpha d γ) ∧ flowW (coupling d γ) scaleR τ (h ω, w) ∈ goodE (alpha d γ) ∧
      piR (alpha d γ) (flowW (coupling d γ) scaleR τ (h ω, w)) = flowX (coupling d γ) τ (piR (alpha d γ) (h ω, w)) := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hr0 : 0 < Real.exp (-τ) := Real.exp_pos _
  filter_upwards [hG.ae_isGMCLimit d γ hγ Ω _ P inferInstance h hcone, hM d γ hγ Ω _ P inferInstance h hcone,
    hC.clock_spec d γ hγ Ω _ P inferInstance h hcone] with ω hω1 hω2 hω3
  have hdec := isLocallyDecaying_of_isMassBounded hω2
  have hlf := isLocallyFiniteMeasure_gmc (alpha d γ) (h ω)
  have hbranch : ∀ᵐ ω' ∂euclideanWienerLaw d, BranchData (gmc (alpha d γ) (h ω)) (Real.exp (-τ)) ω' := by
    filter_upwards [hω3 0, ae_clockExists (ν := gmc (alpha d γ) (h ω)) hd2 (by norm_num) hdec (0 : Euc d),
      ae_tendsto_clockApprox_scaled (ν := gmc (alpha d γ) (h ω)) hd2 (by norm_num) hdec (0 : Euc d) hr0] with ω' h1 h2 h3
    have e : (ContinuousMap.const ℝ≥0 (0 : Euc d) + ω' : BrownianPath d) = ω' := by
      ext s i
      simp
    simp only [e] at h1
    rw [pathFrom_zero] at h2
    simp only [pathFrom_zero] at h3
    exact ⟨h2, ⟨h1.1, continuous_induced_rng.2 h2.continuous_coe, h1.2.2.1, h1.2.2.2⟩, h3⟩
  filter_upwards [ae_branches hbranch, ae_bmR_zero] with w hw hw0
  exact flow_pair_of_branches hγ ⟨_, hω1.2⟩ hw0 τ hw.1 hw.2

end Pair

section Assembly

variable {γ : ℝ}

theorem measurable_flowW_scaleR (Q : ℝ) : Measurable fun p : ℝ × (DistRd d × PathR d) => flowW (d := d) Q scaleR p.1 p.2 := by
  refine Measurable.prodMk ?_ ?_
  · have h : Measurable fun p : ℝ × (DistRd d × PathR d) => ((p.1, p.2.1) : ℝ × DistRd d) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact Measurable.comp (g := fun p : ℝ × DistRd d => flowF Q p.1 p.2) (f := fun p : ℝ × (DistRd d × PathR d) => ((p.1, p.2.1) : ℝ × DistRd d))
      (measurable_flowF_uncurry (d := d) Q) h
  · refine (dilationLaw_bmR (d := d)).measurable.comp (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
    exact (Real.measurable_exp.comp measurable_fst.neg).subtype_mk

/-- `Law(h, X)` is the image of `(h, w)`. -/
theorem coneX_eq_map (hL : MeasurableLBMInput) (α κ : ℝ) (hα : α = alpha d γ) (hκ : κ = kappa d γ) [IsProbabilityMeasure (coneFieldLaw d α κ)] :
    coneX d γ = (coneW d α κ (bmR d)).map (piR α) := by
  subst hα hκ
  set cF := coneFieldLaw d (alpha d γ) (kappa d γ) with hcF
  have hpi := measurable_piR (d := d) (alpha d γ) hL
  have hm : Measurable (Prod.map (id : DistRd d → DistRd d) (glueR (d := d))) := measurable_id.prodMap measurable_glueR
  have h1 : coneW d (alpha d γ) (kappa d γ) (bmR d) = (cF.prod (bm2 d)).map (Prod.map id glueR) := by
    have := Measure.map_prod_map cF (bm2 d) measurable_id (measurable_glueR (d := d))
    rw [Measure.map_id, map_glueR_bm2] at this
    exact this
  rw [h1, Measure.map_map hpi hm, coneX]
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ y ∂(cF.prod (bm2 d)), splitR (glueR y.2) = y.2 := Measure.quasiMeasurePreserving_snd.ae ae_splitR_glueR
  filter_upwards [h2] with y hy
  show piX (alpha d γ) (y.1, y.2) = piX (alpha d γ) (y.1, splitR (glueR y.2))
  rw [hy]

set_option maxHeartbeats 2000000 in
/-- **`RerootInvariantInput`** from the Campbell formula. -/
theorem rerootInvariantInput_of_campbell (hG : GMCInput) (hM : MassBoundsInput) (hC : ClockInput) (hL : MeasurableLBMInput) (hCamp : RootedCampbellInput) :
    RerootInvariantInput := by
  intro d γ hγ t
  have hd := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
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
  have hpi := measurable_piR (d := d) α hL
  have hsf := sFinite_rootedMeasure (d := d) (α := α) hd2
  -- integrals against the cone with the path, on the realization
  have hint : ∀ F : DistRd d × PathR d → ℝ≥0∞, Measurable F → ∫⁻ ξ, F ξ ∂(coneW d α κ (bmR d)) = ∫⁻ ω, ∫⁻ w, F (h ω, w) ∂(bmR d) ∂P := by
    intro F hF
    rw [coneW, lintegral_prod _ hF.aemeasurable, ← hlaw, lintegral_map hF.lintegral_prod_right' hcone.measurable]
  have hsusp : ∀ {A : Set (DistRd d × PathR d)}, MeasurableSet A → suspension (ENNReal.ofReal κ) (coneW d α κ (bmR d)) (flowW Q scaleR) A =
      ENNReal.ofReal κ * ∫⁻ τ, ∫⁻ ω, ∫⁻ w, A.indicator 1 (flowW Q scaleR τ (h ω, w)) ∂(bmR d) ∂P := by
    intro A hA
    rw [suspension_apply hflowm hA]
    congr 1
    have hΦ : Measurable fun p : ℝ × (DistRd d × PathR d) => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR p.1 p.2) :=
      (measurable_one.indicator hA).comp hflowm
    have h1 : ∀ ξ, volume {τ : ℝ | flowW Q scaleR τ ξ ∈ A} = ∫⁻ τ, A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ) := by
      intro ξ
      have hmt : MeasurableSet {τ : ℝ | flowW Q scaleR τ ξ ∈ A} := (hflowm.comp (measurable_id.prodMk measurable_const)) hA
      rw [← lintegral_indicator_one hmt]
      rfl
    simp_rw [h1]
    rw [lintegral_lintegral_swap (f := fun (ξ : DistRd d × PathR d) (τ : ℝ) => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ))
      ((hΦ.comp measurable_swap).aemeasurable)]
    refine lintegral_congr fun τ => ?_
    have hτ : Measurable fun ξ : DistRd d × PathR d => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ) :=
      Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR p.1 p.2))
        (f := fun ξ : DistRd d × PathR d => (τ, ξ)) hΦ (measurable_const.prodMk measurable_id)
    exact hint (fun ξ => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ ξ)) hτ
  have hae := fun τ => ae_ae_flow_pair (d := d) hγ hG hM hC hcone τ
  -- `𝕄` is carried by the good pairs
  have hgoodM : ∀ᵐ x ∂rootedMeasure d α (bmR d), x ∈ goodE α := by
    rw [ae_iff, hsus]
    have hG' : MeasurableSet (goodE (d := d) α)ᶜ := (measurableSet_goodE α).compl
    have e : {x | ¬ x ∈ goodE (d := d) α} = (goodE α)ᶜ := rfl
    rw [e, hsusp hG']
    have hz : ∀ τ : ℝ, ∫⁻ ω, ∫⁻ w, (goodE α)ᶜ.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowW Q scaleR τ (h ω, w)) ∂(bmR d) ∂P = 0 := by
      intro τ
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [hae τ] with ω hω
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
      filter_upwards [hω] with w hw
      exact indicator_of_notMem (by simpa using hw.2.1) _
    simp_rw [hz]
    simp
  -- the image of `𝕄` is the suspension of `Law(h, X)`
  have hconeX : coneX d γ = (coneW d α κ (bmR d)).map (piR α) := coneX_eq_map hL α κ rfl rfl
  have hprobX : IsProbabilityMeasure (coneX d γ) := by unfold coneX; infer_instance
  have himage : (rootedMeasure d α (bmR d)).map (piR α) = suspension (ENNReal.ofReal κ) (coneX d γ) (flowX Q) := by
    refine Measure.ext fun A hA => ?_
    have hvol : Measurable fun ξ : DistRd d × PathR d => volume {τ : ℝ | flowX Q τ ξ ∈ A} :=
      measurable_measure_prodMk_right (show MeasurableSet {p : ℝ × (DistRd d × PathR d) | flowX Q p.1 p.2 ∈ A} from measurable_flowX_uncurry Q hA)
    rw [Measure.map_apply hpi hA, hsus, hsusp (hpi hA), suspension_apply (measurable_flowX_uncurry Q) hA, hconeX, lintegral_map hvol hpi]
    congr 1
    have hΦ : Measurable fun p : ℝ × (DistRd d × PathR d) => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowX Q p.1 (piR α p.2)) :=
      (measurable_one.indicator hA).comp ((measurable_flowX_uncurry Q).comp (measurable_fst.prodMk (hpi.comp measurable_snd)))
    have h1 : ∀ ξ, volume {τ : ℝ | flowX Q τ (piR α ξ) ∈ A} =
        ∫⁻ τ, A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowX Q τ (piR α ξ)) := by
      intro ξ
      have hmt : MeasurableSet {τ : ℝ | flowX Q τ (piR α ξ) ∈ A} :=
        measurable_prodMk_right (measurable_flowX_uncurry Q hA)
      rw [← lintegral_indicator_one hmt]
      rfl
    simp_rw [h1]
    rw [lintegral_lintegral_swap (f := fun (ξ : DistRd d × PathR d) (τ : ℝ) => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowX Q τ (piR α ξ)))
      ((hΦ.comp measurable_swap).aemeasurable)]
    refine lintegral_congr fun τ => ?_
    have hτ : Measurable fun ξ : DistRd d × PathR d => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowX Q τ (piR α ξ)) :=
      Measurable.comp (g := fun p : ℝ × (DistRd d × PathR d) => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowX Q p.1 (piR α p.2)))
        (f := fun ξ : DistRd d × PathR d => (τ, ξ)) hΦ (measurable_const.prodMk measurable_id)
    rw [hint (fun ξ => A.indicator (1 : DistRd d × PathR d → ℝ≥0∞) (flowX Q τ (piR α ξ))) hτ]
    refine lintegral_congr_ae ?_
    filter_upwards [hae τ] with ω hω
    refine lintegral_congr_ae ?_
    filter_upwards [hω] with w hw
    show (piR α ⁻¹' A).indicator 1 (flowW Q scaleR τ (h ω, w)) = A.indicator 1 (flowX Q τ (piR α (h ω, w)))
    rw [← hw.2.2]
    rfl
  obtain ⟨𝔏, h𝔏s, h𝔏, hF⟩ := hCamp d γ hγ
  have hinv := map_piR_rerootX (d := d) (α := α) hd1 hL h𝔏 hF hgoodM t
  rwa [himage] at hinv

/-- **`RerootingInput`**: T4 Theorem 5.8 in the form (6.D), from the named inputs. -/
theorem rerootingInput_of_inputs (hG : GMCInput) (hM : MassBoundsInput) (hC : ClockInput) (hL : MeasurableLBMInput) (hCamp : RootedCampbellInput) : RerootingInput :=
  rerootingInput_of_invariant hG hC hL (rerootInvariantInput_of_campbell hG hM hC hL hCamp)

end Assembly

end Rerooting
end GMCTilings
