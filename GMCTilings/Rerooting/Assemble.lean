import GMCTilings.Rerooting.Reroot
import ParameterizedWalk.Path.PathSpaceTopology

/-!
# `RerootingInput` from the invariance of the suspension (block F)

`rerootingInput_of_invariant`: (5.2), with the measures, in the form (6.D), from:
`GMCInput` ((D1) and the a.s. existence of the GMC), `ClockInput` (the clock from `0`), the joint measurability of `lbmPath`, and `RerootInvariantInput`.
`R_t` is `scaleX`: a Borel function of `(h, X)`, with no randomization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The restriction of a path to the rationals. -/
def rationalR (X : PathR d) : ℚ → Euc d := fun q => X q

theorem measurable_rationalR : Measurable (rationalR (d := d)) := measurable_pi_iff.2 fun _ => measurable_evalR _

theorem injective_rationalR : Function.Injective (rationalR (d := d)) := by
  intro S S' h
  ext1 t
  exact Rat.denseRange_cast.induction_on (p := fun t => S t = S' t) t (isClosed_eq S.continuous S'.continuous) fun q => congrFun h q

theorem measurableEmbedding_rationalR : MeasurableEmbedding (rationalR (d := d)) :=
  measurable_rationalR.measurableEmbedding injective_rationalR

/-- The continuous path through the given rational values; `0` if there is none. -/
noncomputable def extR (v : ℚ → Euc d) : PathR d := Function.extend rationalR id (fun _ => 0) v

theorem measurable_extR : Measurable (extR (d := d)) :=
  measurableEmbedding_rationalR.measurable_extend measurable_id measurable_const

theorem extR_rationalR (X : PathR d) : extR (rationalR X) = X := injective_rationalR.extend_apply _ _ _

theorem extR_of_continuous {X : ℝ → Euc d} (hX : Continuous X) : extR (fun q : ℚ => X q) = ⟨X, hX⟩ :=
  extR_rationalR ⟨X, hX⟩

/-- The two Brownian paths. -/
noncomputable def bm2 (d : ℕ) : Measure (BrownianPath d × BrownianPath d) := (euclideanWienerLaw d).prod (euclideanWienerLaw d)

instance : IsProbabilityMeasure (bm2 d) := by unfold bm2; infer_instance

/-- `(f, w⁺, w⁻) ↦ (f, X)`, the LBM of `ν_f`. -/
noncomputable def piX (α : ℝ) (x : DistRd d × (BrownianPath d × BrownianPath d)) : DistRd d × PathR d :=
  (x.1, extR fun q : ℚ => twoSidedLBM (gmc α x.1) x.2.1 x.2.2 q)

/-- `Law(h, X)`. -/
noncomputable def coneX (d : ℕ) (γ : ℝ) : Measure (DistRd d × PathR d) :=
  ((coneFieldLaw d (alpha d γ) (kappa d γ)).prod (bm2 d)).map (piX (alpha d γ))

/-- **The invariance of the suspension of the cone under the rerooting.** -/
def RerootInvariantInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∀ t : ℝ,
    (suspension (ENNReal.ofReal (kappa d γ)) (coneX d γ) (flowX (coupling d γ))).map (rerootX t) =
      suspension (ENNReal.ofReal (kappa d γ)) (coneX d γ) (flowX (coupling d γ))

/-- The joint measurability of `(g, w) ↦ lbmPath (gmc β g) w`. This is GST-W9's `measurable_lbmPath_gmc` (`Clock/JointMeasurable.lean`); `measurableLBMInput`
(`Rerooting/Campbell.lean`) discharges it. -/
def MeasurableLBMInput : Prop :=
  ∀ (d : ℕ) (β : ℝ), Measurable fun p : DistRd d × BrownianPath d => lbmPath (gmc β p.1) p.2

theorem measurable_lbm_eval (hL : MeasurableLBMInput) {α : ℝ} (_hg : Measurable (gmc α : DistRd d → Measure (Euc d))) (t : ℝ≥0) :
    Measurable fun p : DistRd d × BrownianPath d => (lbmPath (gmc α p.1) p.2).path t :=
  (PathSpace.measurable_iff_eval.1 (hL d α)) t

theorem measurable_twoSided_eval (hL : MeasurableLBMInput) {α : ℝ} (hg : Measurable (gmc α : DistRd d → Measure (Euc d))) (t : ℝ) :
    Measurable fun x : DistRd d × (BrownianPath d × BrownianPath d) => twoSidedLBM (gmc α x.1) x.2.1 x.2.2 t := by
  unfold twoSidedLBM
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    exact Measurable.comp (g := fun p : DistRd d × BrownianPath d => (lbmPath (gmc α p.1) p.2).path t.toNNReal)
      (f := fun x : DistRd d × (BrownianPath d × BrownianPath d) => (x.1, x.2.1)) (measurable_lbm_eval hL hg _)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · simp only [ht, ↓reduceIte]
    exact Measurable.comp (g := fun p : DistRd d × BrownianPath d => (lbmPath (gmc α p.1) p.2).path (-t).toNNReal)
      (f := fun x : DistRd d × (BrownianPath d × BrownianPath d) => (x.1, x.2.2)) (measurable_lbm_eval hL hg _)
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

theorem measurable_piX (hL : MeasurableLBMInput) {α : ℝ} (hg : Measurable (gmc α : DistRd d → Measure (Euc d))) : Measurable (piX (d := d) α) :=
  measurable_fst.prodMk (measurable_extR.comp (measurable_pi_iff.2 fun q => measurable_twoSided_eval hL hg (q : ℝ)))

/-- The two branches of `twoSidedLBM` glue when they agree at time `0`. -/
theorem continuous_twoSidedLBM {ν : Measure (Euc d)} {wp wn : BrownianPath d}
    (h0 : (lbmPath ν wp).path 0 = (lbmPath ν wn).path 0) : Continuous (twoSidedLBM ν wp wn) := by
  unfold twoSidedLBM
  refine Continuous.if_le ((lbmPath ν wp).path.continuous.comp continuous_real_toNNReal)
    ((lbmPath ν wn).path.continuous.comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id ?_
  intro t ht
  subst ht
  simpa using h0

/-- The LBM starts at the starting point of the path. -/
theorem lbmPath_path_zero {ν : Measure (Euc d)} {w : BrownianPath d} (h0 : clock ν w 0 = 0) (hs : StrictMono (clock ν w)) :
    (lbmPath ν w).path 0 = w 0 := by
  show timeChangedPath Set.univ (clock ν) w 0 = w 0
  unfold timeChangedPath
  split_ifs with hc
  · show w (inverseTime Set.univ (clock ν) w 0).toNNReal = w 0
    have hinf : inverseTime Set.univ (clock ν) w 0 = 0 := by
      unfold inverseTime
      have h1 : ⨅ s ∈ {s : ℝ≥0 | (0 : ℝ≥0) < clock ν w s}, (s : ℝ≥0∞) = 0 := by
        refine le_antisymm ?_ zero_le
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨r, hr0, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
        have hr : (0 : ℝ≥0) < r := by exact_mod_cast hr0
        have hmem : r ∈ {s : ℝ≥0 | (0 : ℝ≥0) < clock ν w s} := by
          show 0 < clock ν w r
          rw [← h0]
          exact hs hr
        exact absurd (iInf₂_le r hmem) (not_le.2 hr1)
      rw [h1]
      exact min_eq_left zero_le
    rw [hinf]
    rfl
  · rfl

set_option maxHeartbeats 2000000 in
/-- **`RerootingInput`**: (5.2) with the measures, in the form (6.D). -/
theorem rerootingInput_of_invariant (hG : GMCInput) (hC : ClockInput) (hL : MeasurableLBMInput) (hI : RerootInvariantInput) : RerootingInput := by
  intro d γ hγ Ω _ P _ h hcone
  have hd := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  set α := alpha d γ with hα
  set Qc := coupling d γ with hQc
  set κ := kappa d γ with hκdef
  have hκ : 0 < κ := hγ.kappa_pos
  have hQ : Qc = κ + α := by rw [hκdef, hα, hQc]; unfold kappa; ring
  have hgα : Measurable (gmc α : DistRd d → Measure (Euc d)) := hG.measurable_gmc d α
  have hgγ : Measurable (gmc γ : DistRd d → Measure (Euc d)) := hG.measurable_gmc d γ
  obtain ⟨T, hT, hTe⟩ := exists_measurable_conePath (d := d) α
  have hpi := measurable_piX (d := d) hL hgα
  have hlaw : P.map h = coneFieldLaw d α κ := map_eq_coneFieldLaw hd1 hcone
  have : IsProbabilityMeasure (P.map h) := inferInstance
  have : IsProbabilityMeasure (coneFieldLaw d α κ) := by rw [← hlaw]; infer_instance
  have hprobC : IsProbabilityMeasure (coneX d γ) := by unfold coneX; infer_instance
  -- the section
  have hheight : ∀ᵐ ξ ∂coneX d γ, ∀ᵐ τ : ℝ, heightOf κ T (flowF Qc τ ξ.1) = τ := by
    have h1 := ae_ae_heightOf_flowF (d := d) hd hκ hQ hT hTe
    have h2 : (coneX d γ).map Prod.fst = coneFieldLaw d α κ := by
      rw [coneX, Measure.map_map measurable_fst hpi]
      have : (Prod.fst ∘ piX (d := d) α) = Prod.fst := rfl
      rw [this, Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  intro Q X t
  have hsec := map_secX_rerootX_eq hκ hT hheight t (hI d γ hγ t)
  -- the two sides as images of `(h, w⁺, w⁻)`
  set Rt : DistRd d × (ℝ → Euc d) × ℝ → ℝ := fun y => scaleX Qc κ T t (y.1, extR fun q : ℚ => y.2.1 q) with hRt
  have hRtm : Measurable Rt := by
    refine (measurable_scaleX hκ hT t).comp (measurable_fst.prodMk (measurable_extR.comp (measurable_pi_iff.2 fun q => ?_)))
    exact (measurable_pi_apply (q : ℝ)).comp (measurable_fst.comp measurable_snd)
  refine ⟨Rt, hRtm, fun y => Real.exp_pos _, ?_⟩
  -- the marginal on `(f, w⁺, w⁻)`
  let proj : DistRd d × BrownianPath d × BrownianPath d × ℝ → DistRd d × (BrownianPath d × BrownianPath d) := fun x => (x.1, (x.2.1, x.2.2.1))
  have hproj : Measurable proj := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := ⟨by simp⟩
  set μ₀ := (P.map h).prod (bm2 d) with hμ₀
  have hQproj : Q.map proj = μ₀ := by
    have h1 : ((euclideanWienerLaw d).prod ((volume : Measure ℝ).restrict (Set.Ioo 0 1))).map Prod.fst = euclideanWienerLaw d := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h2 := Measure.map_prod_map (euclideanWienerLaw d) ((euclideanWienerLaw d).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) measurable_id (measurable_fst (β := ℝ))
    rw [Measure.map_id, h1] at h2
    have h3 := Measure.map_prod_map (P.map h) ((euclideanWienerLaw d).prod ((euclideanWienerLaw d).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) measurable_id
      (measurable_id.prodMap (measurable_fst (β := ℝ)) : Measurable (Prod.map (id : BrownianPath d → BrownianPath d) (Prod.fst : BrownianPath d × ℝ → BrownianPath d)))
    rw [Measure.map_id, ← h2] at h3
    exact h3.symm
  -- the good event
  have hmeasA : MeasurableSet {f : DistRd d | (∃ μ, IsGMCLimit γ f μ) ∧ ∃ μ, IsGMCLimit α f μ} :=
    (measurableSet_gmcExists γ).inter (measurableSet_gmcExists α)
  have hAω := hG.ae_isGMCLimit d γ hγ Ω _ P inferInstance h hcone
  have hA : ∀ᵐ f ∂(P.map h), (∃ μ, IsGMCLimit γ f μ) ∧ ∃ μ, IsGMCLimit α f μ := by
    rw [ae_map_iff hcone.measurable.aemeasurable hmeasA]
    filter_upwards [hAω] with ω hω
    exact ⟨⟨_, hω.1⟩, ⟨_, hω.2⟩⟩
  -- the branches agree at time `0`
  set B : Set (DistRd d × (BrownianPath d × BrownianPath d)) :=
    {y | (lbmPath (gmc α y.1) y.2.1).path 0 = (lbmPath (gmc α y.1) y.2.2).path 0} with hB
  have hmeasB : MeasurableSet B := by
    have h1 : Measurable fun y : DistRd d × (BrownianPath d × BrownianPath d) => (lbmPath (gmc α y.1) y.2.1).path 0 :=
      Measurable.comp (g := fun p : DistRd d × BrownianPath d => (lbmPath (gmc α p.1) p.2).path 0)
        (f := fun x : DistRd d × (BrownianPath d × BrownianPath d) => (x.1, x.2.1)) (measurable_lbm_eval hL hgα _)
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun y : DistRd d × (BrownianPath d × BrownianPath d) => (lbmPath (gmc α y.1) y.2.2).path 0 :=
      Measurable.comp (g := fun p : DistRd d × BrownianPath d => (lbmPath (gmc α p.1) p.2).path 0)
        (f := fun x : DistRd d × (BrownianPath d × BrownianPath d) => (x.1, x.2.2)) (measurable_lbm_eval hL hgα _)
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact measurableSet_eq_fun h1 h2
  have hstart : ∀ᵐ w ∂euclideanWienerLaw d, w 0 = 0 := by
    filter_upwards [ae_startAt_zero (d := d) 0] with w hw
    simpa [startAt_apply] using hw
  have hbranch : ∀ᵐ ω ∂P, ∀ᵐ w ∂euclideanWienerLaw d, (lbmPath (gmc α (h ω)) w).path 0 = 0 := by
    filter_upwards [hC.clock_spec d γ hγ Ω _ P inferInstance h hcone] with ω hω
    filter_upwards [hω 0, hstart] with w hw hw0
    have e : (ContinuousMap.const ℝ≥0 (0 : Euc d) + w : BrownianPath d) = w := by
      ext s i
      simp
    simp only [e] at hw
    rw [lbmPath_path_zero hw.1 hw.2.2.1, hw0]
  have hBae : ∀ᵐ y ∂μ₀, y ∈ B := by
    rw [hμ₀, Measure.ae_prod_mem_iff_ae_ae_mem hmeasB]
    have hmset : MeasurableSet {f : DistRd d | ∀ᵐ w ∂bm2 d, (f, w) ∈ B} := by
      have hm := measurable_measure_prodMk_left (ν := bm2 d) hmeasB.compl
      exact hm (measurableSet_singleton 0)
    rw [ae_map_iff hcone.measurable.aemeasurable hmset]
    filter_upwards [hbranch] with ω hω
    have h1 : ∀ᵐ w ∂bm2 d, (lbmPath (gmc α (h ω)) w.1).path 0 = 0 := Measure.quasiMeasurePreserving_fst.ae hω
    have h2 : ∀ᵐ w ∂bm2 d, (lbmPath (gmc α (h ω)) w.2).path 0 = 0 := Measure.quasiMeasurePreserving_snd.ae hω
    filter_upwards [h1, h2] with w hw1 hw2
    show (lbmPath (gmc α (h ω)) w.1).path 0 = (lbmPath (gmc α (h ω)) w.2).path 0
    rw [hw1, hw2]
  have hgood : ∀ᵐ x ∂Q, proj x ∈ B ∧ ((∃ μ, IsGMCLimit γ x.1 μ) ∧ ∃ μ, IsGMCLimit α x.1 μ) := by
    have h1 : ∀ᵐ y ∂(Q.map proj), y ∈ B ∧ ((∃ μ, IsGMCLimit γ y.1 μ) ∧ ∃ μ, IsGMCLimit α y.1 μ) := by
      rw [hQproj]
      filter_upwards [hBae, Measure.quasiMeasurePreserving_fst.ae hA] with y h1 h2 using ⟨h1, h2⟩
    exact ae_of_ae_map hproj.aemeasurable h1
  -- the output map
  let Φ : DistRd d × PathR d → DistRd d × Measure (Euc d) × Measure (Euc d) × (ℝ → Euc d) :=
    fun y => (y.1, gmc γ y.1, gmc α y.1, fun s => y.2 s)
  have hΦ : Measurable Φ := by
    refine measurable_fst.prodMk ((hgγ.comp measurable_fst).prodMk ((hgα.comp measurable_fst).prodMk ?_))
    exact measurable_pi_iff.2 fun s => (measurable_evalR s).comp measurable_snd
  have hsecm : Measurable (secX (d := d) Qc κ T) :=
    (measurable_flowX_uncurry Qc).comp ((measurable_tmHat (measurable_flowX_uncurry Qc) (measurable_heightX hκ hT)).neg.prodMk measurable_id)
  have hcomp : Measurable (secX (d := d) Qc κ T ∘ rerootX t) := hsecm.comp (measurable_rerootX t)
  -- the two sides, almost surely
  have hL1 : (fun x => rerootedEnv γ t (Rt (x.1, X x, x.2.2.2)) x.1 (X x)) =ᵐ[Q] Φ ∘ (secX Qc κ T ∘ rerootX t) ∘ piX α ∘ proj := by
    filter_upwards [hgood] with x hx
    obtain ⟨hxB, hγx, hαx⟩ := hx
    have hcont : Continuous (X x) := continuous_twoSidedLBM hxB
    have hY : (extR fun q : ℚ => X x q) = ⟨X x, hcont⟩ := extR_of_continuous hcont
    have hpix : piX α (proj x) = (x.1, ⟨X x, hcont⟩) := by
      show (x.1, extR fun q : ℚ => X x q) = _
      rw [hY]
    have hR : Rt (x.1, X x, x.2.2.2) = scaleX Qc κ T t (x.1, ⟨X x, hcont⟩) := by
      show scaleX Qc κ T t (x.1, extR fun q : ℚ => X x q) = _
      rw [hY]
    simp only [Function.comp_apply]
    rw [hpix, secX_rerootX, hR]
    set R := scaleX Qc κ T t (x.1, ⟨X x, hcont⟩) with hRdef
    have hRpos : 0 < R := Real.exp_pos _
    have hmγ := hG.coneMove (β := γ) (Q := Qc) (X x t) hRpos 0 x.1 hγx
    have hmα := hG.coneMove (β := α) (Q := Qc) (X x t) hRpos 0 x.1 hαx
    have e1 : γ * Qc - γ ^ 2 / 2 - d = 0 := by rw [hγ.gamma_identity]; ring
    have e2 : α * Qc - α ^ 2 / 2 - d = 2 - d := by rw [hγ.alpha_identity]
    rw [e1] at hmγ
    rw [e2] at hmα
    simp only [mul_zero, Real.exp_zero, one_mul, Real.rpow_zero, ENNReal.ofReal_one, one_smul] at hmγ hmα
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (gmc_eq_of_isGMCLimit hmγ).symm
    · exact (gmc_eq_of_isGMCLimit hmα).symm
    · rfl
  have hL2 : (fun x => (x.1, gmc γ x.1, gmc α x.1, X x)) =ᵐ[Q] Φ ∘ piX α ∘ proj := by
    filter_upwards [hgood] with x hx
    have hcont : Continuous (X x) := continuous_twoSidedLBM hx.1
    have hY : (extR fun q : ℚ => X x q) = ⟨X x, hcont⟩ := extR_of_continuous hcont
    have hpix : piX α (proj x) = (x.1, ⟨X x, hcont⟩) := by
      show (x.1, extR fun q : ℚ => X x q) = _
      rw [hY]
    simp only [Function.comp_apply]
    rw [hpix]
    rfl
  have hconeX : coneX d γ = μ₀.map (piX α) := by rw [coneX, hμ₀, hlaw]
  rw [Measure.map_congr hL1, Measure.map_congr hL2]
  calc Q.map (Φ ∘ (secX Qc κ T ∘ rerootX t) ∘ piX α ∘ proj)
      = (Q.map proj).map (Φ ∘ (secX Qc κ T ∘ rerootX t) ∘ piX α) := (Measure.map_map (hΦ.comp (hcomp.comp hpi)) hproj).symm
    _ = (μ₀.map (piX α)).map (Φ ∘ (secX Qc κ T ∘ rerootX t)) := by
        rw [hQproj]
        exact (Measure.map_map (hΦ.comp hcomp) hpi).symm
    _ = ((coneX d γ).map (secX Qc κ T ∘ rerootX t)).map Φ := by
        rw [← hconeX]
        exact (Measure.map_map hΦ hcomp).symm
    _ = (μ₀.map (piX α)).map Φ := by rw [hsec, hconeX]
    _ = (Q.map proj).map (Φ ∘ piX α) := by
        rw [hQproj]
        exact Measure.map_map hΦ hpi
    _ = Q.map (Φ ∘ piX α ∘ proj) := Measure.map_map (hΦ.comp hpi) hproj

end Rerooting
end GMCTilings
