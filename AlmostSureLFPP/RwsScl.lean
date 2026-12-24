import AlmostSureLFPP.RwsJoi
import AlmostSureLFPP.RwsCam

/-!
# C7: (S3)

`zoom_law`: the image of the law at the level `0` under the zoom is the law `j` levels above, with the noise at all scales. `indep_low`: `(W|_{u ≤ 1}, D, E)` is independent of the noise at `u > 1`. `scl`: (S3).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open NonposCharge.Proofs.S10Loc NonposCharge.Proofs.S10Scl NonposCharge.Proofs.S10Lcl NonposCharge.Proofs.S10Lim NonposCharge.Proofs.S10Can
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

namespace AlmostSureLFPP.Rws
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {γ : Measure (Noise d)}

/-- the zoom of `(W, D, E)` -/
def zmT (S₀ : Setup K γ) (ξ : ℝ) (κ κ' : PosReal) (z : Space d) (j : ℕ) (p : Triple d) : Triple d :=
  (noiseR (simN z j) p.1, zoomMet ξ κ (S₀.sharp j p.1) z j p.2.1, zoomMet ξ κ' (S₀.sharp j p.1) z j p.2.2)

theorem aem_zoom (S₀ : Setup K γ) {ξ : ℝ} (hξ : 0 < ξ) (κ : PosReal) {z : Space d} (hz : IsDyadic z) (j : ℕ) {μ : Measure (Triple d)} {D : Triple d → ExtMetric (Space d)}
    (hD : AEMeasurable D μ) (hr : ∀ᵐ p ∂μ, IsLocallyRegular (D p)) : AEMeasurable (fun p => zoomMet ξ κ (S₀.sharp j p.1) z j (D p)) μ := by
  have hl : Measurable fun p : Triple d => shC ξ j κ (S₀.sharp j p.1) :=
    ((continuous_shC ξ j).comp (Continuous.prodMk_right κ)).measurable.comp ((S₀.measurable_sharp j).comp measurable_fst)
  have h1 : AEMeasurable (fun p => weylMet (D p) (ew (wt ξ j κ (S₀.sharp j p.1)))) μ := Win.aemeasurable_tilt hξ.le hl.aemeasurable hD hr
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  refine aemeasurable_of_fam ((((continuous_pullFam (-(j : ℤ)) hz).measurable.comp measurable_fam).comp_aemeasurable h1).congr ?_)
    (hr.mono fun p hp => Nor.zoomMet_isLocallyRegular ξ κ (S₀.sharp j p.1).continuous z j hp)
  filter_upwards [hr] with p hp
  exact (fam_zoom hξ κ _ hz j hp).symm

omit [NeZero d] in
theorem zoom_limit {ξ : ℝ} (hξ : 0 < ξ) (κ : PosReal) (f : C(Space d, ℝ)) {z : Space d} (hz : IsDyadic z) (j : ℕ) {A B : FamLSC d} (hA : LimO A) (hB : LimO B)
    (h : famMet B = weylMet (famMet A) (ew (wt ξ j κ f))) : zoomMet ξ κ f z j (famMet A) = famMet (pullFam (-(j : ℤ)) hz B) := by
  rw [zoomMet_wt hξ κ f z j hA.reg, famMet_pullFam j hz hB.ext, h]

variable {S₀ : Setup K γ} {ξ : ℝ} {e₁ e₂ : ℕ → ℕ → Noise d → ExtMetric (Space d)} {k₁ k₂ : ℕ → ℕ → PosReal} {κ₁ κ₂ : ℕ → PosReal} {ν : ℕ → NoiseLaw d (FamLSC d × FamLSC d)}

theorem IsSch.aem_zmT (hξ : 0 < ξ) (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (κ κ' : PosReal) {z : Space d} (hz : IsDyadic z) (j : ℕ) : AEMeasurable (zmT S₀ ξ κ κ' z j) (law (ν 0)) :=
  have hr := H.law_reg 0
  ((measurable_noiseR _).comp measurable_fst).aemeasurable.prodMk
    ((aem_zoom S₀ hξ κ hz j (measurable_fst.comp measurable_snd).aemeasurable (hr.mono fun _ hp => hp.1)).prodMk
      (aem_zoom S₀ hξ κ' hz j (measurable_snd.comp measurable_snd).aemeasurable (hr.mono fun _ hp => hp.2)))

/-- **(S3) with the noise at all scales** -/
theorem IsSch.zoom_law (hξ : 0 < ξ) (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (j : ℕ) {z : Space d} (hz : IsDyadic z) : (law (ν 0)).map (zmT S₀ ξ (κ₁ j) (κ₂ j) z j) = law (ν j) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  obtain ⟨f, μ, J⟩ := exists_joint hξ H (m := 1) fun _ => j
  have hc : Measurable fun p : Noise d × XJ d 1 => (p.1, p.2.2.1) := measurable_fst.prodMk (by fun_prop)
  let g : XJ d 1 → FamLSC d × FamLSC d := fun x => (pullFam (-(j : ℤ)) hz (x.2.2 0).1, pullFam (-(j : ℤ)) hz (x.2.2 0).2)
  have hg : Measurable (Prod.map (noiseR (simN z j)) g : Noise d × XJ d 1 → _) :=
    (measurable_noiseR _).prodMap (((continuous_pullFam _ hz).measurable.comp (by fun_prop)).prodMk ((continuous_pullFam _ hz).measurable.comp (by fun_prop)))
  have hT := H.aem 0
  have hTj := H.aem j
  have hla : ∀ᵐ p ∂μ.toMeasure, LimO p.2.2.1.1 ∧ LimO p.2.2.1.2 := ae_of_ae_map hc.aemeasurable (J.marg ▸ H.lo 0)
  have hpull : μ.toMeasure.map (Prod.map (noiseR (simN z j)) g) = (ν j).toMeasure := J.pull 0 z hz
  have hZ := (H.aem_zmT hξ (κ₁ j) (κ₂ j) hz j)
  have hZT := hZ.comp_aemeasurable hT
  rw [law, AEMeasurable.map_map_of_aemeasurable hZ hT, law]
  rw [J.marg] at hZT ⊢
  rw [← hpull] at hTj ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hZT hc.aemeasurable, AEMeasurable.map_map_of_aemeasurable hTj hg.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hla, J.lo 0, J.w₁ 0, J.w₂ 0] with p h1 h2 h3 h4
  exact Prod.ext rfl (Prod.ext (zoom_limit hξ _ _ hz j h1.1 h2.1 h3.1) (zoom_limit hξ _ _ hz j h1.2 h2.2 h4.1))

/-! ### Independence -/

omit [NeZero d] in
open Classical in
/-- extension by zero -/
def extN (l : LowNoise d) : Noise d := fun v => if h : v ∈ supportedNoiseVectors (d := d) (Ioc (0 : ℝ) 1 ×ˢ univ) then l ⟨v, h⟩ else 0

omit [NeZero d] in
theorem measurable_extN : Measurable (extN (d := d)) := measurable_pi_iff.2 fun v => by
  by_cases h : v ∈ supportedNoiseVectors (d := d) (Ioc (0 : ℝ) 1 ×ˢ univ)
  · simp only [extN, dite_eq_left h]; exact measurable_pi_apply _
  · simp only [extN, dite_eq_right h]; exact measurable_const

omit [NeZero d] in
theorem lowNoise_extN (l : LowNoise d) : lowNoise (extN l) = l := funext fun v => by simp only [lowNoise, extN, dite_eq_left v.2]

omit [NeZero d] in
/-- independence passes through `M ↦ inf_F M^F`, although this map is measurable only up to null sets of the joint law -/
theorem indep_T3 {μ : Measure (Noise d × FamLSC d × FamLSC d)} (h : ∀ᵐ p ∂μ, LimO p.2.1 ∧ LimO p.2.2)
    (hI : IndepFun (fun p : Noise d × FamLSC d × FamLSC d => ((lowNoise p.1, p.2) : LowNoise d × FamLSC d × FamLSC d)) (fun p (v : supportedNoiseVectors (highS d)) => p.1 v) μ) :
    IndepFun (fun p : Triple d => (lowNoise p.1, p.2)) (fun p (v : supportedNoiseVectors (highS d)) => p.1 v) (μ.map T3) := by
  have hhigh : Measurable fun (p : Triple d) (v : supportedNoiseVectors (highS d)) => p.1 v :=
    measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  refine indepFun_map (aemeasurable_T3 h) Nor.measurable_low hhigh ?_
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hI ⊢
  intro s t hs ht
  obtain ⟨C, hC, hsC⟩ := exists_borel (Nor.measurable_low hs)
  let q : LowNoise d × FamLSC d × FamLSC d → Noise d × FamLSC d × FamLSC d := fun x => (extN x.1, psi x.2.1, psi x.2.2)
  have hq : Measurable q := (measurable_extN.comp measurable_fst).prodMk ((measurable_psi.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_psi.comp (measurable_snd.comp measurable_snd)))
  have e : ((fun p : Triple d => ((lowNoise p.1, p.2) : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d))) ∘ T3) ⁻¹' s =ᵐ[μ]
      (fun p : Noise d × FamLSC d × FamLSC d => ((lowNoise p.1, p.2) : LowNoise d × FamLSC d × FamLSC d)) ⁻¹' (q ⁻¹' C) := by
    filter_upwards [h] with p hp
    refine propext ?_
    have h1 := hsC (extN (lowNoise p.1), famMet p.2.1, famMet p.2.2) hp.1.reg hp.2.reg
    simp only [trip, hp.1.psi.2, hp.2.psi.2, mem_preimage, lowNoise_extN] at h1
    exact h1
  have h2 := hI (q ⁻¹' C) t (hq hC) ht
  rw [measure_congr e]
  refine Eq.trans (measure_congr (e.inter (ae_eq_refl _))) h2

theorem IsSch.indep_low (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (j : ℕ) :
    IndepFun (fun p : Triple d => (lowNoise p.1, p.2)) (fun p (v : supportedNoiseVectors (highS d)) => p.1 v) (law (ν j)) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have : Nonempty (FamLSC d × FamLSC d) := ⟨((pathMet 1 0).fam, (pathMet 1 0).fam)⟩
  refine indep_T3 (H.lo j) (indep_limit S₀ (fun n => (H.c₁.meas n j).prodMk (H.c₂.meas n j)) (H.lim j) (supportedNoiseVectors (lowS d)) (supportedNoiseVectors (highS d)) (Eventually.of_forall fun n => ?_))
  have hle : ∀ E, MeasurableSpace.comap (fullNoiseRestriction S₀.W E) MeasurableSpace.pi ≤ noiseBlockSigma γ S₀.W E := fun E =>
    HigherDimLQGMetric.le_wnsComplete (Measurable.comap_le (measurable_pi_iff.2 fun v => S₀.whiteNoise.measurable _))
  have h1 := (iIndep_noiseBlockSigma S₀.whiteNoise (fun b : Bool => if b then lowS d else highS d) fun i j hij => by
    have h : Disjoint (lowS d) (highS d) := disjoint_left.2 fun p h1 h2 => not_lt.2 h1.1.2 h2.1
    cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false] at hij ⊢ <;>
      first | exact h | exact h.symm).indep (show (true : Bool) ≠ false by decide)
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 (hle _)) ?_)
  exact Measurable.comap_le (Measurable.prodMk ((comap_measurable (fullNoiseRestriction S₀.W (lowS d))).mono (hle _) le_rfl) ((H.c₁.low n j).prodMk (H.c₂.low n j)))

/-- **(S3)** -/
theorem IsSch.scl (hξ : 0 < ξ) (H : IsSch S₀ ξ e₁ e₂ k₁ k₂ κ₁ κ₂ ν) (V : Setup K (law (ν 0))) (hV : V.W = fun v p => p.1 v) (j : ℕ) (z : Space d) (hz : IsDyadic z) :
    let X : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
      (zoomNoise z j p.1, zoomMet ξ (κ₁ j) (fun x => V.H 0 j x p) z j p.2.1, zoomMet ξ (κ₂ j) (fun x => V.H 0 j x p) z j p.2.2)
    IndepFun X (fullNoiseRestriction V.W (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) (law (ν 0)) ∧ (law (ν 0)).map X = (law (ν j)).map fun p => (lowNoise p.1, p.2) := by
  intro X
  have hT := H.aem_zmT hξ (κ₁ j) (κ₂ j) hz j
  have hTe := H.zoom_law hξ j hz
  have hlow : Measurable fun p : Triple d => (lowNoise p.1, p.2) := Nor.measurable_low
  have hhigh : Measurable fun (p : Triple d) (v : supportedNoiseVectors (highS d)) => p.1 v :=
    measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  have hXT : (fun p : Triple d => (lowNoise p.1, p.2)) ∘ zmT S₀ ξ (κ₁ j) (κ₂ j) z j =ᵐ[law (ν 0)] X := by
    filter_upwards [H.lev 0 V hV] with p hp
    have h1 : (fun x => V.H 0 j x p) = (S₀.sharp j p.1 : Space d → ℝ) := congrArg (fun g : C(Space d, ℝ) => (g : Space d → ℝ)) (hp j)
    simp only [X, h1]
    rfl
  constructor
  · have h1 := H.indep_low j
    rw [← hTe] at h1
    have h2 : IndepFun ((fun p : Triple d => (lowNoise p.1, p.2)) ∘ zmT S₀ ξ (κ₁ j) (κ₂ j) z j)
        ((fun (p : Triple d) (v : supportedNoiseVectors (highS d)) => p.1 v) ∘ zmT S₀ ξ (κ₁ j) (κ₂ j) z j) (law (ν 0)) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul] at h1 ⊢
      intro s t hs ht
      have h3 := h1 s t hs ht
      rwa [Measure.map_apply_of_aemeasurable hT ((hlow hs).inter (hhigh ht)), Measure.map_apply_of_aemeasurable hT (hlow hs),
        Measure.map_apply_of_aemeasurable hT (hhigh ht)] at h3
    have h3 := h2.comp (φ := id) (ψ := fun (w : supportedNoiseVectors (highS d) → ℝ) (v : supportedNoiseVectors (d := d) (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) =>
      w ⟨_, symm_mem_high z j v.2⟩) measurable_id (measurable_pi_iff.2 fun v => measurable_pi_apply _)
    refine h3.congr hXT (Eventually.of_forall fun p => funext fun v => ?_)
    change p.1 (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) ((noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d))).symm v)) = V.W v p
    rw [LinearIsometryEquiv.apply_symm_apply, hV]
  · rw [← Measure.map_congr hXT, ← hTe, AEMeasurable.map_map_of_aemeasurable hlow.aemeasurable hT]

end AlmostSureLFPP.Rws
