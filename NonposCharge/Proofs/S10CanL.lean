import NonposCharge.Proofs.S10CanB
import NonposCharge.Proofs.S10CanK

/-!
# Proposition 10.5 (`prop:canonsystem`): the part `PartKey`

`exists_good_set`: up to `ε + 2δ`, the points `(Ψ(w),M,N)` of the limit law are limits of values at outcomes in `G_n` and in the good events of Section 10.2.
`part_key`: the transfer to the canonical metrics. The image of a Borel set under `(z,M,N) ↦ (z,psi M,psi N)` is analytic, hence null measurable, so `Q` need not be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Can
open S10Loc S10Lim

variable {d : ℕ}

theorem polish : PolishSpace (FamLSC d) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  let _ := metrizableSpaceMetric (FamLSC d)
  infer_instance

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- Convergence of laws `(W,X_n)` gives convergence of the integrals of functions of `X_n`. -/
theorem tendsto_integral_snd {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : ℕ → Ω → E} (hX : ∀ n, Measurable (X n)) {ν : NoiseLaw d E} (h : Tendsto (fun n => S.lawWith (X n)) atTop (𝓝 ν))
    (φ : E →ᵇ ℝ) : Tendsto (fun n => ∫ ω, φ (X n ω) ∂P) atTop (𝓝 (∫ x, φ x ∂ν.toMeasure.map Prod.snd)) := by
  have h1 := noiseLaw_tendsto_iff.1 h 0 Fin.elim0 (φ.compContinuous ⟨fun q => q.2, continuous_snd⟩)
  rw [integral_map measurable_snd.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  refine h1.congr fun n => ?_
  exact integral_map ((measurable_noise S).prodMk (hX n)).aemeasurable (φ.continuous.measurable.comp measurable_snd).aestronglyMeasurable

/-- The set of the limits `(z,M,N)` of the values at outcomes in `G_n`, along which both sequences of metrics are good. -/
def goodPts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ : ℝ) (t s : ℕ → ℝ≥0) {Z : Type*} [TopologicalSpace Z] (Ψ : Noise d → Z)
    (G : ℕ → Set Ω) : Set (Z × FamLSC d × FamLSC d) :=
  {x | ∃ (n : ℕ → ℕ) (o : ℕ → Ω), Tendsto n atTop atTop ∧ (∀ k, o k ∈ G (n k)) ∧ Tendsto (fun k => Ψ fun v => S.W v (o k)) atTop (𝓝 x.1) ∧
    (Good fun k => S.dMet ξ (t (n k)) (o k)) ∧ (Good fun k => S.dMet ξ (s (n k)) (o k)) ∧
    (∀ F, Tendsto (fun k => (S.dMet ξ (t (n k)) (o k)).fam F) atTop (𝓝 (x.2.1 F))) ∧
    ∀ F, Tendsto (fun k => (S.dMet ξ (s (n k)) (o k)).fam F) atTop (𝓝 (x.2.2 F))}

theorem exists_good_set.{u} (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {t s : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (hs : Tendsto s atTop atTop) {ν : NoiseLaw d (FamLSC d × FamLSC d)} [IsProbabilityMeasure ν.toMeasure]
    (h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 ν))
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ψ : Noise d → Z} (hΨ : Measurable Ψ)
    {ε : ℝ≥0∞} {G : ℕ → Set Ω} (hG : ∃ᶠ n in atTop, P (G n)ᶜ ≤ ε) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ C : Set (Z × FamLSC d × FamLSC d), MeasurableSet C ∧ C ⊆ goodPts S ξ t s Ψ G ∧ ν.toMeasure {p | (Ψ p.1, p.2) ∉ C} ≤ ε + (δ + δ) := by
  have := S.isProbabilityMeasure
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  let _ := upgradeIsCompletelyMetrizable Z
  obtain ⟨e, he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Z)
  have hem : Measurable e := he.continuous.measurable
  obtain ⟨ψ, hψ, hGψ⟩ := extraction_of_frequently_atTop hG
  let F : ℕ → Ω → FamLSC d × FamLSC d := fun n ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)
  have hF : ∀ n, Measurable (F n) := fun n => (measurable_dMet_fam S hξ.le (t n)).prodMk (measurable_dMet_fam S hξ.le (s n))
  have hW := measurable_noise S
  let X : ℕ → Ω → (ℕ → unitInterval) × (FamLSC d × FamLSC d) := fun n ω => (e (Ψ fun v => S.W v ω), F (ψ n) ω)
  have hX : ∀ n, Measurable (X n) := fun n => (hem.comp (hΨ.comp hW)).prodMk (hF _)
  obtain ⟨φ, hφ, μ, hμ, hlim⟩ := exists_subseq S hX
  have hμp := isProbabilityMeasure_of_mem hμ
  let τ : ℕ → ℕ := fun n => ψ (φ n)
  have hτ : Tendsto τ atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  -- the marginal `(W, families)`
  have hm2 : ν.toMeasure = μ.toMeasure.map (Prod.map id Prod.snd) := by
    have hh := tendsto_map hlim (g := Prod.snd) continuous_snd measurable_snd
    have e1 : ∀ n, (⟨(S.lawWith (X (φ n))).toMeasure.map (Prod.map id Prod.snd)⟩ : NoiseLaw d (FamLSC d × FamLSC d)) = S.lawWith (F (τ n)) := fun n =>
      congrArg NoiseLaw.mk (Measure.map_map (measurable_id.prodMap measurable_snd) (hW.prodMk (hX _)))
    simp only [e1] at hh
    have : IsProbabilityMeasure (μ.toMeasure.map (Prod.map id Prod.snd)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap measurable_snd).aemeasurable).2 inferInstance
    exact limit_unique (ν' := ⟨μ.toMeasure.map (Prod.map id Prod.snd)⟩) (h0.comp hτ) hh
  -- the marginal `(W, e(Ψ(W)))`
  have hgr : ∀ᵐ p ∂μ.toMeasure, p.2.1 = e (Ψ p.1) := by
    have hh := tendsto_map hlim (g := Prod.fst) continuous_fst measurable_fst
    have hg : Measurable fun w : Noise d => (w, e (Ψ w)) := measurable_id.prodMk (hem.comp hΨ)
    have e1 : ∀ n, (⟨(S.lawWith (X (φ n))).toMeasure.map (Prod.map id Prod.fst)⟩ : NoiseLaw d (ℕ → unitInterval)) =
        ⟨(noiseLaw S).map fun w => (w, e (Ψ w))⟩ := fun n => by
      refine congrArg NoiseLaw.mk ((Measure.map_map (measurable_id.prodMap measurable_fst) (hW.prodMk (hX _))).trans ?_)
      rw [noiseLaw, Measure.map_map hg hW]
      rfl
    simp only [e1] at hh
    have : IsProbabilityMeasure (μ.toMeasure.map (Prod.map id Prod.fst)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap measurable_fst).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((noiseLaw S).map fun w => (w, e (Ψ w))) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
    have h3 : (noiseLaw S).map (fun w => (w, e (Ψ w))) = μ.toMeasure.map (Prod.map id Prod.fst) :=
      limit_unique (ν := ⟨(noiseLaw S).map fun w => (w, e (Ψ w))⟩) (ν' := ⟨μ.toMeasure.map (Prod.map id Prod.fst)⟩) tendsto_const_nhds hh
    have hs1 : MeasurableSet {q : Noise d × (ℕ → unitInterval) | q.2 = e (Ψ q.1)} :=
      measurableSet_eq_fun measurable_snd (hem.comp (hΨ.comp measurable_fst))
    have h4 : ∀ᵐ q ∂(noiseLaw S).map (fun w => (w, e (Ψ w))), q.2 = e (Ψ q.1) := (ae_map_iff hg.aemeasurable hs1).2 (ae_of_all _ fun w => rfl)
    rw [h3] at h4
    exact (ae_map_iff (measurable_id.prodMap measurable_fst).aemeasurable hs1).1 h4
  -- the good events
  obtain ⟨Lc, Λ, hLc, hgood⟩ := goodEvt_prob.{u} hd K hξ hq
  obtain ⟨J₀, v, hgood⟩ := hgood δ hδ
  let G' : ℕ → Set Ω := fun n => G (τ n) ∩ (goodEvt S ξ Lc Λ J₀ v (t (τ n)) ∩ goodEvt S ξ Lc Λ J₀ v (s (τ n)))
  have hG' : ∀ n, P (G' n)ᶜ ≤ ε + (δ + δ) := fun n => by
    simp only [G', compl_inter]
    exact (measure_union_le _ _).trans (add_le_add (hGψ _) ((measure_union_le _ _).trans (add_le_add (hgood S _) (hgood S _))))
  have : IsProbabilityMeasure (μ.toMeasure.map Prod.snd) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hbad := compl_limit_le (fun n => hX (φ n)) (tendsto_integral_snd S (fun n => hX (φ n)) hlim) hG'
  set B := {x | ¬ ∃ (n : ℕ → ℕ) (ω : ℕ → Ω), (∀ k, k ≤ n k) ∧ (∀ k, ω k ∈ G' (n k)) ∧ Tendsto (fun k => X (φ (n k)) (ω k)) atTop (𝓝 x)} with hB
  let T := toMeasurable (μ.toMeasure.map Prod.snd) B
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hem2 : Measurable fun x : Z × FamLSC d × FamLSC d => (e x.1, x.2) := (hem.comp measurable_fst).prodMk measurable_snd
  refine ⟨(fun x => (e x.1, x.2)) ⁻¹' Tᶜ, hem2 hT.compl, fun x hx => ?_, ?_⟩
  · have h1 : (e x.1, x.2) ∉ B := fun h => hx (subset_toMeasurable _ _ h)
    obtain ⟨n, o, hn, ho, hl⟩ := not_not.1 h1
    have hn' : Tendsto (fun k => τ (n k)) atTop atTop := hτ.comp (tendsto_atTop_mono hn tendsto_id)
    have hl1 := (continuous_fst.tendsto _).comp hl
    have hl2 := (continuous_snd.tendsto _).comp hl
    refine ⟨fun k => τ (n k), o, hn', fun k => (ho k).1, he.tendsto_nhds_iff.2 hl1, good_of_mem hd hξ hLc S (ht.comp hn') fun k => (ho k).2.1,
      good_of_mem hd hξ hLc S (hs.comp hn') fun k => (ho k).2.2, ?_, ?_⟩
    · exact tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl2)
    · exact tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl2)
  · have hm : MeasurableSet {p : Noise d × FamLSC d × FamLSC d | (e (Ψ p.1), p.2) ∈ T} :=
      ((hem.comp (hΨ.comp measurable_fst)).prodMk measurable_snd) hT
    have h1 : {p : Noise d × FamLSC d × FamLSC d | (Ψ p.1, p.2) ∉ (fun x : Z × FamLSC d × FamLSC d => (e x.1, x.2)) ⁻¹' Tᶜ} = {p | (e (Ψ p.1), p.2) ∈ T} := by
      ext p; simp
    rw [h1, hm2, Measure.map_apply (measurable_id.prodMap measurable_snd) hm]
    refine le_trans (measure_mono_ae ?_) ((Measure.map_apply (μ := μ.toMeasure) measurable_snd hT).symm.trans (measure_toMeasurable B) |>.trans_le hbad)
    filter_upwards [hgr] with p hp hq
    change p.2 ∈ T
    have hq' : (e (Ψ p.1), p.2.2) ∈ T := hq
    rwa [← hp] at hq'

/-- **Part `PartKey`** of Proposition 10.5. -/
theorem part_key.{u} : PartKey.{u} K ξ := by
  intro hd hξ hq Ω _ P S ω t s ht hs hlim Z _ _ _ _ Ψ hΨ ε G hG Q hQ
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have := polish (d := d)
  have h0 : Tendsto (fun n => S.lawWith fun ω => ((S.dMet ξ (t n) ω).fam, (S.dMet ξ (s n) ω).fam)) atTop (𝓝 (ω.1.2.2 0)) := by
    have h1 := (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).tendsto ω.1).comp hlim
    simpa only [Setup.env, Function.comp_def, Nat.cast_zero, tsub_zero] using h1
  have hν : IsProbabilityMeasure (ω.1.2.2 0).toMeasure := isProbabilityMeasure_of_mem (snd_mem_of_mem_limitSet S hξ.le ω.2 0)
  have hc := aemeasurable_canon hd hξ hq S ω.2
  have hlaw : (S.canon ξ).law ω = (ω.1.2.2 0).toMeasure.map fun p => (p.1, famMet p.2.1, famMet p.2.2) := rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ2 : (δ : ℝ≥0∞) / 2 ≠ 0 := by simpa using hδ.ne'
  obtain ⟨C, hC, hCg, hCν⟩ := exists_good_set hd hξ hq S ht hs h0 hΨ hG hδ2
  rw [ENNReal.add_halves] at hCν
  -- the image under `psi`
  let g : Z × FamLSC d × FamLSC d → Z × FamLSC d × FamLSC d := fun x => (x.1, psi x.2.1, psi x.2.2)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_psi.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_psi.comp (measurable_snd.comp measurable_snd)))
  let A : Set ((Z × FamLSC d × FamLSC d) × (Z × FamLSC d × FamLSC d)) := {q | q.2 ∈ C ∧ q.1 = g q.2}
  have hA : MeasurableSet A := (measurable_snd hC).inter (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd))
  let f : Triple d → Z × FamLSC d × FamLSC d := fun p => (Ψ p.1, p.2.1.fam, p.2.2.fam)
  have hf : Measurable f := (hΨ.comp measurable_fst).prodMk
    ((measurable_fam.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_fam.comp (measurable_snd.comp measurable_snd)))
  have hfin : IsProbabilityMeasure ((S.canon ξ).law ω) := (Measure.isProbabilityMeasure_map_iff hc).2 hν
  have hfin2 : IsProbabilityMeasure (((S.canon ξ).law ω).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hfin
  have hJ := ((Appendix.lemmaA8_borel_projection hA).2 (((S.canon ξ).law ω).map f) inferInstance).2
  have key : ∀ (D : ExtMetric (Space d)) (M : FamLSC d), IsLocallyRegular D → IsLocallyRegular (famMet M) → IsOuterLimit (famMet M) M → D.fam = psi M → D = famMet M := by
    intro D M h1 h2 h3 h4
    rw [← S10Loc.famMet_fam h2 h3] at h4
    rw [← NonposCharge.famMet_fam h1, h4, NonposCharge.famMet_fam h2]
  -- outside of the image `Q` holds
  have h1 : (S.canon ξ).law ω {p | ¬ Q (Ψ p.1) p.2.1 p.2.2} ≤ (S.canon ξ).law ω (f ⁻¹' (Prod.fst '' A)ᶜ) := by
    refine measure_mono_ae ?_
    filter_upwards [canon_regular hd hξ hq S ω] with p hp hnQ
    rintro ⟨⟨y, x⟩, ⟨hx, hy⟩, hyp⟩
    have hy' : f p = g x := hyp.symm.trans hy
    obtain ⟨n, o, hn, ho, hz, hgt, hgs, hM, hN⟩ := hCg hx
    have e1 : Ψ p.1 = x.1 := congrArg Prod.fst hy'
    have e2 := key _ _ hp.1 (hgt.isLocallyRegular hM) (hgt.isOuterLimit hM) (congrArg (fun q => q.2.1) hy')
    have e3 := key _ _ hp.2 (hgs.isLocallyRegular hN) (hgs.isOuterLimit hN) (congrArg (fun q => q.2.2) hy')
    refine hnQ (hQ n o p.1 p.2.1 p.2.2 hn ho (e1 ▸ hz) hp.1 hp.2 ?_ ?_)
    · rw [e2]; exact good_epiLim hgt hM
    · rw [e3]; exact good_epiLim hgs hN
  refine h1.trans ?_
  rw [← Measure.map_apply₀ hf.aemeasurable hJ]
  have hcomp : ((S.canon ξ).law ω).map f = (ω.1.2.2 0).toMeasure.map (f ∘ fun p => (p.1, famMet p.2.1, famMet p.2.2)) := by
    rw [hlaw, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hc]
  rw [hcomp] at hJ ⊢
  rw [Measure.map_apply₀ (hf.comp_aemeasurable hc) hJ]
  refine (measure_mono_ae ?_).trans hCν
  filter_upwards [ae_limit_law hd hξ hq S ω.2] with p hp hnJ hin
  refine hnJ ⟨(g (Ψ p.1, p.2), (Ψ p.1, p.2)), ⟨hin, rfl⟩, ?_⟩
  exact Prod.ext rfl (Prod.ext hp.1.2.symm hp.2.2.symm)

end NonposCharge.Proofs.S10Can
