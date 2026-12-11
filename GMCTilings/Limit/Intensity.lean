import GMCTilings.Limit.Cox
import HigherDimLQGMetric.Field.Measurable

/-!
# Changing the sampling intensity: Lemma 7.2 and the identity (7.1) of T6

Let `h` be the cone, `b = γ⁻¹ log ε⁻¹`. Then `e^{γ b} = ε⁻¹`, `e^{α b} = N_ε`. Adding `b` to the field multiplies `ν_h` by `N_ε` and `M_h` by `ε⁻¹`, and by Proposition 2.3 `h + b` has the law of the rescaled cone `h̃`. A
dilation about the origin does not change the law of `(g(V_j), E_j)` (`clockLaw_dilate`), so this law at intensity `ε⁻¹` for `N_ε ν_h` is the law at unit intensity for `ν_h`. The argument is pointwise in the field, for
`T(f) = ∫ clockLaw(ν_f)(nuclei N)(E) ppp(M_f)(dN)`: no joint measurability of the dilation in the scale and the configuration is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit

variable {d : ℕ} {γ' : ℝ}

lemma affineComp_one_zero (h : DistRd d) : affineComp 1 0 h = h := by
  ext φ
  rw [affineComp_one_apply, testAffinePull_one_zero]
  rfl

lemma coneMove_one (Q b : ℝ) (h : DistRd d) : coneMove Q 0 1 b h = addConst h b := by
  simp [coneMove]

lemma coneMove_add (Q r a b : ℝ) (h : DistRd d) : addConst (coneMove Q 0 r a h) b = coneMove Q 0 r (a + b) h := by
  simp only [coneMove, addConst_addConst]
  congr 1
  ring

instance gmc_isLocallyFinite (β : ℝ) (h : DistRd d) : IsLocallyFiniteMeasure (gmc β h) := by
  classical
  by_cases hμ : ∃ μ, IsGMCLimit β h μ
  · simp only [gmc, hμ, dite_true]
    exact hμ.choose_spec.1
  · simp only [gmc, hμ, dite_false]
    infer_instance

/-- Adding a constant multiplies `μ_{h,β}` by `e^{β b}`. -/
lemma gmc_addConst (H : GMCInput) {β : ℝ} {f : DistRd d} (hf : IsGMCLimit β f (gmc β f)) (b : ℝ) :
    gmc β (addConst f b) = ENNReal.ofReal (Real.exp (β * b)) • gmc β f := by
  have h1 := H.coneMove (β := β) (Q := 0) (0 : Euc d) one_pos b f ⟨_, hf⟩
  rw [coneMove_one] at h1
  have hmap : (gmc β f).map (fun x : Euc d => (1 : ℝ)⁻¹ • (x - 0)) = gmc β f := by
    have : (fun x : Euc d => (1 : ℝ)⁻¹ • (x - 0)) = id := by
      funext x; simp
    rw [this, Measure.map_id]
  rw [hmap] at h1
  simp only [Real.one_rpow, mul_one] at h1
  exact gmc_eq_of_isGMCLimit h1

/-- The dilation of the field at level `0`: T5 (6.C), T6's display after Lemma 7.1, from (1.6). -/
lemma gmc_coneMove_dil (H : GMCInput) (hγ : InRange d γ') {f : DistRd d} (hf : IsGMCLimit γ' f (gmc γ' f))
    (hf' : IsGMCLimit (alpha d γ') f (gmc (alpha d γ') f)) {r : ℝ} (hr : 0 < r) :
    gmc γ' (coneMove (coupling d γ') 0 r 0 f) = (gmc γ' f).map (dil r) ∧
      gmc (alpha d γ') (coneMove (coupling d γ') 0 r 0 f) = dilMeasure r (gmc (alpha d γ') f) := by
  have hfun : (fun x : Euc d => r⁻¹ • (x - 0)) = dil r := by
    funext x; simp [dil]
  have h1 := H.coneMove (β := γ') (Q := coupling d γ') (0 : Euc d) hr 0 f ⟨_, hf⟩
  have h2 := H.coneMove (β := alpha d γ') (Q := coupling d γ') (0 : Euc d) hr 0 f ⟨_, hf'⟩
  rw [hfun] at h1 h2
  have e1 : γ' * coupling d γ' - γ' ^ 2 / 2 - d = 0 := by rw [hγ.gamma_identity]; ring
  have e2 : alpha d γ' * coupling d γ' - alpha d γ' ^ 2 / 2 - d = 2 - d := by rw [hγ.alpha_identity]
  rw [e1] at h1
  rw [e2] at h2
  simp only [mul_zero, Real.exp_zero, one_mul, Real.rpow_zero, ENNReal.ofReal_one, one_smul] at h1 h2
  refine ⟨gmc_eq_of_isGMCLimit h1, ?_⟩
  rw [gmc_eq_of_isGMCLimit h2, dilMeasure, dilFactor_eq (by have := hγ.three_le; omega) hr]

lemma isLocallyFinite_smul {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (c • μ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hμ⟩ := μ.finiteAt_nhds x
  exact ⟨s, hs, by simpa using ENNReal.mul_lt_top hc.lt_top hμ⟩

section Setup

/-- The standing data of block J at a cone. -/
structure ConeData (d : ℕ) (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d)
    (G : Set (Config (Euc d))) : Prop where
  inputs : Theorem11Inputs
  range : InRange d γ
  cone : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P
  good_meas : MeasurableSet G
  good : ∀ N ∈ G, IsGoodNuclei (nuclei N)
  good_full : ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → pppLaw (ENNReal.ofReal c • gmc γ (h ω)) Gᶜ = 0
  kernel : Measurable (fun p : DistRd d × Config (Euc d) =>
    open Classical in if p.2 ∈ G then walkSpeedLaw (gmc (alpha d γ) p.1) (nuclei p.2) else 0)

open Classical in
/-- The walk with its speed ratios, as a kernel of the field and the configuration, with junk `0` off `G`. -/
noncomputable def walkKer (d : ℕ) (γ : ℝ) (G : Set (Config (Euc d))) (p : DistRd d × Config (Euc d)) :
    Measure ((ℕ → Euc d) × (ℕ → ℝ≥0∞)) :=
  if p.2 ∈ G then walkSpeedLaw (gmc (alpha d γ) p.1) (nuclei p.2) else 0

/-- The marked clock law as a kernel. -/
noncomputable def clockKer (d : ℕ) (γ : ℝ) (G : Set (Config (Euc d))) (p : DistRd d × Config (Euc d)) :
    Measure ((ℕ → ℝ≥0∞) × (ℕ → ℝ)) :=
  ((walkKer d γ G p).map Prod.snd).prod expIid

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {G : Set (Config (Euc d))}

/-- Unit-intensity Cox form of the family of the theorem. -/
lemma poissonIntensity_one : (poissonIntensity γ 1 : DistRd d → Measure (Euc d)) = gmc γ := by
  funext f
  simp [poissonIntensity]

namespace ConeData

variable (D : ConeData d γ P h G)

include D

lemma measurable_walkKer : Measurable (walkKer d γ G) := D.kernel

lemma measurable_clockKer : Measurable (clockKer d γ G) :=
  measurable_prod_const ((Measure.measurable_map _ measurable_snd).comp D.measurable_walkKer) expIid

lemma hd2 : 2 ≤ d := by have := D.range.three_le; omega

lemma exists_walkLaw {N : Config (Euc d)} (hN : N ∈ G) : ∃ L, IsWalkLaw (nuclei N) (rootNucleus (nuclei N)) L :=
  D.inputs.good.exists_walkLaw (D.good N hN) _ (D.good N hN).root_mem.1

lemma isWalkLaw {N : Config (Euc d)} (hN : N ∈ G) : IsWalkLaw (nuclei N) (rootNucleus (nuclei N)) (walkTrajLaw (nuclei N)) :=
  isWalkLaw_walkTrajLaw (D.exists_walkLaw hN)

/-- On good configurations, the kernel is the law of the walk with its speed ratios. -/
lemma aemeasurable_speed {N : Config (Euc d)} (hN : N ∈ G) (ν : Measure (Euc d)) :
    AEMeasurable (speedSeq ν (nuclei N)) (walkTrajLaw (nuclei N)) :=
  (D.isWalkLaw hN).aemeasurable_speedSeq (D.good N hN).countable (D.good N hN).root_mem.1
    (fun v hv => ⟨(D.good N hN).pi_ne_zero v hv, (D.good N hN).pi_ne_top v hv⟩) ν

lemma clockKer_of_mem {N : Config (Euc d)} (hN : N ∈ G) (f : DistRd d) :
    clockKer d γ G (f, N) = clockLaw (gmc (alpha d γ) f) (nuclei N) := by
  classical
  have hae := D.aemeasurable_speed hN (gmc (alpha d γ) f)
  have hpair : AEMeasurable (fun x => (x, speedSeq (gmc (alpha d γ) f) (nuclei N) x)) (walkTrajLaw (nuclei N)) :=
    aemeasurable_id.prodMk hae
  simp only [clockKer, walkKer, hN, ite_true, clockLaw, walkSpeedLaw]
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
  rfl

/-- The intensities are σ-finite and `pppLaw` is a probability kernel of them. -/
lemma pppLaw_prob (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : DistRd d) (β : ℝ) : IsProbabilityMeasure (pppLaw (c • gmc β f)) := by
  have : IsLocallyFiniteMeasure (c • gmc β f) := isLocallyFinite_smul hc _
  exact (D.inputs.poisson.spec _).1.prob

lemma pppLaw_prob' (f : DistRd d) (β : ℝ) : IsProbabilityMeasure (pppLaw (gmc β f)) :=
  (D.inputs.poisson.spec _).1.prob

lemma measurable_pppLaw_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (β : ℝ) : Measurable fun f : DistRd d => pppLaw (c • gmc β f) := by
  have hI : Measurable fun f : DistRd d => c • gmc β f :=
    (Measure.measurable_of_measurable_coe _ fun s hs => by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact ((Measure.measurable_coe hs).comp (D.inputs.gmc.measurable_gmc d β)).const_mul c)
  have hσ : ∀ f : DistRd d, SigmaFinite (c • gmc β f) := fun f => by
    have : IsLocallyFiniteMeasure (c • gmc β f) := isLocallyFinite_smul hc _
    infer_instance
  exact Measure.measurable_of_measurable_coe _ fun B hB => D.inputs.poisson.measurable_apply hB hI hσ

lemma measurable_pppLaw (β : ℝ) : Measurable fun f : DistRd d => pppLaw (gmc β f) :=
  Measure.measurable_of_measurable_coe _ fun _ hB =>
    D.inputs.poisson.measurable_apply hB (D.inputs.gmc.measurable_gmc d β) fun _ => inferInstance

/-- The configurations are almost surely good. -/
lemma ae_pts_mem {N : Ω → Config (Euc d)} {ε : ℝ} (hε : 0 < ε) (hcox : IsCoxGiven h N (poissonIntensity γ ε) P) : ∀ᵐ ω ∂P, N ω ∈ G := by
  have hj := hcox.joint univ Gᶜ MeasurableSet.univ D.good_meas.compl
  have hzero : ∫⁻ ω in h ⁻¹' univ, pppLaw (poissonIntensity γ ε (h ω)) Gᶜ ∂P = 0 := by
    rw [preimage_univ, Measure.restrict_univ]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [D.good_full] with ω hω
    exact hω ε⁻¹ (inv_pos.2 hε)
  rw [hzero, preimage_univ, univ_inter] at hj
  exact measure_eq_zero_iff_ae_notMem.1 hj |>.mono fun ω hω => not_not.1 hω

/-- `T(f)`: the expectation of the clock event at unit intensity for the field `f`. -/
noncomputable def clockT (d : ℕ) (γ : ℝ) (G : Set (Config (Euc d))) (E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))) (f : DistRd d) : ℝ≥0∞ :=
  ∫⁻ N, clockKer d γ G (f, N) E ∂pppLaw (gmc γ f)

lemma measurable_clockT {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E) : Measurable (clockT d γ G E) := by
  let κ : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (gmc γ f), D.measurable_pppLaw γ⟩
  have : IsMarkovKernel κ := ⟨fun f => D.pppLaw_prob' f γ⟩
  have hg : Measurable fun p : DistRd d × Config (Euc d) => clockKer d γ G p E :=
    (Measure.measurable_coe hE).comp D.measurable_clockKer
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) hg

/-- **`T` is invariant under the dilation of the field**, at a fixed scale. -/
lemma clockT_dilate {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E) {f : DistRd d} (hf : IsGMCLimit γ f (gmc γ f))
    (hf' : IsGMCLimit (alpha d γ) f (gmc (alpha d γ) f)) (hfull : pppLaw (gmc γ f) Gᶜ = 0) {r : ℝ} (hr : 0 < r)
    (hfull' : pppLaw (gmc γ (coneMove (coupling d γ) 0 r 0 f)) Gᶜ = 0) :
    clockT d γ G E (coneMove (coupling d γ) 0 r 0 f) = clockT d γ G E f := by
  classical
  obtain ⟨e1, e2⟩ := gmc_coneMove_dil D.inputs.gmc D.range hf hf' hr
  set f' := coneMove (coupling d γ) 0 r 0 f with hf'def
  have hmeasD := measurable_dil (d := d) r
  have hσ : SigmaFinite ((gmc γ f).map (dil r)) := by
    rw [← e1]; infer_instance
  have hlaw : pppLaw (gmc γ f') = (pppLaw (gmc γ f)).map fun N => N.map (dil r) := by
    rw [e1]
    exact pppLaw_map_of_spec D.inputs.poisson hmeasD
  have hmN : Measurable fun N : Config (Euc d) => N.map (dil r) := Measure.measurable_map _ hmeasD
  have hmeas : Measurable fun N' : Config (Euc d) => clockKer d γ G (f', N') E :=
    (Measure.measurable_coe hE).comp (D.measurable_clockKer.comp measurable_prodMk_left)
  have hG1 : ∀ᵐ N ∂pppLaw (gmc γ f), N ∈ G :=
    measure_eq_zero_iff_ae_notMem.1 hfull |>.mono fun _ hN => not_not.1 hN
  have hG2 : ∀ᵐ N ∂pppLaw (gmc γ f), N.map (dil r) ∈ G := by
    rw [hlaw, Measure.map_apply hmN D.good_meas.compl] at hfull'
    exact measure_eq_zero_iff_ae_notMem.1 hfull' |>.mono fun _ hN => not_not.1 hN
  unfold clockT
  rw [hlaw, lintegral_map hmeas hmN]
  refine lintegral_congr_ae ?_
  filter_upwards [hG1, hG2] with N h1 h2
  rw [D.clockKer_of_mem h2, D.clockKer_of_mem h1, e2, nuclei_map_dil hr, clockLaw_dilate D.hd2 hr _ (D.good N h1) (D.exists_walkLaw h1)]

/-- **The identity (7.1), T6.** The law of `(g^ε_j, E_j)_j` under the annealed law at intensity `ε⁻¹` is the law of `(g_j, E_j)_j` at unit intensity, in integrated form on every event. -/
theorem clockLaw_intensity {pts : ℝ → Ω → Config (Euc d)} (hcox : ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P)
    {E : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ))} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ ω, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)) E ∂P =
      ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (pts 1 ω)) E ∂P := by
  classical
  have hγ := D.range
  have hh := D.cone.measurable
  set b : ℝ := γ⁻¹ * Real.log ε⁻¹ with hb
  have hexp1 : Real.exp (γ * b) = ε⁻¹ := by
    rw [hb, ← mul_assoc, mul_inv_cancel₀ hγ.pos.ne', one_mul, Real.exp_log (inv_pos.2 hε)]
  have hexp2 : Real.exp (alpha d γ * b) = ε ^ (-theta d γ) := by
    rw [Real.rpow_def_of_pos hε, hb, Real.log_inv, theta]
    congr 1
    field_simp [hγ.pos.ne']
  have hlim := D.inputs.gmc.ae_isGMCLimit d γ hγ Ω _ P inferInstance h D.cone
  -- the two measures of `h + b`
  have hM : ∀ᵐ ω ∂P, gmc γ (addConst (h ω) b) = poissonIntensity γ ε (h ω) := by
    filter_upwards [hlim] with ω hω
    rw [gmc_addConst D.inputs.gmc hω.1, hexp1]
    rfl
  have hν : ∀ᵐ ω ∂P, gmc (alpha d γ) (addConst (h ω) b) = ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω) := by
    filter_upwards [hlim] with ω hω
    rw [gmc_addConst D.inputs.gmc hω.2, hexp2]
  have hacm : Measurable fun f : DistRd d => addConst f b := measurable_addConst_left b
  have hg : Measurable fun p : DistRd d × Config (Euc d) => clockKer d γ G (addConst p.1 b, p.2) E :=
    (Measure.measurable_coe hE).comp (D.measurable_clockKer.comp ((hacm.comp measurable_fst).prodMk measurable_snd))
  have hker_ε : Measurable fun f : DistRd d => pppLaw (poissonIntensity γ ε f) :=
    D.measurable_pppLaw_smul _ ENNReal.ofReal_ne_top γ
  have hprob_ε : ∀ f : DistRd d, IsProbabilityMeasure (pppLaw (poissonIntensity γ ε f)) := fun f =>
    D.pppLaw_prob _ ENNReal.ofReal_ne_top f γ
  -- step A: the law at `ε` is `T` at `h + b`
  have hA : ∫⁻ ω, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)) E ∂P =
      ∫⁻ ω, clockT d γ G E (addConst (h ω) b) ∂P := by
    have h1 : ∫⁻ ω, clockLaw (ENNReal.ofReal (ε ^ (-theta d γ)) • gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)) E ∂P =
        ∫⁻ ω, clockKer d γ G (addConst (h ω) b, pts ε ω) E ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [D.ae_pts_mem hε (hcox ε hε), hν] with ω hω hνω
      rw [D.clockKer_of_mem hω, hνω]
    rw [h1, (hcox ε hε).lintegral_eq hh hker_ε hprob_ε hg]
    refine lintegral_congr_ae ?_
    filter_upwards [hM] with ω hω
    rw [clockT, hω]
  -- step B: the laws of `h + b` and of the rescaled cone agree
  obtain ⟨r, hrm, hrpos, -, hφae, hlaw⟩ := D.inputs.radial.scaling d γ hγ Ω _ P inferInstance h D.cone (-b)
  set Q := coupling d γ with hQ
  set h' : Ω → DistRd d := fun ω => coneMove Q 0 (r (h ω)) 0 (h ω) with hh'
  have hh'eq : h' = (fun f => addConst f b) ∘ fun ω => coneMove Q 0 (r (h ω)) (-b) (h ω) := by
    funext ω
    simp only [hh', Function.comp_apply, coneMove_add, neg_add_cancel]
  have hh'ae : AEMeasurable h' P := by
    rw [hh'eq]
    exact hacm.comp_aemeasurable hφae
  have hlaw' : P.map h' = P.map fun ω => addConst (h ω) b := by
    rw [hh'eq, ← AEMeasurable.map_map_of_aemeasurable hacm.aemeasurable hφae, hlaw, Measure.map_map hacm hh]
    rfl
  have hTm := D.measurable_clockT hE
  have hB : ∫⁻ ω, clockT d γ G E (addConst (h ω) b) ∂P = ∫⁻ ω, clockT d γ G E (h' ω) ∂P := by
    have e1 : ∫⁻ ω, clockT d γ G E (addConst (h ω) b) ∂P = ∫⁻ f, clockT d γ G E f ∂P.map (fun ω => addConst (h ω) b) :=
      (lintegral_map hTm (hacm.comp hh)).symm
    have e2 : ∫⁻ ω, clockT d γ G E (h' ω) ∂P = ∫⁻ f, clockT d γ G E f ∂P.map h' := (lintegral_map' hTm.aemeasurable hh'ae).symm
    rw [e1, e2, hlaw']
  -- step C: `T` at the rescaled cone is `T` at the cone
  have hsm : MeasurableSet {f : DistRd d | pppLaw (gmc γ f) Gᶜ = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe D.good_meas.compl).comp (D.measurable_pppLaw γ)) measurable_const
  have hfull₁ : ∀ᵐ ω ∂P, pppLaw (gmc γ (h ω)) Gᶜ = 0 := by
    filter_upwards [D.good_full] with ω hω
    simpa using hω 1 one_pos
  have hfull₂ : ∀ᵐ ω ∂P, pppLaw (gmc γ (h' ω)) Gᶜ = 0 := by
    have h1 : ∀ᵐ ω ∂P, pppLaw (gmc γ (addConst (h ω) b)) Gᶜ = 0 := by
      filter_upwards [D.good_full, hM] with ω hω hMω
      rw [hMω]
      exact hω ε⁻¹ (inv_pos.2 hε)
    have h2 : ∀ᵐ f ∂P.map (fun ω => addConst (h ω) b), f ∈ {f : DistRd d | pppLaw (gmc γ f) Gᶜ = 0} :=
      (ae_map_iff (hacm.comp hh).aemeasurable hsm).2 h1
    rw [← hlaw'] at h2
    exact (ae_map_iff hh'ae hsm).1 h2
  have hC : ∫⁻ ω, clockT d γ G E (h' ω) ∂P = ∫⁻ ω, clockT d γ G E (h ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hlim, hfull₁, hfull₂] with ω hω h1 h2
    exact D.clockT_dilate hE hω.1 hω.2 h1 (hrpos _) h2
  -- step D: `T` at the cone is the unit-intensity law
  have hcox1 : IsCoxGiven h (pts 1) (gmc γ) P := by
    have := hcox 1 one_pos
    rwa [poissonIntensity_one] at this
  have hg1 : Measurable fun p : DistRd d × Config (Euc d) => clockKer d γ G p E :=
    (Measure.measurable_coe hE).comp D.measurable_clockKer
  have hD : ∫⁻ ω, clockT d γ G E (h ω) ∂P = ∫⁻ ω, clockLaw (gmc (alpha d γ) (h ω)) (nuclei (pts 1 ω)) E ∂P := by
    have h1 := hcox1.lintegral_eq hh (D.measurable_pppLaw γ) (fun f => D.pppLaw_prob' f γ) hg1
    have h2 : ∫⁻ ω, clockT d γ G E (h ω) ∂P = ∫⁻ ω, clockKer d γ G (h ω, pts 1 ω) E ∂P := h1.symm
    rw [h2]
    refine lintegral_congr_ae ?_
    have hc1 := hcox 1 one_pos
    filter_upwards [D.ae_pts_mem one_pos hc1] with ω hω
    rw [D.clockKer_of_mem hω]
  rw [hA, hB, hC, hD]

end ConeData

end Setup

end GMCTilings
