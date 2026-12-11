import GMCTilings.Environment.Translation
import GMCTilings.Environment.ClockLaw
import GMCTilings.Environment.Assembly
import GMCTilings.Poisson.Rain
import GMCTilings.Spec.Transfer
import GMCTilings.Limit.Cox
import GMCTilings.GMC.ConeInputs
import GMCTilings.ConeMass.Discharge
import GMCTilings.Forgetting.Decorated

/-!
# `TranslationTrivialityInput` from the two LBM properties, through the marked canonical space

The exterior tail input (T2 Theorem 2.5 with T5 (I3)) is stated for the cone with its *marked* process. Given a cone `h` on `Ω` and an
unmarked Cox process `N`, we pass to `Ω × Config (ℝ^d × ℝ)` with the marked Poisson kernel; there the unmarked process `N_u` (the image
of the marks) has the unmarked exterior σ-algebras inside the marked ones, so its tail is trivial, and Theorem 6.5 holds by
`translationTriviality_of_lbm`. The conclusion only depends on the law of `(h, N)`, which is the same (`IsCoxGiven.map_pair_eq`).

* `isPoissonLaw_map`: the mapping theorem between two spaces; `pppLaw_markedIntensity_map`: forgetting the marks;
* `LBMStationarityInput`, `ExteriorAveragesInput`: the two properties for every cone with its process;
* **`translationTrivialityInput_of_lbm`**: `TranslationTrivialityInput` from these two inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric ParameterizedWalk

variable {d : ℕ}

/-! ### The Poisson mapping theorem between two spaces, and forgetting the marks -/

theorem isPoissonLaw_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {M : Measure X} {L : Measure (Config X)}
    (hL : IsPoissonLaw M L) {φ : X → Y} (hφ : Measurable φ) : IsPoissonLaw (M.map φ) (L.map fun N => N.map φ) := by
  have := hL.prob
  have hm : Measurable fun N : Config X => N.map φ := Measure.measurable_map φ hφ
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun n A hA hdisj hfin => ?_⟩
  have hA' : ∀ i, MeasurableSet (φ ⁻¹' A i) := fun i => hφ (hA i)
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => φ ⁻¹' A i) := fun i j hij => (hdisj hij).preimage φ
  have hfin' : ∀ i, M (φ ⁻¹' A i) ≠ ⊤ := fun i => by
    have := hfin i
    rwa [Measure.map_apply hφ (hA i)] at this
  have hcounts := hL.counts n (fun i => φ ⁻¹' A i) hA' hdisj' hfin'
  have hev : Measurable fun (N : Config Y) (i : Fin n) => N (A i) := measurable_pi_iff.2 fun i => Measure.measurable_coe (hA i)
  rw [Measure.map_map hev hm]
  have hcomp2 : ((fun (N : Config Y) (i : Fin n) => N (A i)) ∘ fun N : Config X => N.map φ) =
      fun (N : Config X) (i : Fin n) => N (φ ⁻¹' A i) := by
    funext N i
    exact Measure.map_apply hφ (hA i)
  rw [hcomp2, hcounts]
  simp only [Measure.map_apply hφ (hA _)]

lemma map_fst_markedIntensity (M : Measure (Euc d)) : (markedIntensity M).map Prod.fst = M := by
  rw [markedIntensity, Measure.map_fst_prod]
  simp

instance sigmaFinite_markedIntensity (M : Measure (Euc d)) [SigmaFinite M] : SigmaFinite (markedIntensity M) := by
  unfold markedIntensity; infer_instance

/-- **Forgetting the marks** of a marked Poisson process gives the Poisson process. -/
lemma pppLaw_markedIntensity_map (M : Measure (Euc d)) [SigmaFinite M] :
    (pppLaw (markedIntensity M)).map (fun n => n.map Prod.fst) = pppLaw M := by
  have h := isPoissonLaw_map (GMCTilings.Poisson.pppLaw_spec (markedIntensity M)).1 measurable_fst
  rw [map_fst_markedIntensity] at h
  exact (GMCTilings.Poisson.pppLaw_spec M).2 _ h

/-- The joint law of the field and a Cox process. -/
lemma IsCoxGiven.map_pair_eq {Ω F X : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace X] {h : Ω → F}
    {N : Ω → Config X} {I : F → Measure X} {P : Measure Ω} [IsProbabilityMeasure P] (hc : IsCoxGiven h N I P) (hh : Measurable h)
    (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) :
    P.map (fun ω => (h ω, N ω)) = (P.map h) ⊗ₘ GMCTilings.Poisson.pppKernel hI hσ := by
  have hpair : Measurable fun ω => (h ω, N ω) := hh.prodMk hc.measurable
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA' : MeasurableSet A := hA
    have hB' : MeasurableSet B := hB
    have hset : (fun ω => (h ω, N ω)) ⁻¹' (A ×ˢ B) = h ⁻¹' A ∩ N ⁻¹' B := rfl
    rw [Measure.map_apply hpair (hA'.prod hB'), Measure.compProd_apply_prod hA' hB',
      setLIntegral_map hA' ((GMCTilings.Poisson.pppKernel hI hσ).measurable_coe hB') hh, hset, hc.joint A B hA' hB']
    rfl
  · rw [Measure.map_apply hpair MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]

/-! ### The named inputs -/

/-- **Input: the stationarity of the environment seen from the LBM**, for every cone with its process. -/
def LBMStationarityInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P → LBMStationarity γ P h N

/-- **Input: the exterior averages**, for every cone with its process. -/
def ExteriorAveragesInput : Prop :=
  ∀ (d : ℕ) (γ : ℝ), InRange d γ → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : Ω → DistRd d), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P →
    ∀ N : Ω → Config (Euc d), IsCoxGiven h N (gmc γ) P → ExteriorAverages γ P h N

/-! ### The marked canonical space -/

section Canon

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {h : Ω → DistRd d}

lemma measurable_markedIntensity_gmc (hg : Measurable (gmc γ : DistRd d → Measure (Euc d))) :
    Measurable fun f : DistRd d => markedIntensity (gmc γ f) :=
  measurable_prod_const hg _

lemma sigmaFinite_markedIntensity_gmc (γ : ℝ) (f : DistRd d) : SigmaFinite (markedIntensity (gmc γ f)) :=
  have := Spec.sigmaFinite_gmc γ f
  inferInstance

/-- The marked Poisson kernel of the cone. -/
noncomputable def markKernel (hg : Measurable (gmc γ : DistRd d → Measure (Euc d))) : Kernel (DistRd d) (Config (Euc d × ℝ)) :=
  GMCTilings.Poisson.pppKernel (measurable_markedIntensity_gmc hg) (sigmaFinite_markedIntensity_gmc γ)

instance (hg : Measurable (gmc γ : DistRd d → Measure (Euc d))) : IsMarkovKernel (markKernel hg) := by
  unfold markKernel; infer_instance

/-- The marked canonical law: the cone and its marked process. -/
noncomputable def markLaw (P : Measure Ω) (hh : Measurable h) (hg : Measurable (gmc γ : DistRd d → Measure (Euc d))) :
    Measure (Ω × Config (Euc d × ℝ)) :=
  P ⊗ₘ (markKernel hg).comap h hh

/-- The unmarked process. -/
noncomputable def unmark (x : Ω × Config (Euc d × ℝ)) : Config (Euc d) := x.2.map Prod.fst

lemma measurable_unmark : Measurable (unmark (Ω := Ω) (d := d)) :=
  (Measure.measurable_map _ measurable_fst).comp measurable_snd

variable {P : Measure Ω} [IsProbabilityMeasure P] (hh : Measurable h) (hg : Measurable (gmc γ : DistRd d → Measure (Euc d)))

instance : IsProbabilityMeasure (markLaw P hh hg) := by unfold markLaw; infer_instance

lemma measurePreserving_fst_markLaw : MeasurePreserving Prod.fst (markLaw P hh hg) P :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

lemma isCoxGiven_markLaw :
    IsCoxGiven (h ∘ Prod.fst) Prod.snd (fun f => markedIntensity (gmc γ f)) (markLaw P hh hg) :=
  GMCTilings.Poisson.isCoxGiven_compProd P hh (measurable_markedIntensity_gmc hg) (sigmaFinite_markedIntensity_gmc γ)

lemma isCoxGiven_unmark : IsCoxGiven (h ∘ Prod.fst) unmark (gmc γ) (markLaw P hh hg) := by
  have hC := isCoxGiven_markLaw (P := P) hh hg
  refine ⟨measurable_unmark, fun A B hA hB => ?_⟩
  have hmap : Measurable fun n : Config (Euc d × ℝ) => n.map Prod.fst := Measure.measurable_map _ measurable_fst
  have hset : (h ∘ Prod.fst) ⁻¹' A ∩ unmark ⁻¹' B =
      (h ∘ Prod.fst) ⁻¹' A ∩ Prod.snd ⁻¹' ((fun n : Config (Euc d × ℝ) => n.map Prod.fst) ⁻¹' B) := rfl
  rw [hset, hC.joint A _ hA (hmap hB)]
  refine setLIntegral_congr_fun ((hh.comp measurable_fst) hA) fun x _ => ?_
  have := Spec.sigmaFinite_gmc γ (h x.1)
  rw [← Measure.map_apply hmap hB, pppLaw_markedIntensity_map]

lemma extSigmaU_unmark_le (R : ℕ) (h' : Ω × Config (Euc d × ℝ) → DistRd d) :
    extSigmaU R h' unmark ≤ exteriorSigma R h' Prod.snd := by
  refine sup_le_sup le_rfl (iSup_le fun A => ?_)
  have e : (fun x : Ω × Config (Euc d × ℝ) => unmark x A.1) = fun x => x.2 (A.1 ×ˢ (univ : Set ℝ)) := by
    funext x
    rw [unmark, Measure.map_apply measurable_fst A.2.1, ← Set.prod_univ]
  rw [e]
  exact le_iSup_of_le ⟨A.1 ×ˢ univ, A.2.1.prod MeasurableSet.univ, prod_mono A.2.2 subset_rfl⟩ le_rfl

end Canon

/-! ### The reduction -/

/-- **`TranslationTrivialityInput` (T5 Theorem 6.5)** from the stationarity of the environment seen from the LBM and the exterior
averages. The other inputs (`gmcInput`, `massBoundsInput`, the cone mass input and the exterior tail input) are proved. -/
theorem translationTrivialityInput_of_lbm (hS : LBMStationarityInput) (hE : ExteriorAveragesInput) :
    TranslationTrivialityInput := by
  intro d γ hγ Ω mΩ P hP h hc N hcox
  have hd : 1 ≤ d := one_le_of_inRange hγ
  have hgγ : Measurable (gmc γ : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d γ
  have hgα : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d)) := gmcInput.measurable_gmc d (alpha d γ)
  have hh := hc.measurable
  set Pm := markLaw P hh hgγ with hPm
  have hcm : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) (h ∘ Prod.fst) Pm :=
    Spec.IsAlphaQuantumCone.comp hc (measurePreserving_fst_markLaw hh hgγ)
  have hcoxu : IsCoxGiven (h ∘ Prod.fst) unmark (gmc γ) Pm := isCoxGiven_unmark hh hgγ
  have hcoxm := isCoxGiven_markLaw (P := P) hh hgγ
  have hT := Forgetting.exteriorTailInput_of_gmcInput gmcInput d γ hγ _ _ Pm inferInstance (h ∘ Prod.fst) hcm Prod.snd hcoxm
  have htail : TailTrivial (fun R => extSigmaU R (h ∘ Prod.fst) unmark) Pm := by
    intro S hS'
    refine hT S fun R hR => ?_
    obtain ⟨S', hS'm, hSS'⟩ := hS' R hR
    exact ⟨S', extSigmaU_unmark_le R _ S' hS'm, hSS'⟩
  have hgood : ∀ᵐ x ∂Pm, envOf γ (h ∘ Prod.fst) unmark x ∈ goodPair d := by
    filter_upwards [ae_mem_goodSet massBoundsInput (ConeMass.coneMassInput_of_gmcInput gmcInput massBoundsInput) hγ hcm hcoxu]
      with x hx
    refine ⟨hx, fun R => ?_⟩
    have := Spec.isLocallyFiniteMeasure_gmc (alpha d γ) (h x.1)
    exact (isCompact_closedBall (0 : Euc d) (R : ℝ)).measure_lt_top (μ := gmc (alpha d γ) (h x.1)) |>.ne
  have hTT := translationTriviality_of_lbm hd (hh.comp measurable_fst) hgα measurable_unmark hgood htail
    (hS d γ hγ _ _ Pm inferInstance _ hcm _ hcoxu) (hE d γ hγ _ _ Pm inferInstance _ hcm _ hcoxu)
  -- transfer through the law of `(h, N)`
  intro F hF hb hinv
  obtain ⟨c, hcF⟩ := hTT F hF hb hinv
  refine ⟨c, ?_⟩
  have hlaw1 := IsCoxGiven.map_pair_eq hcox hh hgγ (Spec.sigmaFinite_gmc γ)
  have hlaw2 := IsCoxGiven.map_pair_eq hcoxu (hh.comp measurable_fst) hgγ (Spec.sigmaFinite_gmc γ)
  have hfst : Pm.map (h ∘ Prod.fst) = P.map h := by
    rw [← Measure.map_map hh measurable_fst, (measurePreserving_fst_markLaw hh hgγ).map_eq]
  set S : Set (DistRd d × Config (Euc d)) := {q | F (gmc (alpha d γ) q.1, q.2) = c} with hS
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun (hF.comp ((hgα.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hp1 : Measurable fun ω => (h ω, N ω) := hh.prodMk hcox.measurable
  have hp2 : Measurable fun x : Ω × Config (Euc d × ℝ) => ((h ∘ Prod.fst) x, unmark x) :=
    (hh.comp measurable_fst).prodMk measurable_unmark
  have h1 : ∀ᵐ q ∂(Pm.map fun x => ((h ∘ Prod.fst) x, unmark x)), q ∈ S := (ae_map_iff hp2.aemeasurable hSm).2 hcF
  rw [hlaw2, hfst, ← hlaw1] at h1
  exact (ae_map_iff hp1.aemeasurable hSm).1 h1

end GMCTilings.Environment
