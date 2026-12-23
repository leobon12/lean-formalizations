import NonposCharge.Proofs.S08OccSca
import NonposCharge.Proofs.S02Ind
import NonposCharge.Proofs.S05MtaInd
import NonposCharge.Checks.S04
import NonposCharge.Defs.S09Cert

/-!
# Proposition 8.2 (`prop:occupation`), part 8: independent mesh points for finitely many scales

`exists_ext`: on `Ω × ∏ I` there are the noise of `S`, for every `i` the scaled setup at scale `c i` and mesh points for it, such that the noise in disjoint sets together with the uniform
variables of the different `i` are independent.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge.Proofs.Occ

/-- If the `a o` are independent, the `b o` are independent, and `A ≥ a o`, `B ≥ b o` are independent, then the `a o ⊔ b o` are independent. -/
theorem iIndep_sup_sup {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {A B : MeasurableSpace Ω} {a b : ι → MeasurableSpace Ω}
    (hA : A ≤ mΩ) (hB : B ≤ mΩ) (ha : ∀ i, a i ≤ A) (hb : ∀ i, b i ≤ B) (h1 : iIndep a P) (h2 : iIndep b P) (h : Indep A B P) : iIndep (fun i => a i ⊔ b i) P := by
  classical
  have key : ∀ (s : Finset ι) (f g : ι → Set Ω), (∀ i ∈ s, MeasurableSet[a i] (f i)) → (∀ i ∈ s, MeasurableSet[b i] (g i)) →
      P (⋂ i ∈ s, f i ∩ g i) = (∏ i ∈ s, P (f i)) * ∏ i ∈ s, P (g i) := by
    intro s f g hf hg
    have e : (⋂ i ∈ s, f i ∩ g i) = (⋂ i ∈ s, f i) ∩ ⋂ i ∈ s, g i := by
      ext ω; simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun H => ⟨fun i hi => (H i hi).1, fun i hi => (H i hi).2⟩, fun H i hi => ⟨H.1 i hi, H.2 i hi⟩⟩
    rw [e, (Indep_iff _ _ _).1 h _ _ (Finset.measurableSet_biInter s fun i hi => ha i _ (hf i hi)) (Finset.measurableSet_biInter s fun i hi => hb i _ (hg i hi)),
      (iIndep_iff _ _).1 h1 s hf, (iIndep_iff _ _).1 h2 s hg]
  refine iIndepSets.iIndep (fun i => sup_le ((ha i).trans hA) ((hb i).trans hB))
    (fun i => {s | ∃ f g, MeasurableSet[a i] f ∧ MeasurableSet[b i] g ∧ s = f ∩ g}) ?_ ?_ ?_
  · rintro i _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩ -
    exact ⟨f ∩ f', g ∩ g', hf.inter hf', hg.inter hg', inter_inter_inter_comm _ _ _ _⟩
  · intro i
    refine le_antisymm (sup_le (fun s hs => ?_) fun s hs => ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨s, univ, hs, MeasurableSet.univ, (inter_univ s).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, s, MeasurableSet.univ, hs, (univ_inter s).symm⟩
    · rintro _ ⟨f, g, hf, hg, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : a i ≤ a i ⊔ b i) _ hf) ((le_sup_right : b i ≤ a i ⊔ b i) _ hg)
  · refine (iIndepSets_iff _ _).2 fun s f hf => ?_
    choose! u v hu hv huv using hf
    have h3 : ∀ i ∈ s, P (f i) = P (u i) * P (v i) := fun i hi => by
      have := key {i} u v (by simpa using hu i hi) (by simpa using hv i hi)
      simpa [huv i hi] using this
    rw [Finset.prod_congr rfl h3, Finset.prod_mul_distrib, ← key s u v hu hv]
    exact congrArg _ (iInter₂_congr huv)

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The law of the uniform variables of one family of mesh points. -/
def unifLaw (d : ℕ) : Measure (ℕ × Zd d → I) := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure (unifLaw d) := by unfold unifLaw; infer_instance

theorem mesh_of_unif {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {U : Ω → ℕ × Zd d → I} (hU : Measurable U)
    (hlaw : P.map U = unifLaw d) (hind : IndepFun U (fun ω v => S.W v ω) P) : ∃ X : MeshPoints S ξ, ∀ k n ω, X.unif k n ω = U ω (k, n) := by
  have hP := S.isProbabilityMeasure
  have hm : ∀ p : ℕ × Zd d, Measurable fun ω => U ω p := fun p => (measurable_pi_apply p).comp hU
  have hunif : ∀ p : ℕ × Zd d, P.map (fun ω => U ω p) = volume := fun p => by
    rw [show (fun ω => U ω p) = (fun u : ℕ × Zd d → I => u p) ∘ U from rfl, ← Measure.map_map (measurable_pi_apply _) hU, hlaw]
    exact Measure.infinitePi_map_eval _ _
  have hr : ∀ k : ℕ, 0 < rhoZero * (2 : ℝ) ^ (-(k : ℝ)) := fun k => by unfold rhoZero; positivity
  choose Φ h1 h2 h3 h4 using fun (k : ℕ) (n : Zd d) => exists_sampler (d := d) (-betaPar d ξ) (vtx k n) (hr k)
  refine ⟨{ unif := fun k n ω => U ω (k, n)
            sampler := Φ
            measurable_unif := fun k n => hm (k, n)
            map_unif := fun k n => hunif (k, n)
            iIndepFun_unif := ?_
            indepFun_noise := hind
            measurable_sampler := h1
            sampler_mem := h2
            sampler_congr := h3
            map_sampler_eq := h4 }, fun _ _ _ => rfl⟩
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (p : ℕ × Zd d) ω => U ω p) hm).2 ?_
  rw [show (fun ω (p : ℕ × Zd d) => U ω p) = U from rfl, hlaw, unifLaw]
  exact congrArg _ (funext fun p => (hunif p).symm)

/-- The noise of `Ω`, seen on the product, and the second coordinate are independent. -/
theorem exists_ext (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {N : ℕ} (c : Fin N → ℕ) (z : Space d) (E : Option (Fin N) → Set (ℝ × Space d))
    (hE : Pairwise fun i j => Disjoint (E i) (E j)) :
    ∃ (Q : Measure (Option (Fin N) → ℕ × Zd d → I)), IsProbabilityMeasure Q ∧ ∃ (T : Setup K (P.prod Q)) (S' : Fin N → Setup K (P.prod Q)) (X : ∀ i, MeshPoints (S' i) ξ)
      (mY : Fin N → MeasurableSpace (Ω × (Option (Fin N) → ℕ × Zd d → I))),
      (∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂(P.prod Q), ∀ x, T.H s t x ω = S.H s t x ω.1) ∧
      (∀ i, (S' i).W = (fun v => T.W (noiseSim (c i) z (LinearIsometryEquiv.refl ℝ (Space d)) v)) ∧
        ∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂(P.prod Q), ∀ y, T.H (c i + s) (c i + t) (aff z ((2 : ℝ) ^ (-(c i : ℝ))) y) ω = (S' i).H s t y ω) ∧
      (∀ i, mY i ≤ (inferInstance : MeasurableSpace (Ω × (Option (Fin N) → ℕ × Zd d → I)))) ∧ (∀ i k n, Measurable[mY i] ((X i).unif k n)) ∧
      iIndep (fun o : Option (Fin N) => o.elim (noiseBlockSigma (P.prod Q) T.W (E none)) fun i => noiseBlockSigma (P.prod Q) T.W (E (some i)) ⊔ mY i) (P.prod Q) := by
  have hP := S.isProbabilityMeasure
  set Q : Measure (Option (Fin N) → ℕ × Zd d → I) := Measure.infinitePi fun _ => unifLaw d with hQ
  have hfst : (P.prod Q).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hSW : HigherDimLFPP.IsWhiteNoise ((P.prod Q).map Prod.fst) S.W := by rw [hfst]; exact S.whiteNoise
  have hsnd : (P.prod Q).map Prod.snd = Q := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨T, hT⟩ := Setup.exists_setup (PositiveQMetric.S14.isWhiteNoise_comp_of_map measurable_fst hSW) K
  choose S' hS' hS'H using fun i => exists_scaled T (c i) z
  have hUm : ∀ i, Measurable fun ω : Ω × (Option (Fin N) → ℕ × Zd d → I) => ω.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have hUl : ∀ i, (P.prod Q).map (fun ω : Ω × (Option (Fin N) → ℕ × Zd d → I) => ω.2 i) = unifLaw d := fun i => by
    rw [show (fun ω : Ω × (Option (Fin N) → ℕ × Zd d → I) => ω.2 i) = (fun u : Option (Fin N) → ℕ × Zd d → I => u i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply _) measurable_snd, hsnd]
    exact Measure.infinitePi_map_eval _ _
  have hind : IndepFun (Prod.snd : Ω × (Option (Fin N) → ℕ × Zd d → I) → _) (Prod.fst : Ω × (Option (Fin N) → ℕ × Zd d → I) → Ω) (P.prod Q) :=
    (indepFun_prod measurable_id measurable_id).symm
  have hWm : ∀ v, Measurable (S.W v) := fun v => S.whiteNoise.measurable v
  have hX : ∀ i, ∃ X : MeshPoints (S' i) ξ, ∀ k n ω, X.unif k n ω = ω.2 (some i) (k, n) := fun i => by
    refine mesh_of_unif (S' i) (hUm (some i)) (hUl (some i)) ?_
    have h' := hind.comp (measurable_pi_apply (some i)) (Measurable.of_eval
      (f := fun (ω : Ω) (v : WhiteNoiseIndex d) => S.W (noiseSim (c i) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) fun v => hWm _)
    refine h'.congr (Eventually.of_forall fun ω => rfl) (Eventually.of_forall fun ω => ?_)
    funext v
    rw [hS', hT]; rfl
  choose X hXu using hX
  refine ⟨Q, inferInstance, T, S', X, fun i => MeasurableSpace.comap (fun ω : Ω × (Option (Fin N) → ℕ × Zd d → I) => ω.2 (some i)) inferInstance, fun s t hst => ?_, fun i => ⟨hS' i, hS'H i⟩, fun i => (hUm (some i)).comap_le, fun i k n => ?_, ?_⟩
  · have h1 := T.band_le hst
    have h2 := S.band_le hst
    have h3 : HigherDimLFPP.IsBandVersion (P.prod Q) T.W K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) fun x ω => S.H s t x ω.1 :=
      ⟨fun ω => h2.continuous ω.1, fun x => (h2.measurable x).comp measurable_fst, fun x => by
        rw [hT]
        exact (measurePreserving_fst (μ := P) (ν := Q)).quasiMeasurePreserving.ae_eq_comp (h2.ae_eq x)⟩
    exact h1.ae_eq_forall h3
  · have : (X i).unif k n = (fun u : ℕ × Zd d → I => u (k, n)) ∘ fun ω : Ω × (Option (Fin N) → ℕ × Zd d → I) => ω.2 (some i) := funext fun ω => hXu i k n ω
    rw [this]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  · set b : Option (Fin N) → MeasurableSpace (Ω × (Option (Fin N) → ℕ × Zd d → I)) := fun o => MeasurableSpace.comap (fun ω => ω.2 o) inferInstance with hb
    have h1 := iIndep_noiseBlockSigma T.whiteNoise E hE
    have hU : iIndepFun (fun (i : Option (Fin N)) (ω : Ω × (Option (Fin N) → ℕ × Zd d → I)) => ω.2 i) (P.prod Q) := by
      refine (iIndepFun_iff_map_fun_eq_infinitePi_map hUm).2 ?_
      rw [show (fun (ω : Ω × (Option (Fin N) → ℕ × Zd d → I)) (i : Option (Fin N)) => ω.2 i) = Prod.snd from rfl, hsnd, hQ]
      exact congrArg _ (funext fun i => (hUl i).symm)
    have h2 : iIndep b (P.prod Q) := hU.iIndep
    have h3 : Indep (noiseBlockSigma (P.prod Q) T.W univ) (MeasurableSpace.comap (Prod.snd : Ω × (Option (Fin N) → ℕ × Zd d → I) → _) inferInstance) (P.prod Q) := by
      refine (Indep_iff _ _ _).2 ?_
      rintro A B ⟨hA1, A'', hA2, hAA⟩ hB
      have hA3 : MeasurableSet[MeasurableSpace.comap (Prod.fst : Ω × (Option (Fin N) → ℕ × Zd d → I) → Ω) inferInstance] A'' := by
        obtain ⟨C, hC, rfl⟩ := hA2
        refine ⟨(fun ω (f : supportedNoiseVectors (univ : Set (ℝ × Space d))) => S.W f ω) ⁻¹' C, (Measurable.of_eval fun f => hWm _) hC, ?_⟩
        rw [hT]; rfl
      have h4 := (IndepFun_iff _ _ _).1 hind B A'' hB hA3
      have e1 : (A ∩ B : Set _) =ᵐ[P.prod Q] (A'' ∩ B : Set _) := hAA.inter (EventuallyEqSet.refl _ _)
      rw [measure_congr e1, inter_comm, h4, measure_congr hAA, mul_comm]
    have h4 := iIndep_sup_sup (wnsComplete_le _ _) measurable_snd.comap_le (fun o => noiseBlockSigma_mono (subset_univ _)) 
      (fun o => Measurable.comap_le ((measurable_pi_apply o).comp (comap_measurable _))) h1 h2 h3
    refine (iIndep_iff _ _).2 fun s f hf => (iIndep_iff _ _).1 h4 s fun o ho => ?_
    have h5 := hf o ho
    cases o with
    | none => exact (le_sup_left : noiseBlockSigma (P.prod Q) T.W (E none) ≤ _ ⊔ b none) _ h5
    | some i => exact h5

end NonposCharge.Proofs.Occ
