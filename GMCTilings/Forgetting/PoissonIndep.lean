import GMCTilings.Poisson.Exists
import GMCTilings.Poisson.Kernel

/-!
# Independence of a Poisson process on disjoint sets, and the Kolmogorov zero-one law

`indep_cntSig`: the σ-fields `σ(N(s) : s ⊆ E)` of disjoint sets are independent under a Poisson law. `zero_one_poisson`: an event which, for every `r`, agrees modulo null sets with an event of
the process outside `F r`, for `F r ↑ X`, has probability `0` or `1`. This is the Kolmogorov law used in the Poisson part of Theorem 2.5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Forgetting

open GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X] {M : Measure X} [SigmaFinite M] {L : Measure (Config X)}

lemma extProb_univ (r : ℝ≥0∞) : extProb r univ = 1 := by
  classical
  unfold extProb
  split_ifs
  · simp
  · simp

/-- The counts on two finite disjoint families are independent. -/
theorem indepFun_counts (h : IsPoissonLaw M L) {ι κ : Type*} [Fintype ι] [Fintype κ] (D : ι → Set X) (D' : κ → Set X)
    (hD : ∀ i, MeasurableSet (D i)) (hD' : ∀ k, MeasurableSet (D' k)) (hd : Pairwise (Function.onFun Disjoint D))
    (hd' : Pairwise (Function.onFun Disjoint D')) (hc : ∀ i k, Disjoint (D i) (D' k)) :
    IndepFun (fun (N : Config X) (i : ι) => N (D i)) (fun (N : Config X) (k : κ) => N (D' k)) L := by
  have := h.prob
  have hf : Measurable fun (N : Config X) (i : ι) => N (D i) := measurable_pi_iff.2 fun i => Measure.measurable_coe (hD i)
  have hg : Measurable fun (N : Config X) (k : κ) => N (D' k) := measurable_pi_iff.2 fun k => Measure.measurable_coe (hD' k)
  rw [IndepFun_iff_Indep]
  refine IndepSets.indep hf.comap_le hg.comap_le
    (isPiSystem_pi.comap _) (isPiSystem_pi.comap _)
    (by rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]; rfl)
    (by rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]; rfl) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩ ⟨_, ⟨C', hC', rfl⟩, rfl⟩
  have hCm : ∀ i, MeasurableSet (C i) := fun i => hC i (mem_univ i)
  have hCm' : ∀ k, MeasurableSet (C' k) := fun k => hC' k (mem_univ k)
  have e1 : (fun (N : Config X) (i : ι) => N (D i)) ⁻¹' (univ.pi C) = {N | ∀ i, N (D i) ∈ C i} := by
    ext N; simp
  have e2 : (fun (N : Config X) (k : κ) => N (D' k)) ⁻¹' (univ.pi C') = {N | ∀ k, N (D' k) ∈ C' k} := by
    ext N; simp
  have e3 : {N : Config X | ∀ i, N (D i) ∈ C i} ∩ {N | ∀ k, N (D' k) ∈ C' k} =
      {N | ∀ x : ι ⊕ κ, N (Sum.elim D D' x) ∈ Sum.elim C C' x} := by
    ext N
    simp [Sum.forall]
  have hdis : Pairwise (Function.onFun Disjoint (Sum.elim D D')) := by
    rintro (i | k) (i' | k') hne
    · exact hd fun h => hne (by rw [h])
    · exact hc i k'
    · exact (hc i' k).symm
    · exact hd' fun h => hne (by rw [h])
  rw [e1, e2, e3, h.prob_rect_ext _ (fun x => by cases x <;> simp [hD, hD']) hdis _ (fun x => by cases x <;> simp [hCm, hCm']),
    h.prob_rect_ext D hD hd C hCm, h.prob_rect_ext D' hD' hd' C' hCm', Fintype.prod_sum_type]
  rfl

/-- `σ(N(s) : s ⊆ E)`. -/
@[instance_reducible] noncomputable def cntSig (E : Set X) : MeasurableSpace (Config X) :=
  ⨆ s : {s : Set X // MeasurableSet s ∧ s ⊆ E}, MeasurableSpace.comap (fun N : Config X => N s.1) inferInstance

lemma cntSig_mono {E E' : Set X} (h : E ⊆ E') : cntSig E ≤ cntSig E' :=
  iSup_le fun s => le_iSup_of_le ⟨s.1, s.2.1, s.2.2.trans h⟩ le_rfl

lemma cntSig_le (E : Set X) : cntSig E ≤ (inferInstance : MeasurableSpace (Config X)) :=
  iSup_le fun s => (Measure.measurable_coe s.2.1).comap_le

lemma measurable_cntSig {E s : Set X} (hs : MeasurableSet s) (hE : s ⊆ E) : Measurable[cntSig E] fun N : Config X => N s :=
  Measurable.mono (comap_measurable _) (le_iSup_of_le ⟨s, hs, hE⟩ le_rfl) le_rfl

/-- The coordinates of `cntSig`. -/
noncomputable def cntCoord (E : Set X) (N : Config X) (s : {s : Set X // MeasurableSet s ∧ s ⊆ E}) : ℝ≥0∞ := N s.1

lemma cntSig_eq_comap (E : Set X) : cntSig E = MeasurableSpace.comap (cntCoord E) MeasurableSpace.pi := by
  simp only [cntSig, MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

open Classical in
/-- The sum over the atoms inside a set of the family. -/
noncomputable def atomSum {ι : Type*} [Fintype ι] (u : Pattern ι → ℝ≥0∞) (j : ι) : ℝ≥0∞ :=
  ∑ s ∈ (Finset.univ.filter fun s : Pattern ι => s.1 j = true), u s

lemma measurable_atomSum {ι : Type*} [Fintype ι] : Measurable (atomSum : (Pattern ι → ℝ≥0∞) → ι → ℝ≥0∞) :=
  measurable_pi_iff.2 fun _ => Finset.measurable_sum _ fun s _ => measurable_pi_apply s

lemma apply_eq_atomSum {ι : Type*} [Fintype ι] (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (N : Measure X) (j : ι) :
    N (A j) = atomSum (fun s : Pattern ι => N (atom A s.1)) j :=
  apply_eq_sum_atom A hA N j

omit [MeasurableSpace X] in
lemma atom_subset_of_pattern {ι : Type*} (A : ι → Set X) {E : Set X} (hA : ∀ j, A j ⊆ E) (s : Pattern ι) : atom A s.1 ⊆ E := by
  obtain ⟨j, hj⟩ : ∃ j, s.1 j = true := by
    by_contra hcon
    push Not at hcon
    exact s.2 (funext fun j => by simpa using hcon j)
  exact (atom_subset A hj).trans (hA j)

open Classical in
/-- **Disjoint sets are independent.** -/
theorem indep_cntSig (h : IsPoissonLaw M L) {E₁ E₂ : Set X} (hdis : Disjoint E₁ E₂) : Indep (cntSig E₁) (cntSig E₂) L := by
  have := h.prob
  rw [cntSig_eq_comap, cntSig_eq_comap]
  have hm : ∀ E : Set X, Measurable (cntCoord E) := fun E => measurable_pi_iff.2 fun s => Measure.measurable_coe s.2.1
  refine IndepSets.indep (hm E₁).comap_le (hm E₂).comap_le (isPiSystem_measurableCylinders.comap _)
    (isPiSystem_measurableCylinders.comap _)
    (by rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]; rfl)
    (by rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]; rfl) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  obtain ⟨J₁, S₁, hS₁, rfl⟩ := (mem_measurableCylinders _).1 hc₁
  obtain ⟨J₂, S₂, hS₂, rfl⟩ := (mem_measurableCylinders _).1 hc₂
  let A₁ : J₁ → Set X := fun j => j.1.1
  let A₂ : J₂ → Set X := fun j => j.1.1
  have hA₁ : ∀ j, MeasurableSet (A₁ j) := fun j => j.1.2.1
  have hA₂ : ∀ j, MeasurableSet (A₂ j) := fun j => j.1.2.1
  have hind := indepFun_counts h (fun s : Pattern J₁ => atom A₁ s.1) (fun s : Pattern J₂ => atom A₂ s.1)
    (fun s => measurableSet_atom A₁ hA₁ s.1) (fun s => measurableSet_atom A₂ hA₂ s.1)
    (fun s t hst => disjoint_atom A₁ fun e => hst (Subtype.ext e)) (fun s t hst => disjoint_atom A₂ fun e => hst (Subtype.ext e))
    (fun s t => hdis.mono (atom_subset_of_pattern A₁ (fun j => j.1.2.2) s) (atom_subset_of_pattern A₂ (fun j => j.1.2.2) t))
  have e1 : cntCoord E₁ ⁻¹' (MeasureTheory.cylinder J₁ S₁) =
      (fun (N : Config X) (s : Pattern J₁) => N (atom A₁ s.1)) ⁻¹' (atomSum ⁻¹' S₁) := by
    ext N
    have : J₁.restrict (cntCoord E₁ N) = atomSum fun s : Pattern J₁ => N (atom A₁ s.1) := funext fun j => apply_eq_atomSum A₁ hA₁ N j
    show J₁.restrict (cntCoord E₁ N) ∈ S₁ ↔ _
    rw [this]
    rfl
  have e2 : cntCoord E₂ ⁻¹' (MeasureTheory.cylinder J₂ S₂) =
      (fun (N : Config X) (s : Pattern J₂) => N (atom A₂ s.1)) ⁻¹' (atomSum ⁻¹' S₂) := by
    ext N
    have : J₂.restrict (cntCoord E₂ N) = atomSum fun s : Pattern J₂ => N (atom A₂ s.1) := funext fun j => apply_eq_atomSum A₂ hA₂ N j
    show J₂.restrict (cntCoord E₂ N) ∈ S₂ ↔ _
    rw [this]
    rfl
  rw [e1, e2]
  exact hind.measure_inter_preimage_eq_mul _ _ (measurable_atomSum hS₁) (measurable_atomSum hS₂)

/-- **The Kolmogorov zero-one law.** -/
theorem zero_one_poisson (h : IsPoissonLaw M L) {F : ℕ → Set X} (hFm : ∀ r, MeasurableSet (F r)) (hmono : Monotone F) (hU : ⋃ r, F r = univ)
    {C : Set (Config X)} (hCm : MeasurableSet C) (hC : ∀ r, ∃ C', MeasurableSet[cntSig (F r)ᶜ] C' ∧ C =ᵐ[L] C') : L C = 0 ∨ L C = 1 := by
  have := h.prob
  let p : Set (Set (Config X)) := {G | ∃ r, MeasurableSet[cntSig (F r)] G}
  have hpi : IsPiSystem p := by
    rintro G₁ ⟨r₁, h₁⟩ G₂ ⟨r₂, h₂⟩ -
    refine ⟨max r₁ r₂, MeasurableSet.inter ?_ ?_⟩
    · exact cntSig_mono (hmono (le_max_left _ _)) _ h₁
    · exact cntSig_mono (hmono (le_max_right _ _)) _ h₂
  have hgen : (inferInstance : MeasurableSpace (Config X)) = MeasurableSpace.generateFrom p := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun s => iSup_le fun hs => ?_
      rw [← measurable_iff_comap_le]
      let _ : MeasurableSpace (Config X) := MeasurableSpace.generateFrom p
      have e : (fun N : Config X => N s) = fun N => ⨆ r, N (s ∩ F r) := by
        funext N
        have hm : Monotone fun r => s ∩ F r := fun a b hab => inter_subset_inter_right _ (hmono hab)
        rw [← hm.measure_iUnion, ← inter_iUnion, hU, inter_univ]
      rw [e]
      refine Measurable.iSup fun r => ?_
      have h1 := measurable_cntSig (E := F r) (hs.inter (hFm r)) inter_subset_right
      exact h1.mono (fun G hG => MeasurableSpace.measurableSet_generateFrom ⟨r, hG⟩) le_rfl
    · rintro G ⟨r, hG⟩
      exact cntSig_le _ _ hG
  have hmeas : L.restrict C = L C • L := by
    have hfin : IsFiniteMeasure (L C • L) := Measure.smul_finite L (measure_ne_top _ _)
    refine ext_of_generate_finite p hgen hpi ?_ ?_
    · rintro G ⟨r, hG⟩
      obtain ⟨C', hC', hCe⟩ := hC r
      have hGm : MeasurableSet G := cntSig_le _ _ hG
      have hind := indep_cntSig h (E₁ := F r) (E₂ := (F r)ᶜ) disjoint_compl_right
      rw [Measure.restrict_apply hGm, Measure.smul_apply, smul_eq_mul]
      have e1 : L (G ∩ C) = L (G ∩ C') := measure_congr (ae_eq_set_inter (ae_eq_refl G) hCe)
      rw [e1, (Indep_iff _ _ _).1 hind G C' hG hC', measure_congr hCe, mul_comm]
    · simp
  have := congrArg (fun ν : Measure (Config X) => ν C) hmeas
  simp only [Measure.restrict_apply hCm, inter_self, Measure.smul_apply, smul_eq_mul] at this
  by_cases h0 : L C = 0
  · exact Or.inl h0
  · exact Or.inr ((ENNReal.mul_eq_left h0 (measure_ne_top _ _)).1 this.symm)

/-- The event on the restricted process. -/
theorem pppLaw_cntSig_eq {E : Set X} (hE : MeasurableSet E) {B : Set (Config X)} (hB : MeasurableSet[cntSig E] B) :
    pppLaw M B = pppLaw (M.restrict E) B := by
  have hP := isPoissonLaw_pppLaw M
  have hr := hP.restrict hE
  have e := (Poisson.pppLaw_spec (M.restrict E)).2 _ hr
  rw [← e, Measure.map_apply (measurable_config_restrict hE) (cntSig_le _ _ hB)]
  congr 1
  rw [cntSig_eq_comap] at hB
  obtain ⟨B₀, -, rfl⟩ := hB
  ext N
  show cntCoord E N ∈ B₀ ↔ cntCoord E (N.restrict E) ∈ B₀
  have : cntCoord E (N.restrict E) = cntCoord E N := by
    funext s
    show (N.restrict E) s.1 = N s.1
    rw [Measure.restrict_apply s.2.1, inter_eq_left.2 s.2.2]
  rw [this]

end GMCTilings.Forgetting
