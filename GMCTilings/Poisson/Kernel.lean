import GMCTilings.Poisson.Atoms

/-!
# `M ↦ pppLaw M` is a kernel on σ-finite intensities

* `IsPoissonLaw.prob_rect`: the product formula for counts on disjoint sets of finite mass;
* `IsPoissonLaw.ae_eq_top`: a set of infinite mass carries infinitely many points;
* `IsPoissonLaw.prob_rect_ext`: the product formula on disjoint sets of arbitrary mass;
* `measurable_pppLaw_apply`: statement of ARCHITECTURE §3.3, item 9, with exactly its hypotheses (two π-λ arguments: rectangles of counts
  on disjoint sets, then cylinders).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

local notation "castE" => fun k : ℕ => (k : ℝ≥0∞)

/-- The product formula for counts on disjoint sets of finite mass. -/
theorem _root_.GMCTilings.IsPoissonLaw.prob_rect {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L) {ι : Type*} [Fintype ι]
    (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Function.onFun Disjoint D)) (hfin : ∀ i, M (D i) ≠ ⊤)
    (C : ι → Set ℝ≥0∞) (hC : ∀ i, MeasurableSet (C i)) :
    L {N | ∀ i, N (D i) ∈ C i} = ∏ i, poissonMeasure (M (D i)).toNNReal (castE ⁻¹' C i) := by
  let e := Fintype.equivFin ι
  let D' : Fin (Fintype.card ι) → Set X := fun j => D (e.symm j)
  have hD' : ∀ j, MeasurableSet (D' j) := fun j => hD _
  have hd' : Pairwise (Function.onFun Disjoint D') := fun j k hjk => hd fun hh => hjk (e.symm.injective hh)
  have hc := h.counts _ D' hD' hd' fun j => hfin _
  let E : Set (Fin (Fintype.card ι) → ℝ≥0∞) := univ.pi fun j => C (e.symm j)
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun j => hC _
  have hset : {N : Config X | ∀ i, N (D i) ∈ C i} = (fun (N : Config X) (j : Fin (Fintype.card ι)) => N (D' j)) ⁻¹' E := by
    ext N
    simp only [mem_ofPred_eq, mem_preimage, E, mem_univ_pi, D']
    exact ⟨fun hN j => hN _, fun hN i => by simpa using hN (e i)⟩
  have hk : Measurable fun (k : Fin (Fintype.card ι) → ℕ) (j : Fin (Fintype.card ι)) => (k j : ℝ≥0∞) :=
    measurable_pi_iff.2 fun j => measurable_from_nat.comp (measurable_pi_apply j)
  rw [hset, ← Measure.map_apply (measurable_counts hD') hE, hc, Measure.map_apply hk hE]
  have hpre : (fun (k : Fin (Fintype.card ι) → ℕ) (j : Fin (Fintype.card ι)) => (k j : ℝ≥0∞)) ⁻¹' E =
      univ.pi fun j => castE ⁻¹' C (e.symm j) := by
    ext k
    simp [E]
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

/-- Poisson probabilities of bounded counts vanish as the rate grows. -/
lemma tendsto_poissonMeasure_le {r : ℕ → ℝ≥0} (hr : Tendsto (fun k => (r k : ℝ)) atTop atTop) (K : ℕ) :
    Tendsto (fun k => poissonMeasure (r k) (castE ⁻¹' Iic (K : ℝ≥0∞))) atTop (𝓝 0) := by
  have hsub : castE ⁻¹' Iic (K : ℝ≥0∞) ⊆ ⋃ j ∈ Finset.range (K + 1), {j} := by
    intro j hj
    have hj₀ : (j : ℝ≥0∞) ≤ K := hj
    have hj' : j ≤ K := by exact_mod_cast hj₀
    exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj'), rfl⟩
  have hbound : ∀ k, poissonMeasure (r k) (castE ⁻¹' Iic (K : ℝ≥0∞)) ≤
      ∑ j ∈ Finset.range (K + 1), poissonMeasure (r k) {j} := fun k =>
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hterm : ∀ j : ℕ, Tendsto (fun k => poissonMeasure (r k) {j}) atTop (𝓝 0) := by
    intro j
    simp only [poissonMeasure_singleton]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hr).div_const (j.factorial : ℝ)
    simp only [zero_div] at h1
    refine h1.congr fun k => ?_
    simp only [Function.comp]
    ring
  have hsum : Tendsto (fun k => ∑ j ∈ Finset.range (K + 1), poissonMeasure (r k) {j}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (K + 1)) fun j _ => hterm j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) hbound

/-- **A set of infinite mass carries infinitely many points.** -/
theorem _root_.GMCTilings.IsPoissonLaw.ae_eq_top {M : Measure X} [SigmaFinite M] {L : Measure (Config X)} (h : IsPoissonLaw M L)
    {B : Set X} (hB : MeasurableSet B) (hM : M B = ⊤) : ∀ᵐ N ∂L, N B = ⊤ := by
  have := h.prob
  have hBk : ∀ k, MeasurableSet (B ∩ spanningSets M k) := fun k => hB.inter (measurableSet_spanningSets M k)
  have hfin : ∀ k, M (B ∩ spanningSets M k) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (measure_spanningSets_lt_top M k).ne (measure_mono inter_subset_right)
  have hmono : Monotone fun k => B ∩ spanningSets M k := fun a b hab =>
    inter_subset_inter_right _ (monotone_spanningSets M hab)
  have hlim : Tendsto (fun k => M (B ∩ spanningSets M k)) atTop (𝓝 ⊤) := by
    have := tendsto_measure_iUnion_atTop (μ := M) hmono
    rwa [← inter_iUnion, iUnion_spanningSets, inter_univ, hM] at this
  have hr : Tendsto (fun k => (((M (B ∩ spanningSets M k)).toNNReal : ℝ≥0) : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge b
    have hev := (ENNReal.tendsto_nhds_top_iff_nat.1 hlim) n
    filter_upwards [hev] with k hk
    have h2 : (n : ℝ) ≤ (M (B ∩ spanningSets M k)).toReal := by
      simpa using ENNReal.toReal_mono (hfin k) hk.le
    exact hn.trans h2
  have hbound : ∀ K : ℕ, L {N | N B ≤ (K : ℝ≥0∞)} = 0 := by
    intro K
    have hle : ∀ k, L {N | N B ≤ (K : ℝ≥0∞)} ≤ poissonMeasure (M (B ∩ spanningSets M k)).toNNReal (castE ⁻¹' Iic (K : ℝ≥0∞)) := by
      intro k
      have hmap := h.map_apply (hBk k) (hfin k)
      have heq : L.map (fun N => N (B ∩ spanningSets M k)) (Iic (K : ℝ≥0∞)) =
          (poissonMeasure (M (B ∩ spanningSets M k)).toNNReal).map castE (Iic (K : ℝ≥0∞)) := by rw [hmap]
      rw [Measure.map_apply (Measure.measurable_coe (hBk k)) measurableSet_Iic,
        Measure.map_apply measurable_from_nat measurableSet_Iic] at heq
      rw [← heq]
      exact measure_mono fun N hN => (measure_mono inter_subset_left).trans hN
    exact le_antisymm (ge_of_tendsto' (tendsto_poissonMeasure_le hr K) hle) bot_le
  have hae : ∀ᵐ N ∂L, ∀ K : ℕ, ¬ N B ≤ (K : ℝ≥0∞) :=
    ae_all_iff.2 fun K => measure_eq_zero_iff_ae_notMem.1 (hbound K)
  filter_upwards [hae] with N hN
  by_contra hne
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hne
  exact hN K hK.le

/-- The law of a count: Poisson, with `δ_∞` at infinite mass. -/
noncomputable def extProb (r : ℝ≥0∞) (C : Set ℝ≥0∞) : ℝ≥0∞ :=
  haveI := Classical.dec
  if r = ⊤ then C.indicator 1 ⊤ else poissonMeasure r.toNNReal (castE ⁻¹' C)

lemma measurable_extProb (C : Set ℝ≥0∞) : Measurable fun r : ℝ≥0∞ => extProb r C := by
  classical
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  have heq : (fun r : ℝ≥0∞ => poissonMeasure r.toNNReal (castE ⁻¹' C)) = fun r =>
      ∑' j : ℕ, (castE ⁻¹' C).indicator (fun j => poissonMeasure r.toNNReal {j}) j := by
    funext r
    rw [Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
  rw [heq]
  refine Measurable.tsum fun j => ?_
  by_cases hj : j ∈ castE ⁻¹' C
  · simp only [indicator_of_mem hj, poissonMeasure_singleton]
    refine ENNReal.measurable_ofReal.comp ?_
    have hm : Measurable fun r : ℝ≥0∞ => ((r.toNNReal : ℝ≥0) : ℝ) := ENNReal.measurable_toReal
    exact ((Real.measurable_exp.comp hm.neg).mul (hm.pow_const j)).div_const _
  · simp only [indicator_of_notMem hj, measurable_const]

/-- The product formula for counts on disjoint sets of arbitrary mass. -/
theorem _root_.GMCTilings.IsPoissonLaw.prob_rect_ext {M : Measure X} [SigmaFinite M] {L : Measure (Config X)} (h : IsPoissonLaw M L)
    {ι : Type*} [Fintype ι] (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Function.onFun Disjoint D))
    (C : ι → Set ℝ≥0∞) (hC : ∀ i, MeasurableSet (C i)) :
    L {N | ∀ i, N (D i) ∈ C i} = ∏ i, extProb (M (D i)) (C i) := by
  classical
  by_cases hbad : ∃ i, M (D i) = ⊤ ∧ ⊤ ∉ C i
  · obtain ⟨i, hi, hiC⟩ := hbad
    have hzero : extProb (M (D i)) (C i) = 0 := by
      simp [extProb, hi, hiC]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h.ae_eq_top (hD i) hi] with N hN hcon
    exact hiC (hN ▸ hcon i)
  · push Not at hbad
    let T := {i // M (D i) ≠ ⊤}
    have hfinT : ∀ i : T, M (D i.1) ≠ ⊤ := fun i => i.2
    have hrect := h.prob_rect (fun i : T => D i.1) (fun i => hD _) (fun i j hij => hd fun e => hij (Subtype.ext e)) hfinT
      (fun i => C i.1) (fun i => hC _)
    have hae : ∀ᵐ N ∂L, ∀ i, M (D i) = ⊤ → N (D i) = ⊤ := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : M (D i) = ⊤
      · filter_upwards [h.ae_eq_top (hD i) hi] with N hN _ using hN
      · exact Eventually.of_forall fun _ hc => absurd hc hi
    have hcongr : L {N | ∀ i, N (D i) ∈ C i} = L {N | ∀ i : T, N (D i.1) ∈ C i.1} := by
      refine measure_congr ?_
      filter_upwards [hae] with N hN
      refine propext ⟨fun hc i => hc i.1, fun hc i => ?_⟩
      by_cases hi : M (D i) = ⊤
      · rw [hN i hi]
        exact hbad i hi
      · exact hc ⟨i, hi⟩
    rw [hcongr, hrect]
    have hval : ∀ i : T, poissonMeasure (M (D i.1)).toNNReal (castE ⁻¹' C i.1) = extProb (M (D i.1)) (C i.1) := fun i => by
      simp [extProb, i.2]
    simp_rw [hval]
    rw [← Finset.prod_subtype (Finset.univ.filter fun i => M (D i) ≠ ⊤) (by simp)
      (fun i => extProb (M (D i)) (C i))]
    refine Finset.prod_filter_of_ne fun i _ hne => ?_
    intro hi
    apply hne
    simp [extProb, hi, hbad i hi]

section KernelProof

variable {F : Type*} [MeasurableSpace F] {I : F → Measure X}

lemma measurable_counts' {ι : Type*} (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i)) :
    Measurable fun (N : Config X) (i : ι) => N (D i) :=
  measurable_pi_iff.2 fun i => Measure.measurable_coe (hD i)

/-- Rectangles, then all measurable sets of counts on a fixed disjoint family. -/
lemma measurable_pppLaw_counts (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) {ι : Type*} [Fintype ι]
    (D : ι → Set X) (hD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Function.onFun Disjoint D))
    {E : Set (ι → ℝ≥0∞)} (hE : MeasurableSet E) :
    Measurable fun f => pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' E) := by
  have hprob : ∀ f, IsProbabilityMeasure (pppLaw (I f)) := fun f => (isPoissonLaw_pppLaw (I f)).prob
  have hc := measurable_counts' D hD
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => Measurable fun f => pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' E))
    generateFrom_pi.symm isPiSystem_pi (by simp) ?_ ?_ ?_ E hE
  · intro t ht
    obtain ⟨C, hC, rfl⟩ := ht
    have hC' : ∀ i, MeasurableSet (C i) := fun i => hC i (mem_univ i)
    have heq : (fun f => pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' univ.pi C)) =
        fun f => ∏ i, extProb (I f (D i)) (C i) := by
      funext f
      rw [← (isPoissonLaw_pppLaw (I f)).prob_rect_ext D hD hd C hC']
      congr 1
      ext N
      simp
    rw [heq]
    exact Finset.measurable_prod _ fun i _ => (measurable_extProb (C i)).comp ((Measure.measurable_coe (hD i)).comp hI)
  · intro t htm ih
    have heq : (fun f => pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' tᶜ)) =
        fun f => 1 - pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' t) := by
      funext f
      rw [preimage_compl, prob_compl_eq_one_sub (hc htm)]
    rw [heq]
    exact measurable_const.sub ih
  · intro g hdisj hgm ih
    have heq : (fun f => pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' ⋃ n, g n)) =
        fun f => ∑' n, pppLaw (I f) ((fun (N : Config X) (i : ι) => N (D i)) ⁻¹' g n) := by
      funext f
      rw [preimage_iUnion, measure_iUnion (fun a b hab => (hdisj hab).preimage _) fun n => hc (hgm n)]
    rw [heq]
    exact Measurable.tsum ih

/-- Cylinders: counts on a finite family of arbitrary measurable sets, through the atoms of the family. -/
lemma measurable_pppLaw_family (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) {S : Set (ι → ℝ≥0∞)} (hS : MeasurableSet S) :
    Measurable fun f => pppLaw (I f) ((fun (N : Config X) (i : ι) => N (A i)) ⁻¹' S) := by
  classical
  let D : Pattern ι → Set X := fun s => atom A s.1
  have hD : ∀ s, MeasurableSet (D s) := fun s => measurableSet_atom A hA s.1
  have hd : Pairwise (Function.onFun Disjoint D) := fun s t hst => disjoint_atom A fun e => hst (Subtype.ext e)
  let ψ : (Pattern ι → ℝ≥0∞) → ι → ℝ≥0∞ := fun v i => ∑ s ∈ (Finset.univ.filter fun s : Pattern ι => s.1 i = true), v s
  have hψ : Measurable ψ := measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun s _ => measurable_pi_apply s
  have hset : (fun (N : Config X) (i : ι) => N (A i)) ⁻¹' S = (fun (N : Config X) (s : Pattern ι) => N (D s)) ⁻¹' (ψ ⁻¹' S) := by
    ext N
    have : (fun i => N (A i)) = ψ fun s => N (D s) := by
      funext i
      exact apply_eq_sum_atom A hA N i
    simp only [mem_preimage, this]
  rw [hset]
  exact measurable_pppLaw_counts hI hσ D hD hd (hψ hS)

/-- **`M ↦ pppLaw M` is measurable**, on σ-finite intensities (ARCHITECTURE §3.3, item 9). -/
theorem measurable_pppLaw_apply {B : Set (Config X)} (hB : MeasurableSet B) (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) :
    Measurable fun f => pppLaw (I f) B := by
  have hprob : ∀ f, IsProbabilityMeasure (pppLaw (I f)) := fun f => (isPoissonLaw_pppLaw (I f)).prob
  let 𝓐 := {s : Set X // MeasurableSet s}
  let φ : Config X → 𝓐 → ℝ≥0∞ := fun N s => N s.1
  have hφ : Measurable φ := measurable_pi_iff.2 fun s => Measure.measurable_coe s.2
  have hgen : (inferInstance : MeasurableSpace (Config X)) ≤ MeasurableSpace.comap φ inferInstance := by
    refine iSup_le fun s => iSup_le fun hs => ?_
    rw [← measurable_iff_comap_le]
    let _ : MeasurableSpace (Config X) := MeasurableSpace.comap φ inferInstance
    exact (measurable_pi_apply (⟨s, hs⟩ : 𝓐)).comp (comap_measurable φ)
  obtain ⟨E, hE, rfl⟩ := hgen B hB
  clear hB
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => Measurable fun f => pppLaw (I f) (φ ⁻¹' E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_ E hE
  · intro t ht
    obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).1 ht
    exact measurable_pppLaw_family hI hσ (fun i : J => i.1.1) (fun i => i.1.2) hS
  · intro t htm ih
    have hm : MeasurableSet (φ ⁻¹' t) := hφ htm
    have heq : (fun f => pppLaw (I f) (φ ⁻¹' tᶜ)) = fun f => 1 - pppLaw (I f) (φ ⁻¹' t) := by
      funext f
      rw [preimage_compl, prob_compl_eq_one_sub hm]
    rw [heq]
    exact measurable_const.sub ih
  · intro g hdisj hgm ih
    have heq : (fun f => pppLaw (I f) (φ ⁻¹' ⋃ n, g n)) = fun f => ∑' n, pppLaw (I f) (φ ⁻¹' g n) := by
      funext f
      rw [preimage_iUnion, measure_iUnion (fun a b hab => (hdisj hab).preimage _) fun n => hφ (hgm n)]
    rw [heq]
    exact Measurable.tsum ih

/-- The Poisson kernel. -/
noncomputable def pppKernel (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) : Kernel F (Config X) where
  toFun f := pppLaw (I f)
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hB => measurable_pppLaw_apply hB hI hσ

instance isMarkovKernel_pppKernel (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) : IsMarkovKernel (pppKernel hI hσ) :=
  ⟨fun f => (isPoissonLaw_pppLaw (I f)).prob⟩

end KernelProof

end GMCTilings.Poisson
