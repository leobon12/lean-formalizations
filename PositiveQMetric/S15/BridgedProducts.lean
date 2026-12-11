import PositiveQMetric.S15.CellAssembly
import PositiveQMetric.S12.BridgedLFPPProbability
import PositiveQMetric.S12.FineConditionalIndependence

/-!
# Proposition 12.17 in the form consumed by Proposition 13.10 (SV-15.3)

§§12.5–12.8 proved SV-12.17 as conditional independence given a σ-field
(`intrinsic_iCondIndepFun_of_ae_continuous`, `iCondIndepFun_of_antitone_limit`),
conditional on the finite-stage products `hstage` (SV-12.16). Proposition 13.10
consumes it after disintegration: for almost every noise value `w`, the codes are
independent under the regular conditional law `κ w`
(`DisjointOpenConditionalProductInput`). This file proves the passage.

* `ae_iIndepFun_of_kernel_iIndepFun`: for a countable family of codes with
  countably generated targets, kernel independence `Kernel.iIndepFun g κ ν` is the
  same as independence under `ν`-a.e. fiber `κ w` (a countable generating π-system
  of finite intersections swaps `∀ sets` and `∀ᵐ w`).
* `kernel_iIndepFun_condDistrib_of_iCondIndepFun`: conditional independence given
  `σ(W)` of codes `g i ∘ X` is kernel independence of `g` under `condDistrib X W μ`.
* `ae_iIndepFun_of_iCondIndepFun_comap`: hence a.e. fiber independence under any
  kernel `κ` with `law(W, X) = law(W) ⊗ κ`.
* `disjointOpenConditionalProductInput_of_stages`: S15's input
  `DisjointOpenConditionalProductInput` from S12's finite-stage hypothesis
  (`StageConditionalProductInput`: finitely many bounded open buffers with
  pairwise disjoint closures have conditionally independent intrinsic codes
  given `σ(W)`), measurability of bounded intrinsic codes (A.2) and fiberwise
  continuity of the metric points (Prop. 12.7). The passage from the stages to
  arbitrary disjoint open sets is S12's antitone limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

/-! ### A countable generating π-system -/

/-- Finite intersections of the countable generating family. -/
def finInterGen (β : Type*) [MeasurableSpace β] [CountablyGenerated β] : Set (Set β) :=
  sInter '' {T | T.Finite ∧ T ⊆ countableGeneratingSet β}

theorem countable_finInterGen (β : Type*) [MeasurableSpace β] [CountablyGenerated β] :
    (finInterGen β).Countable :=
  (countable_ofPred_finite_subset countable_countableGeneratingSet).image _

theorem isPiSystem_finInterGen (β : Type*) [MeasurableSpace β] [CountablyGenerated β] :
    IsPiSystem (finInterGen β) := by
  rintro _ ⟨T₁, ⟨f₁, h₁⟩, rfl⟩ _ ⟨T₂, ⟨f₂, h₂⟩, rfl⟩ _
  exact ⟨T₁ ∪ T₂, ⟨f₁.union f₂, union_subset h₁ h₂⟩, sInter_union T₁ T₂⟩

theorem univ_mem_finInterGen (β : Type*) [MeasurableSpace β] [CountablyGenerated β] :
    univ ∈ finInterGen β :=
  ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩

theorem measurableSet_of_mem_finInterGen {β : Type*} [MeasurableSpace β] [CountablyGenerated β]
    {t : Set β} (ht : t ∈ finInterGen β) : MeasurableSet t := by
  obtain ⟨T, ⟨hf, hT⟩, rfl⟩ := ht
  exact MeasurableSet.sInter hf.countable fun s hs => measurableSet_countableGeneratingSet (hT hs)

theorem generateFrom_finInterGen (β : Type*) [mβ : MeasurableSpace β] [CountablyGenerated β] :
    generateFrom (finInterGen β) = mβ := by
  apply le_antisymm
  · exact generateFrom_le fun t ht => measurableSet_of_mem_finInterGen ht
  · calc mβ = generateFrom (countableGeneratingSet β) := generateFrom_countableGeneratingSet.symm
      _ ≤ generateFrom (finInterGen β) := generateFrom_mono fun t ht =>
          ⟨{t}, ⟨finite_singleton t, singleton_subset_iff.mpr ht⟩, sInter_singleton t⟩

/-! ### Kernel independence and fiberwise independence -/

/-- **Fiberwise independence.** For countably many codes with countably generated
targets, kernel independence holds iff independence holds under almost every fiber. -/
theorem ae_iIndepFun_of_kernel_iIndepFun {S M ι β : Type*} [MeasurableSpace S]
    [MeasurableSpace M] [Countable ι] [MeasurableSpace β] [CountablyGenerated β]
    {ν : Measure S} {κ : Kernel S M} (g : ι → M → β) (hg : ∀ i, Measurable (g i))
    (h : Kernel.iIndepFun g κ ν) : ∀ᵐ w ∂ν, iIndepFun g (κ w) := by
  classical
  obtain ⟨e, he⟩ := (countable_finInterGen β).exists_eq_range ⟨univ, univ_mem_finInterGen β⟩
  have hemeas : ∀ n, MeasurableSet (e n) := fun n =>
    measurableSet_of_mem_finInterGen (he ▸ mem_range_self n)
  -- one countable family of identities
  let A : (s : Finset ι) → (s → ℕ) → ι → Set β := fun s t i =>
    if hi : i ∈ s then e (t ⟨i, hi⟩) else univ
  have hkey : ∀ (s : Finset ι) (t : s → ℕ), ∀ᵐ w ∂ν,
      κ w (⋂ i ∈ s, g i ⁻¹' A s t i) = ∏ i ∈ s, κ w (g i ⁻¹' A s t i) := by
    intro s t
    refine ((Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul _ _).mp h) s (fun i hi => ?_)
    simp only [A, hi, ↓reduceDIte]
    exact hemeas _
  have hall : ∀ᵐ w ∂ν, ∀ (s : Finset ι) (t : s → ℕ),
      κ w (⋂ i ∈ s, g i ⁻¹' A s t i) = ∏ i ∈ s, κ w (g i ⁻¹' A s t i) :=
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun t => hkey s t
  filter_upwards [hall] with w hw
  rw [iIndepFun_iff_iIndep]
  refine iIndepSets.iIndep (m := fun i => MeasurableSpace.comap (g i) inferInstance)
    (fun i => (hg i).comap_le) (fun i => {s | ∃ t ∈ finInterGen β, g i ⁻¹' t = s})
    (fun i => (isPiSystem_finInterGen β).comap (g i))
    (fun i => (congrArg (MeasurableSpace.comap (g i)) (generateFrom_finInterGen β).symm).trans
      comap_generateFrom) ?_
  rw [iIndepSets_iff]
  intro s f hf
  have hex : ∀ i : s, ∃ n, g i ⁻¹' e n = f i := by
    intro i
    obtain ⟨t, ht, hft⟩ := hf i i.2
    rw [he] at ht
    obtain ⟨n, rfl⟩ := ht
    exact ⟨n, hft⟩
  choose t ht using hex
  have hA : ∀ i ∈ s, g i ⁻¹' A s t i = f i := by
    intro i hi
    simp only [A, hi, ↓reduceDIte]
    exact ht ⟨i, hi⟩
  have h1 : (⋂ i ∈ s, f i) = ⋂ i ∈ s, g i ⁻¹' A s t i :=
    iInter₂_congr fun i hi => (hA i hi).symm
  rw [h1, hw s t]
  exact Finset.prod_congr rfl fun i hi => by rw [hA i hi]

/-- Kernel independence over a countable index set follows from kernel
independence of every finite subfamily. -/
theorem kernel_iIndepFun_of_finset {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i} {κ : Kernel α Ω}
    {μ : Measure α} (h : ∀ s : Finset ι, Kernel.iIndepFun (fun i : s => f i) κ μ) :
    Kernel.iIndepFun f κ μ := by
  classical
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 := ((Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul _ _).mp (h S)) Finset.univ
    (sets := fun i : S => sets i) (fun i _ => hsets i i.2)
  filter_upwards [h1] with a ha
  have e1 : (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ i ∈ (Finset.univ : Finset S), f i ⁻¹' sets i := by
    ext x
    simp only [mem_iInter, mem_preimage, Finset.mem_univ, forall_const, Subtype.forall]
  have e2 : (∏ i ∈ S, κ a (f i ⁻¹' sets i)) =
      ∏ i ∈ (Finset.univ : Finset S), κ a (f i ⁻¹' sets i) :=
    (Finset.prod_coe_sort S fun i => κ a (f i ⁻¹' sets i)).symm
  rw [e1, e2]
  exact ha

/-- **Conditional independence given `σ(W)` is kernel independence under the
regular conditional law.** -/
theorem kernel_iIndepFun_condDistrib_of_iCondIndepFun {Ω S M ι : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [mS : MeasurableSpace S]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] {W : Ω → S} (hW : Measurable W) {X : Ω → M}
    (hX : Measurable X) (g : ∀ i, M → β i) (hg : ∀ i, Measurable (g i))
    (h : iCondIndepFun (MeasurableSpace.comap W mS) hW.comap_le (fun i ω => g i (X ω)) μ) :
    Kernel.iIndepFun g (condDistrib X W μ) (μ.map W) := by
  rw [Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  have hB : MeasurableSet (⋂ i ∈ s, g i ⁻¹' A i) :=
    Finset.measurableSet_biInter s fun i hi => hg i (hA i hi)
  have hBi : ∀ i ∈ s, MeasurableSet (g i ⁻¹' A i) := fun i hi => hg i (hA i hi)
  have h0 := ((Kernel.iIndepFun_iff_measure_inter_preimage_eq_mul _ _).mp h) s hA
  have h1 := ae_of_ae_trim hW.comap_le h0
  have h2 := condDistrib_apply_ae_eq_condExpKernel_map (μ := μ) hX hW hB
  have h3 : ∀ᵐ a ∂μ, ∀ i ∈ s, condDistrib X W μ (W a) (g i ⁻¹' A i) =
      (condExpKernel μ (MeasurableSpace.comap W mS)).map X a (g i ⁻¹' A i) :=
    (eventually_all_finset s).mpr fun i hi =>
      condDistrib_apply_ae_eq_condExpKernel_map (μ := μ) hX hW (hBi i hi)
  have hset : MeasurableSet {w | condDistrib X W μ w (⋂ i ∈ s, g i ⁻¹' A i) =
      ∏ i ∈ s, condDistrib X W μ w (g i ⁻¹' A i)} :=
    measurableSet_eq_fun (Kernel.measurable_coe _ hB)
      (Finset.measurable_prod s fun i hi => Kernel.measurable_coe _ (hBi i hi))
  rw [ae_map_iff hW.aemeasurable hset]
  filter_upwards [h1, h2, h3] with a ha1 ha2 ha3
  rw [ha2, Kernel.map_apply' _ hX _ hB, Finset.prod_congr rfl fun i hi => ha3 i hi,
    Finset.prod_congr rfl fun i hi =>
      Kernel.map_apply' (condExpKernel μ (MeasurableSpace.comap W mS)) hX a (hBi i hi),
    preimage_iInter₂]
  exact ha1

/-- **Disintegrated form.** If `law(W, X) = law(W) ⊗ κ`, conditional independence
given `σ(W)` of countably many codes `g i ∘ X` with countably generated targets gives
independence of the codes `g i` under almost every fiber `κ w`. -/
theorem ae_iIndepFun_of_iCondIndepFun_comap {Ω S M ι β : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [mS : MeasurableSpace S]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Countable ι]
    [MeasurableSpace β] [CountablyGenerated β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {W : Ω → S} (hW : Measurable W) {X : Ω → M}
    (hX : Measurable X) (κ : Kernel S M) [IsFiniteKernel κ]
    (hjoint : μ.map (fun ω => (W ω, X ω)) = μ.map W ⊗ₘ κ)
    (g : ι → M → β) (hg : ∀ i, Measurable (g i))
    (h : iCondIndepFun (MeasurableSpace.comap W mS) hW.comap_le (fun i ω => g i (X ω)) μ) :
    ∀ᵐ w ∂μ.map W, iIndepFun g (κ w) := by
  have hk := ae_iIndepFun_of_kernel_iIndepFun g hg
    (kernel_iIndepFun_condDistrib_of_iCondIndepFun μ hW hX g hg h)
  have heq := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hW hX hjoint
  filter_upwards [hk, heq] with w hw hweq
  rwa [hweq] at hw

/-! ### From S12's finite stages to S15's disjoint-open product input -/

variable {d : ℕ}

/-- The intrinsic rational code of S12 is the actual internal distance of S15. -/
theorem intrinsicRationalArray_eq_internalEDist (D : ExtMetric (Space d)) (U : Set (Space d))
    (pq : (Fin d → ℚ) × (Fin d → ℚ)) :
    S12.Backward.intrinsicRationalArray D U pq =
      LQGMetric.MetricGeometry.internalEDist (D.pt '' U) (D.pt (HigherDimLFPP.ratPt pq.1))
        (D.pt (HigherDimLFPP.ratPt pq.2)) := by
  have htop : ∀ {x y : Space d}, (x ∉ U ∨ y ∉ U) →
      LQGMetric.MetricGeometry.internalEDist (D.pt '' U) (D.pt x) (D.pt y) = ⊤ := by
    intro x y hxy
    refine eq_top_iff.mpr (le_iInf fun γ => ?_)
    exfalso
    rcases hxy with hx | hy
    · obtain ⟨z, hz, hzx⟩ := γ.2 0
      rw [γ.1.source] at hzx
      have hzx' : z = x := by simpa using congrArg D.val hzx
      exact hx (hzx' ▸ hz)
    · obtain ⟨z, hz, hzy⟩ := γ.2 1
      rw [γ.1.target] at hzy
      have hzy' : z = y := by simpa using congrArg D.val hzy
      exact hy (hzy' ▸ hz)
  unfold S12.Backward.intrinsicRationalArray
  by_cases hp : HigherDimLFPP.ratPt pq.1 ∈ U
  · by_cases hq : HigherDimLFPP.ratPt pq.2 ∈ U
    · rw [iInf_pos hp, iInf_pos hq]
      rfl
    · rw [iInf_pos hp, iInf_neg hq, htop (Or.inr hq)]
  · rw [iInf_neg hp, htop (Or.inl hp)]

/-- **S12's remaining hypothesis of SV-12.17** (the finite-stage products, `hstage`;
SV-12.16 via `stage_iCondIndepFun_of_fine_blocks`), on a probability space carrying the
white noise `W` and the metric code `X`: finitely many bounded open buffers with pairwise
disjoint closures (hence positively separated, `positive_separation_of_disjoint_open`)
have conditionally independent intrinsic codes given `σ(W)`. -/
def StageConditionalProductInput {Ω S M : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [mS : MeasurableSpace S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Ω → S) (hW : Measurable W) (X : Ω → M) (code : M → ExtMetric (Space d)) : Prop :=
  ∀ (ι : Type) [Fintype ι] (V : ι → Set (Space d)), (∀ i, IsOpen (V i)) →
    (∀ i, Bornology.IsBounded (V i)) →
    Pairwise (Function.onFun Disjoint fun i => closure (V i)) →
    iCondIndepFun (MeasurableSpace.comap W mS) hW.comap_le
      (fun i ω => S12.Backward.intrinsicRationalArray (code (X ω)) (V i)) μ

/-- The `k`-th buffer of an open set: points of norm `< k` at extended distance
`> (k+1)⁻¹` from the complement. -/
def stageBuffer (U : Set (Space d)) (k : ℕ) : Set (Space d) :=
  {x | ‖x‖ < k ∧ ((k : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist x Uᶜ}

theorem isOpen_stageBuffer (U : Set (Space d)) (k : ℕ) : IsOpen (stageBuffer U k) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Metric.continuous_infEDist)

theorem isBounded_stageBuffer (U : Set (Space d)) (k : ℕ) :
    Bornology.IsBounded (stageBuffer U k) :=
  (Metric.isBounded_ball (x := (0 : Space d)) (r := k)).subset fun _ hx =>
    mem_ball_zero_iff.mpr hx.1

theorem closure_stageBuffer_subset (U : Set (Space d)) (k : ℕ) :
    closure (stageBuffer U k) ⊆ U := by
  have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.mpr (by simp)
  have hcl : closure (stageBuffer U k) ⊆ {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Uᶜ} :=
    closure_minimal (fun x hx => hx.2.le) (isClosed_le continuous_const Metric.continuous_infEDist)
  intro x hx
  by_contra hxU
  have h0 : Metric.infEDist x Uᶜ = 0 := Metric.infEDist_zero_of_mem hxU
  have h1 := hcl hx
  simp only [mem_ofPred_eq, h0] at h1
  exact (lt_irrefl _ (hpos.trans_le h1))

theorem monotone_stageBuffer (U : Set (Space d)) : Monotone (stageBuffer U) := by
  intro k k' hkk' x hx
  refine ⟨hx.1.trans_le (by exact_mod_cast hkk'), lt_of_le_of_lt ?_ hx.2⟩
  have hk : (k : ℝ≥0∞) + 1 ≤ k' + 1 := by gcongr
  exact ENNReal.inv_le_inv.mpr hk

theorem iUnion_stageBuffer {U : Set (Space d)} (hU : IsOpen U) : ⋃ k, stageBuffer U k = U := by
  apply Subset.antisymm
  · exact iUnion_subset fun k => subset_closure.trans (closure_stageBuffer_subset U k)
  · intro x hx
    have hpos : 0 < Metric.infEDist x Uᶜ := by
      rw [Metric.infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
      exact fun h => h hx
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.mpr ⟨max n m, ?_, lt_of_le_of_lt ?_ hn⟩
    · exact hm.trans_le (by exact_mod_cast le_max_right n m)
    · exact ENNReal.inv_le_inv.mpr ((Nat.cast_le.mpr (le_max_left n m)).trans le_self_add)

/-- **SV-12.17 discharged into S15's form.** If `law(W, X) = law(W) ⊗ κ`, S12's
finite-stage products given `σ(W)`, measurability of bounded intrinsic codes (A.2) and
fiberwise continuity of the metric points (Prop. 12.7) give S15's
`DisjointOpenConditionalProductInput` for `law(W)` and `κ`. -/
theorem disjointOpenConditionalProductInput_of_stages {Ω S M : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [mS : MeasurableSpace S]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    (μ : Measure Ω) [IsFiniteMeasure μ] {W : Ω → S} (hW : Measurable W) {X : Ω → M}
    (hX : Measurable X) (κ : Kernel S M) [IsFiniteKernel κ]
    (hjoint : μ.map (fun ω => (W ω, X ω)) = μ.map W ⊗ₘ κ)
    (code : M → ExtMetric (Space d))
    (hmeas : ∀ V : Set (Space d), IsOpen V → Bornology.IsBounded V →
      Measurable fun m => S12.Backward.intrinsicRationalArray (code m) V)
    (hcont : ∀ᵐ w ∂μ.map W, ∀ᵐ m ∂κ w, Continuous (code m).val)
    (hstage : StageConditionalProductInput μ W hW X code) :
    DisjointOpenConditionalProductInput (μ.map W) κ code := by
  intro ι _ U hUo hUd
  let V : ι → ℕ → Set (Space d) := fun i k => stageBuffer (U i) k
  have hVopen : ∀ i k, IsOpen (V i k) := fun i k => isOpen_stageBuffer (U i) k
  have hVb : ∀ i k, Bornology.IsBounded (V i k) := fun i k => isBounded_stageBuffer (U i) k
  have hVmono : ∀ i, Monotone (V i) := fun i => monotone_stageBuffer (U i)
  have hVU : ∀ i, ⋃ k, V i k = U i := fun i => iUnion_stageBuffer (hUo i)
  have hVd : ∀ k, Pairwise (Function.onFun Disjoint fun i => closure (V i k)) :=
    fun k i j hij => (hUd hij).mono (closure_stageBuffer_subset (U i) k)
      (closure_stageBuffer_subset (U j) k)
  have hVm : ∀ i k, Measurable fun m => S12.Backward.intrinsicRationalArray (code m) (V i k) :=
    fun i k => hmeas _ (hVopen i k) (hVb i k)
  -- finite-stage products over the countable family
  have hk : ∀ k, iCondIndepFun (MeasurableSpace.comap W mS) hW.comap_le
      (fun i ω => S12.Backward.intrinsicRationalArray (code (X ω)) (V i k)) μ := by
    intro k
    exact @kernel_iIndepFun_of_finset Ω Ω ι (MeasurableSpace.comap W mS) mΩ _ _ _ _ _
      fun s => hstage s (fun i => V i k) (fun i => hVopen i k) (fun i => hVb i k)
        fun i j hij => hVd k (Subtype.coe_injective.ne hij)
  -- S12's antitone limit
  let g : ι → M → (Fin d → ℚ) × (Fin d → ℚ) → ℝ≥0∞ := fun i m c =>
    ⨅ k, S12.Backward.intrinsicRationalArray (code m) (V i k) c
  have hgm : ∀ i, Measurable (g i) := fun i =>
    measurable_iInf_intrinsic_stage code V hVm i
  have hanti : ∀ i ω c, Antitone fun k =>
      S12.Backward.intrinsicRationalArray (code (X ω)) (V i k) c :=
    fun i ω c k k' hkk' => intrinsicRationalArray_anti (code (X ω)) (hVmono i hkk') c
  have hind : iCondIndepFun (MeasurableSpace.comap W mS) hW.comap_le
      (fun i ω => g i (X ω)) μ :=
    @iCondIndepFun_of_antitone_limit Ω ι _ mΩ _ _ μ _
      (fun k i ω => S12.Backward.intrinsicRationalArray (code (X ω)) (V i k))
      (fun i ω => g i (X ω)) (fun k i => (hVm i k).comp hX) (fun i => (hgm i).comp hX)
      hanti (fun i ω c => tendsto_atTop_iInf (hanti i ω c))
      (MeasurableSpace.comap W mS) hW.comap_le hk
  -- disintegration
  have hfib := ae_iIndepFun_of_iCondIndepFun_comap μ hW hX κ hjoint g hgm hind
  filter_upwards [hfib, hcont] with w hw hc
  refine (iIndepFun_congr fun i => ?_).mp hw
  filter_upwards [hc] with m hm
  funext pq
  rw [← intrinsicRationalArray_eq_internalEDist]
  exact (intrinsicRationalArray_eq_iInf_exhaustion (code m) hm (V i) (hVopen i) (hVmono i)
    (hVU i) pq).symm

/-- **SV-12.17 on the disintegrated noise–metric coupling.** For a noise law `lawW` and a
Markov kernel `κ` (the regular conditional law of the metric code given the noise), S12's
finite-stage products on `lawW ⊗ κ` given the noise coordinate, measurability of bounded
intrinsic codes (A.2) and fiberwise continuity of the metric points (Prop. 12.7) give
S15's `DisjointOpenConditionalProductInput lawW κ`. -/
theorem disjointOpenConditionalProductInput_of_compProd_stages {S M : Type*}
    [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace M] [StandardBorelSpace M]
    [Nonempty M] (lawW : Measure S) [IsProbabilityMeasure lawW] (κ : Kernel S M)
    [IsMarkovKernel κ] (code : M → ExtMetric (Space d))
    (hmeas : ∀ V : Set (Space d), IsOpen V → Bornology.IsBounded V →
      Measurable fun m => S12.Backward.intrinsicRationalArray (code m) V)
    (hcont : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, Continuous (code m).val)
    (hstage : StageConditionalProductInput (lawW ⊗ₘ κ) Prod.fst measurable_fst Prod.snd code) :
    DisjointOpenConditionalProductInput lawW κ code := by
  have hfst : (lawW ⊗ₘ κ).map Prod.fst = lawW := Measure.fst_compProd lawW κ
  have hjoint : (lawW ⊗ₘ κ).map (fun x => (x.1, x.2)) = (lawW ⊗ₘ κ).map Prod.fst ⊗ₘ κ := by
    rw [hfst]
    exact Measure.map_id
  have h := disjointOpenConditionalProductInput_of_stages (lawW ⊗ₘ κ) measurable_fst
    measurable_snd κ hjoint code hmeas (by rwa [hfst]) hstage
  rwa [hfst] at h

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.ae_iIndepFun_of_kernel_iIndepFun
#print axioms PositiveQMetric.S15.kernel_iIndepFun_condDistrib_of_iCondIndepFun
#print axioms PositiveQMetric.S15.ae_iIndepFun_of_iCondIndepFun_comap
#print axioms PositiveQMetric.S15.intrinsicRationalArray_eq_internalEDist
#print axioms PositiveQMetric.S15.disjointOpenConditionalProductInput_of_stages
#print axioms PositiveQMetric.S15.disjointOpenConditionalProductInput_of_compProd_stages
