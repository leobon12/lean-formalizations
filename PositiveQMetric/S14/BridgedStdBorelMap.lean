import PositiveQMetric.S14.BridgedSrcPinId

/-!
# PR-SV-14 round 7: pushforwards from standard Borel spaces see every set

For a finite measure `P` on a standard Borel space `Ω` and a measurable `f : Ω → X` whose graph
`{(x, ω) | x = f ω}` is measurable, the pushforward measure of **every** set (measurable or not)
is the outer measure of its preimage:

  `(P.map f) S = P (f ⁻¹' S)`  (`map_apply_eq_of_measurableGraph`).

Proof: disintegrate `ρ = law of (f ω, ω)` along its first coordinate (`Measure.condKernel`). A
measurable hull `N` of `f⁻¹ S` gives the measurable set `U = (univ ×ˢ N) ∪ graphᶜ ⊇ S ×ˢ univ`
of `ρ`-measure `P N`, and `T = {x | 1 ≤ κ x (U_x)} ⊇ S` is measurable with
`(P.map f) T ≤ ∫ κ x (U_x) = ρ U`.

Consequences, with no measurability of the events involved:
* `ae_map_of_ae_measurableGraph`: almost sure properties of `f ω` pass to the law `P.map f`;
* `fullMixed_map_of_measurableGraph`: SV-14.14's event bound passes from `P` to the law;
* `measurableSet_graph_distribution`: random distributions have measurable graphs (countably many
  generating pairings).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- **Pushforwards from a standard Borel space see every set.** -/
theorem map_apply_le_of_measurableGraph {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → X}
    (hf : Measurable f) (hgraph : MeasurableSet {q : X × Ω | q.1 = f q.2}) (S : Set X) :
    P.map f S ≤ P (f ⁻¹' S) := by
  set g : Ω → X × Ω := fun ω => (f ω, ω) with hgdef
  have hg : Measurable g := hf.prodMk measurable_id
  set ρ : Measure (X × Ω) := P.map g with hρdef
  have hfst : ρ.fst = P.map f := Measure.fst_map_prodMk hf measurable_id
  set N := toMeasurable P (f ⁻¹' S) with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  set U : Set (X × Ω) := (univ ×ˢ N) ∪ {q : X × Ω | q.1 = f q.2}ᶜ with hUdef
  have hU : MeasurableSet U := (MeasurableSet.univ.prod hN).union hgraph.compl
  have hρU : ρ U = P N := by
    rw [hρdef, Measure.map_apply hg hU]
    congr 1
    ext ω
    simp [U, g]
  set κ := ρ.condKernel
  have hdis : ρ.fst ⊗ₘ κ = ρ := Measure.disintegrate ρ κ
  set T : Set X := {x | 1 ≤ κ x (Prod.mk x ⁻¹' U)} with hTdef
  have hT : MeasurableSet T :=
    measurableSet_le measurable_const (Kernel.measurable_kernel_prodMk_left hU)
  have hST : S ⊆ T := by
    intro x hx
    have huniv : Prod.mk x ⁻¹' U = univ := by
      ext ω
      simp only [mem_preimage, mem_univ, iff_true, U, mem_union, mem_prod, mem_compl_iff,
        mem_ofPred_eq, true_and]
      by_cases hxf : x = f ω
      · left
        exact subset_toMeasurable P _ (show f ω ∈ S from hxf ▸ hx)
      · right
        exact hxf
    show 1 ≤ κ x (Prod.mk x ⁻¹' U)
    rw [huniv, measure_univ]
  calc P.map f S ≤ P.map f T := measure_mono hST
    _ = ρ.fst T := by rw [hfst]
    _ = ∫⁻ x, T.indicator 1 x ∂ρ.fst := (lintegral_indicator_one hT).symm
    _ ≤ ∫⁻ x, κ x (Prod.mk x ⁻¹' U) ∂ρ.fst := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ T
        · rw [indicator_of_mem hx]
          exact hx
        · rw [indicator_of_notMem hx]
          exact bot_le
    _ = (ρ.fst ⊗ₘ κ) U := (Measure.compProd_apply hU).symm
    _ = ρ U := by rw [hdis]
    _ = P (f ⁻¹' S) := by rw [hρU, hNdef, measure_toMeasurable]

theorem map_apply_eq_of_measurableGraph {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → X}
    (hf : Measurable f) (hgraph : MeasurableSet {q : X × Ω | q.1 = f q.2}) (S : Set X) :
    P.map f S = P (f ⁻¹' S) :=
  le_antisymm (map_apply_le_of_measurableGraph P hf hgraph S) (Measure.le_map_apply
    hf.aemeasurable S)

/-- Almost sure properties of `f ω` hold almost surely under the law `P.map f`, with no
measurability of the property. -/
theorem ae_map_of_ae_measurableGraph {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → X}
    (hf : Measurable f) (hgraph : MeasurableSet {q : X × Ω | q.1 = f q.2}) {Q : X → Prop}
    (h : ∀ᵐ ω ∂P, Q (f ω)) : ∀ᵐ x ∂P.map f, Q x := by
  rw [ae_iff, map_apply_eq_of_measurableGraph P hf hgraph]
  exact ae_iff.mp h

/-- Random distributions have measurable graphs. -/
theorem measurableSet_graph_distribution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Distribution d} (hf : Measurable f) :
    MeasurableSet {q : Distribution d × Ω | q.1 = f q.2} := by
  have hSeq : {q : Distribution d × Ω | q.1 = f q.2} = ⋂ j : ℕ × ℕ,
      {q : Distribution d × Ω | q.1 (HigherDimLQGMetric.distGen ⊤ j) =
        f q.2 (HigherDimLQGMetric.distGen ⊤ j)} := by
    ext q
    rw [mem_iInter]
    constructor
    · intro h j
      show q.1 (HigherDimLQGMetric.distGen ⊤ j) = f q.2 (HigherDimLQGMetric.distGen ⊤ j)
      have h' : q.1 = f q.2 := h
      rw [h']
    · intro h
      exact HigherDimLQGMetric.injective_distOn_pairings ⊤ (funext h)
  rw [hSeq]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    ((HigherDimLQGMetric.measurable_distOn_apply _).comp measurable_fst)
    ((HigherDimLQGMetric.measurable_distOn_apply _).comp (hf.comp measurable_snd))

/-- **SV-14.14's event bound passes to the law**, with no measurability of the success events. -/
theorem fullMixed_map_of_measurableGraph {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → X}
    (hf : Measurable f) (hgraph : MeasurableSet {q : X × Ω | q.1 = f q.2}) {d : ℕ}
    {A : (Fin d → ℝ) → ℝ → Prop} {D E : X → LSCMetric (Fin d → ℝ)} {R : ℝ → ℝ}
    (h : FullMixedEventBoundOn A P (fun ω => D (f ω)) (fun ω => E (f ω)) R) :
    FullMixedEventBoundOn A (P.map f) D E R := by
  intro ε p₀ hε hp₀
  obtain ⟨K, hK, hev⟩ := h ε p₀ hε hp₀
  refine ⟨K, hK, fun z r hA hr => ?_⟩
  obtain ⟨ev, hP, hS⟩ := hev z r hA hr
  refine ⟨{x | MixedSuccess (D x).toExtMetric (E x).toExtMetric ε (K * R r) 3 z r}, ?_,
    fun x hx => hx⟩
  rw [map_apply_eq_of_measurableGraph P hf hgraph]
  refine le_trans (measure_mono fun ω hω => ?_) hP
  intro hωev
  exact hω (hS ω hωev)

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.map_apply_eq_of_measurableGraph
#print axioms PositiveQMetric.S14.ae_map_of_ae_measurableGraph
#print axioms PositiveQMetric.S14.fullMixed_map_of_measurableGraph
