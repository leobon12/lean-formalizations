import PositiveQMetric.S15.BridgedReplicas
import PositiveQMetric.S12.ConditionalBlocks
import PositiveQMetric.Interfaces.I09Close
import PositiveQMetric.S14.BridgedDensity
import PositiveQMetric.S14.BridgedInverse
import PositiveQMetric.S14.BridgedLabels
import PositiveQMetric.S14.Prop138
import PositiveQMetric.S14.CoreInputs
import PositiveQMetric.S14.LowerCharges
import PositiveQMetric.Bridges.F0.CoordinateRealizationCanonical
import PositiveQMetric.Bridges.IndepCanonical
import LQGMetric.Metric.InternalOps

/-!
# SV-14.18 on the conditional-replica space (interface I09's `I09ReplicaDenseInput`)

SV-15.1 (paper text lines 3253–3262): "Take two independent enhanced conditional samples given
`W`. Their common profile has raw ratio one, so Corollary 13.9 gives a deterministic
comparison." The replica space is `law(W) ⊗ (κ ×ₖ κ)` with `κ = condDistrib id W P`
(`S15.replicaLaw`).

## Generic replica facts

* `replica_map_one`, `replica_map_two`: each replica, together with the noise, has the law of
  `(W, sample)` under `P`; `replica_ae_one`, `replica_ae_two`: almost-sure properties of one
  sample hold for each replica; `replica_ae_noise_one/two`: each replica's own noise is the
  shared noise, almost surely.
* `replica_iIndepFun_blocks` (**the two-replica form of Proposition 12.17**): if, under `P`,
  complete blocks `(X_i(W), Y_i)` (local noise and fine block code) are independent, jointly
  independent of the complementary noise `X₀(W)`, and the noise is recovered from
  `(X, X₀)`, then on the replica space the triples `(X_i(w), Y_i(s₁), Y_i(s₂))` are mutually
  independent. The proof identifies the conditional law of the block vector given `W` with
  the product of local kernels (`conditional_product_of_independent_blocks`, SV-12.15), takes
  the product of the two conditionally independent replicas fiberwise, and integrates the
  product of local factors against the independent local noises.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open HigherDimLFPP (Rd)
open HigherDimLFPP.Perc (Zd)

/-! ### Replica marginals -/

section Marginals

variable {S Wsp : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace Wsp] (μ : Measure S) [IsProbabilityMeasure μ] {N : S → Wsp}

/-- The first replica with the noise has the law of `(N, id)` under `μ`. -/
theorem replica_map_one (hN : Measurable N) :
    (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map (fun x => (x.1, x.2.1)) =
      μ.map (fun s => (N s, s)) := by
  have h1 : (fun x : Wsp × (S × S) => (x.1, x.2.1)) = Prod.map id Prod.fst := rfl
  rw [h1, ← Measure.compProd_map measurable_fst]
  have h2 : (condDistrib id N μ ×ₖ condDistrib id N μ).map Prod.fst = condDistrib id N μ := by
    rw [← Kernel.fst_eq]
    exact Kernel.fst_prod _ _
  rw [h2]
  exact compProd_map_condDistrib hN.aemeasurable aemeasurable_id

/-- The second replica with the noise has the law of `(N, id)` under `μ`. -/
theorem replica_map_two (hN : Measurable N) :
    (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map (fun x => (x.1, x.2.2)) =
      μ.map (fun s => (N s, s)) := by
  have h1 : (fun x : Wsp × (S × S) => (x.1, x.2.2)) = Prod.map id Prod.snd := rfl
  rw [h1, ← Measure.compProd_map measurable_snd]
  have h2 : (condDistrib id N μ ×ₖ condDistrib id N μ).map Prod.snd = condDistrib id N μ := by
    rw [← Kernel.snd_eq]
    exact Kernel.snd_prod _ _
  rw [h2]
  exact compProd_map_condDistrib hN.aemeasurable aemeasurable_id

theorem replica_map_snd_one (hN : Measurable N) :
    (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map (fun x => x.2.1) = μ := by
  calc (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map (fun x => x.2.1)
      = ((S15.replicaLaw (μ.map N) (condDistrib id N μ)).map
          (fun x => (x.1, x.2.1))).map Prod.snd := by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
    _ = (μ.map (fun s => (N s, s))).map Prod.snd := by rw [replica_map_one μ hN]
    _ = μ := by
        rw [Measure.map_map (f := fun s => (N s, s)) measurable_snd (by fun_prop)]
        exact Measure.map_id

theorem replica_map_snd_two (hN : Measurable N) :
    (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map (fun x => x.2.2) = μ := by
  calc (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map (fun x => x.2.2)
      = ((S15.replicaLaw (μ.map N) (condDistrib id N μ)).map
          (fun x => (x.1, x.2.2))).map Prod.snd := by
        rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
    _ = (μ.map (fun s => (N s, s))).map Prod.snd := by rw [replica_map_two μ hN]
    _ = μ := by
        rw [Measure.map_map (f := fun s => (N s, s)) measurable_snd (by fun_prop)]
        exact Measure.map_id

theorem replica_map_fst (hN : Measurable N) :
    (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map Prod.fst = μ.map N := by
  calc (S15.replicaLaw (μ.map N) (condDistrib id N μ)).map Prod.fst
      = ((S15.replicaLaw (μ.map N) (condDistrib id N μ)).map
          (fun x => (x.1, x.2.1))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (by fun_prop)]; rfl
    _ = (μ.map (fun s => (N s, s))).map Prod.fst := by rw [replica_map_one μ hN]
    _ = μ.map N := by
        rw [Measure.map_map (f := fun s => (N s, s)) measurable_fst (by fun_prop)]
        rfl

/-- Almost-sure properties of one sample hold for the first replica. -/
theorem replica_ae_one (hN : Measurable N) {Q : S → Prop} (hQ : ∀ᵐ s ∂μ, Q s) :
    ∀ᵐ x ∂S15.replicaLaw (μ.map N) (condDistrib id N μ), Q x.2.1 := by
  refine ae_of_ae_map (f := fun x : Wsp × (S × S) => x.2.1)
    (measurable_fst.comp measurable_snd).aemeasurable ?_
  rw [replica_map_snd_one μ hN]
  exact hQ

/-- Almost-sure properties of one sample hold for the second replica. -/
theorem replica_ae_two (hN : Measurable N) {Q : S → Prop} (hQ : ∀ᵐ s ∂μ, Q s) :
    ∀ᵐ x ∂S15.replicaLaw (μ.map N) (condDistrib id N μ), Q x.2.2 := by
  refine ae_of_ae_map (f := fun x : Wsp × (S × S) => x.2.2)
    (measurable_snd.comp measurable_snd).aemeasurable ?_
  rw [replica_map_snd_two μ hN]
  exact hQ

/-- Almost-sure properties of the noise hold for the shared noise coordinate. -/
theorem replica_ae_fst (hN : Measurable N) {Q : Wsp → Prop} (hQ : ∀ᵐ w ∂μ.map N, Q w) :
    ∀ᵐ x ∂S15.replicaLaw (μ.map N) (condDistrib id N μ), Q x.1 := by
  refine ae_of_ae_map measurable_fst.aemeasurable ?_
  rw [replica_map_fst μ hN]
  exact hQ

/-- Each replica's own noise is the shared noise, almost surely. -/
theorem replica_ae_noise_one [MeasurableEq Wsp]
    (hN : Measurable N) :
    ∀ᵐ x ∂S15.replicaLaw (μ.map N) (condDistrib id N μ), N x.2.1 = x.1 := by
  have hD : MeasurableSet {p : Wsp × S | N p.2 = p.1} :=
    measurableSet_eq_fun (hN.comp measurable_snd) measurable_fst
  have h : ∀ᵐ p ∂μ.map (fun s => (N s, s)), N p.2 = p.1 := by
    rw [ae_map_iff (f := fun s => (N s, s)) (hN.prodMk measurable_id).aemeasurable hD]
    exact ae_of_all _ fun _ => rfl
  rw [← replica_map_one μ hN] at h
  exact ae_of_ae_map (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable h

theorem replica_ae_noise_two [MeasurableEq Wsp]
    (hN : Measurable N) :
    ∀ᵐ x ∂S15.replicaLaw (μ.map N) (condDistrib id N μ), N x.2.2 = x.1 := by
  have hD : MeasurableSet {p : Wsp × S | N p.2 = p.1} :=
    measurableSet_eq_fun (hN.comp measurable_snd) measurable_fst
  have h : ∀ᵐ p ∂μ.map (fun s => (N s, s)), N p.2 = p.1 := by
    rw [ae_map_iff (f := fun s => (N s, s)) (hN.prodMk measurable_id).aemeasurable hD]
    exact ae_of_all _ fun _ => rfl
  rw [← replica_map_two μ hN] at h
  exact ae_of_ae_map (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable h

end Marginals

/-! ### The two-replica form of Proposition 12.17 -/

section Blocks

variable {S Wsp ι Sx T C : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace Wsp] [Fintype ι] [MeasurableSpace Sx] [MeasurableSpace T]
  [StandardBorelSpace T] [Nonempty T] [MeasurableSpace C]

/-- **SV-12.15 given the noise itself.** If complete blocks `(X_i(N), Y_i)` are independent and
jointly independent of the complementary noise `X₀(N)`, and the noise is recovered from
`(X, X₀)`, then the conditional law of the block vector given `N` is, almost surely, the product
of the local kernels `condDistrib (Y i) (X i ∘ N) μ` evaluated at the local noise. -/
theorem condDistrib_blocks_eq_pi (μ : Measure S) [IsProbabilityMeasure μ] {N : S → Wsp}
    (hN : Measurable N) {X : ι → Wsp → Sx} (hX : ∀ i, Measurable (X i))
    {X₀ : Wsp → C} (hX₀ : Measurable X₀) {Ψ : (ι → Sx) × C → Wsp} (hΨ : Measurable Ψ)
    (hΨN : ∀ᵐ s ∂μ, Ψ ((fun i => X i (N s)), X₀ (N s)) = N s)
    {Y : ι → S → T} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i s => (X i (N s), Y i s)) μ)
    (hind₀ : IndepFun (fun s => ((fun i => X i (N s)), (fun i => Y i s)))
      (fun s => X₀ (N s)) μ) :
    ∀ᵐ w ∂μ.map N, (condDistrib id N μ w).map (fun s i => Y i s) =
      Measure.pi (fun i => condDistrib (Y i) (fun s => X i (N s)) μ (X i w)) := by
  classical
  let π : Wsp → (ι → Sx) × C := fun w => ((fun i => X i w), X₀ w)
  have hπ : Measurable π := (measurable_pi_iff.mpr hX).prodMk hX₀
  let Yv : S → (ι → T) := fun s i => Y i s
  have hYv : Measurable Yv := measurable_pi_iff.mpr hY
  have ha := conditional_product_of_independent_blocks μ (X := fun i s => X i (N s)) (Y := Y)
    (X₀ := fun s => X₀ (N s)) (fun i => (hX i).comp hN) hY (hX₀.comp hN) hind hind₀
  let K' : Kernel ((ι → Sx) × C) (ι → T) := condDistrib Yv (π ∘ N) μ
  have hπN : Measurable (π ∘ N) := hπ.comp hN
  -- the law of `(N, Yv)` disintegrates along `K' ∘ π`
  have hlaw : μ.map (fun s => (N s, Yv s)) = μ.map N ⊗ₘ (K'.comap π hπ) := by
    have e1 : μ.map (fun s => (N s, Yv s)) =
        (μ.map (fun s => ((π ∘ N) s, Yv s))).map (Prod.map Ψ id) := by
      rw [Measure.map_map (hΨ.prodMap measurable_id) (hπN.prodMk hYv)]
      refine Measure.map_congr ?_
      filter_upwards [hΨN] with s hs
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      exact congrArg (fun w => (w, Yv s)) hs.symm
    rw [e1, ← compProd_map_condDistrib hπN.aemeasurable hYv.aemeasurable]
    ext A hA
    have hA' : MeasurableSet (Prod.map Ψ id ⁻¹' A) := (hΨ.prodMap measurable_id) hA
    rw [Measure.map_apply (hΨ.prodMap measurable_id) hA, Measure.compProd_apply hA',
      Measure.compProd_apply hA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA') hπN,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hN]
    refine lintegral_congr_ae ?_
    filter_upwards [hΨN] with s hs
    rw [Kernel.comap_apply]
    congr 1
    ext y
    simp only [mem_preimage, Prod.map_apply, id_eq, Function.comp_apply]
    change (Ψ (π (N s)), y) ∈ A ↔ (N s, y) ∈ A
    rw [show Ψ (π (N s)) = N s from hs]
  have hK := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hN hYv hlaw
  have hcomp := condDistrib_comp (μ := μ) (X := N) (Y := id) hN.aemeasurable aemeasurable_id hYv
  have hπmap : μ.map (fun s => ((fun i => X i (N s)), X₀ (N s))) = (μ.map N).map π := by
    rw [Measure.map_map hπ hN]; rfl
  have ha' : ∀ᵐ w ∂μ.map N, condDistrib (fun s i => Y i s)
      (fun s => ((fun i => X i (N s)), X₀ (N s))) μ (π w) =
        Measure.pi (fun i => condDistrib (Y i) (fun s => X i (N s)) μ ((π w).1 i)) := by
    rw [hπmap] at ha
    exact ae_of_ae_map hπ.aemeasurable ha
  filter_upwards [hK, hcomp, ha'] with w hKw hcw haw
  rw [← Kernel.map_apply _ hYv, ← hcw]
  change condDistrib (Yv ∘ id) N μ w = _
  rw [show (Yv ∘ id) = Yv from rfl, hKw, Kernel.comap_apply]
  exact haw

/-- **Proposition 12.17 for two conditional replicas.** Under the hypotheses of
`condDistrib_blocks_eq_pi`, on the replica space `law(N) ⊗ (κ ×ₖ κ)`,
`κ = condDistrib id N μ`, the triples `(X_i(w), Y_i(s₁), Y_i(s₂))` are mutually independent. -/
theorem replica_iIndepFun_blocks (μ : Measure S) [IsProbabilityMeasure μ] {N : S → Wsp}
    (hN : Measurable N) {X : ι → Wsp → Sx} (hX : ∀ i, Measurable (X i))
    {X₀ : Wsp → C} (hX₀ : Measurable X₀) {Ψ : (ι → Sx) × C → Wsp} (hΨ : Measurable Ψ)
    (hΨN : ∀ᵐ s ∂μ, Ψ ((fun i => X i (N s)), X₀ (N s)) = N s)
    {Y : ι → S → T} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i s => (X i (N s), Y i s)) μ)
    (hind₀ : IndepFun (fun s => ((fun i => X i (N s)), (fun i => Y i s)))
      (fun s => X₀ (N s)) μ) :
    iIndepFun (fun i (x : Wsp × (S × S)) => (X i x.1, Y i x.2.1, Y i x.2.2))
      (S15.replicaLaw (μ.map N) (condDistrib id N μ)) := by
  classical
  set μW := μ.map N with hμW
  have : IsProbabilityMeasure μW := by rw [hμW]; infer_instance
  set κ := condDistrib id N μ with hκ
  let ν : ι → Kernel Sx T := fun i => condDistrib (Y i) (fun s => X i (N s)) μ
  let Yv : S → (ι → T) := fun s i => Y i s
  have hYv : Measurable Yv := measurable_pi_iff.mpr hY
  have hfac := condDistrib_blocks_eq_pi μ hN hX hX₀ hΨ hΨN hY hind hind₀
  -- the local factor of one block
  let g : ι → Set (Sx × T × T) → Sx → ℝ≥0∞ := fun i B x => (ν i ×ₖ ν i) x (Prod.mk x ⁻¹' B)
  have hg : ∀ i B, MeasurableSet B → Measurable (g i B) := fun i B hB =>
    Kernel.measurable_kernel_prodMk_left hB
  -- the replica measure of a finite intersection
  have hformula : ∀ (s : Finset ι) (B : ι → Set (Sx × T × T)), (∀ i, MeasurableSet (B i)) →
      S15.replicaLaw μW κ (⋂ i ∈ s,
        (fun x : Wsp × (S × S) => (X i x.1, Y i x.2.1, Y i x.2.2)) ⁻¹' B i) =
        ∫⁻ w, ∏ i ∈ s, g i (B i) (X i w) ∂μW := by
    intro s B hB
    have hmeasI : MeasurableSet (⋂ i ∈ s,
        (fun x : Wsp × (S × S) => (X i x.1, Y i x.2.1, Y i x.2.2)) ⁻¹' B i) :=
      MeasurableSet.biInter s.countable_toSet fun i _ =>
        (((hX i).comp measurable_fst).prodMk (((hY i).comp (measurable_fst.comp measurable_snd)).prodMk
          ((hY i).comp (measurable_snd.comp measurable_snd)))) (hB i)
    rw [S15.replicaLaw, Measure.compProd_apply hmeasI]
    refine lintegral_congr_ae ?_
    filter_upwards [hfac] with w hw
    rw [Kernel.prod_apply]
    -- push the pair of samples to the pair of block vectors
    let F : Set ((ι → T) × (ι → T)) := {q | ∀ i ∈ s, (X i w, q.1 i, q.2 i) ∈ B i}
    have hF : MeasurableSet F := by
      have : F = ⋂ i ∈ s, (fun q : (ι → T) × (ι → T) => (X i w, q.1 i, q.2 i)) ⁻¹' B i := by
        ext q; simp [F]
      rw [this]
      exact MeasurableSet.biInter s.countable_toSet fun i _ =>
        (measurable_const.prodMk (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))) (hB i)
    have hset : Prod.mk w ⁻¹' (⋂ i ∈ s,
        (fun x : Wsp × (S × S) => (X i x.1, Y i x.2.1, Y i x.2.2)) ⁻¹' B i) =
        Prod.map Yv Yv ⁻¹' F := by
      ext p; simp [F, Yv]
    rw [hset, ← Measure.map_apply (hYv.prodMap hYv) hF,
      ← Measure.map_prod_map _ _ hYv hYv, hw]
    -- the product of two product measures, as a product over the blocks
    have hmp := measurePreserving_arrowProdEquivProdArrow T T ι
      (fun i => ν i (X i w)) (fun i => ν i (X i w))
    rw [← hmp.measure_preimage hF.nullMeasurableSet]
    have hpre : (MeasurableEquiv.arrowProdEquivProdArrow T T ι) ⁻¹' F =
        univ.pi (fun i => if i ∈ s then {p : T × T | (X i w, p.1, p.2) ∈ B i} else univ) := by
      ext q
      simp only [mem_preimage, mem_univ_pi, F, mem_ofPred_eq]
      constructor
      · intro h i
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte, mem_ofPred_eq]; exact h i hi
        · simp only [hi, ↓reduceIte, mem_univ]
      · intro h i hi
        have := h i
        simp only [hi, ↓reduceIte, mem_ofPred_eq] at this
        exact this
    rw [hpre, Measure.pi_pi]
    have hfun : ∀ i, ((ν i (X i w)).prod (ν i (X i w)))
        (if i ∈ s then {p : T × T | (X i w, p.1, p.2) ∈ B i} else univ) =
        if i ∈ s then g i (B i) (X i w) else 1 := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, g, Kernel.prod_apply]
        rfl
      · simp only [hi, ↓reduceIte, measure_univ]
    rw [Finset.prod_congr rfl fun i _ => hfun i, Finset.prod_ite_mem, Finset.univ_inter]
  -- the local noises are independent under `μW`
  have hXind : iIndepFun (fun i (w : Wsp) => X i w) μW := by
    have h1 : iIndepFun (fun i s => X i (N s)) μ :=
      hind.comp (fun _ p => p.1) (fun _ => measurable_fst)
    rw [iIndepFun_iff_map_fun_eq_pi_map (f := fun i s => X i (N s))
      (fun i => ((hX i).comp hN).aemeasurable)] at h1
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable), hμW,
      Measure.map_map (measurable_pi_iff.mpr hX) hN]
    simp_rw [Measure.map_map (hX _) hN]
    exact h1
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s B hB
  let B' : ι → Set (Sx × T × T) := fun i => if i ∈ s then B i else univ
  have hB' : ∀ i, MeasurableSet (B' i) := fun i => by
    by_cases hi : i ∈ s
    · simp only [B', hi, ↓reduceIte]; exact hB i hi
    · simp only [B', hi, ↓reduceIte]; exact MeasurableSet.univ
  have hinter : (⋂ i ∈ s, (fun x : Wsp × (S × S) => (X i x.1, Y i x.2.1, Y i x.2.2)) ⁻¹' B i) =
      ⋂ i ∈ s, (fun x : Wsp × (S × S) => (X i x.1, Y i x.2.1, Y i x.2.2)) ⁻¹' B' i := by
    refine iInter₂_congr fun i hi => ?_
    simp only [B', hi, ↓reduceIte]
  rw [hinter, hformula s B' hB',
    lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i w => g i (B' i) (X i w))
      (hXind.comp (fun i => g i (B' i)) fun i => hg i (B' i) (hB' i))
      fun i => (hg i (B' i) (hB' i)).comp (hX i)]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h1 := hformula {i} B' hB'
  simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton] at h1
  rw [← h1]
  simp only [B', hi, ↓reduceIte]
  rfl

end Blocks

/-! ### Transport helpers -/

section Helpers

/-- White noise read through a measurable map. -/
theorem isWhiteNoise_comp_of_map {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {π : Ω → Ω'} (hπ : Measurable π) {W' : HigherDimLFPP.WN d → Ω' → ℝ}
    (hW' : HigherDimLFPP.IsWhiteNoise (P.map π) W') :
    HigherDimLFPP.IsWhiteNoise P (fun g ω => W' g (π ω)) where
  measurable g := (hW'.measurable g).comp hπ
  hasLaw f c := by
    have h := hW'.hasLaw f c
    have hm : Measurable (fun y => ∑ i, c i * W' (f i) y) :=
      Finset.measurable_sum _ fun i _ => (hW'.measurable (f i)).const_mul (c i)
    refine ⟨(hm.comp hπ).aemeasurable, ?_⟩
    rw [← h.map_eq, Measure.map_map hm hπ]
    rfl

/-- E-24's coarse increments read through a measurable map. -/
theorem e24IsCoarseIncrement_comp {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {π : Ω → Ω'} (hπ : Measurable π)
    {W' : HigherDimLFPP.WN d → Ω' → ℝ} {K : NoiseKernel d} {c : Scale}
    {μ : ProbabilityMeasure (Rd d)} {z : Rd d} {G' : Rd d → Ω' → ℝ}
    (h : E24IsCoarseIncrement (P.map π) W' K c μ z G') :
    E24IsCoarseIncrement P (fun g ω => W' g (π ω)) K c μ z (fun x ω => G' x (π ω)) :=
  ⟨fun ω => h.1 (π ω), fun x => (h.2.1 x).comp hπ, fun ω => h.2.2.1 (π ω),
    fun x => ae_of_ae_map hπ.aemeasurable (h.2.2.2 x)⟩

theorem toFin_toExtMetric {d : ℕ} (M : LSCMetric (Space d)) :
    (LSCMetric.toFin M).toExtMetric = M.toExtMetric.comapEquiv (coordEquiv d) := rfl

/-- The length property survives the coordinate change. -/
theorem isLength_toFin {d : ℕ} (M : LSCMetric (Space d)) (hM : M.toExtMetric.IsLength) :
    (LSCMetric.toFin M).toExtMetric.IsLength := by
  intro x y
  have h := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq
    (X := (LSCMetric.toFin M).toExtMetric.Space) (Z := M.toExtMetric.Space)
    (coordEquiv d) one_ne_zero ENNReal.one_ne_top (fun a b => (one_mul _).symm) univ x y
  simp only [Set.image_univ, one_mul] at h
  have key : LQGMetric.MetricGeometry.internalEDist (univ : Set M.toExtMetric.Space)
      (coordEquiv d x) (coordEquiv d y) =
      LQGMetric.MetricGeometry.internalEDist (univ : Set (LSCMetric.toFin M).toExtMetric.Space)
        x y := by
    rw [← h]
    congr 1
    exact (Set.range_eq_univ.mpr (coordEquiv d).surjective).symm
  exact key.symm.trans (hM (coordEquiv d x) (coordEquiv d y))

/-- Bounded metric balls survive the coordinate change. -/
theorem balls_toFin {d : ℕ} (M : LSCMetric (Space d))
    (hM : MetricBallsBoundedInput M.toExtMetric) (x : Fin d → ℝ) (R : ℝ≥0∞) (hR : R < ∞) :
    Bornology.IsBounded {y | (LSCMetric.toFin M).toExtMetric (x, y) ≤ R} := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hM (coordEquiv d x) R hR)
  exact isBounded_iff_forall_norm_le.mpr
    ⟨C, fun y hy => (norm_le_norm_coordEquiv y).trans (hC (coordEquiv d y) hy)⟩

theorem continuous_val_toFin {d : ℕ} (M : LSCMetric (Space d))
    (hM : MetricBallsBoundedInput M.toExtMetric) :
    Continuous (LSCMetric.toFin M).toExtMetric.val := by
  apply LSCMetric.continuous_val_of_bounded_balls
  intro x
  refine (balls_toFin M hM x 1 (by norm_num)).subset fun y hy => ?_
  change (LSCMetric.toFin M).toExtMetric (y, x) ≤ 1 at hy
  change (LSCMetric.toFin M).toExtMetric (x, y) ≤ 1
  rwa [(LSCMetric.toFin M).toExtMetric.comm x y]

theorem finiteGeodesics_toFin {d : ℕ} (M : LSCMetric (Space d)) (hL : M.toExtMetric.IsLength)
    (hM : MetricBallsBoundedInput M.toExtMetric) :
    FiniteGeodesics (LSCMetric.toFin M).toExtMetric :=
  finiteGeodesics_of_bounded_balls (LSCMetric.toFin M) (isLength_toFin M hL)
    fun x B hB => balls_toFin M hM x B hB

/-- `ProfileDenseComparisonInput` is unchanged by almost-sure modification of the metrics. -/
theorem profileDense_congr_ae {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D D' E E' : Ω → ExtMetric X} {cD cE : ℝ → ℝ}
    (hD : ∀ᵐ ω ∂μ, D' ω = D ω) (hE : ∀ᵐ ω ∂μ, E' ω = E ω)
    (h : ProfileDenseComparisonInput μ D E cD cE) : ProfileDenseComparisonInput μ D' E' cD cE := by
  intro δ hδ hδ1
  obtain ⟨Cδ, hC, hcomp⟩ := h δ hδ hδ1
  refine ⟨Cδ, hC, fun R hR hS => ?_⟩
  filter_upwards [hcomp R hR hS, hD, hE] with ω hω h1 h2
  rw [h1, h2]
  exact hω

/-- The SV-14.17 fine metric depends only on the metric, not on the continuity proof. -/
theorem e24Fine_congr {d : ℕ} {M M' : LSCMetric (Fin d → ℝ)} (h : M = M')
    (hM : Continuous M.toExtMetric.val) (hM' : Continuous M'.toExtMetric.val) (ξ : ℝ)
    (g : Rd d → ℝ) (hg : Continuous g) : e24Fine M hM ξ g hg = e24Fine M' hM' ξ g hg := by
  subst h
  rfl

end Helpers

/-- Fine failure of a pair depends only on the two metrics (not on continuity proofs). -/
theorem fineFailure_iff_of_eq {d : ℕ} {M₁ M₂ M₁' M₂' : LSCMetric (Fin d → ℝ)} (h₁ : M₁ = M₁')
    (h₂ : M₂ = M₂') (hv₁ : Continuous M₁.toExtMetric.val) (hv₂ : Continuous M₂.toExtMetric.val)
    (hv₁' : Continuous M₁'.toExtMetric.val) (hv₂' : Continuous M₂'.toExtMetric.val) (ξ : ℝ)
    (g : Rd d → ℝ) (hg : Continuous g) (ε' K'' : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    (¬ MixedSuccess (e24Fine M₁ hv₁ ξ g hg) (e24Fine M₂ hv₂ ξ g hg) ε' K'' 3 z r) ↔
      ¬ MixedSuccess (e24Fine M₁' hv₁' ξ g hg) (e24Fine M₂' hv₂' ξ g hg) ε' K'' 3 z r := by
  subst h₁
  subst h₂
  rfl

/-! ### SV-14.18 on the replicas of the noise-keeping coupling -/

section I09

open Interfaces Assembly S11

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- The retained noise coordinates selected by `sub`. -/
def coordSel (sub : ℕ → ℕ) (w : ℕ → ℝ) : ℕ → ℝ := fun j => w (sub j)

theorem measurable_coordSel (sub : ℕ → ℕ) : Measurable (coordSel sub) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (sub j)

/-- If the retained noise coordinates `sub j` are the Hilbert-basis coordinates `W(vⱼ)` of a
white noise of the model (`v = coordBasis`, IF-09's repair of SV-15.1; other retained
coordinates, e.g. footprint restrictions, are allowed), the selected limiting coordinates have
law `stdP`. -/
theorem i09_noiseLim_law (C : S11LFPPNoiseCoupling p ε I2 I8 N) (sub : ℕ → ℕ)
    {Wm : WhiteNoiseIndex p.d → N.ΩW → ℝ} (hWm : IsWhiteNoise N.PW Wm)
    (hnoise : ∀ j, N.noise (sub j) = Wm (Bridges.coordBasis p.d j)) :
    (C.P.map C.noiseLim).map (coordSel sub) = GaussianLQG.stdP := by
  have hm : Measurable fun ω => ((fun j => N.noise j ω), N.field ω) :=
    (measurable_pi_iff.mpr N.measurable_noise).prodMk N.measurable_field
  calc (C.P.map C.noiseLim).map (coordSel sub)
      = ((C.P.map (fun x => (C.noiseLim x, C.toPairing.base.hlim x))).map Prod.fst).map
          (coordSel sub) := by
        rw [Measure.map_map measurable_fst
          (C.measurable_noiseLim.prodMk C.toPairing.base.measurable_hlim)]
        rfl
    _ = ((N.PW.map (fun ω => ((fun j => N.noise j ω), N.field ω))).map Prod.fst).map
          (coordSel sub) := by
        rw [C.noiseLim_field_law]
    _ = N.PW.map (fun ω j => N.noise (sub j) ω) := by
        rw [Measure.map_map measurable_fst hm,
          Measure.map_map (measurable_coordSel sub) (measurable_fst.comp hm)]
        rfl
    _ = GaussianLQG.stdP := by
        simp_rw [hnoise]
        exact (Lit.whiteNoise_orthonormal_hasLaw hWm Bridges.orthonormal_coordBasis).map_eq

/-- **Named input (producers SV-11.2 + SV-12.16 + SV-14.15–16, on the noise-keeping coupling;
owners PR-SV-11 with INDEP-1).** Proposition 12.17's complete blocks for the SV-14.17 fine labels
of the two replicas. For every finite family of annuli with pairwise disjoint E-24 footprints
there are, on the coupling,
* local noise coordinates `X i` (the noise restricted to the `i`-th footprint below its cutoff)
  and the complementary noise `X₀`, from which the noise is recovered (`Ψ`), and
* fine block codes `Y i` (the limiting fine LFPP coordinates on the footprint),
such that the complete blocks `(X i (W), Y i)` are independent and jointly independent of
`X₀ (W)`, and, on a full-measure set of samples, the fine mixed-success failure of ANY two
samples with the same noise `w` (the coarse field `G'` of `w` deleted, as in SV-14.17) is read
off `(X i w, Y i s₁, Y i s₂)` (SV-12.16 identification of the fine metric on the footprint with
the block, and SV-14.15–16 locality of the fine success event). -/
def I09ReplicaFineBlocksInput (C : S11LFPPNoiseCoupling p ε I2 I8 N) (sub : ℕ → ℕ) (ξ : ℝ)
    (G' : Scale → Rd p.d → Rd p.d → (ℕ → ℝ) → ℝ)
    (hG'c : ∀ r z w, Continuous fun x => G' r z x w) : Prop :=
  ∀ ε' K' : ℝ, ∀ {n : ℕ} (r : Fin n → Scale) (z : Fin n → Rd p.d),
    Pairwise (fun i j => Disjoint (e24Footprint (e24WorkRegion p.d) (1 / 64) (z i) (r i))
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (z j) (r j))) →
    ∃ (X : Fin n → (ℕ → ℝ) → (ℕ → ℝ)) (X₀ : (ℕ → ℝ) → (ℕ → ℝ))
      (Ψ : (Fin n → ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ))
      (Y : Fin n → S11NSpace p.d I8.Core N.J → Bridges.FineBlockCode)
      (B : Fin n → Set ((ℕ → ℝ) × Bridges.FineBlockCode × Bridges.FineBlockCode))
      (Good : Set (S11NSpace p.d I8.Core N.J)),
      (∀ i, Measurable (X i)) ∧ Measurable X₀ ∧ Measurable Ψ ∧ (∀ i, Measurable (Y i)) ∧
      (∀ i, MeasurableSet (B i)) ∧
      (∀ᵐ s ∂C.P, Ψ ((fun i => X i (C.noiseLim s)), X₀ (C.noiseLim s)) = C.noiseLim s) ∧
      iIndepFun (fun i s => (X i (C.noiseLim s), Y i s)) C.P ∧
      IndepFun (fun s => ((fun i => X i (C.noiseLim s)), (fun i => Y i s)))
        (fun s => X₀ (C.noiseLim s)) C.P ∧
      (∀ᵐ s ∂C.P, s ∈ Good) ∧
      ∀ i w, ∀ s₁ ∈ Good, ∀ s₂ ∈ Good, C.noiseLim s₁ = w → C.noiseLim s₂ = w →
        ∀ (h₁ : Continuous (LSCMetric.toFin (i09CloseCode C s₁)).toExtMetric.val)
          (h₂ : Continuous (LSCMetric.toFin (i09CloseCode C s₂)).toExtMetric.val),
        (¬ MixedSuccess
            (e24Fine (LSCMetric.toFin (i09CloseCode C s₁)) h₁ ξ (fun x => G' (r i) (z i) x (coordSel sub w))
              (hG'c (r i) (z i) (coordSel sub w)))
            (e24Fine (LSCMetric.toFin (i09CloseCode C s₂)) h₂ ξ (fun x => G' (r i) (z i) x (coordSel sub w))
              (hG'c (r i) (z i) (coordSel sub w)))
            ε' (K' * (1 / 1)) 3 (WithLp.ofLp (z i)) (r i).1 ↔
          (X i w, Y i s₁, Y i s₂) ∈ B i)

/-- **`I09ReplicaDenseInput` from SV-14.18 on the replica space.**

On `S15.replicaLaw (law of the limiting noise) κ`, `κ = condDistrib id noiseLim P`:
* the white noise is the canonical coordinate white noise of the shared noise coordinate
  (`isWhiteNoise_coordLim`, COORD-1), the retained coordinates being Hilbert-basis coordinates;
* E-24's coarse increments are any coarse increments `G'` of that coordinate white noise
  (they exist: `e24_coarse_version_exists`), read at the shared noise;
* the two metrics are the two replicas of the Borel limit metric on the cubical carrier,
  regularized on a null set (length property and Euclidean continuity from §12 through
  `i09_close_facts`, finite geodesics from bounded balls, germ inverse Hölder from SV-13.16);
* the fine-label independence is `replica_iIndepFun_blocks` applied to the coupling-level
  blocks of `I09ReplicaFineBlocksInput`;
* SV-14.14's event bound is `hfull` (for the two replicas, raw profile ratio one).

Then `comparison_of_profile_small_bridged` gives SV-14.18's conclusion with the constant
profile `1`, transported back to `Space d`. -/
theorem i09ReplicaDenseInput_of_bridged (hd : 3 ≤ p.d) (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : S11LFPPNoiseCoupling p ε I2 I8 N)
    {Wm : WhiteNoiseIndex p.d → N.ΩW → ℝ} (hWm : IsWhiteNoise N.PW Wm)
    (sub : ℕ → ℕ) (hnoise : ∀ j, N.noise (sub j) = Wm (Bridges.coordBasis p.d j))
    (hgerm : S13.SV13_16Input C.P (i09CloseCode C))
    (K : NoiseKernel p.d) (γ : Scale) (μ0 : ProbabilityMeasure (Rd p.d))
    (G' : Scale → Rd p.d → Rd p.d → (ℕ → ℝ) → ℝ)
    (hG' : ∀ r z, E24IsCoarseIncrement GaussianLQG.stdP
      (Bridges.coordLim (Bridges.coordBasis p.d)) K (e24SplitScale γ r) μ0 z (G' r z))
    (hfull : FullMixedEventBound (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1))
    (hblocks : I09ReplicaFineBlocksInput C sub p.ξ.1 G' (fun r z w => (hG' r z).1 w)) :
    I09ReplicaDenseInput C := by
  classical
  have hne := i09_nonempty_space C
  have hμW : (C.P.map C.noiseLim).map (coordSel sub) = GaussianLQG.stdP :=
    i09_noiseLim_law C sub hWm hnoise
  have hκ : i09CloseKernel C = condDistrib id C.noiseLim C.P := rfl
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C) with hPR
  -- good samples and the regularized metric
  obtain ⟨α, hα, hgermae⟩ := germInverseHolder_of_SV13_16 C.P (i09CloseCode C) hgerm
  have hfacts := i09_close_facts H hε C
  let Good : Set (S11NSpace p.d I8.Core N.J) := {s | I09LimitFacts (i09CloseCode C s) ∧
    GermInverseHolder ((i09CloseCode C s).toExtMetric.comapEquiv (coordEquiv p.d)) α}
  have hGood : ∀ᵐ s ∂C.P, s ∈ Good := hfacts.and hgermae
  let GM : Set (S11NSpace p.d I8.Core N.J) := (toMeasurable C.P Goodᶜ)ᶜ
  have hGMsub : GM ⊆ Good := fun s hs => by
    by_contra h
    exact hs (subset_toMeasurable _ _ h)
  have hGMae : ∀ᵐ s ∂C.P, s ∈ GM := by
    have h0 : C.P Goodᶜ = 0 := ae_iff.mp hGood
    rw [ae_iff]
    simpa [GM, measure_toMeasurable] using h0
  obtain ⟨s0, hs0⟩ := hGMae.exists
  let reg : S11NSpace p.d I8.Core N.J → LSCMetric (Fin p.d → ℝ) := fun s =>
    if s ∈ GM then LSCMetric.toFin (i09CloseCode C s) else LSCMetric.toFin (i09CloseCode C s0)
  have hreg : ∀ s, ∃ s' ∈ Good, reg s = LSCMetric.toFin (i09CloseCode C s') := fun s => by
    by_cases hs : s ∈ GM
    · exact ⟨s, hGMsub hs, by simp only [reg, hs, ↓reduceIte]⟩
    · exact ⟨s0, hGMsub hs0, by simp only [reg, hs, ↓reduceIte]⟩
  have hregeq : ∀ s ∈ GM, reg s = LSCMetric.toFin (i09CloseCode C s) := fun s hs => by
    simp only [reg, hs, ↓reduceIte]
  have hregL : ∀ s, (reg s).toExtMetric.IsLength := fun s => by
    obtain ⟨s', hs', he⟩ := hreg s
    rw [he]
    exact isLength_toFin _ hs'.1.1
  have hregV : ∀ s, Continuous (reg s).toExtMetric.val := fun s => by
    obtain ⟨s', hs', he⟩ := hreg s
    rw [he]
    exact continuous_val_toFin _ hs'.1.2.1
  have hregF : ∀ s, FiniteGeodesics (reg s).toExtMetric := fun s => by
    obtain ⟨s', hs', he⟩ := hreg s
    rw [he]
    exact finiteGeodesics_toFin _ hs'.1.1 hs'.1.2.1
  have hregH : ∀ s, GermInverseHolder (reg s).toExtMetric α := fun s => by
    obtain ⟨s', hs', he⟩ := hreg s
    rw [he]
    exact hs'.2
  -- the replica objects
  let D : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    LSCMetric (Fin p.d → ℝ) := fun x => reg x.2.1
  let E : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    LSCMetric (Fin p.d → ℝ) := fun x => reg x.2.2
  have hsel1 : Measurable (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J ×
      S11NSpace p.d I8.Core N.J) => coordSel sub x.1) := (measurable_coordSel sub).comp measurable_fst
  have hfstmap : PR.map (fun x => coordSel sub x.1) = GaussianLQG.stdP := by
    have h1 : PR.map Prod.fst = C.P.map C.noiseLim := replica_map_fst C.P hN
    rw [show (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) =>
      coordSel sub x.1) = coordSel sub ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_coordSel sub) measurable_fst, h1]
    exact hμW
  let WR : HigherDimLFPP.WN p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) → ℝ :=
    fun g x => Bridges.coordLim (Bridges.coordBasis p.d) g (coordSel sub x.1)
  have hWR : HigherDimLFPP.IsWhiteNoise PR WR :=
    isWhiteNoise_comp_of_map hsel1 (by
      rw [hfstmap]
      exact Bridges.isWhiteNoise_coordLim Bridges.orthonormal_coordBasis
        Bridges.hasCoordExpansion_coordBasis)
  let GR : Scale → Rd p.d → Rd p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) → ℝ :=
    fun r z x ω => G' r z x (coordSel sub ω.1)
  have hGR : ∀ r z, E24IsCoarseIncrement PR WR K (e24SplitScale γ r) μ0 z (GR r z) :=
    fun r z => e24IsCoarseIncrement_comp hsel1 (by rw [hfstmap]; exact hG' r z)
  have hae1 : ∀ᵐ x ∂PR, x.2.1 ∈ GM := by
    exact replica_ae_one C.P hN hGMae
  have hae2 : ∀ᵐ x ∂PR, x.2.2 ∈ GM := by
    exact replica_ae_two C.P hN hGMae
  -- geometry of the regularized replicas
  have hgeomR : ∀ᵐ x ∂PR, LowerSemicontinuous (E x).toExtMetric.dist ∧
      FiniteGeodesics (D x).toExtMetric ∧ FiniteGeodesics (E x).toExtMetric ∧
      GermInverseHolder (D x).toExtMetric α ∧ GermInverseHolder (E x).toExtMetric α :=
    ae_of_all _ fun x => ⟨(E x).2.2, hregF _, hregF _, hregH _, hregH _⟩
  -- SV-14.14 for the regularized replicas
  have hfullR : FullMixedEventBound PR D E
      (fun r => (fun _ : ℝ => (1 : ℝ)) r / (fun _ : ℝ => (1 : ℝ)) r) := by
    intro ε₁ p₀ hε₁ hp₀
    obtain ⟨Kc, hKc, hev⟩ := hfull ε₁ p₀ hε₁ hp₀
    refine ⟨Kc, hKc, fun z r hr => ?_⟩
    obtain ⟨ev, hevP, hevS⟩ := hev z r hr
    have hbad : PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ = 0 := ae_iff.mp (hae1.and hae2)
    refine ⟨ev ∩ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}, ?_, fun x hx => ?_⟩
    · rw [Set.compl_inter]
      calc PR (evᶜ ∪ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ)
          ≤ PR evᶜ + PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ := measure_union_le _ _
        _ = PR evᶜ := by rw [hbad, add_zero]
        _ ≤ _ := hevP
    · have h := hevS x hx.1
      have hD : D x = LSCMetric.toFin (i09CloseCode C x.2.1) := hregeq _ hx.2.1
      have hE : E x = LSCMetric.toFin (i09CloseCode C x.2.2) := hregeq _ hx.2.2
      rw [hD, hE]
      simpa using h
  -- fine-label independence on the replica space
  have hindR : FineMixedFailureIndependenceInput PR D E (fun x => hregV _) (fun x => hregV _)
      p.ξ.1 GR (fun r z ω => (hGR r z).1 ω) (fun _ => 1) (fun _ => 1) (e24WorkRegion p.d)
      (1 / 64) := by
    intro ε' K' n r z hdisj
    obtain ⟨X, X₀, Ψ, Y, B, Gd, hXm, hX₀m, hΨm, hYm, hBm, hΨN, hind, hind₀, hGd, hread⟩ :=
      hblocks ε' K' r z hdisj
    have hrep := replica_iIndepFun_blocks C.P hN hXm hX₀m hΨm hΨN hYm hind hind₀
    refine Bridges.iIndepSet_of_ae_preimage hrep _ B hBm fun i => ?_
    have hg1 : ∀ᵐ x ∂PR, x.2.1 ∈ Gd := by
      exact replica_ae_one C.P hN hGd
    have hg2 : ∀ᵐ x ∂PR, x.2.2 ∈ Gd := by
      exact replica_ae_two C.P hN hGd
    have hn1 : ∀ᵐ x ∂PR, C.noiseLim x.2.1 = x.1 := by
      exact replica_ae_noise_one C.P hN
    have hn2 : ∀ᵐ x ∂PR, C.noiseLim x.2.2 = x.1 := by
      exact replica_ae_noise_two C.P hN
    filter_upwards [hae1, hae2, hg1, hg2, hn1, hn2] with x h1 h2 h3 h4 h5 h6
    have hc1 := continuous_val_toFin _ (hGMsub h1).1.2.1
    have hc2 := continuous_val_toFin _ (hGMsub h2).1.2.1
    have hr := hread i x.1 x.2.1 h3 x.2.2 h4 h5 h6 hc1 hc2
    have hDx : D x = LSCMetric.toFin (i09CloseCode C x.2.1) := hregeq _ h1
    have hEx : E x = LSCMetric.toFin (i09CloseCode C x.2.2) := hregeq _ h2
    apply propext
    exact (fineFailure_iff_of_eq hDx hEx _ _ hc1 hc2 _ _ _ _ _ _ _).trans hr
  have hdense := comparison_of_profile_small_bridged hd PR WR hWR K γ D E (fun x => hregL _)
    (fun x => hregL _) (fun x => hregV _) (fun x => hregV _) p.ξ.2 (fun _ => 1) (fun _ => 1)
    (fun _ _ => one_pos) (fun _ _ => one_pos) hα hα hgeomR hfullR GR μ0 hGR hindR
  refine ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
  refine profileDenseComparisonInput_of_comapEquiv _ _ _ _ _ (coordEquiv p.d) ?_
  refine profileDense_congr_ae ?_ ?_ hdense
  · filter_upwards [hae1] with x hx
    change (i09CloseCode C x.2.1).toExtMetric.comapEquiv (coordEquiv p.d) = (reg x.2.1).toExtMetric
    rw [hregeq _ hx]
    rfl
  · filter_upwards [hae2] with x hx
    change (i09CloseCode C x.2.2).toExtMetric.comapEquiv (coordEquiv p.d) = (reg x.2.2).toExtMetric
    rw [hregeq _ hx]
    rfl

end I09

/-! ### Pullback lemmas along a measurable map -/

section Pullback

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {σ : Ω → Ω'}

/-- Independent measurable events pull back to independent events. -/
theorem iIndepSet_comp_of_map (hσ : Measurable σ) {ι : Type*} {A : ι → Set Ω'}
    (hA : ∀ i, MeasurableSet (A i)) (h : iIndepSet A (P.map σ)) :
    iIndepSet (fun i => σ ⁻¹' A i) P := by
  rw [iIndepSet_iff_meas_biInter hA] at h
  rw [iIndepSet_iff_meas_biInter fun i => hσ (hA i)]
  intro S
  have h1 := h S
  rw [Measure.map_apply hσ (Finset.measurableSet_biInter S fun i _ => hA i)] at h1
  rw [← Set.preimage_iInter₂, h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply hσ (hA i)]

/-- `SeparatedLabelIndependence` pulls back. -/
theorem separatedLabelIndependence_comp_of_map (hσ : Measurable σ) {d : ℕ} {bad : Zd d → Set Ω'}
    (hbad : ∀ x, MeasurableSet (bad x)) {R : ℕ}
    (h : SeparatedLabelIndependence (P.map σ) bad R) :
    SeparatedLabelIndependence P (fun x => σ ⁻¹' bad x) R := fun S hS =>
  iIndepSet_comp_of_map hσ (A := fun x : S => bad x.1) (fun x => hbad x.1) (h S hS)

/-- `DInverseCrossingInput` pulls back. -/
theorem dInverseCrossingInput_comp_of_map (hσ : Measurable σ) {d : ℕ}
    {D : Ω' → LSCMetric (Fin d → ℝ)} {sD : (Fin d → ℝ) → ℝ → Ω' → ℝ}
    (h : DInverseCrossingInput (P.map σ) D sD) :
    DInverseCrossingInput P (fun ω => D (σ ω)) (fun z r ω => sD z r (σ ω)) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun z r hr => ⟨(hb z r hr).1.comp_aemeasurable hσ.aemeasurable, ?_⟩⟩
  have h2 := (hb z r hr).2
  rw [lintegral_map' (hb z r hr).1 hσ.aemeasurable] at h2
  exact h2

/-- E-24's / §13.2's coarse-sphere input pulls back. -/
theorem coarseSphere_comp_of_map [IsProbabilityMeasure P] (hσ : Measurable σ) {d : ℕ} [NeZero d]
    {W' : WhiteNoiseIndex d → Ω' → ℝ} (hW' : IsWhiteNoise (P.map σ) W') (K : NoiseKernel d)
    {H' : Ω' → Distribution d} (h : CoarseSphereAverageIncrementInput (P.map σ) W' K H') :
    CoarseSphereAverageIncrementInput P (fun g ω => W' g (σ ω)) K (fun ω => H' (σ ω)) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun s r hsr z G hGc hGm hGa u hu => ?_⟩
  obtain ⟨G1, hG1c, hG1m, hG1a⟩ := exists_full_coarse_version hW' K s
  obtain ⟨hI1, hB1⟩ := hb s r hsr z G1 hG1c hG1m hG1a u hu
  set f0 : Ω' → ℝ := fun y => Real.exp
    (u * (W' (KernelBand.wnsPt K s.1 z) y - HigherDimLQGMetric.sphereAvg (H' y) r.1 z)) with hf0
  have h10 : (fun y => Real.exp
      (u * (G1 z y - HigherDimLQGMetric.sphereAvg (H' y) r.1 z))) =ᵐ[P.map σ] f0 := by
    filter_upwards [hG1a z] with y hy
    simp only [hf0, hy]
  have hI0 : Integrable f0 (P.map σ) := hI1.congr h10
  have hR0 : (fun ω => Real.exp (u * (G z ω - HigherDimLQGMetric.sphereAvg (H' (σ ω)) r.1 z)))
      =ᵐ[P] fun ω => f0 (σ ω) := by
    filter_upwards [hGa z] with ω hω
    simp only [hf0, hω]
  refine ⟨(hI0.comp_measurable hσ).congr hR0.symm, ?_⟩
  rw [integral_congr_ae hR0, ← integral_map hσ.aemeasurable hI0.aestronglyMeasurable,
    ← integral_congr_ae h10]
  exact hB1

end Pullback

open Classical in
/-- A fine shell crossing (SV-14.12) of one metric; `⊤` when the weight is not continuous. -/
def shellCrossOpt {d : ℕ} (M : ExtMetric (Space d)) (ξ : ℝ) (g : Space d → ℝ) (r : ℝ) (ℓ : ℕ)
    (v : Space d) : ℝ≥0∞ :=
  if h : Continuous ((fun x => Real.exp (-(ξ * g x))) ∘ M.val) then
    (M.weighted (fun x => Real.exp (-(ξ * g x))) h (fun _ => Real.exp_pos _)).internalSetDist
      (shellSet (r * rscale ℓ) ((coordEquiv d).symm v))
      (shellIn (r * rscale ℓ) ((coordEquiv d).symm v))
      (shellOut (r * rscale ℓ) ((coordEquiv d).symm v))
  else ⊤

theorem fineShellCrossing_eq_opt {d : ℕ} {Ω : Type*} (D E : Ω → LSCMetric (Fin d → ℝ))
    (ξ : ℝ) (G : ℕ → Space d → Ω → ℝ) (r : ℝ) (m : Bool) (ℓ : ℕ) (v : Space d) (ω : Ω)
    (hc : Continuous ((fun x => Real.exp (-(ξ * G (ℓ + 1) x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val)) :
    fineShellCrossing D E ξ G r m ℓ v ω hc =
      shellCrossOpt (toSpace (cond m (E ω) (D ω)).toExtMetric) ξ (fun x => G (ℓ + 1) x ω) r ℓ v := by
  unfold fineShellCrossing shellCrossOpt
  simp only [hc, ↓reduceDIte]

/-- Euclidean continuity survives the transport to `Space d`. -/
theorem continuous_val_toSpace {d : ℕ} (M : ExtMetric (Fin d → ℝ)) (hM : Continuous M.val) :
    Continuous (toSpace M).val := by
  have hiso : Isometry (fun a : (toSpace M).Space => M.pt ((coordEquiv d).symm ((toSpace M).val a))) :=
    fun _ _ => rfl
  exact (continuous_coordEquiv d).comp (hM.comp hiso.continuous)

/-! ### SV-14.14 on the replica space from single-replica inputs -/

section Mesh

open Interfaces Assembly S11

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- The single-replica law: (limiting noise, sample) under the coupling. -/
def i09P1 (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    Measure ((ℕ → ℝ) × S11NSpace p.d I8.Core N.J) :=
  C.P.map (fun s => (C.noiseLim s, s))

/-- The limit metric of a sample, on the cubical carrier. -/
def i09E1 (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    (ℕ → ℝ) × S11NSpace p.d I8.Core N.J → LSCMetric (Fin p.d → ℝ) :=
  fun ws => LSCMetric.toFin (i09CloseCode C ws.2)

/-- The limiting field of a sample. -/
def i09h1 (C : S11LFPPNoiseCoupling p ε I2 I8 N) :
    (ℕ → ℝ) × S11NSpace p.d I8.Core N.J → Distribution p.d :=
  fun ws => C.toPairing.base.hlim ws.2

/-- The coordinate white noise of the noise coordinate. -/
def i09W1 (_C : S11LFPPNoiseCoupling p ε I2 I8 N) (sub : ℕ → ℕ) :
    WhiteNoiseIndex p.d → (ℕ → ℝ) × S11NSpace p.d I8.Core N.J → ℝ :=
  fun g ws => Bridges.coordLim (Bridges.coordBasis p.d) g (coordSel sub ws.1)

/-- **SV-14.14 on the replica space (raw profile ratio one) from single-replica inputs.**
The hypotheses are SV-14.11–13's (`meshCoreEventBound_of_literal_labels`) and SV-14.14's
(`DInverseCrossingInput`) for ONE sample of the limit metric together with the limiting noise,
under the single-replica law `i09P1 C`:
* `Gm`: continuous versions of the mesh coarse fields of the coordinate white noise;
* (13.2) for the common profile `c`; 12.12 nonsingularity;
* the coarse-sphere increment input (F-0 / E-21);
* SV-14.10 fine edge moments and fine shell inverse moments (from Theorem 11.1 through §12);
* SV-12.16's independence of the literal labels of separated sites (INDEP-1);
* Theorem 11.1(2)'s inverse crossing moments (`DInverseCrossingInput`).
The two replicas are regularized on a null set by a measurable selector; every replica
functional is a single-replica functional of `(w, sel s_j)`, whose law is `i09P1 C`. -/
theorem i09_replica_fullMixedEventBound (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : S11LFPPNoiseCoupling p ε I2 I8 N)
    {Wm : WhiteNoiseIndex p.d → N.ΩW → ℝ} (hWm : IsWhiteNoise N.PW Wm)
    (sub : ℕ → ℕ) (hnoise : ∀ j, N.noise (sub j) = Wm (Bridges.coordBasis p.d j)) (K : NoiseKernel p.d)
    (Gm : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) → ℝ)
    (hGmc : ∀ z r n w, Continuous fun x => Gm z r n x w)
    (hGmm : ∀ z r n x, Measurable (Gm z r n x))
    (hGma : ∀ z r n x, Gm z r n x =ᵐ[GaussianLQG.stdP]
      Bridges.coordLim (Bridges.coordBasis p.d) (KernelBand.wnsPt K (r * rscale n) x))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ5 : τ < 1 / 5)
    (ha : 0 < a) (hdecay : (p.d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hns : ∀ q, ∀ᵐ s ∂C.P, (LSCMetric.toFin (i09CloseCode C s)).toExtMetric.Nonsingular q)
    (hsph : CoarseSphereAverageIncrementInput (i09P1 C) (i09W1 C sub) K (i09h1 C))
    {pm : ℝ} (hpm : 0 < pm) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c z r m b i neg))
    (hmomY : ∀ z r m b i neg, (∫⁻ ws, fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r m,
      SeparatedLabelIndependence (i09P1 C) (fun b => (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence (i09P1 C) (fun b => (niceEvent (literalGood
        (fineEdgeNorm (i09E1 C) ξ (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x (coordSel sub ws.1)) r ℓ v) ^ a) (i09P1 C))
    (hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x (coordSel sub ws.1)) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv)
    (hinv : DInverseCrossingInput (i09P1 C) (i09E1 C) (fun z r ws =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09h1 C ws) r (coordEquiv p.d z)))) :
    FullMixedEventBound (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.1))
      (fun x => LSCMetric.toFin (i09CloseCode C x.2.2)) (fun _ => 1) := by
  classical
  have hne := i09_nonempty_space C
  have hμW : (C.P.map C.noiseLim).map (coordSel sub) = GaussianLQG.stdP :=
    i09_noiseLim_law C sub hWm hnoise
  have hN := C.measurable_noiseLim
  set PR := S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernel C) with hPR
  -- the measurable selector of good samples
  have hfacts := i09_close_facts H hε C
  let Good : Set (S11NSpace p.d I8.Core N.J) := {s | I09LimitFacts (i09CloseCode C s)}
  let GM : Set (S11NSpace p.d I8.Core N.J) := (toMeasurable C.P Goodᶜ)ᶜ
  have hGMm : MeasurableSet GM := (measurableSet_toMeasurable _ _).compl
  have hGMsub : GM ⊆ Good := fun s hs => by
    by_contra h
    exact hs (subset_toMeasurable _ _ h)
  have hGMae : ∀ᵐ s ∂C.P, s ∈ GM := by
    have h0 : C.P Goodᶜ = 0 := ae_iff.mp hfacts
    rw [ae_iff]
    simpa [GM, measure_toMeasurable] using h0
  obtain ⟨s0, hs0⟩ := hGMae.exists
  let sel : S11NSpace p.d I8.Core N.J → S11NSpace p.d I8.Core N.J := fun s =>
    if s ∈ GM then s else s0
  have hsel : Measurable sel := Measurable.ite hGMm measurable_id measurable_const
  have hselGM : ∀ s, sel s ∈ GM := fun s => by
    by_cases hs : s ∈ GM
    · simp only [sel, hs, ↓reduceIte]
    · simp only [sel, hs, ↓reduceIte]; exact hs0
  have hselid : ∀ s ∈ GM, sel s = s := fun s hs => by simp only [sel, hs, ↓reduceIte]
  let σ₁ : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    (ℕ → ℝ) × S11NSpace p.d I8.Core N.J := fun x => (x.1, sel x.2.1)
  let σ₂ : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    (ℕ → ℝ) × S11NSpace p.d I8.Core N.J := fun x => (x.1, sel x.2.2)
  have hσ₁ : Measurable σ₁ := measurable_fst.prodMk (hsel.comp (measurable_fst.comp measurable_snd))
  have hσ₂ : Measurable σ₂ := measurable_fst.prodMk (hsel.comp (measurable_snd.comp measurable_snd))
  have hae1 : ∀ᵐ x ∂PR, x.2.1 ∈ GM := replica_ae_one C.P hN hGMae
  have hae2 : ∀ᵐ x ∂PR, x.2.2 ∈ GM := replica_ae_two C.P hN hGMae
  have hmap1 : PR.map σ₁ = i09P1 C := by
    rw [Measure.map_congr (g := fun x => (x.1, x.2.1)) (hae1.mono fun x hx => by
      simp only [σ₁, hselid _ hx])]
    exact replica_map_one C.P hN
  have hmap2 : PR.map σ₂ = i09P1 C := by
    rw [Measure.map_congr (g := fun x => (x.1, x.2.2)) (hae2.mono fun x hx => by
      simp only [σ₂, hselid _ hx])]
    exact replica_map_two C.P hN
  have hP1fst : (i09P1 C).map (coordSel sub ∘ Prod.fst) = GaussianLQG.stdP := by
    unfold i09P1
    rw [Measure.map_map (g := coordSel sub ∘ Prod.fst) (f := fun s => (C.noiseLim s, s))
      ((measurable_coordSel sub).comp measurable_fst) (by fun_prop), ← hμW,
      Measure.map_map (measurable_coordSel sub) hN]
    rfl
  have hW1 : IsWhiteNoise (i09P1 C) (i09W1 C sub) :=
    isWhiteNoise_comp_of_map ((measurable_coordSel sub).comp measurable_fst) (by
      rw [hP1fst]
      exact Bridges.isWhiteNoise_coordLim Bridges.orthonormal_coordBasis
        Bridges.hasCoordExpansion_coordBasis)
  -- the replica objects
  let D : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₁ x)
  let E : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    LSCMetric (Fin p.d → ℝ) := fun x => i09E1 C (σ₂ x)
  let WR : WhiteNoiseIndex p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) → ℝ :=
    fun g x => i09W1 C sub g (σ₁ x)
  have hWR : IsWhiteNoise PR WR := isWhiteNoise_comp_of_map hσ₁ (by rw [hmap1]; exact hW1)
  let hR : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) →
    Distribution p.d := fun x => i09h1 C (σ₁ x)
  have hhR : Measurable hR :=
    C.toPairing.base.measurable_hlim.comp (hsel.comp (measurable_fst.comp measurable_snd))
  have hsphR : CoarseSphereAverageIncrementInput PR WR K hR :=
    coarseSphere_comp_of_map hσ₁ (by rw [hmap1]; exact hW1) K (by rw [hmap1]; exact hsph)
  let GR : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d →
      (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) → ℝ :=
    fun z r n x ω => Gm z r n x (coordSel sub ω.1)
  have hsel1 : Measurable (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J ×
      S11NSpace p.d I8.Core N.J) => coordSel sub x.1) := (measurable_coordSel sub).comp measurable_fst
  have hPRfst : PR.map (fun x => coordSel sub x.1) = GaussianLQG.stdP := by
    have h1 : PR.map Prod.fst = C.P.map C.noiseLim := replica_map_fst C.P hN
    rw [show (fun x : (ℕ → ℝ) × (S11NSpace p.d I8.Core N.J × S11NSpace p.d I8.Core N.J) =>
      coordSel sub x.1) = coordSel sub ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_coordSel sub) measurable_fst, h1]
    exact hμW
  have hGRa : ∀ z r n x, GR z r n x =ᵐ[PR] WR (KernelBand.wnsPt K (r * rscale n) x) := by
    intro z r n x
    have h := hGma z r n x
    rw [← hPRfst] at h
    exact ae_of_ae_map hsel1.aemeasurable h
  have hvalE1 : ∀ ws : (ℕ → ℝ) × S11NSpace p.d I8.Core N.J,
      Continuous (i09E1 C (ws.1, sel ws.2)).toExtMetric.val := fun ws =>
    continuous_val_toFin _ (hGMsub (hselGM ws.2)).2.1
  have hcont : ∀ z r (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * GR z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val) := by
    intro z r m n ω
    have hv : Continuous (toSpace (cond m (E ω) (D ω)).toExtMetric).val := by
      cases m
      · exact continuous_val_toSpace _ (hvalE1 (ω.1, ω.2.1))
      · exact continuous_val_toSpace _ (hvalE1 (ω.1, ω.2.2))
    exact (Real.continuous_exp.comp ((hGmc z r n (coordSel sub ω.1)).const_mul ξ).neg).comp hv
  -- SV-14.11–13 transfers
  have hnsR : ∀ q, ∀ᵐ ω ∂PR, (E ω).toExtMetric.Nonsingular q := by
    intro q
    filter_upwards [replica_ae_two C.P hN (hns q), hae2] with x hx h2
    change (LSCMetric.toFin (i09CloseCode C (sel x.2.2))).toExtMetric.Nonsingular q
    rw [hselid _ h2]
    exact hx
  have hYmR : ∀ z r m b i neg, Measurable (fineEdgeNorm E ξ GR c z r m b i neg) :=
    fun z r m b i neg => (hYm z r m b i neg).comp hσ₂
  have hmomYR : ∀ z r m b i neg, (∫⁻ ω, fineEdgeNorm E ξ GR c z r m b i neg ω ^ pm ∂PR) ≤ Cm := by
    intro z r m b i neg
    have h := hmomY z r m b i neg
    rw [← hmap2, lintegral_map ((hYm z r m b i neg).pow_const pm) hσ₂] at h
    exact h
  have hindR : ∀ T z r m,
      SeparatedLabelIndependence PR (fun b => (literalGood (fineEdgeNorm E ξ GR c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence PR
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ GR c) T z r) m b)ᶜ) R := by
    intro T z r m
    obtain ⟨h1, h2⟩ := hind T z r m
    rw [← hmap2] at h1 h2
    have hmG : ∀ m b, MeasurableSet (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c) T z r m b) :=
      fun m b => literalGood_measurable _ T hYm z r m b
    exact ⟨separatedLabelIndependence_comp_of_map hσ₂ (fun b => (hmG m b).compl) h1,
      separatedLabelIndependence_comp_of_map hσ₂
        (fun b => (niceEvent_measurable _ hmG m b).compl) h2⟩
  have hshell : ∀ z r (m : Bool) ℓ v ω,
      fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω) =
        shellCrossOpt (toSpace (i09E1 C (cond m (σ₂ ω) (σ₁ ω))).toExtMetric) ξ
          (fun x => Gm z r (ℓ + 1) x (coordSel sub ω.1)) r ℓ v := by
    intro z r m ℓ v ω
    rw [fineShellCrossing_eq_opt]
    cases m <;> rfl
  have hYR : ∀ z r (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a) PR := by
    intro z r m ℓ v
    simp_rw [hshell]
    cases m
    · have h := hY z r ℓ v
      rw [← hmap1] at h
      exact h.comp_aemeasurable hσ₁.aemeasurable
    · have h := hY z r ℓ v
      rw [← hmap2] at h
      exact h.comp_aemeasurable hσ₂.aemeasurable
  have hmomR : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v, (∫⁻ ω,
      (ENNReal.ofReal (cond m (c (r * rscale (ℓ + 1))) (c (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (GR z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a ∂PR) ≤ Cinv := by
    intro z r hr ℓ hℓ m v
    simp_rw [hshell]
    have h := hmom z r hr ℓ hℓ v
    cases m
    · rw [← hmap1, lintegral_map' (by rw [hmap1]; exact hY z r ℓ v) hσ₁.aemeasurable] at h
      exact h
    · rw [← hmap2, lintegral_map' (by rw [hmap2]; exact hY z r ℓ v) hσ₂.aemeasurable] at h
      exact h
  have hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, c (r * rscale (ℓ + 1)) / c (r * rscale (ℓ + 1)) ≤
      Cprof * (c r / c r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)) := by
    intro r hr ℓ
    rw [div_self (hc _ (mul_pos hr (rscale_pos _))).ne', div_self (hc r hr).ne', mul_one]
    exact one_le_mul_of_one_le_of_one_le hCprof
      (Real.one_le_rpow (by norm_num) (by positivity))
  obtain ⟨Cτ, hCτ, hmesh⟩ := meshCoreEventBound_of_literal_labels hd PR hWR K hR hhR hsphR D E
    hξ hQ hτ ha hdecay hC₀ hCprof c c hc hc hprof hprofR hnsR GR
    (fun z r n ω => hGmc z r n (coordSel sub ω.1)) (fun z r n x => (hGmm z r n x).comp hsel1) hGRa
    hcont hpm Cm hCm hYmR hmomYR R hindR Cinv hCinv Lm hYR hmomR
  have hinvR : DInverseCrossingInput PR D (fun z r ω =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (hR ω) r (coordEquiv p.d z))) :=
    dInverseCrossingInput_comp_of_map hσ₁ (by rw [hmap1]; exact hinv)
  have hfullR := exists_mixed_connector_seed_event_of_mesh PR (by omega) D E hCτ hτ5
    (fun r => c r / c r) _ (fun r hr => div_pos (hc r hr) (hc r hr))
    (fun z r ω hr => mul_pos (hc r hr) (Real.exp_pos _)) hmesh hinvR
  -- back to the unregularized replicas, with raw ratio one
  intro ε₁ p₀ hε₁ hp₀
  obtain ⟨Kc, hKc, hev⟩ := hfullR ε₁ p₀ hε₁ hp₀
  refine ⟨Kc, hKc, fun z r hr => ?_⟩
  obtain ⟨ev, hevP, hevS⟩ := hev z r hr
  have hbad : PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ = 0 := ae_iff.mp (hae1.and hae2)
  refine ⟨ev ∩ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}, ?_, fun x hx => ?_⟩
  · rw [Set.compl_inter]
    calc PR (evᶜ ∪ {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ)
        ≤ PR evᶜ + PR {x | x.2.1 ∈ GM ∧ x.2.2 ∈ GM}ᶜ := measure_union_le _ _
      _ = PR evᶜ := by rw [hbad, add_zero]
      _ ≤ _ := hevP
  · have h := hevS x hx.1
    have hD : D x = LSCMetric.toFin (i09CloseCode C x.2.1) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.1)) = _
      rw [hselid _ hx.2.1]
    have hE : E x = LSCMetric.toFin (i09CloseCode C x.2.2) := by
      change LSCMetric.toFin (i09CloseCode C (sel x.2.2)) = _
      rw [hselid _ hx.2.2]
    rw [hD, hE] at h
    simp only [div_self (hc r hr).ne'] at h
    exact h

end Mesh

/-! ### `I09ReplicaDenseInput` from single-replica inputs -/

section Final

open Interfaces Assembly S11

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- **`I09ReplicaDenseInput` with every replica-specific step proved.** All remaining
hypotheses concern ONE sample of the limit metric on the noise-keeping coupling (with its
limiting noise), or the coupling's fine blocks:
* `H`: XFER-1's §§8, 10–11 bundle (owners §10, §8);
* `hWm`, `hnoise`: the retained noise coordinates are Hilbert-basis coordinates of the model's
  white noise (a choice of `N`; IF-09's repair of SV-15.1);
* `hgerm`: SV-13.16's compact inverse Hölder bound for the limit metric (SV-14.2's conclusion);
* `G'`: E-24 coarse increments of the coordinate white noise (they exist);
* the single-replica hypotheses of `i09_replica_fullMixedEventBound` (SV-14.10–14);
* `hblocks`: Proposition 12.17's complete blocks for the SV-14.17 fine labels
  (`I09ReplicaFineBlocksInput`). -/
theorem i09ReplicaDenseInput_of_single_replica (hd : 3 ≤ p.d) [NeZero p.d] (H : XferS11Inputs p)
    (hε : Tendsto ε atTop smallScales) (C : S11LFPPNoiseCoupling p ε I2 I8 N)
    {Wm : WhiteNoiseIndex p.d → N.ΩW → ℝ} (hWm : IsWhiteNoise N.PW Wm)
    (sub : ℕ → ℕ) (hnoise : ∀ j, N.noise (sub j) = Wm (Bridges.coordBasis p.d j))
    (hgerm : S13.SV13_16Input C.P (i09CloseCode C))
    (K : NoiseKernel p.d) (γ : Scale) (μ0 : ProbabilityMeasure (Rd p.d))
    (G' : Scale → Rd p.d → Rd p.d → (ℕ → ℝ) → ℝ)
    (hG' : ∀ r z, E24IsCoarseIncrement GaussianLQG.stdP
      (Bridges.coordLim (Bridges.coordBasis p.d)) K (e24SplitScale γ r) μ0 z (G' r z))
    (hblocks : I09ReplicaFineBlocksInput C sub p.ξ.1 G' (fun r z w => (hG' r z).1 w))
    (Gm : (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) → ℝ)
    (hGmc : ∀ z r n w, Continuous fun x => Gm z r n x w)
    (hGmm : ∀ z r n x, Measurable (Gm z r n x))
    (hGma : ∀ z r n x, Gm z r n x =ᵐ[GaussianLQG.stdP]
      Bridges.coordLim (Bridges.coordBasis p.d) (KernelBand.wnsPt K (r * rscale n) x))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (hτ5 : τ < 1 / 5)
    (ha : 0 < a) (hdecay : (p.d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hns : ∀ q, ∀ᵐ s ∂C.P, (LSCMetric.toFin (i09CloseCode C s)).toExtMetric.Nonsingular q)
    (hsph : CoarseSphereAverageIncrementInput (i09P1 C) (i09W1 C sub) K (i09h1 C))
    {pm : ℝ} (hpm : 0 < pm) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m b i neg, Measurable (fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c z r m b i neg))
    (hmomY : ∀ z r m b i neg, (∫⁻ ws, fineEdgeNorm (i09E1 C) ξ
      (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c z r m b i neg ws ^ pm ∂i09P1 C) ≤ Cm)
    (R : ℕ)
    (hind : ∀ T z r m,
      SeparatedLabelIndependence (i09P1 C) (fun b => (literalGood (fineEdgeNorm (i09E1 C) ξ
        (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence (i09P1 C) (fun b => (niceEvent (literalGood
        (fineEdgeNorm (i09E1 C) ξ (fun z r n x ws => Gm z r n x (coordSel sub ws.1)) c) T z r) m b)ᶜ) R)
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r ℓ v, AEMeasurable (fun ws =>
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x (coordSel sub ws.1)) r ℓ v) ^ a) (i09P1 C))
    (hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ v, (∫⁻ ws,
      (ENNReal.ofReal (c (r * rscale (ℓ + 1))) / shellCrossOpt (toSpace (i09E1 C ws).toExtMetric) ξ
        (fun x => Gm z r (ℓ + 1) x (coordSel sub ws.1)) r ℓ v) ^ a ∂i09P1 C) ≤ Cinv)
    (hinv : DInverseCrossingInput (i09P1 C) (i09E1 C) (fun z r ws =>
      c r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (i09h1 C ws) r (coordEquiv p.d z)))) :
    I09ReplicaDenseInput C :=
  i09ReplicaDenseInput_of_bridged hd H hε C hWm sub hnoise hgerm K γ μ0 G' hG'
    (i09_replica_fullMixedEventBound hd H hε C hWm sub hnoise K Gm hGmc hGmm hGma hξ hQ hτ hτ5 ha
      hdecay hC₀ hCprof c hc hprof hns hsph hpm Cm hCm hYm hmomY R hind Cinv hCinv Lm hY hmom
      hinv)
    hblocks

end Final

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.replica_map_one
#print axioms PositiveQMetric.S14.replica_map_two
#print axioms PositiveQMetric.S14.replica_ae_one
#print axioms PositiveQMetric.S14.replica_ae_two
#print axioms PositiveQMetric.S14.replica_ae_noise_one
#print axioms PositiveQMetric.S14.replica_ae_noise_two
#print axioms PositiveQMetric.S14.condDistrib_blocks_eq_pi
#print axioms PositiveQMetric.S14.replica_iIndepFun_blocks
#print axioms PositiveQMetric.S14.isWhiteNoise_comp_of_map
#print axioms PositiveQMetric.S14.e24IsCoarseIncrement_comp
#print axioms PositiveQMetric.S14.isLength_toFin
#print axioms PositiveQMetric.S14.continuous_val_toFin
#print axioms PositiveQMetric.S14.finiteGeodesics_toFin
#print axioms PositiveQMetric.S14.profileDense_congr_ae
#print axioms PositiveQMetric.S14.fineFailure_iff_of_eq
#print axioms PositiveQMetric.S14.i09_noiseLim_law
#print axioms PositiveQMetric.S14.measurable_coordSel
#print axioms PositiveQMetric.S14.i09ReplicaDenseInput_of_bridged
#print axioms PositiveQMetric.S14.iIndepSet_comp_of_map
#print axioms PositiveQMetric.S14.separatedLabelIndependence_comp_of_map
#print axioms PositiveQMetric.S14.dInverseCrossingInput_comp_of_map
#print axioms PositiveQMetric.S14.coarseSphere_comp_of_map
#print axioms PositiveQMetric.S14.fineShellCrossing_eq_opt
#print axioms PositiveQMetric.S14.continuous_val_toSpace
#print axioms PositiveQMetric.S14.i09_replica_fullMixedEventBound
#print axioms PositiveQMetric.S14.i09ReplicaDenseInput_of_single_replica
