import AllChargeCovariance.PulDet
import AllChargeCovariance.PulMap
import AllChargeCovariance.PlaneCoupling
import AllChargeCovariance.GluSpace
import NonposCharge.Proofs.S14SysC
import NonposCharge.Proofs.S13Bor

/-!
# The pulled-back metric is a Borel function of the field

* `pullL φ W X`: the pull-back as an lsc metric; `X ↦ pullL φ W X` is a Borel map of `LSCMetric (Space d)`, which is a standard Borel space.
* `Dat`: the data `(Y, g, f)` on one probability space: `g` is admissible with continuous part `f`, and `g = Y^φ` on `φ(N)`.
* `pull_eq_of_dat`: two representations on the same space give almost surely the same pull-back.
* `exists_functional`: `pullL φ W (D g) = G(Y)` almost surely, `G` Borel (conditionally independent copies).
* `transfer`: the same `G` works for every representation of a field with the same law.
* `isWholeSpaceField_mix`: a countable mixture of whole-space fields is a whole-space field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance.Pul

attribute [local instance] cylinder

variable {d : ℕ}

/-- A space with a measurable embedding into a standard Borel space is standard Borel. -/
theorem std_of_embedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] {f : α → β} (hf : MeasurableEmbedding f) : StandardBorelSpace α := by
  have := hf.measurableSet_range.standardBorel
  obtain ⟨τ, hb, hp⟩ := this.polish
  let e : α ≃ range f := Equiv.ofInjective f hf.injective
  let σ : TopologicalSpace α := τ.induced e
  refine ⟨σ, ⟨?_⟩, e.polishSpace_induced⟩
  rw [borel_comap, ← hb.measurable_eq, ← hf.comap_eq]
  exact (MeasurableSpace.comap_comp (g := e) (f := Subtype.val)).symm

local instance pulMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance pulBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

/-- `LSCMetric (ℝ^d)` is a standard Borel space. -/
theorem std_lscMetric : StandardBorelSpace (LSCMetric (Space d)) := by
  have := Proofs.Sys14.std_lsc (d := d)
  have hr : range (LSCMetric.toEpigraph : LSCMetric (Space d) → LSC d) = {φ : LSC d | SupercriticalLQGUniqueness.IsExtMetric (φ : Space d × Space d → ℝ≥0∞)} := by
    ext φ
    exact ⟨fun ⟨D, hD⟩ => hD ▸ D.2.1, fun h => ⟨⟨φ.1, h, φ.2⟩, rfl⟩⟩
  exact std_of_embedding (LSCMetric.isEmbedding_toEpigraph.measurableEmbedding (hr ▸ Proofs.measurableSet_isExtMetric))

section PullL
variable {φ : Space d → Space d} {W : Set (Space d)}

/-- The pull-back as an lsc metric. -/
def pullL (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) (X : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨pull φ W X.toExtMetric, (pull φ W X.toExtMetric).isExtMetric, (lsc_pull hW hc hφ).comp (g := fun p : Space d × Space d => (X, p)) (by fun_prop)⟩

theorem toExtMetric_pullL (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) (X : LSCMetric (Space d)) :
    (pullL hW hc hφ X).toExtMetric = pull φ W X.toExtMetric := rfl

theorem measurable_pullL (hW : IsCompact W) (hc : ContinuousOn φ W) (hφ : InjOn φ W) : Measurable (pullL hW hc hφ) := by
  refine measurable_of_isClosed fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.1 hs
  have h : Measurable fun X : LSCMetric (Space d) => (LSCMetric.toEpigraph (pullL hW hc hφ X) : LSC d) := by
    refine S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter
      ((lsc_pull hW hc hφ).comp (g := fun q : LSCMetric (Space d) × K => (q.1, (q.2 : Space d × Space d))) (by fun_prop))).measurable
    simp only [iInf_subtype']
    exact h2
  exact h ht.measurableSet

end PullL

theorem measurable_confPush {U V : Opens (Space d)} (q : ℝ) (φ : ConformalDiffeo U V) : Measurable (confPush q φ : 𝓓'(U, ℝ) → 𝓓'(V, ℝ)) := by
  refine ST.measurable_cylinder_iff.2 fun ψ => ?_
  simp only [confPush, ST.confPull_apply]
  exact (ST.measurable_cylinder_iff.1 measurable_id _).add_const _

/-- `(g, f)` represents `Y^φ` on `φ(N)`; `f` is the continuous part of `g`. -/
structure Dat {U V : Opens (Space d)} (q : ℝ) (φ : ConformalDiffeo U V) (N : Opens (Space d)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → 𝓓'(U, ℝ))
    (g : Ω → Distribution d) (f : Ω → C(Space d, ℝ)) : Prop where
  mY : Measurable Y
  mg : Measurable g
  mf : Measurable f
  whole : IsWholeSpaceField (E := Space d) (fun ω => g ω - Distribution.ofFun ⊤ (f ω) volume ⊤) P
  eq : ∀ᵐ ω ∂P, restr (Glu.img φ N) (g ω) = restr (Glu.img φ N) (confPush q φ (Y ω))

section Functional
variable {U V : Opens (Space d)} {q : ℝ} {φ : ConformalDiffeo U V} {N : Opens (Space d)} {W : Set (Space d)} {D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → 𝓓'(U, ℝ)} {g : Ω → Distribution d} {f : Ω → C(Space d, ℝ)}

theorem Dat.adm (h : Dat q φ N P Y g f) : IsAdmissible (E := Space d) g P := ⟨h.mg, f, h.mf, h.whole⟩

theorem image_sub (φ : ConformalDiffeo U V) (hWN : W ⊆ N) (hN : N ≤ U) : φ.toFun '' W ⊆ Glu.img φ N := by
  rintro _ ⟨x, hx, rfl⟩; exact Glu.mem_img φ hN (hWN hx)

/-- Two admissible fields which both represent `Y^φ` near `φ(W)`. -/
theorem pull_eq_of_rep (hD : Plane.NiceRule (E := Space d) D) [IsProbabilityMeasure P] {N' : Opens (Space d)} (hWN : W ⊆ N) (hN : N ≤ U) (hWN' : W ⊆ N') {g' : Ω → Distribution d}
    (hg : IsAdmissible (E := Space d) g P) (hg' : IsAdmissible (E := Space d) g' P) (h : ∀ᵐ ω ∂P, restr (Glu.img φ N) (g ω) = restr (Glu.img φ N) (confPush q φ (Y ω)))
    (h' : ∀ᵐ ω ∂P, restr (Glu.img φ N') (g' ω) = restr (Glu.img φ N') (confPush q φ (Y ω))) :
    ∀ᵐ ω ∂P, pull φ.toFun W (D (g ω)).toExtMetric = pull φ.toFun W (D (g' ω)).toExtMetric := by
  have i1 : Glu.img φ (N ⊓ N') ≤ Glu.img φ N := fun y hy => ⟨hy.1, hy.2.1⟩
  have i2 : Glu.img φ (N ⊓ N') ≤ Glu.img φ N' := fun y hy => ⟨hy.1, hy.2.2⟩
  have h3 : ∀ᵐ ω ∂P, restr (Glu.img φ (N ⊓ N')) (g ω) = restr (Glu.img φ (N ⊓ N')) (g' ω) := by
    filter_upwards [h, h'] with ω e1 e2
    rw [← ST.restr_restr i1 le_top (g ω), e1, ← ST.restr_restr i2 le_top (g' ω), e2, ST.restr_restr i1 (Glu.img_le φ N), ST.restr_restr i2 (Glu.img_le φ N')]
  filter_upwards [hD.loc' P g g' hg hg' _ h3] with ω hω
  exact pull_congr _ _ fun x y => hω _ (image_sub φ (fun x hx => ⟨hWN hx, hWN' hx⟩) (inf_le_left.trans hN)) x y

theorem measurableSet_rep (q : ℝ) (φ : ConformalDiffeo U V) (N : Opens (Space d)) :
    MeasurableSet {b : 𝓓'(U, ℝ) × (Distribution d × C(Space d, ℝ)) | restr (Glu.img φ N) b.2.1 = restr (Glu.img φ N) (confPush q φ b.1)} := by
  have : StandardBorelSpace 𝓓'(Glu.img φ N, ℝ) := HigherDimLQGMetric.standardBorelSpace_distOn (U := Glu.img φ N)
  exact measurableSet_eq_fun (ST.measurable_restr _ (measurable_fst.comp measurable_snd)) (ST.measurable_restr _ ((measurable_confPush q φ).comp measurable_fst))

/-- **The pull-back is a Borel function of the field.** -/
theorem Dat.exists_functional (h : Dat q φ N P Y g f) (hD : Plane.NiceRule (E := Space d) D) (hDm : Measurable D) [IsProbabilityMeasure P] (hW : IsCompact W) (hWN : W ⊆ N) (hN : N ≤ U)
    (hc : ContinuousOn φ.toFun W) (hφ : InjOn φ.toFun W) :
    ∃ G : 𝓓'(U, ℝ) → LSCMetric (Space d), Measurable G ∧ ∀ᵐ ω ∂P, G (Y ω) = pullL hW hc hφ (D (g ω)) := by
  have hsT : StandardBorelSpace (Distribution d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := (⊤ : Opens (Space d)))
  have hsb : StandardBorelSpace (Distribution d × C(Space d, ℝ)) := inferInstance
  have := std_lscMetric (d := d)
  have : Nonempty (LSCMetric (Space d)) := ⟨D 0⟩
  have hYm : Measurable fun ω => (g ω, f ω) := h.mg.prodMk h.mf
  have hmf : Measurable fun q : Ω × (Distribution d × C(Space d, ℝ)) => (Y q.1, q.2) := (h.mY.comp measurable_fst).prodMk measurable_snd
  let ν := LQGMetric.condCopyMeasure (fun ω => (g ω, f ω)) Y P h.mY
  have hsnd := LQGMetric.condCopyMeasure_map_snd (μ := P) (X := Y) (Y := fun ω => (g ω, f ω)) h.mY hYm
  have hfst := LQGMetric.condCopyMeasure_fst (Y := fun ω => (g ω, f ω)) (μ := P) h.mY
  have hπ : MeasurePreserving (Prod.fst : Ω × (Distribution d × C(Space d, ℝ)) → Ω) ν P := ⟨measurable_fst, hfst⟩
  have hν : IsProbabilityMeasure ν := Plane.isProb_of_mp hπ
  have hlaw2 : ν.map Prod.snd = P.map fun ω => (g ω, f ω) := by
    have h1 := congrArg (Measure.map Prod.snd) hsnd
    rwa [Measure.map_map measurable_snd hmf, Measure.map_map measurable_snd (h.mY.prodMk hYm)] at h1
  have ha1 : IsAdmissible (E := Space d) (fun q : Ω × (Distribution d × C(Space d, ℝ)) => g q.1) ν := ST.IsAdmissible.comp hπ h.adm
  have ha2 : IsAdmissible (E := Space d) (fun q : Ω × (Distribution d × C(Space d, ℝ)) => q.2.1) ν := Plane.isAdmissible_of_law h.mg h.mf h.whole measurable_snd hlaw2
  have he1 : ∀ᵐ p ∂ν, restr (Glu.img φ N) (g p.1) = restr (Glu.img φ N) (confPush q φ (Y p.1)) := hπ.quasiMeasurePreserving.ae h.eq
  have he2 : ∀ᵐ p ∂ν, restr (Glu.img φ N) p.2.1 = restr (Glu.img φ N) (confPush q φ (Y p.1)) := by
    have h1 : ∀ᵐ b ∂(P.map fun ω => (Y ω, (g ω, f ω))), restr (Glu.img φ N) b.2.1 = restr (Glu.img φ N) (confPush q φ b.1) :=
      (ae_map_iff (h.mY.prodMk hYm).aemeasurable (measurableSet_rep q φ N)).2 h.eq
    rw [← hsnd] at h1
    exact ae_of_ae_map hmf.aemeasurable h1
  have hdet := SupercriticalConformalCovariance.Transport.ae_determined_of_data_copy_eq P Y (fun ω => (g ω, f ω)) (fun b => pullL hW hc hφ (D b.1)) h.mY hYm
    ((measurable_pullL hW hc hφ).comp (hDm.comp measurable_fst)) (by
      filter_upwards [pull_eq_of_rep (Y := fun p : Ω × (Distribution d × C(Space d, ℝ)) => Y p.1) hD hWN hN hWN ha1 ha2 he1 he2] with p hp
      exact Subtype.ext (funext fun x => congrArg (fun M : ExtMetric (Space d) => M x) hp))
  obtain ⟨G, hG, hGe⟩ := hdet
  exact ⟨G, hG, hGe.mono fun ω h => h.symm⟩

/-- **Transfer by laws.** -/
theorem Dat.transfer (h : Dat q φ N P Y g f) (hD : Plane.NiceRule (E := Space d) D) (hDm : Measurable D) [IsProbabilityMeasure P] (hW : IsCompact W) (hWN : W ⊆ N) (hN : N ≤ U)
    (hc : ContinuousOn φ.toFun W) (hφ : InjOn φ.toFun W) {G : 𝓓'(U, ℝ) → LSCMetric (Space d)} (hG : Measurable G) (hGe : ∀ᵐ ω ∂P, G (Y ω) = pullL hW hc hφ (D (g ω)))
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y' : Ω' → 𝓓'(U, ℝ)} (hY' : Measurable Y') (hlaw : P'.map Y' = P.map Y) {N' : Opens (Space d)} (hWN' : W ⊆ N')
    {g' : Ω' → Distribution d} (hg' : IsAdmissible (E := Space d) g' P') (h' : ∀ᵐ ω ∂P', restr (Glu.img φ N') (g' ω) = restr (Glu.img φ N') (confPush q φ (Y' ω))) :
    ∀ᵐ ω ∂P', (G (Y' ω)).toExtMetric = pull φ.toFun W (D (g' ω)).toExtMetric := by
  have hsT : StandardBorelSpace (Distribution d) := HigherDimLQGMetric.standardBorelSpace_distOn (U := (⊤ : Opens (Space d)))
  have hsb : StandardBorelSpace (Distribution d × C(Space d, ℝ)) := inferInstance
  have := std_lscMetric (d := d)
  have : Nonempty (LSCMetric (Space d)) := ⟨D 0⟩
  have hYm : Measurable fun ω => (g ω, f ω) := h.mg.prodMk h.mf
  obtain ⟨Q', hQ', hDes, hRl⟩ := Plane.exists_copy P' P (Y := fun ω => (g ω, f ω)) hY' h.mY hYm hlaw
  have hmf : Measurable fun q : Ω' × (Distribution d × C(Space d, ℝ)) => (Y' q.1, q.2) := (hY'.comp measurable_fst).prodMk measurable_snd
  have hlaw2 : Q'.map Prod.snd = P.map fun ω => (g ω, f ω) := by
    have h1 := congrArg (Measure.map Prod.snd) hRl
    rwa [Measure.map_map measurable_snd hmf, Measure.map_map measurable_snd (h.mY.prodMk hYm)] at h1
  have ha2 : IsAdmissible (E := Space d) (fun q : Ω' × (Distribution d × C(Space d, ℝ)) => q.2.1) Q' := Plane.isAdmissible_of_law h.mg h.mf h.whole measurable_snd hlaw2
  have ha1 : IsAdmissible (E := Space d) (fun q : Ω' × (Distribution d × C(Space d, ℝ)) => g' q.1) Q' := ST.IsAdmissible.comp hDes.1 hg'
  have move : ∀ {S : Set (𝓓'(U, ℝ) × (Distribution d × C(Space d, ℝ)))}, MeasurableSet S → (∀ᵐ ω ∂P, (Y ω, (g ω, f ω)) ∈ S) → ∀ᵐ p ∂Q', (Y' p.1, p.2) ∈ S := fun {S} hS hs => by
    have h1 : ∀ᵐ b ∂(P.map fun ω => (Y ω, (g ω, f ω))), b ∈ S := (ae_map_iff (h.mY.prodMk hYm).aemeasurable hS).2 hs
    rw [← hRl] at h1
    exact ae_of_ae_map hmf.aemeasurable h1
  have he2 := move (measurableSet_rep q φ N) h.eq
  have hG2 := move (S := {b | G b.1 = pullL hW hc hφ (D b.2.1)}) (measurableSet_eq_fun (hG.comp measurable_fst) ((measurable_pullL hW hc hφ).comp (hDm.comp (measurable_fst.comp measurable_snd)))) hGe
  refine hDes.2 _ ?_
  filter_upwards [hG2, pull_eq_of_rep (Y := fun p : Ω' × (Distribution d × C(Space d, ℝ)) => Y' p.1) hD hWN hN hWN' ha2 ha1 he2 (hDes.1.quasiMeasurePreserving.ae h')] with p h1 h2
  rw [← h2, show G (Y' p.1) = pullL hW hc hφ (D p.2.1) from h1]
  rfl

end Functional

open SmallGammaGeodesics.CC (mixMeasure exists_pos_weights isProbabilityMeasure_mixMeasure measurable_of_sigma map_mixMeasure sum_smul_eq_of_tsum_eq_one ae_of_ae_mixMeasure measurable_sigmaMk) in
/-- Data on countably many spaces can be put on one space, their mixture. -/
theorem exists_mix {U V : Opens (Space d)} {q : ℝ} {φ : ConformalDiffeo U V} {N : Opens (Space d)} {ι : Type} [Countable ι] [Nonempty ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {Y : ∀ i, Ω i → 𝓓'(U, ℝ)} {g : ∀ i, Ω i → Distribution d} {f : ∀ i, Ω i → C(Space d, ℝ)} (h : ∀ i, Dat q φ N (P i) (Y i) (g i) (f i)) :
    ∃ M : Measure (Sigma Ω), IsProbabilityMeasure M ∧ (∀ p : Sigma Ω → Prop, (∀ᵐ x ∂M, p x) → ∀ i, ∀ᵐ ω ∂P i, p ⟨i, ω⟩) ∧
      Dat q φ N M (fun x => Y x.1 x.2) (fun x => g x.1 x.2) fun x => f x.1 x.2 := by
  obtain ⟨w, hw0, hw1⟩ := exists_pos_weights ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hX : Measurable fun x : Sigma Ω => g x.1 x.2 - Distribution.ofFun ⊤ (f x.1 x.2) volume ⊤ := measurable_of_sigma fun i => (h i).whole.measurable
  refine ⟨mixMeasure w P, isProbabilityMeasure_mixMeasure hw1, fun p hp i => ae_of_ae_mixMeasure hw0 hp i, measurable_of_sigma fun i => (h i).mY, measurable_of_sigma fun i => (h i).mg,
    measurable_of_sigma fun i => (h i).mf, ?_, ?_⟩
  · have hL := fun i => (ST.isWholeSpaceField_iff_LGF _ _).1 (h i).whole
    refine (ST.isWholeSpaceField_iff_LGF _ _).2 (w3b_isWholeSpaceLGF_of_map_pairProc_eq (hL i₀) hX ?_)
    rw [map_mixMeasure (measurable_pairProc hX)]
    have e : ∀ i, (P i).map (fun ω => pairProc (fun x : Sigma Ω => g x.1 x.2 - Distribution.ofFun ⊤ (f x.1 x.2) volume ⊤) ⟨i, ω⟩) =
        (P i₀).map (pairProc fun ω => g i₀ ω - Distribution.ofFun ⊤ (f i₀ ω) volume ⊤) := fun i => (hL i).map_pairProc_eq (hL i₀)
    simp only [e]
    exact sum_smul_eq_of_tsum_eq_one hw1 _
  · refine Measure.ae_sum_iff.2 fun i => Measure.ae_smul_measure ?_ _
    have : StandardBorelSpace 𝓓'(Glu.img φ N, ℝ) := HigherDimLQGMetric.standardBorelSpace_distOn (U := Glu.img φ N)
    refine (ae_map_iff (measurable_sigmaMk i).aemeasurable (measurableSet_eq_fun ?_ ?_)).2 (h i).eq
    · exact ST.measurable_restr _ (measurable_of_sigma fun i => (h i).mg)
    · exact ST.measurable_restr _ ((measurable_confPush q φ).comp (measurable_of_sigma fun i => (h i).mY))

end AllChargeCovariance.Pul
