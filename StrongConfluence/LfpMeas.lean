import StrongConfluence.LfpPath
import PositiveQMetric.Appendix.A78
import PositiveQMetric.S12.MetricTests
import NonposCharge.Proofs.S14StrMet

/-!
# Limits of LFPP, measurability: almost sure properties of the limit depend only on its law

`X` lives on one probability space, the hypotheses (M1) to (M3) speak about all of them. An almost sure property is carried over by the law if the exceptional set is null-measurable for the law.
The three sets which occur are projections of Borel sets, so analytic, so null-measurable for every finite measure (`PositiveQMetric.Appendix.lemmaA8_borel_projection`):

* `nullMeasurableSet_range`: the epigraphs of separating lsc metrics;
* `nullMeasurableSet_badLen`: `D(x,y) < D(x,y; B_n)` for all `n`, for some `x`, `y`; for a metric with `Barrier` this is "not a length metric" (`isLength_iff`);
* `nullMeasurableSet_oneFiniteComponent`.

The clause on curves needs no measurability: it holds for every limit (`Barrier.continuousOn`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ}

/-- The space of lsc functions `ℝ^d × ℝ^d → [0,∞]` with the epigraph topology. -/
abbrev Epi (d : ℕ) : Type := Appendix.EpigraphFun (Space d × Space d)

scoped instance : CompactSpace (Epi d) := (Appendix.epigraph_topology (Space d × Space d)).1
scoped instance : MetrizableSpace (Epi d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
scoped instance : SecondCountableTopology (Epi d) := by
  let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
  infer_instance
scoped instance : PolishSpace (Epi d) := by
  let _ : MetricSpace (Epi d) := metrizableSpaceMetric _
  infer_instance
scoped instance : MeasurableSpace (Epi d) := borel _
scoped instance : BorelSpace (Epi d) := ⟨rfl⟩
scoped instance : SecondCountableTopology (LSCMetric (Space d)) := LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

theorem measurable_toEpi : Measurable (LSCMetric.toEpigraph (α := Space d)) := LSCMetric.isEmbedding_toEpigraph.continuous.measurable

/-- A map into the metrics is measurable if its epigraph is. -/
theorem measurable_of_toEpi {Ω : Type*} [MeasurableSpace Ω] {f : Ω → LSCMetric (Space d)} (h : Measurable fun ω => (f ω).toEpigraph) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := LSCMetric.isEmbedding_toEpigraph.isOpen_iff.1 hU
  exact h hV.measurableSet

/-- the evaluation `(e, p) ↦ e(p)` is Borel -/
theorem measurable_eval : Measurable fun q : Epi d × (Space d × Space d) => q.1 q.2 := Appendix.EpigraphFun.lowerSemicontinuous_eval.measurable

/-! ### Projections -/

theorem nullMeasurableSet_proj {T : Type*} [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] {A : Set (Epi d × T)} (hA : MeasurableSet A) (μ : Measure (Epi d)) [IsFiniteMeasure μ] :
    NullMeasurableSet {e | ∃ t, (e, t) ∈ A} μ := by
  convert ((Appendix.lemmaA8_borel_projection hA).2 μ inferInstance).1 using 1
  ext e
  exact ⟨fun ⟨t, h⟩ => ⟨(e, t), h, rfl⟩, fun ⟨⟨e', t⟩, h, he⟩ => ⟨t, by simp only at he; exact he ▸ h⟩⟩

theorem nullMeasurableSet_proj_metric {T : Type*} [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] {A : Set (LSCMetric (Space d) × T)} (hA : MeasurableSet A)
    (μ : Measure (LSCMetric (Space d))) [IsFiniteMeasure μ] : NullMeasurableSet {D | ∃ t, (D, t) ∈ A} μ := by
  have hj : Topology.IsInducing fun q : LSCMetric (Space d) × T => (q.1.toEpigraph, q.2) := LSCMetric.isEmbedding_toEpigraph.isInducing.prodMap Topology.IsInducing.id
  have hc : MeasurableSet[MeasurableSpace.comap (fun q : LSCMetric (Space d) × T => (q.1.toEpigraph, q.2)) (borel (Epi d × T))] A := by
    rw [← borel_comap, ← hj.eq_induced, ← BorelSpace.measurable_eq]; exact hA
  rw [← BorelSpace.measurable_eq] at hc
  obtain ⟨A', hA', rfl⟩ := hc
  exact (nullMeasurableSet_proj hA' (μ.map LSCMetric.toEpigraph)).preimage ⟨measurable_toEpi, Measure.AbsolutelyContinuous.rfl⟩

/-- "is the epigraph of a separating lsc metric" -/
theorem nullMeasurableSet_range (μ : Measure (Epi d)) [IsFiniteMeasure μ] : NullMeasurableSet (range (LSCMetric.toEpigraph (α := Space d))) μ := by
  have hm : ∀ f : Epi d × (Space d × Space d × Space d) → Space d × Space d, Measurable f → Measurable fun q : Epi d × (Space d × Space d × Space d) => q.1 (f q) := fun f hf => measurable_eval.comp (measurable_fst.prodMk hf)
  let A : Set (Epi d × (Space d × Space d × Space d)) := {q | q.1 (q.2.1, q.2.1) ≠ 0} ∪ ({q | q.1 (q.2.1, q.2.2.1) = 0} ∩ {q | q.2.1 ≠ q.2.2.1}) ∪
    {q | q.1 (q.2.1, q.2.2.1) ≠ q.1 (q.2.2.1, q.2.1)} ∪ {q | q.1 (q.2.1, q.2.2.1) + q.1 (q.2.2.1, q.2.2.2) < q.1 (q.2.1, q.2.2.2)}
  have hA : MeasurableSet A := by
    refine (((measurableSet_eq_fun (hm _ (by fun_prop)) measurable_const).compl.union ((measurableSet_eq_fun (hm _ (by fun_prop)) measurable_const).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl)).union (measurableSet_eq_fun (hm _ (by fun_prop)) (hm _ (by fun_prop))).compl).union
      (measurableSet_lt ((hm _ (by fun_prop)).add (hm _ (by fun_prop))) (hm _ (by fun_prop)))
  convert (nullMeasurableSet_proj hA μ).compl using 1
  ext e
  constructor
  · rintro ⟨D, rfl⟩ ⟨⟨x, y, z⟩, ((h | h) | h) | h⟩
    · exact h (D.toExtMetric.self x)
    · exact h.2 ((D.toExtMetric.eq_zero_iff x y).1 h.1)
    · exact h (D.toExtMetric.comm x y)
    · exact absurd (D.toExtMetric.triangle x y z) (not_le.2 h)
  · intro h
    have h' : ∀ x y z, (e, (x, y, z)) ∉ A := fun x y z hA => h ⟨_, hA⟩
    refine ⟨⟨e, ⟨fun x => ?_, fun x y h0 => ?_, fun x y => ?_, fun x y z => ?_⟩, e.2⟩, rfl⟩
    · by_contra h0; exact h' x x x (Or.inl (Or.inl (Or.inl h0)))
    · by_contra hne; exact h' x y y (Or.inl (Or.inl (Or.inr ⟨h0, hne⟩)))
    · by_contra hne; exact h' x y y (Or.inl (Or.inr hne))
    · by_contra hlt; exact h' x y z (Or.inr (not_le.1 hlt))

/-! ### Length metrics -/

/-- some pair is joined only by paths which are longer than its distance, in every ball -/
def BadLen (D : LSCMetric (Space d)) : Prop := ∃ p : Space d × Space d, D p < ⨅ n : ℕ, intDist D.toExtMetric (Metric.closedBall 0 n) p.1 p.2

theorem nullMeasurableSet_badLen (μ : Measure (LSCMetric (Space d))) [IsFiniteMeasure μ] : NullMeasurableSet {D : LSCMetric (Space d) | BadLen D} μ := by
  refine nullMeasurableSet_proj_metric (T := Space d × Space d) (A := {q | q.1 q.2 < ⨅ n : ℕ, intDist q.1.toExtMetric (Metric.closedBall 0 n) q.2.1 q.2.2}) ?_ μ
  refine measurableSet_lt (measurable_eval.comp ((measurable_toEpi.comp measurable_fst).prodMk measurable_snd)) (Measurable.iInf fun n => ?_)
  exact (Proofs.lsc_internal_joint (isCompact_closedBall (0 : Space d) n)).measurable

theorem isLength_iff {D : LSCMetric (Space d)} (hB : Barrier D) : D.toExtMetric.IsLength ↔ ¬ BadLen D := by
  constructor
  · rintro hD ⟨⟨x, y⟩, h⟩
    have h1 := weyl_const D.toExtMetric hD one_pos x y
    rw [ENNReal.ofReal_one, one_mul] at h1
    obtain ⟨P, a, b, hP, hL, ha, hb, hlt⟩ := exists_path_of_weyl_lt (h1.trans_lt h)
    simp only at ha hb
    have h2 : arcIntegral D.toExtMetric (fun _ => (1 : ℝ)) P hP hL = D.toExtMetric.len P a b := by
      unfold arcIntegral
      rw [lintegral_const, ENNReal.ofReal_one, one_mul]
      exact curveArclengthMeasure_univ (D.toExtMetric.pt ∘ P) hP.1 hP.2 hL
    rw [h2] at hlt
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn (hB.continuousOn hP.2)).isBounded.subset_closedBall (0 : Space d)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine absurd (hlt.trans_le (iInf_le _ n)) (not_lt.2 ?_)
    have h3 := internalEDist_le_curveLength (Y := D.toExtMetric.pt '' Metric.closedBall 0 n) hP.1 hP.2 fun t ht => ⟨P t, Metric.closedBall_subset_closedBall hn (hR ⟨t, ht, rfl⟩), rfl⟩
    simp only [Function.comp_apply, ha, hb] at h3
    exact h3
  · intro h x y
    refine le_antisymm ?_ (edist_le_internalEDist univ (D.toExtMetric.pt x) (D.toExtMetric.pt y))
    by_contra hlt
    refine h ⟨(x, y), (not_le.1 hlt).trans_le (le_iInf fun n => internalEDist_anti (subset_univ _) _ _)⟩

/-! ### One component -/

theorem nullMeasurableSet_oneFiniteComponent (μ : Measure (LSCMetric (Space d))) [IsFiniteMeasure μ] : NullMeasurableSet {D : LSCMetric (Space d) | OneFiniteComponent D.toExtMetric} μ := by
  have hev : ∀ {T : Type} [MeasurableSpace T] (f : T → Space d × Space d), Measurable f → Measurable fun q : LSCMetric (Space d) × T => q.1 (f q.2) := fun f hf =>
    measurable_eval.comp ((measurable_toEpi.comp measurable_fst).prodMk (hf.comp measurable_snd))
  have h1 := nullMeasurableSet_proj_metric (T := Space d × Space d) (A := {q | q.2.2 ≠ q.2.1} ∩ {q | q.1 q.2 < ∞})
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl.inter (measurableSet_lt (hev id measurable_id) measurable_const)) μ
  have h2 := nullMeasurableSet_proj_metric (T := (Space d × Space d) × (Space d × Space d))
    (A := ({q | q.2.1.2 ≠ q.2.1.1} ∩ {q | q.1 q.2.1 < ∞}) ∩ ({q | q.2.2.2 ≠ q.2.2.1} ∩ {q | q.1 q.2.2 < ∞}) ∩ {q | q.1 (q.2.1.1, q.2.2.1) = ∞})
    ((((measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl.inter (measurableSet_lt (hev Prod.fst (by fun_prop)) measurable_const)).inter
      ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl.inter (measurableSet_lt (hev Prod.snd (by fun_prop)) measurable_const))).inter
      (measurableSet_eq_fun (hev (fun t : (Space d × Space d) × (Space d × Space d) => (t.1.1, t.2.1)) (by fun_prop)) measurable_const)) μ
  convert h1.inter h2.compl using 1
  ext D
  constructor
  · rintro ⟨⟨x, y, hy, hf⟩, h⟩
    refine ⟨⟨(x, y), hy, hf⟩, ?_⟩
    rintro ⟨⟨⟨x, x'⟩, ⟨y, y'⟩⟩, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact (h x ⟨x', h1, h2⟩ y ⟨y', h3, h4⟩).ne h5
  · rintro ⟨⟨⟨x, y⟩, hy, hf⟩, h⟩
    refine ⟨⟨x, y, hy, hf⟩, fun x hx y hy => ?_⟩
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    by_contra h5
    exact h ⟨((x, x'), (y, y')), ⟨⟨h1, h2⟩, h3, h4⟩, not_lt_top_iff.1 h5⟩

/-! ### Transfer through the law -/

/-- a null-measurable property which holds almost surely for `h` holds almost surely for the law of `h` -/
theorem ae_map_of_nullMeasurable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {h : Ω → S} (hh : AEMeasurable h P) {p : S → Prop} (hp : NullMeasurableSet {s | p s} (P.map h))
    (hae : ∀ᵐ ω ∂P, p (h ω)) : ∀ᵐ s ∂(P.map h), p s := by
  obtain ⟨t, hts, ht, hte⟩ := hp.compl.exists_measurable_subset_ae_eq
  have h1 : P.map h t = 0 := by
    rw [Measure.map_apply_of_aemeasurable hh ht]
    exact measure_mono_null (fun ω hω => hts hω) hae
  exact (measure_congr hte).symm.trans h1

theorem ae_map_of_metric {S : Type*} [MeasurableSpace S] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → S} (hh : Measurable h) {D : S → LSCMetric (Space d)}
    (hD : AEMeasurable D (P.map h)) {p : LSCMetric (Space d) → Prop} (hp : ∀ (μ : Measure (LSCMetric (Space d))) [IsFiniteMeasure μ], NullMeasurableSet {D | p D} μ) (hae : ∀ᵐ ω ∂P, p (D (h ω))) :
    ∀ᵐ s ∂(P.map h), p (D s) := by
  refine ae_map_of_nullMeasurable hh.aemeasurable (p := fun s => p (D s)) ?_ hae
  have h1 : NullMeasurableSet {s | p (hD.mk D s)} (P.map h) := (hp ((P.map h).map (hD.mk D))).preimage ⟨hD.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩
  refine h1.congr ?_
  filter_upwards [hD.ae_eq_mk] with s hs
  exact propext (by rw [hs])

/-- A map into the metrics is measurable up to a null set if its epigraph is. -/
theorem aemeasurable_of_toEpi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → LSCMetric (Space d)} (h : AEMeasurable (fun ω => (f ω).toEpigraph) P) : AEMeasurable f P := by
  classical
  obtain ⟨g, hg, hfg⟩ := h
  obtain ⟨R, hRs, hR, hRe⟩ := (nullMeasurableSet_range (d := d) (P.map g)).exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ ω ∂P, g ω ∈ R := by
    refine ae_of_ae_map hg.aemeasurable (p := fun e => e ∈ R) ?_
    have h2 := ae_map_of_nullMeasurable hg.aemeasurable (p := fun e => e ∈ range (LSCMetric.toEpigraph (α := Space d))) (nullMeasurableSet_range _) (hfg.mono fun ω hω => ⟨f ω, hω⟩)
    filter_upwards [h2, hRe] with e he he'
    exact (iff_of_eq he').2 he
  let D₀ : LSCMetric (Space d) := S12.infiniteDiscreteMetric (Space d)
  let f' : Ω → LSCMetric (Space d) := fun ω => if h : g ω ∈ R then (hRs h).choose else D₀
  refine ⟨f', measurable_of_toEpi ?_, ?_⟩
  · have : (fun ω => (f' ω).toEpigraph) = fun ω => if g ω ∈ R then g ω else D₀.toEpigraph := funext fun ω => by
      by_cases h : g ω ∈ R
      · simp only [f', h, dite_true, ite_true]; exact (hRs h).choose_spec
      · simp only [f', h, dite_false, ite_false]
    rw [this]
    exact Measurable.ite (hg hR) hg measurable_const
  · filter_upwards [hfg, h1] with ω h2 h3
    refine LSCMetric.toEpigraph_injective ?_
    simp only [f', h3, dite_true]
    rw [h2]; exact (hRs h3).choose_spec.symm

end StrongConfluence.Lfp
