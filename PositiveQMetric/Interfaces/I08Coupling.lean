import PositiveQMetric.Interfaces.I08Inputs
import PositiveQMetric.Appendix.A56
import PositiveQMetric.S12.EnvelopeBorel
import LQGMetric.Meas.CR
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# I08: the enhanced coupled extraction (SV-11.2) and the passage to a metric coupling

SV-11.2, §12.2 "A countable construction" (paper p. 41, text lines 2217–2228): "Extract jointly
the field, …, the success indicators, … These are tight countably many coordinates. Lemma A.6
makes their convergence simultaneous in one coupling. The field coordinates retain their fixed
joint law, and the smooth prelimit metrics remain measurable functions of the prelimit field
copies in this representation."

A.4 (compact Polish epigraph space) and A.6 (coupled subsequence) applied to the joint law of
the field-model coordinate, the normalized LFPP epigraph coordinate and an arbitrary countable
array of measurable Boolean labels of the field (the retained success bits of Lemma 12.1). The
field marginal is fixed, hence tight; the other two coordinates live in compact spaces.
Metric values are then formed on a measurable probability-one subspace, so no metric is
assigned arbitrarily off that event (`i08_metricCoupling_of_raw`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : BorelSpace (Appendix.EpigraphFun X) := ⟨rfl⟩

/-- Countable Boolean arrays form a Polish space (needed for A.6). -/
local instance {ι : Type} [Countable ι] : PolishSpace (ι → Bool) :=
  { toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := inferInstance }

theorem continuous_normalizedLFPP (p : Parameters)
    (ε : Scale) (h : Distribution p.d) :
    Continuous (normalizedLFPP p ε h) :=
  (ENNReal.continuous_const_mul (a := ENNReal.ofReal ((a p ε)⁻¹))
    ENNReal.ofReal_ne_top).comp
      (continuous_lfppDistance p.ξ.1 p.ρ ε h)

/-- The normalized LFPP distance as a point of A.4's epigraph space. -/
def i08PrelimitEpigraph (p : Parameters)
    (ε : Scale) (h : Distribution p.d) : Appendix.EpigraphFun (Space p.d × Space p.d) :=
  ⟨normalizedLFPP p ε h, (continuous_normalizedLFPP p ε h).lowerSemicontinuous⟩

theorem measurable_i08PrelimitEpigraph (p : Parameters)
    (ε : Scale) : Measurable (i08PrelimitEpigraph p ε) := by
  apply S12.measurable_epigraphFun_of_compactMinima
  intro K _
  apply LQGMetric.measurable_biInf_of_continuous
  · exact fun h => continuous_normalizedLFPP p ε h
  · intro z
    exact measurable_const.mul
      (measurable_lfppDistanceIn p.ξ.1 p.ρ ε isOpen_univ z.1 z.2)

theorem normalizedLFPP_self (p : Parameters) (ε : Scale)
    (h : Distribution p.d) (x : Space p.d) : normalizedLFPP p ε h (x, x) = 0 := by
  unfold normalizedLFPP
  rw [← lfppMetric_edist]
  simp

theorem normalizedLFPP_symm (p : Parameters) (ε : Scale)
    (h : Distribution p.d) (x y : Space p.d) :
    normalizedLFPP p ε h (x, y) = normalizedLFPP p ε h (y, x) := by
  unfold normalizedLFPP
  rw [← lfppMetric_edist, ← lfppMetric_edist, edist_comm]

/-- The elementary metric axioms that are closed under epigraph limits.
Separation and the triangle inequality require the source's annular argument. -/
theorem i08_self_symm_of_epiConverges {X : Type*} [TopologicalSpace X]
    {F : ℕ → X × X → ℝ≥0∞} {f : X × X → ℝ≥0∞}
    (hF : EpiConverges F f)
    (hself : ∀ n x, F n (x, x) = 0)
    (hsymm : ∀ n x y, F n (x, y) = F n (y, x)) :
    (∀ x, f (x, x) = 0) ∧ ∀ x y, f (x, y) = f (y, x) := by
  constructor
  · intro x
    have h := hF.1 (fun _ => (x, x)) (x, x) tendsto_const_nhds
    simp only [hself, liminf_const] at h
    exact le_zero_iff.mp h
  · have hle (x y : X) : f (x, y) ≤ f (y, x) := by
      obtain ⟨z, hz, hrec⟩ := hF.2 (y, x)
      have hswap : Tendsto (fun n => (z n).swap) atTop (𝓝 (x, y)) :=
        (continuous_swap.tendsto (y, x)).comp hz
      have h := hF.1 (fun n => (z n).swap) (x, y) hswap
      have heq : (fun n => F n (z n).swap) = fun n => F n (z n) := by
        funext n
        exact hsymm n (z n).2 (z n).1
      rw [heq, hrec.liminf_eq] at h
      exact h
    exact fun x y => le_antisymm (hle x y) (hle y x)

/-- **SV-11.2, enhanced extraction** (A.4 + A.6), with an arbitrary countable array of
measurable Boolean labels of the prelimit field retained jointly with the field and the
normalized LFPP epigraph coordinate. The field-model input is used only to pass all test
pairings through the same almost-sure convergence. The retained labels converge almost surely
(hence are eventually constant, `s11_bit_eventually_eq`), and at each stage they are a.s. the
labels of that stage's own field copy. -/
theorem i08_enhancedCompactness (p : Parameters) (hmodel : I08FieldRealizationInput p)
    {ι : Type} [Countable ι] (bitsOf : Scale → Distribution p.d → ι → Bool)
    (hbits : ∀ ε i, Measurable fun h => bitsOf ε h i)
    (ε : ℕ → Scale) (hε : Tendsto ε atTop smallScales) :
    ∃ (φ : ℕ → ℕ) (C : I08RawCoupling p) (B : ℕ → C.Ω → ι → Bool) (R : C.Ω → ι → Bool),
      StrictMono φ ∧ I08IsRawCoupledLimit p (ε ∘ φ) C ∧
      (∀ n, Measurable (B n)) ∧ Measurable R ∧
      (∀ n, ∀ᵐ ω ∂C.P, B n ω = bitsOf (ε (φ n)) (C.fields n ω)) ∧
      ∀ᵐ ω ∂C.P, Tendsto (fun n => B n ω) atTop (𝓝 (R ω)) := by
  obtain ⟨S, tS, mS, hPolish, hBorel, ν, realize, hr, hνlaw, htest⟩ := hmodel
  let := tS
  let := mS
  let := hPolish
  let := hBorel
  let E := Appendix.EpigraphFun (Space p.d × Space p.d)
  let T := E × (ι → Bool)
  have hbm (n : ℕ) : Measurable fun h => bitsOf (ε n) h :=
    Measurable.of_eval fun i => hbits (ε n) i
  let build (n : ℕ) (s : S) : S × T :=
    (s, i08PrelimitEpigraph p (ε n) (realize s), bitsOf (ε n) (realize s))
  have hb (n : ℕ) : Measurable (build n) :=
    measurable_id.prodMk (((measurable_i08PrelimitEpigraph p (ε n)).comp hr).prodMk
      ((hbm n).comp hr))
  let μ : ℕ → ProbabilityMeasure (S × T) := fun n => ν.map (build n)
  have hfst (n : ℕ) : (μ n : Measure (S × T)).fst = (ν : Measure S) := by
    change (((ν : Measure S).map (build n)).map Prod.fst) = _
    rw [Measure.map_map measurable_fst (hb n)]
    exact Measure.map_id
  have ht : IsTightMeasureSet (range fun n => (μ n : Measure (S × T))) := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := (ν : Measure S))).subset
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_singleton_iff.mpr (hfst n)
    · exact IsTightMeasureSet.of_compactSpace
  obtain ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw, hconv⟩ :=
    Appendix.lemmaA6_coupledSubsequence μ ht
  let := mΩ
  let := hP
  have hfieldlaw (n : ℕ) :
      P.map (fun ω => (Zk n ω).1) = (ν : Measure S) := by
    change P.map (Prod.fst ∘ Zk n) = _
    rw [← Measure.map_map measurable_fst (hZk n), hlaw n]
    exact hfst (φ n)
  have hfieldconv : ∀ᵐ ω ∂P,
      Tendsto (fun n => (Zk n ω).1) atTop (𝓝 (Z ω).1) :=
    hconv.mono fun _ h => h.fst_nhds
  have hlimitlaw : P.map (fun ω => (Z ω).1) = (ν : Measure S) := by
    have hlim := (tendstoInDistribution_of_ae_tendsto
      (fun n => (hZk n).fst.aemeasurable) hZ.fst.aemeasurable hfieldconv).tendsto
    have heq : (fun n : ℕ =>
        (⟨P.map (fun ω => (Zk n ω).1), inferInstance⟩ : ProbabilityMeasure S)) =
        fun _ => ν := by
      funext n
      exact Subtype.ext (hfieldlaw n)
    rw [heq] at hlim
    exact congrArg (fun m : ProbabilityMeasure S => (m : Measure S))
      (tendsto_nhds_unique hlim tendsto_const_nhds)
  -- the graph relation for the epigraph coordinate
  have hgraph (n : ℕ) : ∀ᵐ ω ∂P,
      (Zk n ω).2.1 = i08PrelimitEpigraph p (ε (φ n)) (realize (Zk n ω).1) := by
    apply ae_of_ae_map (μ := P) (f := Zk n)
      (p := fun z : S × T => z.2.1 = i08PrelimitEpigraph p (ε (φ n)) (realize z.1))
      (hZk n).aemeasurable
    rw [hlaw n]
    change ∀ᵐ z ∂(ν : Measure S).map (build (φ n)),
      z.2.1 = i08PrelimitEpigraph p (ε (φ n)) (realize z.1)
    apply (ae_map_iff (hb (φ n)).aemeasurable
      (measurableSet_eq_fun measurable_snd.fst
        ((measurable_i08PrelimitEpigraph p (ε (φ n))).comp
          (hr.comp measurable_fst)))).mpr
    exact ae_of_all _ fun _ => rfl
  -- the graph relation for each retained label
  have hgraphBit (n : ℕ) (i : ι) : ∀ᵐ ω ∂P,
      (Zk n ω).2.2 i = bitsOf (ε (φ n)) (realize (Zk n ω).1) i := by
    apply ae_of_ae_map (μ := P) (f := Zk n)
      (p := fun z : S × T => z.2.2 i = bitsOf (ε (φ n)) (realize z.1) i)
      (hZk n).aemeasurable
    rw [hlaw n]
    change ∀ᵐ z ∂(ν : Measure S).map (build (φ n)),
      z.2.2 i = bitsOf (ε (φ n)) (realize z.1) i
    apply (ae_map_iff (hb (φ n)).aemeasurable
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.snd)
        ((hbits (ε (φ n)) i).comp (hr.comp measurable_fst)))).mpr
    exact ae_of_all _ fun _ => rfl
  let C : I08RawCoupling p :=
    { Ω := Ω
      measurableSpace := mΩ
      P := P
      fields := fun n ω => realize (Zk n ω).1
      field := fun ω => realize (Z ω).1
      limit := fun ω => (Z ω).2.1 }
  refine ⟨φ, C, fun n ω => (Zk n ω).2.2, fun ω => (Z ω).2.2, hφ,
    ⟨hε.comp hφ.tendsto_atTop, hP, ?_, hr.comp hZ.fst, ?_, hZ.snd.fst, ?_⟩,
    fun n => (hZk n).snd.snd, hZ.snd.snd, fun n => ?_, hconv.mono fun _ h => h.snd_nhds.snd_nhds⟩
  · intro n
    refine ⟨hr.comp (hZk n).fst, ?_⟩
    change P.map (realize ∘ fun ω => (Zk n ω).1) = _
    rw [← Measure.map_map hr (hZk n).fst, hfieldlaw n, hνlaw]
  · change P.map (realize ∘ fun ω => (Z ω).1) = _
    rw [← Measure.map_map hr hZ.fst, hlimitlaw, hνlaw]
  · filter_upwards [hconv, ae_all_iff.mpr hgraph] with ω hω hgraphω
    refine ⟨fun ψ => ((htest ψ).tendsto (Z ω).1).comp hω.fst_nhds, ?_⟩
    have hepi := hω.snd_nhds.fst_nhds
    have heq : (fun n => (Zk n ω).2.1) = fun n =>
        i08PrelimitEpigraph p (ε (φ n)) (realize (Zk n ω).1) := funext hgraphω
    rw [heq] at hepi
    exact Appendix.EpigraphFun.tendsto_iff_epiConverges.mp hepi
  · filter_upwards [ae_all_iff.mpr (hgraphBit n)] with ω hω
    exact funext hω

/-- Once the two geometric clauses hold, restriction to a measurable
probability-one event gives a coupling valued in actual separating metrics.
All field laws and convergence clauses are preserved. -/
theorem i08_metricCoupling_of_raw (p : Parameters) (ε : ℕ → Scale)
    (C : I08RawCoupling p) (hC : I08IsRawCoupledLimit p ε C)
    (hsep : ∀ᵐ ω ∂C.P, ∀ x y : Space p.d, C.limit ω (x, y) = 0 → x = y)
    (htri : ∀ᵐ ω ∂C.P, ∀ x y z : Space p.d,
      C.limit ω (x, z) ≤ C.limit ω (x, y) + C.limit ω (y, z)) :
    ∃ D : Coupling p, IsCoupledLimit p ε D := by
  obtain ⟨hε, hP, hfields, hfield, hfieldlaw, hlimit, hconv⟩ := hC
  let := hP
  have hmetric : ∀ᵐ ω ∂C.P, SupercriticalLQGUniqueness.IsExtMetric (C.limit ω) := by
    filter_upwards [hsep, htri, hconv] with ω hs ht hc
    obtain ⟨hself, hsymm⟩ := i08_self_symm_of_epiConverges hc.2
      (fun n x => normalizedLFPP_self p (ε n) (C.fields n ω) x)
      (fun n x y => normalizedLFPP_symm p (ε n) (C.fields n ω) x y)
    exact ⟨hself, hs, hsymm, ht⟩
  obtain ⟨G, hGae, hG, hmetricG⟩ := hmetric.exists_measurable_mem
  let PG : Measure G := C.P.comap (Subtype.val : G → C.Ω)
  have hmap : PG.map (Subtype.val : G → C.Ω) = C.P := by
    rw [map_comap_subtype_coe hG, Measure.restrict_eq_self_of_ae_mem hGae]
  have : IsProbabilityMeasure PG :=
    (MeasurableEmbedding.subtype_coe hG).isProbabilityMeasure_comap
      (by filter_upwards [hGae] with ω hω; exact ⟨⟨ω, hω⟩, rfl⟩)
  let D : Coupling p :=
    { Ω := G
      measurableSpace := inferInstance
      P := PG
      fields := fun n ω => C.fields n ω.1
      field := fun ω => C.field ω.1
      metric := fun ω => ⟨C.limit ω.1, hmetricG ω.1 ω.2, (C.limit ω.1).2⟩ }
  refine ⟨D, hε, inferInstance, ?_, hfield.comp measurable_subtype_coe, ?_,
    hlimit.comp measurable_subtype_coe, ?_⟩
  · intro n
    refine ⟨(hfields n).1.comp measurable_subtype_coe, ?_⟩
    change PG.map (C.fields n ∘ Subtype.val) = _
    rw [← Measure.map_map (hfields n).1 measurable_subtype_coe, hmap]
    exact (hfields n).2
  · change PG.map (C.field ∘ Subtype.val) = _
    rw [← Measure.map_map hfield measurable_subtype_coe, hmap]
    exact hfieldlaw
  · exact ae_of_ae_map (μ := PG) (f := (Subtype.val : G → C.Ω))
      (p := fun ω =>
        (∀ ψ : Test p.d, Tendsto (fun n => C.fields n ω ψ) atTop (𝓝 (C.field ω ψ))) ∧
        EpiConverges (fun n => normalizedLFPP p (ε n) (C.fields n ω)) (C.limit ω))
      measurable_subtype_coe.aemeasurable (by rwa [hmap])

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i08_enhancedCompactness
#print axioms PositiveQMetric.Interfaces.i08_metricCoupling_of_raw
