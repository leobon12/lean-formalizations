import PositiveQMetric.S11.CompactPaths
import LQGMetric.Metric.CurveNatural
import LQGMetric.Metric.InternalOps

/-!
# Simple rectifiable arcs

SV-11.13, Lemma 12.6, paper pp. 43–44, text lines 2316–2330.
The minimization is performed on curves in a compact set and uses the existing
constant-speed reparametrization and compact curve-code theorems.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology unitInterval
open scoped NNReal ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- The existing path length is the variation of the path on its unit-interval
carrier; this is only a change of the parameter carrier. -/
theorem pathLength_eq_variation_univ {Y : Type*} [PseudoEMetricSpace Y]
    {x y : Y} (γ : Path x y) : pathLength γ = eVariationOn γ univ := by
  have hc := eVariationOn.comp_eq_of_monotoneOn γ.extend
    ((↑) : I → ℝ) (show MonotoneOn ((↑) : I → ℝ) univ from
      fun _ _ _ _ h => h)
  have himage : ((↑) : I → ℝ) '' univ = Icc 0 1 := by
    ext t
    exact ⟨fun ⟨s, _, hs⟩ => hs ▸ s.property, fun ht => ⟨⟨t, ht⟩, mem_univ _, rfl⟩⟩
  rw [himage] at hc
  change eVariationOn γ.extend (Icc 0 1) = _
  rw [← hc]
  apply eVariationOn.eq_of_eqOn
  intro t _
  exact Path.extend_apply γ t.property

/-- A finite rectifiable path in a compact metric set has a shortest competitor
inside that set. No length-space or proper-space assumption is used. -/
theorem exists_length_minimizing_path_in_compact
    {Y : Type*} [MetricSpace Y] {K : Set Y} (hK : IsCompact K)
    {x y : Y} (γ : Path x y) (hγK : range γ ⊆ K) (hfin : pathLength γ < ∞) :
    ∃ δ : Path x y, range δ ⊆ K ∧ pathLength δ ≤ pathLength γ ∧
      ∀ η : Path x y, range η ⊆ K → pathLength δ ≤ pathLength η := by
  classical
  let L : ℝ≥0 := (pathLength γ).toNNReal
  let A : Set C(I, Y) := {Q | (∀ t, Q t ∈ K) ∧
    ∀ s t, dist (Q s) (Q t) ≤ L * dist s t}
  have hω : Tendsto (fun r : ℝ => (L : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (L : ℝ))).mul
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hA : IsCompact A := Appendix.isCompact_curveCodes hK _ hω
  let B : Set C(I, Y) := A ∩ {Q | Q 0 = x} ∩ {Q | Q 1 = y}
  have hB : IsCompact B := (hA.inter_right
    (isClosed_eq (continuous_eval_const 0) continuous_const)).inter_right
      (isClosed_eq (continuous_eval_const 1) continuous_const)
  have hmem (η : Path x y) (hηK : range η ⊆ K) (hlip : LipschitzWith L η) :
      η.toContinuousMap ∈ B :=
    ⟨⟨⟨fun t => hηK (mem_range_self t), fun s t => hlip.dist_le_mul s t⟩,
      η.source⟩, η.target⟩
  obtain ⟨γ', hγ'len, hγ'range, hγ'lip⟩ := exists_lipschitz_path γ (ne_of_lt hfin)
  have hγ'B : γ'.toContinuousMap ∈ B :=
    hmem γ' (hγ'range.trans hγK) hγ'lip
  let F : C(I, Y) → ℝ≥0∞ := fun Q => eVariationOn Q univ
  have hF : LowerSemicontinuous F := by
    intro Q a ha
    exact eVariationOn.lowerSemicontinuous_aux
      (fun t _ => (continuous_eval_const t).continuousAt.tendsto) ha
  obtain ⟨Q, hQB, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨γ'.toContinuousMap, hγ'B⟩ hB (hF.lowerSemicontinuousOn _)
  let δ : Path x y := ⟨Q, hQB.1.2, hQB.2⟩
  have hδK : range δ ⊆ K := by
    rintro _ ⟨t, rfl⟩
    exact hQB.1.1.1 t
  have hδlen : pathLength δ ≤ pathLength γ := by
    rw [pathLength_eq_variation_univ, ← hγ'len, pathLength_eq_variation_univ]
    exact hmin hγ'B
  refine ⟨δ, hδK, hδlen, fun η hηK => ?_⟩
  by_cases hηlen : pathLength η ≤ pathLength γ
  · have hηfin : pathLength η ≠ ∞ := ne_of_lt (hηlen.trans_lt hfin)
    obtain ⟨η', hη'len, hη'range, hη'lip⟩ := exists_lipschitz_path η hηfin
    have hη'L : LipschitzWith L η' := hη'lip.weaken
      (ENNReal.toNNReal_mono (ne_of_lt hfin) hηlen)
    have hη'B := hmem η' (hη'range.trans hηK) hη'L
    rw [pathLength_eq_variation_univ, ← hη'len, pathLength_eq_variation_univ]
    exact hmin hη'B
  · exact hδlen.trans (le_of_not_ge hηlen)

private theorem path_curveLength_le_of_lipschitz
    {Y : Type*} [MetricSpace Y] {x y : Y} (γ : Path x y) {C : ℝ≥0}
    (hC : LipschitzWith C γ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (_hab : a ≤ b) :
    curveLength γ.extend a b ≤ ENNReal.ofReal ((C : ℝ) * (b - a)) := by
  have hlip : LipschitzOnWith C γ.extend (Icc a b) := by
    intro s hs t ht
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
    rw [Path.extend_apply γ hsI, Path.extend_apply γ htI]
    exact hC ⟨s, hsI⟩ ⟨t, htI⟩
  have hv := hlip.comp_eVariationOn_le (g := id) (fun _ h => h)
  rw [eVariationOn_id_Icc] at hv
  have heq : ENNReal.ofReal ((C : ℝ) * (b - a)) =
      (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.ofReal_mul (p := (C : ℝ)) (q := b - a) C.property)
  exact (show curveLength γ.extend a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) from hv).trans_eq heq.symm

/-- The loop-deletion argument at constant speed: a shortest path between
distinct endpoints has no repeated parameter values after reparametrization. -/
theorem injective_of_length_minimal_lipschitz_path
    {Y : Type*} [MetricSpace Y] {K : Set Y} {x y : Y} (hxy : x ≠ y)
    (δ : Path x y) (hδK : range δ ⊆ K) (hfin : pathLength δ < ∞)
    (hmin : ∀ η : Path x y, range η ⊆ K → pathLength δ ≤ pathLength η)
    (hlip : LipschitzWith (pathLength δ).toNNReal δ) : Function.Injective δ := by
  have hLpos : 0 < (pathLength δ).toReal := ENNReal.toReal_pos
    (ne_of_gt ((edist_pos.mpr hxy).trans_le (edist_le_pathLength δ))) (ne_of_lt hfin)
  have hPK : δ.extend '' Icc (0 : ℝ) 1 ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Path.extend_apply δ ht]
    exact hδK (mem_range_self (⟨t, ht⟩ : I))
  have hloop : ∀ s t : I, s < t → δ s ≠ δ t := by
    intro s t hst heq
    have hstR : (s : ℝ) < t := hst
    obtain ⟨α, hαlen, hαrange⟩ := exists_path_of_curve s.property.1
      (δ.continuous_extend.continuousOn : ContinuousOn δ.extend (Icc 0 (s : ℝ)))
    obtain ⟨β, hβlen, hβrange⟩ := exists_path_of_curve t.property.2
      (δ.continuous_extend.continuousOn : ContinuousOn δ.extend (Icc (t : ℝ) 1))
    let α' : Path x (δ s) := α.cast (Path.extend_zero δ).symm
      (Path.extend_apply δ s.property).symm
    let β' : Path (δ s) y := β.cast
      (heq.trans (Path.extend_apply δ t.property).symm) (Path.extend_one δ).symm
    have hαK : range α' ⊆ K := hαrange.trans
      ((image_mono (Icc_subset_Icc le_rfl s.property.2)).trans hPK)
    have hβK : range β' ⊆ K := hβrange.trans
      ((image_mono (Icc_subset_Icc t.property.1 le_rfl)).trans hPK)
    have hminimal := hmin (α'.trans β') (by
      rw [Path.trans_range]
      exact union_subset hαK hβK)
    have hαeq : pathLength α' = curveLength δ.extend 0 s := hαlen
    have hβeq : pathLength β' = curveLength δ.extend t 1 := hβlen
    rw [pathLength_trans, hαeq, hβeq] at hminimal
    have hαbound := path_curveLength_le_of_lipschitz δ hlip
      (a := 0) (b := (s : ℝ)) le_rfl s.property.2 s.property.1
    have hβbound := path_curveLength_le_of_lipschitz δ hlip
      (a := (t : ℝ)) (b := 1) t.property.1 le_rfl t.property.2
    have hsum : curveLength δ.extend 0 s + curveLength δ.extend t 1 ≤
        ENNReal.ofReal ((pathLength δ).toReal * ((s : ℝ) + (1 - t))) := by
      refine (add_le_add hαbound hβbound).trans_eq ?_
      calc
        _ = ENNReal.ofReal ((pathLength δ).toReal * ((s : ℝ) - 0) +
            (pathLength δ).toReal * (1 - (t : ℝ))) := by
          exact (ENNReal.ofReal_add
            (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr s.property.1))
            (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr t.property.2))).symm
        _ = _ := congrArg ENNReal.ofReal (by ring)
    have hshort : ENNReal.ofReal ((pathLength δ).toReal * ((s : ℝ) + (1 - t))) <
        pathLength δ := by
      calc
        _ < ENNReal.ofReal (pathLength δ).toReal := by
          apply (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr
          nlinarith
        _ = pathLength δ := ENNReal.ofReal_toReal (ne_of_lt hfin)
    exact (not_lt_of_ge hminimal) (hsum.trans_lt hshort)
  intro s t heq
  rcases lt_trichotomy s t with hst | hst | hts
  · exact False.elim (hloop s t hst heq)
  · exact hst
  · exact False.elim (hloop t s hts heq.symm)

/-- SV-11.13 in an ordinary metric carrier: the image of a finite rectifiable
path between distinct endpoints contains a simple arc of no greater length. -/
theorem exists_simple_rectifiable_arc_in_compact_metric
    {Y : Type*} [MetricSpace Y] {K : Set Y} (hK : IsCompact K)
    {x y : Y} (hxy : x ≠ y) (γ : Path x y)
    (hγK : range γ ⊆ K) (hfin : pathLength γ < ∞) :
    ∃ δ : Path x y, Function.Injective δ ∧ range δ ⊆ K ∧
      pathLength δ ≤ pathLength γ := by
  obtain ⟨δ, hδK, hδlen, hδmin⟩ :=
    exists_length_minimizing_path_in_compact hK γ hγK hfin
  have hδfin : pathLength δ < ∞ := hδlen.trans_lt hfin
  obtain ⟨η, hηlen, hηrange, hηlip⟩ := exists_lipschitz_path δ (ne_of_lt hδfin)
  have hηK : range η ⊆ K := hηrange.trans hδK
  have hηfin : pathLength η < ∞ := hηlen.trans_lt hδfin
  have hηmin : ∀ ζ : Path x y, range ζ ⊆ K → pathLength η ≤ pathLength ζ :=
    fun ζ hζ => hηlen.le.trans (hδmin ζ hζ)
  refine ⟨η, injective_of_length_minimal_lipschitz_path hxy η hηK hηfin hηmin ?_,
    hηK, hηlen.le.trans hδlen⟩
  simpa only [hηlen] using hηlip

/-- A finite extended-metric path lies in one of the existing ordinary metric
components. Simple-arc extraction there preserves its image and partition length. -/
theorem ExtMetric.exists_simple_arc_in_path_image {X : Type*} (D : ExtMetric X)
    {x y : X} (hxy : x ≠ y) (γ : Path (D.pt x) (D.pt y))
    (hfin : pathLength γ < ∞) :
    ∃ δ : Path (D.pt x) (D.pt y), Function.Injective δ ∧
      range δ ⊆ range γ ∧ pathLength δ ≤ pathLength γ := by
  letI := D.componentMetricSpace x
  have hγfinite (t : I) : D.FiniteDist x (D.val (γ t)) :=
    (edist_le_pathLength_apply γ t).trans_lt hfin
  let xc : D.Component x := ⟨D.pt x, by simp [ExtMetric.FiniteDist]⟩
  let yc : D.Component x := ⟨D.pt y, (edist_le_pathLength γ).trans_lt hfin⟩
  let γc : Path xc yc :=
    { toFun := fun t => ⟨γ t, hγfinite t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hγclen : pathLength γc = pathLength γ := by
    have hmap := pathLength_map_of_edist_eq (f := (Subtype.val : D.Component x → D.Space))
      (c := 1) (fun a b => by
        change D (D.val a.val, D.val b.val) =
          (1 : ℝ≥0∞) * D (D.val a.val, D.val b.val)
        exact (one_mul _).symm) continuous_subtype_val γc
    have heq : γc.map continuous_subtype_val = γ := by ext t; rfl
    rw [heq, one_mul] at hmap
    exact hmap.symm
  obtain ⟨δc, hδcinj, hδcrange, hδclen⟩ :=
    exists_simple_rectifiable_arc_in_compact_metric (isCompact_range γc.continuous)
      (show xc ≠ yc from fun h => hxy (congrArg (fun z : D.Component x => D.val z.val) h)) γc
      (Subset.refl _) (hγclen.trans_lt hfin)
  let δ : Path (D.pt x) (D.pt y) := δc.map continuous_subtype_val
  have hδlen : pathLength δ = pathLength δc := by
    have hm := pathLength_map_of_edist_eq (f := (Subtype.val : D.Component x → D.Space))
      (c := 1) (fun a b => by
        change D (D.val a.val, D.val b.val) =
          (1 : ℝ≥0∞) * D (D.val a.val, D.val b.val)
        exact (one_mul _).symm) continuous_subtype_val δc
    simpa only [one_mul] using hm
  refine ⟨δ, ?_, ?_, hδlen.le.trans (hδclen.trans hγclen.le)⟩
  · intro s t hst
    apply hδcinj
    exact Subtype.ext hst
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hδcrange (mem_range_self t)
    exact ⟨s, congrArg Subtype.val hs⟩

/-- Lemma 12.6 (SV-11.13): inside a compact ambient set, a finite rectifiable
metric-continuous path between distinct endpoints contains an injective
metric-continuous arc of no greater length; the arc is ambient continuous. -/
theorem LSCMetric.exists_simple_rectifiable_arc_in_compact
    {X : Type*} [MetricSpace X] (D : LSCMetric X) {K : Set X} (hK : IsCompact K)
    {P : ℝ → X} {a b : ℝ} (hP : D.toExtMetric.IsCurve P a b)
    (hPK : MapsTo P (Icc a b) K) (hxy : P a ≠ P b)
    (hfin : D.toExtMetric.len P a b < ∞) :
    ∃ δ : Path (D.toExtMetric.pt (P a)) (D.toExtMetric.pt (P b)),
      Function.Injective δ ∧ (∀ t, D.toExtMetric.val (δ t) ∈ K) ∧
      Continuous (D.toExtMetric.val ∘ δ) ∧
      pathLength δ ≤ D.toExtMetric.len P a b := by
  obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hP.1 hP.2
  obtain ⟨δ, hδinj, hδrange, hδlen⟩ :=
    D.toExtMetric.exists_simple_arc_in_path_image hxy γ (hγlen.trans_lt hfin)
  have hδK : ∀ t, D.toExtMetric.val (δ t) ∈ K := by
    intro t
    obtain ⟨s, hs, heq⟩ := hγrange (hδrange (mem_range_self t))
    have hv : P s = D.toExtMetric.val (δ t) := congrArg D.toExtMetric.val heq
    exact hv ▸ hPK hs
  refine ⟨δ, hδinj, hδK, ?_, hδlen.trans hγlen.le⟩
  exact (D.uniformContinuousOn_val_compact hK).continuousOn.comp_continuous
    δ.continuous (fun t => ⟨D.toExtMetric.val (δ t), hδK t, rfl⟩)

end PositiveQMetric
