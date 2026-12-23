import NonposCharge.Defs.S13
import NonposCharge.Checks.S10
import NonposCharge.Checks.S12
import PositiveQMetric.S12.EnvelopeBorel

/-!
# Lemma 13.3 (`lem:borel`): measurability of the lower limits

(a) The functions in `LSC` which violate one of the axioms of an extended metric are projections of `σ`-compact sets (`measurableSet_projection`).
(b) `M_*^F` and `D^♯` have the form `G(p) = sup_{O ∋ p} L(O)`, where `L` is a decreasing function of open sets. For compact `K` then `inf_K G = sup_n L(U_n)`, where `U_n` is the `1/(n+1)`-neighbourhood of `K`
(`iInf_eq_iSup_thickening`). So it is enough that `L(O)` is a Borel function of `(u_n)_n` for every open set `O`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

/-! ### Part (a) -/

/-- The projection of the intersection of a closed and an open set is Borel, if the spaces are `σ`-compact and metrizable. -/
theorem measurableSet_projection {Y E : Type*} [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y]
    [TopologicalSpace E] [MetrizableSpace E] [SigmaCompactSpace E] {C U : Set (Y × E)} (hC : IsClosed C) (hU : IsOpen U) :
    @MeasurableSet Y (borel Y) (Prod.fst '' (C ∩ U)) := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let _ := metrizableSpaceMetric (Y × E)
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have h1 : C ∩ U = ⋃ q : ℕ × ℕ, C ∩ F q.1 ∩ compactCovering (Y × E) q.2 := by
    ext p
    simp only [← hFU, mem_inter_iff, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨hp, n, hn⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering p
      exact ⟨n, m, ⟨hp, hn⟩, hm⟩
    · rintro ⟨n, m, ⟨hp, hn⟩, -⟩
      exact ⟨hp, n, hn⟩
  rw [h1, image_iUnion]
  exact MeasurableSet.iUnion fun q =>
    (((isCompact_compactCovering _ q.2).inter_left (hC.inter (hF q.1))).image continuous_fst).isClosed.measurableSet

/-- **Lemma 13.3(a)**, for functions on any `σ`-compact locally compact metrizable space. -/
theorem measurableSet_isExtMetric {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    @MeasurableSet (Appendix.EpigraphFun (X × X)) (borel _)
      {φ | SupercriticalLQGUniqueness.IsExtMetric (φ : X × X → ℝ≥0∞)} := by
  let _ : MeasurableSpace (Appendix.EpigraphFun (X × X)) := borel _
  let Y := Appendix.EpigraphFun (X × X)
  have hev : LowerSemicontinuous fun p : Y × (X × X) => p.1 p.2 := (Appendix.epigraph_topology (X × X)).2.2.1
  have ev : ∀ {E : Type _} [TopologicalSpace E] (g : E → X × X), Continuous g →
      LowerSemicontinuous fun p : Y × E => p.1 (g p.2) := fun g hg =>
    hev.comp (continuous_fst.prodMk (hg.comp continuous_snd))
  -- the four sets of functions which violate an axiom
  have h1 : MeasurableSet {φ : Y | ∃ x, 0 < φ (x, x)} := by
    have h := measurableSet_projection (Y := Y) (E := X) isClosed_univ
      ((ev (fun x : X => (x, x)) (by fun_prop)).isOpen_preimage 0)
    convert h using 1
    ext φ; simp
  have h2 : MeasurableSet {φ : Y | ∃ x y, φ (x, y) ≤ 0 ∧ x ≠ y} := by
    have h := measurableSet_projection (Y := Y) (E := X × X)
      ((ev (fun x : X × X => x) (by fun_prop)).isClosed_preimage 0)
      (isOpen_ne_fun (f := fun p : Y × (X × X) => p.2.1) (g := fun p => p.2.2) (by fun_prop) (by fun_prop))
    convert h using 1
    ext φ; simp
  have h3 : ∀ a : ℚ, MeasurableSet {φ : Y | ∃ x y, φ (x, y) ≤ ENNReal.ofReal a ∧ ENNReal.ofReal a < φ (y, x)} := fun a => by
    have h := measurableSet_projection (Y := Y) (E := X × X)
      ((ev (fun x : X × X => x) (by fun_prop)).isClosed_preimage (ENNReal.ofReal a))
      ((ev (fun x : X × X => (x.2, x.1)) (by fun_prop)).isOpen_preimage (ENNReal.ofReal a))
    convert h using 1
    ext φ; simp
  have h4 : ∀ a : ℚ, MeasurableSet {φ : Y | ∃ x y z, φ (x, y) + φ (y, z) ≤ ENNReal.ofReal a ∧
      ENNReal.ofReal a < φ (x, z)} := fun a => by
    have h := measurableSet_projection (Y := Y) (E := X × X × X)
      (((ev (fun x : X × X × X => (x.1, x.2.1)) (by fun_prop)).add
        (ev (fun x : X × X × X => (x.2.1, x.2.2)) (by fun_prop))).isClosed_preimage (ENNReal.ofReal a))
      ((ev (fun x : X × X × X => (x.1, x.2.2)) (by fun_prop)).isOpen_preimage (ENNReal.ofReal a))
    convert h using 1
    ext φ; simp
  have hbtw : ∀ {s t : ℝ≥0∞}, s < t → ∃ a : ℚ, s ≤ ENNReal.ofReal a ∧ ENNReal.ofReal a < t := fun h => by
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
    exact ⟨q, hq1.le, hq2⟩
  convert ((h1.union h2).union ((MeasurableSet.iUnion h3).union (MeasurableSet.iUnion h4))).compl using 1
  ext φ
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_iUnion, not_or]
  constructor
  · rintro ⟨g1, g2, g3, g4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, hx⟩; exact hx.ne' (g1 x)
    · rintro ⟨x, y, hxy, hne⟩; exact hne (g2 x y (nonpos_iff_eq_zero.1 hxy))
    · rintro ⟨a, x, y, hx, hy⟩; exact absurd (g3 y x) (hx.trans_lt hy).ne'
    · rintro ⟨a, x, y, z, hx, hy⟩; exact absurd (g4 x y z) (hx.trans_lt hy).not_ge
  · rintro ⟨⟨g1, g2⟩, g3, g4⟩
    have hs : ∀ x y, φ (y, x) ≤ φ (x, y) := fun x y => not_lt.1 fun h => by
      obtain ⟨a, h, h'⟩ := hbtw h
      exact g3 ⟨a, x, y, h, h'⟩
    refine ⟨fun x => nonpos_iff_eq_zero.1 (not_lt.1 fun h => g1 ⟨x, h⟩), fun x y h => ?_, fun x y => le_antisymm (hs y x) (hs x y),
      fun x y z => not_lt.1 fun h => ?_⟩
    · by_contra hne; exact g2 ⟨x, y, h.le, hne⟩
    · obtain ⟨a, h, h'⟩ := hbtw h
      exact g4 ⟨a, x, y, z, h, h'⟩

/-! ### Infima over compact sets -/

/-- Let `G(p)` be the supremum of `L(O)` over the open sets `O ∋ p`, where `L` is decreasing and `L` of a finite union is the smallest of the values.
Then `inf_K G` is the supremum of the values of `L` at the `1/(n+1)`-neighbourhoods of `K`, for compact `K`. -/
theorem iInf_eq_iSup_thickening {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K) {L : Set X → ℝ≥0∞} {G : X → ℝ≥0∞}
    (hL : ∀ O O' : Set X, O ⊆ O' → L O' ≤ L O)
    (hfin : ∀ (a : ℝ≥0∞) (t : Finset X) (V : X → Set X), (∀ x ∈ t, a < L (V x)) → a ≤ L (⋃ x ∈ t, V x))
    (h1 : ∀ (O : Set X), IsOpen O → ∀ p ∈ O, L O ≤ G p)
    (h2 : ∀ (p : X) (a : ℝ≥0∞), a < G p → ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ a < L O) :
    ⨅ x ∈ K, G x = ⨆ n : ℕ, L (Metric.thickening (1 / ((n : ℝ) + 1)) K) := by
  apply le_antisymm
  · refine le_of_forall_lt fun b hb => ?_
    obtain ⟨a, hba, ha⟩ := exists_between hb
    choose! V hVo hVm hVa using fun x (hx : x ∈ K) => h2 x a (ha.trans_le (iInf₂_le x hx))
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x _ => V x) fun x hx => (hVo x hx).mem_nhds (hVm x hx)
    classical
    let s : Finset X := t.image Subtype.val
    have hs : ∀ x ∈ s, x ∈ K := fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact y.2
    have hKs : K ⊆ ⋃ x ∈ s, V x := fun y hy => by
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion₂.2 ⟨x, Finset.mem_image_of_mem _ hx, hxy⟩
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open (isOpen_biUnion fun x hx => hVo x (hs x hx)) hKs
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine hba.trans_le ((hfin a s V fun x hx => hVa x (hs x hx)).trans (le_iSup_of_le n (hL _ _ ?_)))
    exact (Metric.thickening_mono hn.le K).trans hsub
  · exact iSup_le fun n => le_iInf₂ fun x hx => h1 _ Metric.isOpen_thickening x (Metric.self_subset_thickening (by positivity) K hx)

/-- The Borel criterion which follows: `ω ↦ f_ω` is Borel if `f_ω(p) = sup_{O ∋ p} L_ω(O)` and all `ω ↦ L_ω(O)` are measurable. -/
theorem measurable_epigraph_of_open {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (f : Ω → Appendix.EpigraphFun X) (L : Ω → Set X → ℝ≥0∞) (hm : ∀ O : Set X, IsOpen O → Measurable fun ω => L ω O)
    (hL : ∀ ω (O O' : Set X), O ⊆ O' → L ω O' ≤ L ω O)
    (hfin : ∀ ω (a : ℝ≥0∞) (t : Finset X) (V : X → Set X), (∀ x ∈ t, a < L ω (V x)) → a ≤ L ω (⋃ x ∈ t, V x))
    (h1 : ∀ ω (O : Set X), IsOpen O → ∀ p ∈ O, L ω O ≤ f ω p)
    (h2 : ∀ ω (p : X) (a : ℝ≥0∞), a < f ω p → ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ a < L ω O) :
    @Measurable _ _ _ (borel _) f := by
  refine S12.measurable_epigraphFun_of_compactMinima f fun K hK => ?_
  simp only [fun ω => iInf_eq_iSup_thickening hK (hL ω) (hfin ω) (h1 ω) (h2 ω)]
  exact Measurable.iSup fun n => hm _ Metric.isOpen_thickening

/-- `f ↦ inf_O f` is a Borel function on the lsc functions, for open `O`. -/
theorem measurable_iInf_open {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] {O : Set X} (hO : IsOpen O) :
    @Measurable (Appendix.EpigraphFun X) ℝ≥0∞ (borel _) _ fun f => ⨅ p ∈ O, f p := by
  let _ : MeasurableSpace (Appendix.EpigraphFun X) := borel _
  have : BorelSpace (Appendix.EpigraphFun X) := ⟨rfl⟩
  refine measurable_of_Iio fun r => ?_
  convert (Appendix.EpigraphFun.isOpen_hit hO r).measurableSet using 1
  ext f
  simp [Appendix.EpigraphFun.hit, iInf_lt_iff]

/-! ### Part (b) -/

variable {d : ℕ}

/-- The box `{(x',y') ∈ F × F : |x'-x|_∞ < r, |y'-y|_∞ < r}` of `nearInf`. -/
def nearBox (F : Set (Space d)) (p : Space d × Space d) (r : ℝ) : Set (F × F) :=
  {q | (q.1 : Space d) ∈ obox p.1 r ∧ (q.2 : Space d) ∈ obox p.2 r}

theorem nearInf_eq (F : Set (Space d)) (φ : F × F → ℝ≥0∞) (p : Space d × Space d) (r : ℝ) :
    nearInf F φ p r = ⨅ q ∈ nearBox F p r, φ q := by
  simp only [nearInf, nearBox, mem_ofPred_eq, iInf_and]

theorem isOpen_boxProd (p : Space d × Space d) (r : ℝ) : IsOpen (obox p.1 r ×ˢ obox p.2 r) :=
  (HigherDimLFPP.DGZ.isOpen_obox _ _).prod (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem mem_boxProd (p : Space d × Space d) {r : ℝ} (hr : 0 < r) : p ∈ obox p.1 r ×ˢ obox p.2 r :=
  ⟨fun i => by simpa using hr, fun i => by simpa using hr⟩

theorem isOpen_nearBox (F : Set (Space d)) (p : Space d × Space d) (r : ℝ) : IsOpen (nearBox F p r) :=
  (isOpen_boxProd p r).preimage (f := fun q : F × F => ((q.1 : Space d), (q.2 : Space d))) (by fun_prop)

/-- The boxes about `p` are a basis of neighbourhoods in `ℝ^d × ℝ^d`. -/
theorem exists_boxProd_subset {p : Space d × Space d} {O : Set (Space d × Space d)} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ r : ℝ, 0 < r ∧ obox p.1 r ×ˢ obox p.2 r ⊆ O := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hp)
  obtain ⟨r, hr, hrA⟩ := exists_obox_subset hA
  obtain ⟨s, hs, hsB⟩ := exists_obox_subset hB
  refine ⟨min r s, lt_min hr hs, (Set.prod_mono ?_ ?_).trans hAB⟩
  · exact fun z hz => hrA fun i => (hz i).trans_le (min_le_left _ _)
  · exact fun z hz => hsB fun i => (hz i).trans_le (min_le_right _ _)

theorem exists_nearBox_subset {F : Set (Space d)} {p : F × F} {O : Set (F × F)} (hO : IsOpen O) (hp : p ∈ O) :
    ∃ r : ℝ, 0 < r ∧ nearBox F (p.1, p.2) r ⊆ O := by
  have hi : IsInducing fun q : F × F => ((q.1 : Space d), (q.2 : Space d)) := IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  obtain ⟨O', hO', rfl⟩ := hi.isOpen_iff.1 hO
  obtain ⟨r, hr, h⟩ := exists_boxProd_subset (p := ((p.1 : Space d), (p.2 : Space d))) hO' hp
  exact ⟨r, hr, fun q hq => h ⟨hq.1, hq.2⟩⟩

/-- The infimum over a finite union. -/
theorem le_iInf_finset_union {X : Type*} {f : X → ℝ≥0∞} {a : ℝ≥0∞} {t : Finset X} {V : X → Set X}
    (h : ∀ x ∈ t, a < ⨅ p ∈ V x, f p) : a ≤ ⨅ p ∈ ⋃ x ∈ t, V x, f p :=
  le_iInf₂ fun p hp => by
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    exact (h x hx).le.trans (iInf₂_le p hpx)

/-- `(M_n)_n ↦ M_*^F` is a Borel map on sequences of families. -/
theorem measurable_lowerLim (F : Polycube d) : Measurable fun M : ℕ → FamLSC d => lowerLim M F := by
  refine measurable_epigraph_of_open (fun M : ℕ → FamLSC d => lowerLim M F)
    (fun M O => liminf (fun n => ⨅ p ∈ O, M n F p) atTop) (fun O hO => ?_) (fun M O O' h => ?_) (fun M a t V h => ?_)
    (fun M O hO p hp => ?_) fun M p a ha => ?_
  · exact Measurable.liminf fun n => (measurable_iInf_open hO).comp ((measurable_pi_apply F).comp (measurable_pi_apply n))
  · exact liminf_le_liminf (Eventually.of_forall fun n => biInf_mono h)
  · have h1 : ∀ᶠ n in atTop, ∀ x ∈ t, a < ⨅ p ∈ V x, M n F p :=
      (Filter.eventually_all_finset t).2 fun x hx => eventually_lt_of_lt_liminf (h x hx)
    exact le_liminf_of_le (h := h1.mono fun n hn => le_iInf_finset_union hn)
  · obtain ⟨r, hr, hrO⟩ := exists_nearBox_subset hO hp
    rw [lowerLim_apply]
    refine le_iSup₂_of_le r hr (liminf_le_liminf (Eventually.of_forall fun n => ?_))
    rw [nearInf_eq]
    exact biInf_mono hrO
  · rw [lowerLim_apply] at ha
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 ha
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    simp only [nearInf_eq] at hr
    exact ⟨_, isOpen_nearBox _ _ r, mem_boxProd ((p.1 : Space d), (p.2 : Space d)) hr0, hr⟩

/-- `M ↦ D^♯` is a Borel map on families. -/
theorem measurable_dSharp : @Measurable (FamLSC d) (LSC d) _ (borel _) dSharp := by
  let ι : ∀ F : Polycube d, F.1 × F.1 → Space d × Space d := fun F q => ((q.1 : Space d), (q.2 : Space d))
  have hι : ∀ F, Continuous (ι F) := fun F => by fun_prop
  refine measurable_epigraph_of_open (dSharp : FamLSC d → LSC d)
    (fun M O => ⨅ F : Polycube d, ⨅ q ∈ ι F ⁻¹' O, M F q) (fun O hO => ?_) (fun M O O' h => ?_) (fun M a t V h => ?_)
    (fun M O hO p hp => ?_) fun M p a ha => ?_
  · exact Measurable.iInf fun F => (measurable_iInf_open (hO.preimage (hι F))).comp (measurable_pi_apply F)
  · exact iInf_mono fun F => biInf_mono (preimage_mono h)
  · refine le_iInf fun F => le_iInf₂ fun q hq => ?_
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hq
    exact (h x hx).le.trans (iInf_le_of_le F (iInf₂_le q hqx))
  · obtain ⟨r, hr, hrO⟩ := exists_boxProd_subset hO hp
    change _ ≤ ⨆ (r : ℝ) (_ : 0 < r), ⨅ F : Polycube d, nearInf (F : Set (Space d)) (M F) p r
    refine le_iSup₂_of_le r hr (iInf_mono fun F => ?_)
    rw [nearInf_eq]
    exact biInf_mono fun q hq => hrO ⟨hq.1, hq.2⟩
  · change a < ⨆ (r : ℝ) (_ : 0 < r), ⨅ F : Polycube d, nearInf (F : Set (Space d)) (M F) p r at ha
    obtain ⟨r, hr⟩ := lt_iSup_iff.1 ha
    obtain ⟨hr0, hr⟩ := lt_iSup_iff.1 hr
    simp only [nearInf_eq] at hr
    exact ⟨_, isOpen_boxProd p r, mem_boxProd p hr0, hr⟩

/-- `(u_n)_n ↦ (d_n^F)_{n,F}` is a Borel map. -/
theorem measurable_seqFam {ξ : ℝ} (hξ : 0 ≤ ξ) (c : ℕ → PosReal) : Measurable fun u : ℕ → C(Space d, ℝ) => seqFam ξ c u :=
  measurable_pi_iff.2 fun n => (continuous_dMet_fam (c n) hξ).measurable.comp (measurable_pi_apply n)

/-- The lower limit depends only on the tail of the sequence. -/
theorem lowerLim_congr {M M' : ℕ → FamLSC d} (h : ∀ᶠ n in atTop, M n = M' n) : lowerLim M = lowerLim M' := by
  funext F
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [lowerLim_apply, lowerLim_apply]
  exact iSup_congr fun r => iSup_congr fun _ => liminf_congr (h.mono fun n hn => by rw [hn])

/-- **Lemma 13.3** (`lem:borel`). -/
theorem lower_limit_borel {ξ : ℝ} (hξ : 0 < ξ) :
    (@MeasurableSet (LSC d) (borel _) {φ | SupercriticalLQGUniqueness.IsExtMetric (φ : Space d × Space d → ℝ≥0∞)}) ∧
    ∀ c : ℕ → PosReal,
      (∀ F : Polycube d, Measurable fun u : ℕ → C(Space d, ℝ) => lowerLim (seqFam ξ c u) F) ∧
      (@Measurable _ (LSC d) _ (borel _) fun u : ℕ → C(Space d, ℝ) => dSharp (lowerLim (seqFam ξ c u))) ∧
      ∀ (m : ℕ) (u u' : ℕ → C(Space d, ℝ)), (∀ n, m ≤ n → u n = u' n) →
        lowerLim (seqFam ξ c u) = lowerLim (seqFam ξ c u') ∧
          dSharp (lowerLim (seqFam ξ c u)) = dSharp (lowerLim (seqFam ξ c u')) := by
  refine ⟨measurableSet_isExtMetric, fun c => ?_⟩
  have h1 : ∀ F : Polycube d, Measurable fun u : ℕ → C(Space d, ℝ) => lowerLim (seqFam ξ c u) F := fun F =>
    (measurable_lowerLim F).comp (measurable_seqFam hξ.le c)
  refine ⟨h1, measurable_dSharp.comp (measurable_pi_iff.2 h1), fun m u u' h => ?_⟩
  have h2 : lowerLim (seqFam ξ c u) = lowerLim (seqFam ξ c u') :=
    lowerLim_congr ((eventually_ge_atTop m).mono fun n hn => by simp only [seqFam, h n hn])
  exact ⟨h2, by rw [h2]⟩

end NonposCharge.Proofs
