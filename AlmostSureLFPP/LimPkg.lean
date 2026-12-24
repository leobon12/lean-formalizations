import AlmostSureLFPP.JonMain
import AlmostSureLFPP.SkelB3
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S09LocA
import PositiveQMetric.Appendix.A78

/-!
# Step B6n: the package depends on the law of the world only

`StB0L` gives the equality of the laws of `(h, W.cut o ε)`. `World.Pkg` bounds an OUTER probability, so the package passes to another world with the same law only if the package event is null-measurable for the law. This is proved here.

* `Cv M S A B f L`: `f : [0,1] → S` is `L`-Lipschitz for `M` and joins `A` to `B`: a closed condition on `(M,f,L)`. Every arm has such a parametrization (`exists_Cv`).
* `mixed_iff`: failure of `MixedContact M₁ M₂ κ 0 r C ρ` is the projection of a Borel set of `((M₁,M₂), curves, speeds)`: the internal distance of an open set is a countable infimum of the internal distances of compact sets, which are jointly lsc, and an infimum of an lsc function over compact parameters is lsc.
* `exists_pkg_set`; `pkg_transfer`: worlds with the same kernel have the same package.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Lim
variable {d : ℕ}

/-! ### The spaces -/

local instance limMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance limBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩
local instance limCompactLSC : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
local instance limMetrizableLSC : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
local instance limSecondLSC : SecondCountableTopology (LSC d) := by
  let _ : MetricSpace (LSC d) := metrizableSpaceMetric _
  infer_instance
local instance limPolishLSC : PolishSpace (LSC d) := by
  let _ : MetricSpace (LSC d) := metrizableSpaceMetric _
  infer_instance
local instance limSecondMet : SecondCountableTopology (LSCMetric (Space d)) := LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

theorem continuous_toEpi : Continuous (LSCMetric.toEpigraph (α := Space d)) := LSCMetric.isEmbedding_toEpigraph.continuous

/-- projections of Borel sets are null-measurable, for pairs of metrics -/
theorem nullMeas_proj {T : Type*} [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] {A : Set ((LSCMetric (Space d) × LSCMetric (Space d)) × T)} (hA : MeasurableSet A)
    (μ : Measure (LSCMetric (Space d) × LSCMetric (Space d))) [IsFiniteMeasure μ] : NullMeasurableSet {M | ∃ t, (M, t) ∈ A} μ := by
  let j : LSCMetric (Space d) × LSCMetric (Space d) → LSC d × LSC d := Prod.map LSCMetric.toEpigraph LSCMetric.toEpigraph
  have hj : Topology.IsInducing fun q : (LSCMetric (Space d) × LSCMetric (Space d)) × T => (j q.1, q.2) :=
    (LSCMetric.isEmbedding_toEpigraph.isInducing.prodMap LSCMetric.isEmbedding_toEpigraph.isInducing).prodMap Topology.IsInducing.id
  have hc : MeasurableSet[MeasurableSpace.comap (fun q : (LSCMetric (Space d) × LSCMetric (Space d)) × T => (j q.1, q.2)) (borel ((LSC d × LSC d) × T))] A := by
    rw [← borel_comap, ← hj.eq_induced, ← BorelSpace.measurable_eq]; exact hA
  rw [← BorelSpace.measurable_eq] at hc
  obtain ⟨A', hA', rfl⟩ := hc
  have hjm : Measurable j := (continuous_toEpi.prodMap continuous_toEpi).measurable
  have h1 := ((Appendix.lemmaA8_borel_projection hA').2 (μ.map j) inferInstance).1
  convert h1.preimage ⟨hjm, Measure.AbsolutelyContinuous.rfl⟩ using 1
  ext M
  exact ⟨fun ⟨t, h⟩ => ⟨(j M, t), h, rfl⟩, fun ⟨⟨e', t⟩, h, he⟩ => ⟨t, by obtain rfl : e' = j M := he; exact h⟩⟩

/-! ### The internal metric of an open set -/

theorem exists_exhaustion {U : Set (Space d)} (hU : IsOpen U) : ∃ F : ℕ → Set (Space d), (∀ n, IsCompact (F n)) ∧ (∀ n, F n ⊆ U) ∧ ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' E n, fun n => (E.isCompact n).image continuous_subtype_val, fun n => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun K hK hKU => ?_⟩
  have h1 : IsCompact (Subtype.val ⁻¹' K : Set U) := Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hK
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact h1
  exact ⟨n, fun x hx => ⟨⟨x, hKU hx⟩, hn hx, rfl⟩⟩

theorem intDist_open {U : Set (Space d)} {F : ℕ → Set (Space d)} (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) {D : ExtMetric (Space d)} (hD : EucCont D) (x y : Space d) :
    ⨅ n, intDist D (F n) x y = intDist D U x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => Bind.intDist_anti D (h1 n) x y)
  obtain ⟨Q, s, t, hQ, rfl, rfl, hQU, hL⟩ := Jon.exists_curve hc
  obtain ⟨n, hn⟩ := h2 _ (isCompact_Icc.image_of_continuousOn (hD Q s t hQ hL.ne_top)) hQU
  exact (iInf_le _ n).trans_lt ((NonposCharge.intDist_le_len hQ (mapsTo_iff_image_subset.2 hn)).trans_lt hL)

/-- distances of compact sets inside a compact set are Borel in the metric -/
theorem measurable_intSetDist {F A B : Set (Space d)} (hF : IsCompact F) (hA : IsCompact A) (hB : IsCompact B) : Measurable fun M : LSCMetric (Space d) => intSetDist M.toExtMetric F A B := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have h : LowerSemicontinuous fun q : LSCMetric (Space d) × (A × B) => intDist q.1.toExtMetric F q.2.1 q.2.2 :=
    (lsc_internal_joint hF).comp (g := fun q : LSCMetric (Space d) × (A × B) => (q.1, ((q.2.1 : Space d), (q.2.2 : Space d)))) (by fun_prop)
  have h1 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h).measurable
  convert h1 using 2 with M
  simp only [intSetDist, iInf_prod, iInf_subtype']

theorem intSetDist_open {U : Set (Space d)} {F : ℕ → Set (Space d)} (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) {D : ExtMetric (Space d)} (hD : EucCont D) (A B : Set (Space d)) :
    ⨅ n, intSetDist D (F n) A B = intSetDist D U A B := by
  simp only [intSetDist]
  rw [iInf_comm]; refine iInf_congr fun x => ?_
  rw [iInf_comm]; refine iInf_congr fun _ => ?_
  rw [iInf_comm]; refine iInf_congr fun y => ?_
  rw [iInf_comm]; exact iInf_congr fun _ => intDist_open h1 h2 hD x y

/-! ### Curves with constant speed -/

/-- `f : [0,1] → S` is `L`-Lipschitz for `D` and joins `A` to `B` -/
structure Cv (D : ExtMetric (Space d)) (S A B : Set (Space d)) (f : C(I, Space d)) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  lip : ∀ s t : I, D (f s, f t) ≤ ENNReal.ofReal (L * |(s : ℝ) - t|)
  mem : ∀ s, f s ∈ S
  left : f 0 ∈ A
  right : f 1 ∈ B

theorem isClosed_Cv {S A B : Set (Space d)} (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | Cv q.1.toExtMetric S A B q.2.1 q.2.2} := by
  have h0 : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)
  have hev : ∀ s : I, Continuous fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => q.2.1 s := fun s => (continuous_eval_const s).comp (continuous_fst.comp continuous_snd)
  have h1 : IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | ∀ s t : I, q.1.toExtMetric (q.2.1 s, q.2.1 t) ≤ ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
    have h2 := (h0.comp (g := fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => (q.1, (q.2.1 s, q.2.1 t))) (continuous_fst.prodMk ((hev s).prodMk (hev t)))).isClosed_epigraph
    exact h2.preimage (f := fun q : LSCMetric (Space d) × (C(I, Space d) × ℝ) => (q, ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|))) (continuous_id.prodMk (ENNReal.continuous_ofReal.comp (by fun_prop)))
  have h2 : IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | ∀ s, q.2.1 s ∈ S} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => hS.preimage (hev s)
  have h3 : IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | 0 ≤ q.2.2} := isClosed_le continuous_const (by fun_prop)
  convert (((h3.inter h1).inter h2).inter (hA.preimage (hev 0))).inter (hB.preimage (hev 1)) using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩

theorem isClosed_lsph (z : Space d) (r : ℝ) : IsClosed (lsph z r) := (isCompact_cbox z r).isClosed.sdiff (HigherDimLFPP.DGZ.isOpen_obox z r)

theorem isCompact_lsph (z : Space d) (r : ℝ) : IsCompact (lsph z r) := (isCompact_cbox z r).diff (HigherDimLFPP.DGZ.isOpen_obox z r)

section
variable {D : ExtMetric (Space d)} {z : Space d} {r : ℝ} {f : C(I, Space d)} {L : ℝ}

/-- the curve of `Cv` is an arm of length `≤ L` -/
theorem Cv.isArm (h : Cv D (shl z r) (lsph z r) (lsph z (2 * r)) f L) : IsArm D z r (IccExtend zero_le_one f) 0 1 ∧ D.len (IccExtend zero_le_one f) 0 1 ≤ ENNReal.ofReal L := by
  have h0 : LipschitzOnWith L.toNNReal (D.pt ∘ IccExtend zero_le_one f) (Icc 0 1) := fun s hs t ht => by
    have h1 := h.lip ⟨s, hs⟩ ⟨t, ht⟩
    rw [ENNReal.ofReal_mul h.nonneg] at h1
    have e : ENNReal.ofReal |s - t| = edist s t := by rw [edist_dist, Real.dist_eq]
    rw [e] at h1
    simp only [Function.comp_apply, IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
    exact h1
  have hl : D.len (IccExtend zero_le_one f) 0 1 ≤ ENNReal.ofReal L := by
    have h1 := h0.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
    rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h1
    exact h1
  refine ⟨⟨⟨⟨zero_le_one, h0.continuousOn⟩, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl, fun s hs => ?_⟩, ?_, ?_⟩, hl⟩
  · rw [IccExtend_of_mem _ _ hs]; exact h.mem _
  · rw [IccExtend_left]; exact h.left
  · rw [IccExtend_right]; exact h.right

theorem tr_ext (f : C(I, Space d)) : tr (IccExtend zero_le_one f) 0 1 = range f := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, (IccExtend_of_mem _ _ hs).symm⟩
  · rintro ⟨s, rfl⟩; exact ⟨s, s.2, IccExtend_val _ _ _⟩

/-- every arm has a parametrization on `[0,1]` with constant speed -/
theorem exists_Cv (hD : EucCont D) {P : ℝ → Space d} {a b : ℝ} (h : IsArm D z r P a b) : ∃ f : C(I, Space d), Cv D (shl z r) (lsph z r) (lsph z (2 * r)) f (D.len P a b).toReal ∧ range f ⊆ tr P a b := by
  obtain ⟨Q, sg, hQ, hsgm, hsg, hPQ, hu⟩ := exists_length_param D h.curve h.finite
  set l := (D.len P a b).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  have himg : Q '' Icc 0 l = P '' Icc a b := by rw [← hsg, ← image_comp]; exact (image_congr hPQ).symm
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.curve.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 h.curve.1
  have h0 : sg a = 0 := by
    obtain ⟨t, ht, h0⟩ := (hsg ▸ left_mem_Icc.2 hl : (0 : ℝ) ∈ sg '' Icc a b)
    exact le_antisymm (h0 ▸ hsgm ha ht ht.1) (hsg ▸ mem_image_of_mem sg ha : sg a ∈ Icc 0 l).1
  have h1 : sg b = l := by
    obtain ⟨t, ht, h1⟩ := (hsg ▸ right_mem_Icc.2 hl : l ∈ sg '' Icc a b)
    exact le_antisymm (hsg ▸ mem_image_of_mem sg hb : sg b ∈ Icc 0 l).2 (h1.symm.le.trans (hsgm ht hb ht.2))
  have hmem : ∀ s : I, l * (s : ℝ) ∈ Icc 0 l := fun s => ⟨mul_nonneg hl s.2.1, mul_le_of_le_one_right hl s.2.2⟩
  have hin : ∀ s : I, Q (l * s) ∈ tr P a b := fun s => by
    change Q (l * s) ∈ P '' Icc a b
    rw [← himg]; exact mem_image_of_mem Q (hmem s)
  have hcont : ContinuousOn Q (Icc 0 l) := hD Q 0 l hQ (by rw [hu 0 l le_rfl hl le_rfl]; exact ENNReal.ofReal_ne_top)
  have key : ∀ s t : I, (s : ℝ) ≤ t → D (Q (l * s), Q (l * t)) ≤ ENNReal.ofReal (l * |(s : ℝ) - t|) := fun s t hst => by
    have h2 : l * (s : ℝ) ≤ l * t := mul_le_mul_of_nonneg_left hst hl
    refine (D.le_len Q h2).trans (le_of_eq ?_)
    rw [hu _ _ (hmem s).1 h2 (hmem t).2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_sub]
  refine ⟨⟨fun s => Q (l * s), hcont.comp_continuous (by fun_prop) hmem⟩, ⟨hl, fun s t => ?_, fun s => ?_, ?_, ?_⟩, ?_⟩
  · rcases le_total (s : ℝ) t with hst | hst
    · exact key s t hst
    · rw [D.comm, abs_sub_comm]; exact key t s hst
  · obtain ⟨u, hu', e⟩ := hin s
    change Q (l * s) ∈ shl z r
    rw [← show P u = Q (l * s) from e]; exact h.mapsTo hu'
  · change Q (l * ((0 : I) : ℝ)) ∈ _
    rw [Icc.coe_zero, mul_zero, ← h0, ← show P a = Q (sg a) from hPQ ha]; exact h.left
  · change Q (l * ((1 : I) : ℝ)) ∈ _
    rw [Icc.coe_one, mul_one, ← h1, ← show P b = Q (sg b) from hPQ hb]; exact h.right
  · rintro _ ⟨s, rfl⟩; exact hin s

end

/-! ### Mixed contact -/

/-- two curves and their speeds -/
abbrev Par (d : ℕ) : Type := (C(I, Space d) × ℝ) × (C(I, Space d) × ℝ)

/-- the distance in `F` from the first curve to the `ρ`-neighbourhood of the second, for the second metric -/
def gapD (F : Set (Space d)) (ρ : ℝ) (q : (LSCMetric (Space d) × LSCMetric (Space d)) × Par d) : ℝ≥0∞ :=
  ⨅ t : I × I × cbox (0 : Space d) ρ, intDist q.1.2.toExtMetric F (q.2.1.1 t.1) (q.2.2.1 t.2.1 + t.2.2)

theorem measurable_gapD {F : Set (Space d)} (hF : IsCompact F) (ρ : ℝ) : Measurable (gapD (d := d) F ρ) := by
  have : CompactSpace (cbox (0 : Space d) ρ) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  have hg : Continuous fun q : ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) × (I × I × cbox (0 : Space d) ρ) => (q.1.1.2, (q.1.2.1.1 q.2.1, q.1.2.2.1 q.2.2.1 + (q.2.2.2 : Space d))) := by
    have e1 : Continuous fun q : ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) × (I × I × cbox (0 : Space d) ρ) => q.1.2.1.1 q.2.1 :=
      ContinuousEval.continuous_eval.comp (f := fun q : ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) × (I × I × cbox (0 : Space d) ρ) => (q.1.2.1.1, q.2.1)) (by fun_prop)
    have e2 : Continuous fun q : ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) × (I × I × cbox (0 : Space d) ρ) => q.1.2.2.1 q.2.2.1 :=
      ContinuousEval.continuous_eval.comp (f := fun q : ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) × (I × I × cbox (0 : Space d) ρ) => (q.1.2.2.1, q.2.2.1)) (by fun_prop)
    exact (by fun_prop : Continuous fun q : ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) × (I × I × cbox (0 : Space d) ρ) => q.1.1.2).prodMk (e1.prodMk (e2.add (by fun_prop)))
  exact (Appendix.lowerSemicontinuous_iInf_compact_parameter ((lsc_internal_joint hF).comp hg)).measurable

theorem gapD_eq (F : Set (Space d)) (ρ : ℝ) (M₁ M₂ : LSCMetric (Space d)) (p : Par d) : gapD F ρ ((M₁, M₂), p) = intSetDist M₂.toExtMetric F (range p.1.1) (nb ρ (range p.2.1)) := by
  refine le_antisymm (le_iInf₂ ?_) (le_iInf ?_)
  · rintro _ ⟨s, rfl⟩
    refine le_iInf₂ ?_
    rintro y ⟨_, ⟨t, rfl⟩, hy⟩
    refine iInf_le_of_le (s, t, ⟨y - p.2.1 t, fun i => by simpa using hy i⟩) (le_of_eq ?_)
    simp
  · rintro ⟨s, t, u, hu⟩
    exact iInf₂_le_of_le _ ⟨s, rfl⟩ (iInf₂_le _ ⟨_, ⟨t, rfl⟩, fun i => by simpa using hu i⟩)

/-- the failures of mixed contact at `A_r(0)`; `F` a compact exhaustion of the buffer -/
def bad (F : ℕ → Set (Space d)) (r κ C ρ : ℝ) : Set ((LSCMetric (Space d) × LSCMetric (Space d)) × Par d) :=
  {q | Cv q.1.2.toExtMetric (shl 0 r) (lsph 0 r) (lsph 0 (2 * r)) q.2.1.1 q.2.1.2 ∧ Cv q.1.1.toExtMetric (shl 0 r) (lsph 0 r) (lsph 0 (2 * r)) q.2.2.1 q.2.2.2 ∧
    ENNReal.ofReal C * (ENNReal.ofReal q.2.1.2 + ENNReal.ofReal κ * ENNReal.ofReal q.2.2.2) < ⨅ m, gapD (F m) ρ q}

theorem measurableSet_bad {F : ℕ → Set (Space d)} (hF : ∀ n, IsCompact (F n)) (r κ C ρ : ℝ) : MeasurableSet (bad F r κ C ρ) := by
  have hS := (isCompact_shl (0 : Space d) r).isClosed
  have h1 := ((isClosed_Cv hS (isClosed_lsph 0 r) (isClosed_lsph 0 (2 * r))).preimage (f := fun q : (LSCMetric (Space d) × LSCMetric (Space d)) × Par d => (q.1.2, q.2.1)) (by fun_prop)).measurableSet
  have h2 := ((isClosed_Cv hS (isClosed_lsph 0 r) (isClosed_lsph 0 (2 * r))).preimage (f := fun q : (LSCMetric (Space d) × LSCMetric (Space d)) × Par d => (q.1.1, q.2.2)) (by fun_prop)).measurableSet
  exact h1.inter (h2.inter (measurableSet_lt (by fun_prop) (Measurable.iInf fun m => measurable_gapD (hF m) ρ)))

theorem mixed_iff {F : ℕ → Set (Space d)} {r κ C ρ : ℝ} (h1 : ∀ n, F n ⊆ buf 0 r) (h2 : ∀ K, IsCompact K → K ⊆ buf 0 r → ∃ n, K ⊆ F n) {M₁ M₂ : LSCMetric (Space d)} (hM₁ : EucCont M₁.toExtMetric) (hM₂ : EucCont M₂.toExtMetric) :
    ¬ MixedContact M₁.toExtMetric M₂.toExtMetric κ 0 r C ρ ↔ ∃ p, ((M₁, M₂), p) ∈ bad F r κ C ρ := by
  have e : ∀ p : Par d, ⨅ m, gapD (F m) ρ ((M₁, M₂), p) = intSetDist M₂.toExtMetric (buf 0 r) (range p.1.1) (nb ρ (range p.2.1)) := fun p => by
    simp only [gapD_eq]; exact intSetDist_open h1 h2 hM₂ _ _
  constructor
  · intro h
    simp only [MixedContact, not_forall, not_le] at h
    obtain ⟨P, a, b, A, a', b', hP, hA, hlt⟩ := h
    obtain ⟨f₂, g₂, r₂⟩ := exists_Cv hM₁ hP
    obtain ⟨f₁, g₁, r₁⟩ := exists_Cv hM₂ hA
    refine ⟨((f₁, _), (f₂, _)), g₁, g₂, ?_⟩
    rw [e]
    change ENNReal.ofReal C * (ENNReal.ofReal (M₂.toExtMetric.len A a' b').toReal + ENNReal.ofReal κ * ENNReal.ofReal (M₁.toExtMetric.len P a b).toReal) < _
    rw [ENNReal.ofReal_toReal hA.finite, ENNReal.ofReal_toReal hP.finite]
    exact hlt.trans_le ((intSetDist_mono_left _ _ _ r₁).trans (intSetDist_mono_right _ _ _ (nb_mono le_rfl r₂)))
  · rintro ⟨⟨⟨f₁, L₁⟩, ⟨f₂, L₂⟩⟩, g₁, g₂, hlt⟩ h
    obtain ⟨a₁, l₁⟩ := Cv.isArm g₁
    obtain ⟨a₂, l₂⟩ := Cv.isArm g₂
    rw [e] at hlt
    have h3 := h _ _ _ _ _ _ a₂ a₁
    rw [tr_ext, tr_ext] at h3
    refine absurd (h3.trans ?_) (not_le.2 hlt)
    simp only at l₁ l₂ ⊢
    gcongr

theorem contact_iff {M : ExtMetric (Space d)} {z : Space d} {r C : ℝ} : Contact M z r C ↔ MixedContact M M 1 z r C 0 := by
  refine ⟨fun h => h.mixed le_rfl, fun h P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂ => ?_⟩
  have h3 := h _ _ _ _ _ _ h₂ h₁
  rwa [Jon.nb_zero, ENNReal.ofReal_one, one_mul] at h3

end AlmostSureLFPP.Lim
