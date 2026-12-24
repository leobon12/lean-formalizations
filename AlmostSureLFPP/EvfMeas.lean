import AlmostSureLFPP.EvfGeo
import NonposCharge.Proofs.S14StrMet
import AllChargeCovariance.PulFun
import LQGMetric.Meas.UM

/-!
# Measurability of tests, part 1: projections of Borel sets, curves with constant speed, joining

* `Pj S`: `S` is the projection of a Borel set along a standard Borel space. Closed under countable unions and intersections, preimages, `∃` over a standard Borel space; `Pj S` is universally measurable (`Pj.uMeas`).
* `Ng Q`, for a condition `Q F G` on two metrics: there is a set `S` with `Pj S` such that for locally regular lsc metrics `(F,G) ∈ S ↔ ¬ Q F G`.
* `ng_join`, `ng_start`, `ng_ge`, `ng_le`: the conditions "every `F`-crossing and every `G`-crossing are joined at the cost `≤ α + β len + γ len`", "a fixed compact set is joined to every `F`-crossing", and bounds of the distance of compact sets.

A violation is a pair of curves; they can be parametrized on `[0,1]` with constant speed, and "`f` is `L`-Lipschitz for `F`" is a closed condition on `(F, f, L)`, because `F` is lower semicontinuous.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open LQGMetric.MetricGeometry
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Evf
open Skel
variable {d : ℕ}

/-! ### Projections of Borel sets -/

section Proj
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- `S` is the projection of a Borel subset of `X × T`, `T` standard Borel -/
def Pj (S : Set X) : Prop := ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : Nonempty T) (B : Set (X × T)), MeasurableSet B ∧ ∀ x, x ∈ S ↔ ∃ t, (x, t) ∈ B

theorem Pj.of_meas {S : Set X} (hS : MeasurableSet S) : Pj S :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, Prod.fst ⁻¹' S, measurable_fst hS, fun _ => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

theorem Pj.preimage {S : Set X} (hS : Pj S) {f : Y → X} (hf : Measurable f) : Pj (f ⁻¹' S) := by
  obtain ⟨T, _, _, _, B, hB, h⟩ := hS
  exact ⟨T, inferInstance, inferInstance, inferInstance, (fun p : Y × T => (f p.1, p.2)) ⁻¹' B, ((hf.comp measurable_fst).prodMk measurable_snd) hB, fun y => h (f y)⟩

theorem Pj.iInter {ι : Type} [Countable ι] {S : ι → Set X} (hS : ∀ i, Pj (S i)) : Pj (⋂ i, S i) := by
  choose T _ _ _ B hB h using hS
  refine ⟨∀ i, T i, inferInstance, inferInstance, inferInstance, ⋂ i, (fun p : X × ∀ i, T i => (p.1, p.2 i)) ⁻¹' B i, MeasurableSet.iInter fun i => (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) (hB i), fun x => ?_⟩
  simp only [mem_iInter, mem_preimage, h]
  exact ⟨fun H => ⟨fun i => (H i).choose, fun i => (H i).choose_spec⟩, fun ⟨t, ht⟩ i => ⟨t i, ht i⟩⟩

theorem Pj.iUnion {ι : Type} [Countable ι] {S : ι → Set X} (hS : ∀ i, Pj (S i)) : Pj (⋃ i, S i) := by
  cases isEmpty_or_nonempty ι
  · rw [iUnion_of_empty]; exact .of_meas .empty
  choose T _ _ _ B hB h using hS
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  refine ⟨(∀ i, T i) × ι, inferInstance, inferInstance, inferInstance, ⋃ i, (fun p : X × ((∀ i, T i) × ι) => p.2.2) ⁻¹' {i} ∩ (fun p : X × ((∀ i, T i) × ι) => (p.1, p.2.1 i)) ⁻¹' B i,
    MeasurableSet.iUnion fun i => ((measurable_snd.comp measurable_snd) (measurableSet_singleton i)).inter ((measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))) (hB i)), fun x => ?_⟩
  simp only [mem_iUnion, h]
  constructor
  · rintro ⟨i, t, ht⟩
    classical
    exact ⟨(Function.update (fun i => Classical.arbitrary (T i)) i t, i), i, rfl, by simpa using ht⟩
  · rintro ⟨⟨t, i⟩, k, -, hk⟩
    exact ⟨k, _, hk⟩

theorem Pj.union {S S' : Set X} (h : Pj S) (h' : Pj S') : Pj (S ∪ S') := by
  rw [union_eq_iUnion]; exact .iUnion fun b => by cases b <;> assumption

theorem Pj.inter {S S' : Set X} (h : Pj S) (h' : Pj S') : Pj (S ∩ S') := by
  rw [inter_eq_iInter]; exact .iInter fun b => by cases b <;> assumption

theorem Pj.exists [StandardBorelSpace Y] [Nonempty Y] {S : Set (X × Y)} (hS : Pj S) : Pj {x | ∃ y, (x, y) ∈ S} := by
  obtain ⟨T, _, _, _, B, hB, h⟩ := hS
  refine ⟨Y × T, inferInstance, inferInstance, inferInstance, (fun p : X × (Y × T) => ((p.1, p.2.1), p.2.2)) ⁻¹' B, (by fun_prop : Measurable _) hB, fun x => ?_⟩
  simp only [mem_ofPred_eq, h, mem_preimage, Prod.exists]

theorem Pj.uMeas [StandardBorelSpace X] {S : Set X} (hS : Pj S) : LQGMetric.UMeasurableSet S := by
  obtain ⟨T, _, _, _, B, hB, h⟩ := hS
  have h1 := LQGMetric.UMeasurableSet.setOf_exists hB
  convert h1 using 1
  ext x; exact h x

end Proj

/-! ### Conditions on two metrics -/

/-- the failure of `Q` is, for locally regular lsc metrics, the projection of a Borel set -/
def Ng (Q : ExtMetric (Space d) → ExtMetric (Space d) → Prop) : Prop :=
  ∃ S : Set (LSCMetric (Space d) × LSCMetric (Space d)), Pj S ∧ ∀ M N : LSCMetric (Space d), IsLocallyRegular M.toExtMetric → IsLocallyRegular N.toExtMetric → ((M, N) ∈ S ↔ ¬ Q M.toExtMetric N.toExtMetric)

section Ng
variable {Q Q' : ExtMetric (Space d) → ExtMetric (Space d) → Prop}

theorem Ng.congr (h : Ng Q) (e : ∀ F G, Q F G ↔ Q' F G) : Ng Q' := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, h1, fun M N hM hN => by rw [h2 M N hM hN, e]⟩

theorem Ng.all {ι : Type} [Countable ι] {Q : ι → ExtMetric (Space d) → ExtMetric (Space d) → Prop} (h : ∀ i, Ng (Q i)) : Ng fun F G => ∀ i, Q i F G := by
  choose S h1 h2 using h
  exact ⟨⋃ i, S i, .iUnion h1, fun M N hM hN => by simp only [mem_iUnion, h2 _ M N hM hN, not_forall]⟩

theorem Ng.and (h : Ng Q) (h' : Ng Q') : Ng fun F G => Q F G ∧ Q' F G := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨S', h1', h2'⟩ := h'
  exact ⟨S ∪ S', h1.union h1', fun M N hM hN => by rw [mem_union, h2 M N hM hN, h2' M N hM hN, not_and_or]⟩

theorem Ng.swap (h : Ng Q) : Ng fun F G => Q G F := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨Prod.swap ⁻¹' S, h1.preimage measurable_swap, fun M N hM hN => h2 N M hN hM⟩

theorem Ng.left (h : Ng Q) : Ng fun F _ => Q F F := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨(fun p => (p.1, p.1)) ⁻¹' S, h1.preimage (measurable_fst.prodMk measurable_fst), fun M N hM _ => h2 M M hM hM⟩

theorem Ng.right (h : Ng Q) : Ng fun _ G => Q G G := h.left.swap

end Ng

/-! ### Internal metrics as infima over compact sets -/

theorem secondCountable_metrics : SecondCountableTopology (LSCMetric (Space d)) := by
  have h := Appendix.epigraph_topology (Space d × Space d)
  have := h.1
  have := h.2.1
  let _ := metrizableSpaceMetric (Appendix.EpigraphFun (Space d × Space d))
  exact LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

/-- the compact sets `F n` compute the internal metric of `U` -/
structure Exh (U : Set (Space d)) (F : ℕ → Set (Space d)) : Prop where
  cpt : ∀ n, IsCompact (F n)
  sub : ∀ n, F n ⊆ U
  exh : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n

theorem exh_compact {K : Set (Space d)} (hK : IsCompact K) : Exh K fun _ => K := ⟨fun _ => hK, fun _ => Subset.rfl, fun _ _ h => ⟨0, h⟩⟩

theorem exists_exh {U : Set (Space d)} (hU : IsOpen U) : ∃ F, Exh U F := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' E n, fun n => (E.isCompact n).image continuous_subtype_val, fun n => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun K hK hKU => ?_⟩
  have h1 : IsCompact (Subtype.val ⁻¹' K : Set U) := Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hK
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact h1
  exact ⟨n, fun x hx => ⟨⟨x, hKU hx⟩, hn hx, rfl⟩⟩

theorem intDist_anti {D : ExtMetric (Space d)} {S T : Set (Space d)} (h : S ⊆ T) (x y : Space d) : intDist D T x y ≤ intDist D S x y := internalEDist_anti (image_mono h) _ _

theorem Exh.eq {U : Set (Space d)} {F : ℕ → Set (Space d)} (h : Exh U F) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (x y : Space d) : ⨅ n, intDist D (F n) x y = intDist D U x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => intDist_anti (h.sub n) x y)
  obtain ⟨P, L, hP, rfl, rfl, hL⟩ := exists_finCurve hc
  obtain ⟨n, hn⟩ := h.exh _ (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)) (image_subset_iff.2 hP.mapsTo)
  exact (iInf_le _ n).trans_lt ((Proofs.intDist_le_len hP.curve (image_subset_iff.1 hn)).trans_lt hL)

/-- the distance of two compact sets which depend continuously on a parameter is a Borel function of the metric and the parameter -/
theorem measurable_gap {Z A B : Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [CompactSpace B] {N : Z → LSCMetric (Space d)} (hN : Continuous N)
    {a : Z × A → Space d} (ha : Continuous a) {b : Z × B → Space d} (hb : Continuous b) {F : ℕ → Set (Space d)} (hF : ∀ n, IsCompact (F n)) :
    Measurable fun z => ⨅ n, ⨅ s, ⨅ t, intDist (N z).toExtMetric (F n) (a (z, s)) (b (z, t)) := by
  refine Measurable.iInf fun n => ?_
  have h1 : LowerSemicontinuous fun p : Z × (A × B) => intDist (N p.1).toExtMetric (F n) (a (p.1, p.2.1)) (b (p.1, p.2.2)) :=
    (lsc_internal_joint (hF n)).comp (g := fun p : Z × (A × B) => (N p.1, (a (p.1, p.2.1), b (p.1, p.2.2)))) (by fun_prop)
  have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h1).measurable
  simpa only [iInf_prod] using h2

theorem Exh.gap_eq {U : Set (Space d)} {F : ℕ → Set (Space d)} (h : Exh U F) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {A B : Type} (a : A → Space d) (b : B → Space d) :
    ⨅ n, ⨅ s, ⨅ t, intDist D (F n) (a s) (b t) = intSetDist D U (range a) (range b) := by
  rw [iInf_comm]
  simp only [intSetDist, iInf_range]
  refine iInf_congr fun s => ?_
  rw [iInf_comm]
  exact iInf_congr fun t => h.eq hD _ _

/-! ### Curves with constant speed -/

/-- a curve of finite length in `S` from `A` to `B` -/
def Cro (D : ExtMetric (Space d)) (S A B : Set (Space d)) (P : ℝ → Space d) (a b : ℝ) : Prop := FinCurve D S P a b ∧ P a ∈ A ∧ P b ∈ B

theorem isArm_iff {D : ExtMetric (Space d)} {z : Space d} {r : ℝ} {P : ℝ → Space d} {a b : ℝ} : IsArm D z r P a b ↔ Cro D (shl z r) (lsph z r) (lsph z (2 * r)) P a b := ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- `f : [0,1] → S` is `L`-Lipschitz for `D` and joins `A` to `B` -/
structure CS (D : ExtMetric (Space d)) (S A B : Set (Space d)) (f : C(I, Space d)) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  lip : ∀ s t : I, D (f s, f t) ≤ ENNReal.ofReal (L * |(s : ℝ) - t|)
  mem : ∀ s, f s ∈ S
  left : f 0 ∈ A
  right : f 1 ∈ B

theorem isClosed_CS {S A B : Set (Space d)} (hS : IsClosed S) (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed {q : LSCMetric (Space d) × (C(I, Space d) × ℝ) | CS q.1.toExtMetric S A B q.2.1 q.2.2} := by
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

section
variable {D : ExtMetric (Space d)} {S A B : Set (Space d)} {f : C(I, Space d)} {L : ℝ}

theorem CS.lipschitz (h : CS D S A B f L) : LipschitzOnWith L.toNNReal (D.pt ∘ IccExtend zero_le_one f) (Icc 0 1) := fun s hs t ht => by
  have h1 := h.lip ⟨s, hs⟩ ⟨t, ht⟩
  rw [ENNReal.ofReal_mul h.nonneg] at h1
  have e : ENNReal.ofReal |s - t| = edist s t := by rw [edist_dist, Real.dist_eq]
  rw [e] at h1
  simp only [Function.comp_apply, IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
  exact h1

theorem CS.len_le (h : CS D S A B f L) : D.len (IccExtend zero_le_one f) 0 1 ≤ ENNReal.ofReal L := by
  have h1 := h.lipschitz.comp_eVariationOn_le (mapsTo_id (Icc 0 1))
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h1
  exact h1

theorem CS.cro (h : CS D S A B f L) : Cro D S A B (IccExtend zero_le_one f) 0 1 := by
  refine ⟨⟨⟨zero_le_one, h.lipschitz.continuousOn⟩, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.len_le, fun s hs => ?_⟩, ?_, ?_⟩
  · rw [IccExtend_of_mem _ _ hs]; exact h.mem _
  · rw [IccExtend_left]; exact h.left
  · rw [IccExtend_right]; exact h.right

theorem tr_extend (f : C(I, Space d)) : tr (IccExtend zero_le_one f) 0 1 = range f := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩; rw [IccExtend_of_mem _ _ hs]; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨s, s.2, by rw [IccExtend_val]⟩

/-- every crossing has a parametrization on `[0,1]` with constant speed -/
theorem exists_CS (hD : IsLocallyRegular D) {P : ℝ → Space d} {a b : ℝ} (h : Cro D S A B P a b) : ∃ f : C(I, Space d), CS D S A B f (D.len P a b).toReal ∧ range f ⊆ tr P a b ∧ f 0 = P a ∧ f 1 = P b := by
  obtain ⟨hP, hA, hB⟩ := h
  obtain ⟨Q, θ, hQ, hθm, hθ, hPQ, hu⟩ := exists_length_param D hP.curve hP.finite
  set l := (D.len P a b).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  have himg : Q '' Icc 0 l = P '' Icc a b := by rw [← hθ, ← image_comp]; exact (image_congr hPQ).symm
  have ha : a ∈ Icc a b := left_mem_Icc.2 hP.curve.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 hP.curve.1
  have h0 : Q 0 = P a := by
    obtain ⟨t, ht, h0⟩ := (hθ ▸ left_mem_Icc.2 hl : (0 : ℝ) ∈ θ '' Icc a b)
    have : θ a = 0 := le_antisymm (h0 ▸ hθm ha ht ht.1) (hθ ▸ mem_image_of_mem θ ha : θ a ∈ Icc 0 l).1
    rw [hPQ ha, Function.comp, this]
  have h1 : Q l = P b := by
    obtain ⟨t, ht, h1⟩ := (hθ ▸ right_mem_Icc.2 hl : l ∈ θ '' Icc a b)
    have : θ b = l := le_antisymm (hθ ▸ mem_image_of_mem θ hb : θ b ∈ Icc 0 l).2 (h1.symm.le.trans (hθm ht hb ht.2))
    rw [hPQ hb, Function.comp, this]
  have hmem : ∀ s : I, l * (s : ℝ) ∈ Icc 0 l := fun s => ⟨mul_nonneg hl s.2.1, mul_le_of_le_one_right hl s.2.2⟩
  have hlip : ∀ s t : I, (s : ℝ) ≤ t → D (Q (l * s), Q (l * t)) ≤ ENNReal.ofReal (l * |(s : ℝ) - t|) := fun s t hst => by
    refine (D.le_len Q (mul_le_mul_of_nonneg_left hst hl)).trans (le_of_eq ?_)
    rw [hu _ _ (hmem s).1 (mul_le_mul_of_nonneg_left hst hl) (hmem t).2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_sub]
  refine ⟨⟨fun s => Q (l * s), (isCurve_continuousOn hD hQ).comp_continuous (by fun_prop) hmem⟩, ⟨hl, fun s t => ?_, fun s => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rcases le_total (s : ℝ) t with hst | hst
    · exact hlip s t hst
    · rw [D.comm, abs_sub_comm]; exact hlip t s hst
  · obtain ⟨u, hu', he⟩ := (himg ▸ mem_image_of_mem Q (hmem s) : Q (l * s) ∈ P '' Icc a b)
    change Q (l * s) ∈ S
    rw [← he]; exact hP.mapsTo hu'
  · change Q (l * ((0 : I) : ℝ)) ∈ A
    rwa [Icc.coe_zero, mul_zero, h0]
  · change Q (l * ((1 : I) : ℝ)) ∈ B
    rwa [Icc.coe_one, mul_one, h1]
  · rintro _ ⟨s, rfl⟩
    rw [tr, ← himg]; exact ⟨_, hmem s, rfl⟩
  · change Q (l * ((0 : I) : ℝ)) = _
    rw [Icc.coe_zero, mul_zero, h0]
  · change Q (l * ((1 : I) : ℝ)) = _
    rw [Icc.coe_one, mul_one, h1]

end

/-- the `ρ`-neighbourhood of a curve as a continuous image -/
theorem nb_range (f : C(I, Space d)) (ρ : ℝ) : nb ρ (range f) = range fun p : I × cbox (0 : Space d) ρ => f p.1 + p.2.1 := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, hx⟩
    exact ⟨(s, ⟨x - f s, fun i => by simpa using hx i⟩), by simp⟩
  · rintro ⟨⟨s, u, hu⟩, rfl⟩
    exact ⟨f s, ⟨s, rfl⟩, fun i => by simpa using hu i⟩

end AlmostSureLFPP.Evf
