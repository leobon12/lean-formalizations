import AlmostSureLFPP.LwoProj
import AlmostSureLFPP.JonMain
import AlmostSureLFPP.SkelVocC
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S09LocB
import NonposCharge.Proofs.S11BindBasic

/-!
# Step C10b, part 2: properties of pairs of metrics which speak about all arms

`Cod p`: there is an analytic set (`An`) of pairs of lsc metrics which is, on the pairs of locally regular metrics, the set where `p` FAILS.
The pattern is the one of `StrongConfluence.Suc`: a curve of finite length has a Lipschitz parametrization on `[0,1]`, a closed condition on `(M, f, L)`; the internal distance of an open set is a countable infimum of internal distances of compact sets, which are jointly lsc in the metric and the points
(`NonposCharge.Proofs.lsc_internal_joint`), and infima of lsc functions over compact parameters are lsc.

* `cod_join`: all two arms are joined at cost `≤ h + α len A + β len P`; `cod_start`: a fixed compact set and an arm; `cod_len`: a lower bound for the lengths of arms.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal unitInterval

namespace AlmostSureLFPP.Lwo
variable {d : ℕ}

/-- the lsc metrics -/
abbrev Sp (d : ℕ) := LSCMetric (Space d)

local instance lwoSecondMet : SecondCountableTopology (LSCMetric (Space d)) := by
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : SecondCountableTopology (LSC d) := by
    let _ : MetricSpace (LSC d) := metrizableSpaceMetric _
    infer_instance
  exact LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

/-! ### Codes of properties of pairs -/

/-- the failure of `p` is an analytic set of pairs of metrics, on the locally regular metrics -/
def Cod (p : ExtMetric (Space d) → ExtMetric (Space d) → Prop) : Prop :=
  ∃ S : Set (Sp d × Sp d), An S ∧ ∀ M N : Sp d, IsLocallyRegular M.toExtMetric → IsLocallyRegular N.toExtMetric → ((M, N) ∈ S ↔ ¬ p M.toExtMetric N.toExtMetric)

variable {p p' : ExtMetric (Space d) → ExtMetric (Space d) → Prop}

theorem Cod.and (h : Cod p) (h' : Cod p') : Cod fun M N => p M N ∧ p' M N := by
  obtain ⟨S, hS, e⟩ := h
  obtain ⟨S', hS', e'⟩ := h'
  exact ⟨S ∪ S', hS.union hS', fun M N hM hN => by rw [mem_union, e M N hM hN, e' M N hM hN, not_and_or]⟩

theorem Cod.all {ι : Type*} [Countable ι] {p : ι → ExtMetric (Space d) → ExtMetric (Space d) → Prop} (h : ∀ i, Cod (p i)) : Cod fun M N => ∀ i, p i M N := by
  choose S hS e using h
  exact ⟨⋃ i, S i, An.iUnion hS, fun M N hM hN => by simp only [mem_iUnion, e _ M N hM hN, not_forall]⟩

theorem Cod.congr (h : Cod p) (e : ∀ M N, p M N ↔ p' M N) : Cod p' := by
  have : p = p' := funext fun M => funext fun N => propext (e M N)
  exact this ▸ h

theorem Cod.swap (h : Cod p) : Cod fun M N => p N M := by
  obtain ⟨S, hS, e⟩ := h
  exact ⟨Prod.swap ⁻¹' S, hS.preimage measurable_swap, fun M N hM hN => e N M hN hM⟩

theorem Cod.fst (h : Cod p) : Cod fun M _ => p M M := by
  obtain ⟨S, hS, e⟩ := h
  exact ⟨(fun q => (q.1, q.1)) ⁻¹' S, hS.preimage (measurable_fst.prodMk measurable_fst), fun M _ hM _ => e M M hM hM⟩

theorem Cod.snd (h : Cod p) : Cod fun _ N => p N N := h.fst.swap

/-- a Borel property of the first metric -/
theorem Cod.of_meas {q : ExtMetric (Space d) → Prop} {S : Set (Sp d)} (hS : MeasurableSet S) (h : ∀ M : Sp d, IsLocallyRegular M.toExtMetric → (M ∈ S ↔ q M.toExtMetric)) : Cod fun M _ => q M :=
  ⟨Prod.fst ⁻¹' Sᶜ, .of_meas (hS.compl.preimage measurable_fst), fun M _ hM _ => not_congr (h M hM)⟩

/-! ### The internal metric of an open set -/

theorem exists_exhaustion {U : Set (Space d)} (hU : IsOpen U) : ∃ F : ℕ → Set (Space d), (∀ n, IsCompact (F n)) ∧ (∀ n, F n ⊆ U) ∧ ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' E n, fun n => (E.isCompact n).image continuous_subtype_val, fun n => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun K hK hKU => ?_⟩
  have h1 : IsCompact (Subtype.val ⁻¹' K : Set U) := Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hK
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact h1
  exact ⟨n, fun x hx => ⟨⟨x, hKU hx⟩, hn hx, rfl⟩⟩

section
variable {U : Set (Space d)} {F : ℕ → Set (Space d)} {D : ExtMetric (Space d)}

theorem intDist_open (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) (hD : IsLocallyRegular D) (x y : Space d) : ⨅ n, NonposCharge.intDist D (F n) x y = NonposCharge.intDist D U x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => Bind.intDist_anti D (h1 n) x y)
  obtain ⟨Q, s, t, hQ, rfl, rfl, hQU, hL⟩ := Jon.exists_curve hc
  obtain ⟨n, hn⟩ := h2 _ (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hQ)) hQU
  exact (iInf_le _ n).trans_lt ((Proofs.intDist_le_len hQ (mapsTo_iff_image_subset.2 hn)).trans_lt hL)

theorem intSetDist_open (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) (hD : IsLocallyRegular D) (A B : Set (Space d)) : ⨅ n, intSetDist D (F n) A B = intSetDist D U A B := by
  simp only [intSetDist]
  rw [iInf_comm]; refine iInf_congr fun x => ?_
  rw [iInf_comm]; refine iInf_congr fun _ => ?_
  rw [iInf_comm]; refine iInf_congr fun y => ?_
  rw [iInf_comm]; exact iInf_congr fun _ => intDist_open h1 h2 hD x y
end

/-- the infimum of the internal distances in a compact set over compact parameters is Borel -/
theorem measurable_inf {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y] {K : Set (Space d)} (hK : IsCompact K) {e : X × Y → Sp d × (Space d × Space d)} (he : Continuous e) :
    Measurable fun x => ⨅ y, NonposCharge.intDist (e (x, y)).1.toExtMetric K (e (x, y)).2.1 (e (x, y)).2.2 :=
  (Appendix.lowerSemicontinuous_iInf_compact_parameter ((lsc_internal_joint hK).comp he)).measurable

theorem measurable_intSetDist {K A B : Set (Space d)} (hK : IsCompact K) (hA : IsCompact A) (hB : IsCompact B) : Measurable fun M : Sp d => intSetDist M.toExtMetric K A B := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  convert measurable_inf hK (X := Sp d) (Y := A × B) (e := fun q => (q.1, ((q.2.1 : Space d), (q.2.2 : Space d)))) (by fun_prop) using 2 with M
  simp only [intSetDist, iInf_prod, iInf_subtype']

/-- a bound for the distance of two compact sets inside a compact or an open set -/
theorem cod_dist {U A B : Set (Space d)} (hU : IsOpen U) (hA : IsCompact A) (hB : IsCompact B) (c : ℝ≥0∞) : Cod fun M _ => intSetDist M U A B ≤ c := by
  obtain ⟨F, hF, h1, h2⟩ := exists_exhaustion hU
  exact .of_meas (measurableSet_le (Measurable.iInf fun n => measurable_intSetDist (hF n) hA hB) measurable_const) fun M hM => by rw [mem_ofPred_eq, intSetDist_open h1 h2 hM]

/-! ### Arms with constant speed -/

/-- `p = (f, L)`: `f : [0,1] → A_r(z)` is `L`-Lipschitz for `D` and runs from the inner to the outer boundary -/
structure Ar (z : Space d) (r : ℝ) (D : ExtMetric (Space d)) (p : C(I, Space d) × ℝ) : Prop where
  nonneg : 0 ≤ p.2
  lip : ∀ s t : I, D (p.1 s, p.1 t) ≤ ENNReal.ofReal (p.2 * |(s : ℝ) - t|)
  mem : ∀ s, p.1 s ∈ shl z r
  left : p.1 0 ∈ lsph z r
  right : p.1 1 ∈ lsph z (2 * r)

theorem isClosed_lsph (z : Space d) (r : ℝ) : IsClosed (lsph z r) := (isCompact_cbox z r).isClosed.sdiff (HigherDimLFPP.DGZ.isOpen_obox z r)
theorem isCompact_lsph (z : Space d) (r : ℝ) : IsCompact (lsph z r) := (isCompact_cbox z r).diff (HigherDimLFPP.DGZ.isOpen_obox z r)

theorem isClosed_Ar (z : Space d) (r : ℝ) : IsClosed {q : Sp d × (C(I, Space d) × ℝ) | Ar z r q.1.toExtMetric q.2} := by
  have h0 : LowerSemicontinuous fun p : Sp d × (Space d × Space d) => p.1.toExtMetric p.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)
  have hev : ∀ s : I, Continuous fun q : Sp d × (C(I, Space d) × ℝ) => q.2.1 s := fun s => (continuous_eval_const s).comp (continuous_fst.comp continuous_snd)
  have h1 : IsClosed {q : Sp d × (C(I, Space d) × ℝ) | ∀ s t : I, q.1.toExtMetric (q.2.1 s, q.2.1 t) ≤ ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
    have h2 := (h0.comp (g := fun q : Sp d × (C(I, Space d) × ℝ) => (q.1, (q.2.1 s, q.2.1 t))) (continuous_fst.prodMk ((hev s).prodMk (hev t)))).isClosed_epigraph
    exact h2.preimage (f := fun q : Sp d × (C(I, Space d) × ℝ) => (q, ENNReal.ofReal (q.2.2 * |(s : ℝ) - t|))) (continuous_id.prodMk (ENNReal.continuous_ofReal.comp (by fun_prop)))
  have h2 : IsClosed {q : Sp d × (C(I, Space d) × ℝ) | ∀ s, q.2.1 s ∈ shl z r} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => (isCompact_shl z r).isClosed.preimage (hev s)
  have h3 : IsClosed {q : Sp d × (C(I, Space d) × ℝ) | 0 ≤ q.2.2} := isClosed_le continuous_const (by fun_prop)
  convert (((h3.inter h1).inter h2).inter ((isClosed_lsph z r).preimage (hev 0))).inter ((isClosed_lsph z (2 * r)).preimage (hev 1)) using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩

section
variable {D : ExtMetric (Space d)} {z : Space d} {r : ℝ} {q : C(I, Space d) × ℝ}

theorem Ar.isArm (h : Ar z r D q) : IsArm D z r (IccExtend zero_le_one q.1) 0 1 ∧ D.len (IccExtend zero_le_one q.1) 0 1 ≤ ENNReal.ofReal q.2 := by
  have h0 : LipschitzOnWith q.2.toNNReal (D.pt ∘ IccExtend zero_le_one q.1) (Icc 0 1) := fun s hs t ht => by
    have h1 := h.lip ⟨s, hs⟩ ⟨t, ht⟩
    rw [ENNReal.ofReal_mul h.nonneg] at h1
    have e : ENNReal.ofReal |s - t| = edist s t := by rw [edist_dist, Real.dist_eq]
    rw [e] at h1
    simp only [Function.comp_apply, IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
    exact h1
  have hl : D.len (IccExtend zero_le_one q.1) 0 1 ≤ ENNReal.ofReal q.2 := by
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

/-- every arm has a parametrization on `[0,1]` with constant speed, with the same ends -/
theorem exists_Ar (hD : IsLocallyRegular D) {P : ℝ → Space d} {a b : ℝ} (h : IsArm D z r P a b) :
    ∃ f : C(I, Space d), Ar z r D (f, (D.len P a b).toReal) ∧ range f ⊆ tr P a b ∧ f 0 = P a ∧ f 1 = P b := by
  obtain ⟨Q, τ, hQ, hτm, hτ, hPQ, hu⟩ := exists_length_param D h.curve h.finite
  set l := (D.len P a b).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  have himg : Q '' Icc 0 l = P '' Icc a b := by rw [← hτ, ← image_comp]; exact (image_congr hPQ).symm
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.curve.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 h.curve.1
  have h0 : τ a = 0 := by
    obtain ⟨t, ht, h0⟩ := (hτ ▸ left_mem_Icc.2 hl : (0 : ℝ) ∈ τ '' Icc a b)
    exact le_antisymm (h0 ▸ hτm ha ht ht.1) (hτ ▸ mem_image_of_mem τ ha : τ a ∈ Icc 0 l).1
  have h1 : τ b = l := by
    obtain ⟨t, ht, h1⟩ := (hτ ▸ right_mem_Icc.2 hl : l ∈ τ '' Icc a b)
    exact le_antisymm (hτ ▸ mem_image_of_mem τ hb : τ b ∈ Icc 0 l).2 (h1.symm.le.trans (hτm ht hb ht.2))
  have hmem : ∀ s : I, l * (s : ℝ) ∈ Icc 0 l := fun s => ⟨mul_nonneg hl s.2.1, mul_le_of_le_one_right hl s.2.2⟩
  have hin : ∀ s : I, Q (l * s) ∈ tr P a b := fun s => by
    rw [show tr P a b = Q '' Icc 0 l from himg.symm]; exact mem_image_of_mem Q (hmem s)
  have e0 : Q (l * ((0 : I) : ℝ)) = P a := by rw [Icc.coe_zero, mul_zero, ← h0]; exact (hPQ ha).symm
  have e1 : Q (l * ((1 : I) : ℝ)) = P b := by rw [Icc.coe_one, mul_one, ← h1]; exact (hPQ hb).symm
  have key : ∀ s t : I, (s : ℝ) ≤ t → D (Q (l * s), Q (l * t)) ≤ ENNReal.ofReal (l * |(s : ℝ) - t|) := fun s t hst => by
    have h2 : l * (s : ℝ) ≤ l * t := mul_le_mul_of_nonneg_left hst hl
    refine (D.le_len Q h2).trans (le_of_eq ?_)
    rw [hu _ _ (hmem s).1 h2 (hmem t).2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_sub]
  refine ⟨⟨fun s => Q (l * s), (isCurve_continuousOn hD hQ).comp_continuous (by fun_prop) hmem⟩, ⟨hl, fun s t => ?_, fun s => ?_, ?_, ?_⟩, ?_, e0, e1⟩
  · rcases le_total (s : ℝ) t with hst | hst
    · exact key s t hst
    · rw [D.comm, abs_sub_comm]; exact key t s hst
  · obtain ⟨u, hu', e⟩ := hin s
    change Q (l * s) ∈ _
    rw [← e]; exact h.mapsTo hu'
  · exact (show Q (l * ((0 : I) : ℝ)) ∈ _ from e0 ▸ h.left)
  · exact (show Q (l * ((1 : I) : ℝ)) ∈ _ from e1 ▸ h.right)
  · rintro _ ⟨s, rfl⟩; exact hin s

end
end AlmostSureLFPP.Lwo
