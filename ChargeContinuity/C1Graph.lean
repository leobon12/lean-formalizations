import ChargeContinuity.SkelC
import ChargeContinuity.SkelCTest
import ChargeContinuity.A5Skel

/-!
# `StC1`, part 2: competitors are finite families of codes

For a locally regular metric `M` and levels `f` (a record `(M,f)`), every competitor `G` with `n` paths has a family `t : Fin n → C([0,1],ℝ^d) × ℝ` of constant speed codes with the same image and the same weighted length, for every weight (`exists_codes_of_gr`), and every such family is a competitor (`gr_of_codes`).
The set `CG V n` of the pairs (record, family) is Borel (`measurableSet_CG`): a finite union of paths is connected iff the paths can be linked by a chain of paths which meet (`isConnected_iUnion_iff`). The objective is a Borel function `costG` of the pair (`measurable_costG`).
So `F` is an infimum over codes: `F_eq_iInf`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence StrongConfluence.Tkt
open NonposCharge.Proofs.Mean (Fld)
open HigherDimLFPP.DGZ (cbox)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3 ChargeContinuity.A5
open scoped ENNReal unitInterval

namespace ChargeContinuity.C1

variable {d : ℕ}

/-! ### Connected finite unions -/

section Conn
variable {X : Type*} [TopologicalSpace X] {n : ℕ} {A : Fin n → Set X}

/-- `A i` and `A j` meet -/
def Meet (A : Fin n → Set X) (i j : Fin n) : Prop := (A i ∩ A j).Nonempty

theorem isConnected_iUnion_iff (hc : ∀ i, IsConnected (A i)) (hcl : ∀ i, IsClosed (A i)) :
    IsConnected (⋃ i, A i) ↔ Nonempty (Fin n) ∧ ∀ i j, Relation.ReflTransGen (Meet A) i j := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨i₀, -⟩ := mem_iUnion.1 hx
    refine ⟨⟨i₀⟩, fun i j => ?_⟩
    by_contra hij
    let s : Set (Fin n) := {k | Relation.ReflTransGen (Meet A) i k}
    have hcs : ∀ s : Set (Fin n), IsClosed (⋃ k ∈ s, A k) := fun s => s.toFinite.isClosed_biUnion fun k _ => hcl k
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 h.isPreconnected _ _ (hcs s) (hcs sᶜ) (fun y hy => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      by_cases hks : k ∈ s
      · exact Or.inl (mem_biUnion hks hk)
      · exact Or.inr (mem_biUnion (show k ∈ sᶜ from hks) hk)) (by
        obtain ⟨y, hy⟩ := (hc i).nonempty
        exact ⟨y, mem_iUnion_of_mem i hy, mem_biUnion (show i ∈ s from .refl) hy⟩) (by
        obtain ⟨y, hy⟩ := (hc j).nonempty
        exact ⟨y, mem_iUnion_of_mem j hy, mem_biUnion (show j ∈ sᶜ from hij) hy⟩)
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy1
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy2
    exact hl (Relation.ReflTransGen.tail hk ⟨y, hyk, hyl⟩)
  · rintro ⟨h, hR⟩
    exact IsConnected.iUnion_of_reflTransGen hc hR

/-- `range f` and `range g` meet: a closed condition -/
theorem isClosed_meet [T2Space X] : IsClosed {q : C(I, X) × C(I, X) | (range q.1 ∩ range q.2).Nonempty} := by
  have h1 : IsClosed {p : (C(I, X) × C(I, X)) × (I × I) | p.1.1 p.2.1 = p.1.2 p.2.2} :=
    isClosed_eq ((continuous_fst.comp continuous_fst).eval (continuous_fst.comp continuous_snd)) ((continuous_snd.comp continuous_fst).eval (continuous_snd.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ h1 using 1
  ext q
  simp only [mem_image, Prod.exists, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, ⟨t, ht⟩⟩; exact ⟨q.1, q.2, s, t, ht.symm, rfl⟩
  · rintro ⟨f, g, s, t, h, rfl⟩; exact ⟨f s, ⟨s, rfl⟩, ⟨t, h.symm⟩⟩
end Conn

/-! ### Codes -/

/-- **Every path has a code with the same image and the same weighted length, for every weight.** (`A5.exists_code_wlen` has the ends instead of the image.) -/
theorem exists_code_im {D : ExtMetric (Space d)} (hD : Reg D) {U : Set (Space d)} {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) (hU : MapsTo P (Icc u v) U) :
    ∃ (f : C(I, Space d)) (ℓ : ℝ), IsCode (fun p => D p) f ℓ ∧ range f = P '' Icc u v ∧ ∀ w : Space d → ℝ, ContinuousOn w U → cWLen (fun p => D p) w f 0 1 = wlen D w P u v := by
  rcases hP.curve.1.eq_or_lt with rfl | huv
  · have hu : P u ∈ U := hU (left_mem_Icc.2 le_rfl)
    refine ⟨ContinuousMap.const I (P u), 0, isCode_const D _, ?_, fun w hw => ?_⟩
    · rw [Icc_self, image_singleton]; exact range_const
    have h0 : ∀ {Q : ℝ → Space d} {a b : ℝ} (h : IsPath D Q a b), D.len Q a b = 0 → wlen D w Q a b = 0 := fun {Q a b} h hL => by
      rw [wlen, dite_eq_left h, NonposCharge.arcIntegral]
      have h1 : curveArclengthMeasure (D.pt ∘ Q) h.curve.1 h.curve.2 h.finite = 0 := by
        exact Measure.measure_univ_eq_zero.1 ((curveArclengthMeasure_univ (D.pt ∘ Q) h.curve.1 h.curve.2 h.finite).trans hL)
      rw [h1, lintegral_zero_measure]
    rw [← wlen_code hD hw (isCode_const D _) (fun _ => hu), h0 (isCode_const D (P u)).isPath (by rw [(isCode_const D (P u)).len_total, ENNReal.ofReal_zero]), h0 hP]
    exact eVariationOn.subsingleton _ (by rw [Icc_self]; exact subsingleton_singleton)
  · obtain ⟨f, φ, hf, hφ, him, hφu, hφv, hPf, -⟩ := exists_code hD huv hP.curve hP.finite
    refine ⟨f, _, hf, ?_, fun w hw => ?_⟩
    · ext x
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨r', h2, h3⟩ : (r : ℝ) ∈ φ '' Icc u v := him ▸ r.2
        exact ⟨r', h2, by rw [hPf h2, Function.comp_apply, h3, A5.ext, IccExtend_val]⟩
      · rintro ⟨r, hr, rfl⟩
        have h1 : φ r ∈ Icc (0 : ℝ) 1 := him ▸ mem_image_of_mem φ hr
        exact ⟨⟨φ r, h1⟩, by rw [hPf hr, Function.comp_apply, A5.ext, IccExtend_of_mem _ _ h1]⟩
    · rw [wlen_eq_weightedLen hD hw hP hU, S17.weightedLen_eq_weightedLengthWith, cWLen]
      have h2 := A5.weightedLengthWith_comp (fun x y => D (x, y)) w (ext f) huv.le (A5.continuousOn_of_mono huv.le hφ him) hφ
      rw [hφu, hφv] at h2
      rw [← h2]
      refine HigherDimLQGMetric.partitionSup_congr fun s t hs hst ht => ?_
      have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hs ht
      refine congrArg₂ (· * ·) (HigherDimLQGMetric.infAlong_congr fun r hr => by rw [hPf (hsub hr)]) (HigherDimLQGMetric.partitionSup_congr fun a b ha hab hb => ?_)
      rw [hPf (hsub ⟨ha, hab.trans hb⟩), hPf (hsub ⟨ha.trans hab, hb⟩)]

/-! ### The penalty of a union of codes -/

/-- the image of a family of codes -/
def imT {n : ℕ} (t : Fin n → C(I, Space d) × ℝ) : Set (Space d) := ⋃ i, range (t i).1

theorem continuous_ev (j : ℕ) : Continuous fun q : Fld d × Space d => q.1 j q.2 := ((continuous_apply j).comp continuous_fst).eval continuous_snd

theorem lsc_lexc (al : ℝ) (m : ℕ) (c : Space d) : LowerSemicontinuous fun q : Fld d × Space d => lexc al m c q.1 q.2 := by
  refine lowerSemicontinuous_iSup fun l => Continuous.lowerSemicontinuous ?_
  have h : Continuous fun q : Fld d × Space d => q.1 m c := (continuous_ev m).comp (continuous_fst.prodMk continuous_const)
  exact ENNReal.continuous_ofReal.comp (((continuous_ev (m + l)).sub h).sub continuous_const)

theorem secPen_imT {n : ℕ} (al : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) (f : Fld d) (t : Fin n → C(I, Space d) × ℝ) (s : ℝ) :
    secPen al m T i f (imT t) s = min (m : ℝ≥0∞) (⨅ k, ⨅ r : I, ⨅ _ : (t k).1 r ∈ T.W m i ∧ (t k).1 r (T.j i) = s, lexc al m (T.z i) f ((t k).1 r)) := by
  rw [secPen]
  congr 1
  refine le_antisymm (le_iInf fun k => le_iInf fun r => le_iInf fun h => iInf₂_le_of_le _ ⟨⟨mem_iUnion_of_mem k ⟨r, rfl⟩, h.1⟩, h.2⟩ le_rfl) (le_iInf₂ fun x hx => ?_)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  obtain ⟨k, r, rfl⟩ := mem_iUnion.1 h1
  exact iInf_le_of_le k (iInf_le_of_le r (iInf_le_of_le ⟨h2, h3⟩ le_rfl))

theorem measurable_pen {Z : Type*} [MeasurableSpace Z] {n : ℕ} (al : ℝ) (m : ℕ) (T : Tgt d) (i : Fin 2) {f : Z → Fld d} (hf : Measurable f) {t : Z → Fin n → C(I, Space d) × ℝ} (ht : Measurable t) :
    Measurable fun z => pen al m T i (f z) (imT (t z)) := by
  simp only [pen, secPen_imT]
  refine Measurable.div_const ?_ _
  have h := measurable_penalty (W := T.W m i) (HigherDimLFPP.DGZ.isClosed_cbox _ _) (p := fun x : Space d => x (T.j i)) (by fun_prop) (lsc_lexc al m (T.z i)) (m : ℝ≥0∞) (T.J m i) hf
    (g := fun z k => (t z k).1) fun k => ((measurable_pi_apply k).comp ht).fst
  exact h

/-! ### The records and the families -/

/-- the record: the metric and the levels -/
abbrev Rc (d : ℕ) : Type := LSCMetric (Space d) × Fld d

/-- **the families of `n` codes in `V` whose union is connected** -/
def CG (V : Set (Space d)) (n : ℕ) : Set (Rc d × (Fin n → C(I, Space d) × ℝ)) :=
  {q | (∀ i, IsCode (fun p => q.1.1 p) (q.2 i).1 (q.2 i).2 ∧ ∀ r, (q.2 i).1 r ∈ V) ∧ Nonempty (Fin n) ∧ ∀ i j, Relation.ReflTransGen (Meet fun k => range (q.2 k).1) i j}

theorem measurableSet_CG {V : Set (Space d)} (hV : IsOpen V) (n : ℕ) : MeasurableSet (CG V n) := by
  have hM : Measurable fun q : Rc d × (Fin n → C(I, Space d) × ℝ) => q.1.1 := measurable_fst.fst
  have hq : ∀ i, Measurable fun q : Rc d × (Fin n → C(I, Space d) × ℝ) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  refine MeasurableSet.inter ?_ (.inter (.const _) ?_)
  · have h : ∀ i, MeasurableSet {q : Rc d × (Fin n → C(I, Space d) × ℝ) | IsCode (fun p => q.1.1 p) (q.2 i).1 (q.2 i).2 ∧ ∀ r, (q.2 i).1 r ∈ V} := fun i =>
      (measurableSet_isCode (rdist_metric hM) (hq i).fst (hq i).snd).inter (measurableSet_mapsTo_open hV (hq i).fst)
    exact (MeasurableSet.iInter h).congr (by ext q; exact mem_iInter)
  · let Φ : Rc d × (Fin n → C(I, Space d) × ℝ) → Fin n → Fin n → Prop := fun q => Meet fun k => range (q.2 k).1
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurableSet_setOfPred.1 (isClosed_meet.measurableSet.preimage ((hq i).fst.prodMk (hq j).fst))
    exact hΦ (toFinite {R : Fin n → Fin n → Prop | ∀ i j, Relation.ReflTransGen R i j}).measurableSet

open Classical in
/-- the objective of a family of codes; `∞` if it leaves `V` -/
def costG (Q : Par d) (n : ℕ) (q : Rc d × (Fin n → C(I, Space d) × ℝ)) : ℝ≥0∞ :=
  ∑ i, (if ∀ r, (q.2 i).1 r ∈ V3 d then cWLen (fun p => q.1.1 p) Q.w (q.2 i).1 0 1 else ∞) + ∑ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i q.1.2 (imT q.2)).toReal))

theorem measurable_costG (Q : Par d) (hw : ContinuousOn Q.w (V3 d)) (n : ℕ) : Measurable (costG Q n) := by
  have hM : Measurable fun q : Rc d × (Fin n → C(I, Space d) × ℝ) => q.1.1 := measurable_fst.fst
  have hq : ∀ i, Measurable fun q : Rc d × (Fin n → C(I, Space d) × ℝ) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).add (Finset.measurable_fun_sum _ fun i _ => ?_)
  · exact measurable_cWLen_on (rdist_metric hM) Metric.isOpen_ball hw (hq i).fst measurable_const measurable_const
  · exact ((((measurable_pen Q.al Q.m Q.T i measurable_fst.snd measurable_snd).ennreal_toReal).const_mul _).exp).ennreal_ofReal

/-- the graph of a family of codes -/
def grT {n : ℕ} (t : Fin n → C(I, Space d) × ℝ) : Gr d := ⟨n, fun i => ext (t i).1, fun _ => 0, fun _ => 1⟩

theorem range_ext (f : C(I, Space d)) : ext f '' Icc 0 1 = range f := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, (IccExtend_of_mem _ _ hr).symm⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, IccExtend_val _ _ r⟩

theorem im_grT {n : ℕ} (t : Fin n → C(I, Space d) × ℝ) : (grT t).im = imT t := iUnion_congr fun i => range_ext (t i).1

theorem isConnected_range (f : C(I, Space d)) : IsConnected (range f) := _root_.isConnected_range f.continuous

/-- **A family in `CG` is a competitor.** -/
theorem gr_of_codes {M : LSCMetric (Space d)} {f : Fld d} {V : Set (Space d)} {n : ℕ} {t : Fin n → C(I, Space d) × ℝ} (h : ((M, f), t) ∈ CG V n) : IsGr M.toExtMetric V (grT t) := by
  refine ⟨fun i => (h.1 i).1.isPath, fun i => (continuous_IccExtend_iff.2 (t i).1.continuous).continuousOn, ?_, ?_⟩
  · rw [im_grT]; exact iUnion_subset fun i => range_subset_iff.2 (h.1 i).2
  · rw [im_grT]; exact (isConnected_iUnion_iff (fun i => isConnected_range _) fun i => (isCompact_range (t i).1.continuous).isClosed).2 h.2

theorem costG_eq (Q : Par d) (hw : ContinuousOn Q.w (V3 d)) {x : St d} (hD : Reg (Q.E x)) {n : ℕ} {t : Fin n → C(I, Space d) × ℝ} (h : ((Q.D x.1, x.2), t) ∈ CG (V3 d) n) :
    costG Q n ((Q.D x.1, x.2), t) = Q.obj x (grT t) := by
  rw [costG, Par.obj, SkelC.mass_univ hD Q.w (gr_of_codes h), im_grT]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (h.1 i).2]
  exact (wlen_code hD hw (h.1 i).1 (h.1 i).2).symm

/-- **Every competitor has a family of codes** with the same image and, path by path, the same weighted lengths for every weight. -/
theorem exists_codes_of_gr {M : LSCMetric (Space d)} (hD : Reg M.toExtMetric) (f : Fld d) {V : Set (Space d)} {G : Gr d} (hG : IsGr M.toExtMetric V G) :
    ∃ t : Fin G.n → C(I, Space d) × ℝ, ((M, f), t) ∈ CG V G.n ∧ imT t = G.im ∧
      ∀ i, ∀ w : Space d → ℝ, ContinuousOn w V → wlen M.toExtMetric w (ext (t i).1) 0 1 = wlen M.toExtMetric w (G.P i) (G.u i) (G.v i) := by
  have hV : ∀ i, MapsTo (G.P i) (Icc (G.u i) (G.v i)) V := fun i r hr => hG.sub (mem_iUnion_of_mem i (mem_image_of_mem _ hr))
  choose g ℓ h1 h2 h3 using fun i => exists_code_im hD (hG.path i) (hV i)
  have him : imT (fun i => (g i, ℓ i)) = G.im := iUnion_congr h2
  have hgV : ∀ i r, g i r ∈ V := fun i r => hG.sub (him ▸ mem_iUnion_of_mem i ⟨r, rfl⟩)
  refine ⟨fun i => (g i, ℓ i), ⟨fun i => ⟨h1 i, hgV i⟩, ?_⟩, him, fun i w hw => ?_⟩
  · refine (isConnected_iUnion_iff (fun i => isConnected_range _) fun i => (isCompact_range (g i).continuous).isClosed).1 ?_
    rw [show (⋃ i, range (g i)) = G.im from him]; exact hG.conn
  · exact (wlen_code hD hw (h1 i) (hgV i)).trans (h3 i w hw)

theorem obj_codes (Q : Par d) (hw : ContinuousOn Q.w (V3 d)) {x : St d} (hD : Reg (Q.E x)) {G : Gr d} (hG : IsGr (Q.E x) (V3 d) G) :
    ∃ t : Fin G.n → C(I, Space d) × ℝ, ((Q.D x.1, x.2), t) ∈ CG (V3 d) G.n ∧ imT t = G.im ∧ Q.obj x (grT t) = Q.obj x G := by
  obtain ⟨t, h1, h2, h3⟩ := exists_codes_of_gr hD x.2 hG
  refine ⟨t, h1, h2, ?_⟩
  rw [Par.obj, Par.obj, SkelC.mass_univ hD Q.w (gr_of_codes h1), SkelC.mass_univ hD Q.w hG, im_grT, h2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h3 i Q.w hw

/-- **`F` is an infimum over codes.** -/
theorem F_eq_iInf (Q : Par d) (hw : ContinuousOn Q.w (V3 d)) {x : St d} (hD : Reg (Q.E x)) :
    Q.F x = ⨅ n, ⨅ t, ⨅ _ : ((Q.D x.1, x.2), t) ∈ CG (V3 d) n, costG Q n ((Q.D x.1, x.2), t) := by
  refine le_antisymm (le_iInf fun n => le_iInf₂ fun t ht => ?_) (le_iInf₂ fun G hG => ?_)
  · rw [costG_eq Q hw hD ht]
    exact iInf₂_le (grT t) (gr_of_codes ht)
  · obtain ⟨t, h1, -, h3⟩ := obj_codes Q hw hD hG
    exact iInf_le_of_le G.n (iInf₂_le_of_le t h1 (by rw [costG_eq Q hw hD h1, h3]))

end ChargeContinuity.C1
