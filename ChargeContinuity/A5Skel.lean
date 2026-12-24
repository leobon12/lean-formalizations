import ChargeContinuity.A5Annular
import ChargeContinuity.SkelPDef

/-!
# `StA5`, part 9: the forms for `StP3`, `StR5` and `StD6` in the common words

* `hTestAt_iff`: the annular test `Skel.HTestAt` is an `ArcTest`; `nullMeasurableSet_hTestAt`, `hTestAt_local` (`StP3`);
* `wdist_eq_iInf_codes`: the penalized distance `wdist D w U x y` is an infimum over codes; `aemeasurable_wdist`: it is a.e. measurable for a random metric and random points; the weight has to be continuous on the open set `U` only;
* `exists_sel`: **the selection for `StR5`**: ONE Borel map `sel` on the records `(M, x, y)` which gives, for almost every record under each of finitely many laws, a minimizing path between `x` and `y`, on `[0,1]`, whenever there is one.
* `hitAfter_eq_sInf_visits`, `hitBefore_eq_sSup_visits`: the hits of `A5Tests` are the first and the last visit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric HigherDimLQGMetric NonposCharge StrongConfluence.Tkt
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {d : ℕ}

/-! ### `StP3` -/

/-- the pairs of points on the two spheres of a round band, in either order -/
def sph (z : Space d) (a b : ℝ) : Set (Space d × Space d) := {p | (‖p.1 - z‖ = a ∧ ‖p.2 - z‖ = b) ∨ (‖p.1 - z‖ = b ∧ ‖p.2 - z‖ = a)}

theorem isClosed_sph (z : Space d) (a b : ℝ) : IsClosed (sph z a b) :=
  ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))).union ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))

theorem ne_of_mem_sph {z : Space d} {a b : ℝ} (hab : a ≠ b) (p : Space d × Space d) (hp : p ∈ sph z a b) : p.1 ≠ p.2 := by
  rintro h
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hab (by rw [← h1, ← h2, h])
  · exact hab (by rw [← h1, ← h2, h])

theorem isClosed_cband (z : Space d) (r a b : ℝ) : IsClosed (cband .round z r a b) :=
  (isClosed_le (f := fun _ : Space d => r * a) (g := fun x => ‖x - z‖) (by fun_prop) (by fun_prop)).inter (isClosed_le (f := fun x : Space d => ‖x - z‖) (g := fun _ => r * b) (by fun_prop) (by fun_prop))

theorem isCompact_cband (z : Space d) (r a b : ℝ) : IsCompact (cband .round z r a b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cband z r a b) (Metric.isBounded_closedBall.subset fun x hx => show dist x z ≤ r * b by rw [dist_eq_norm]; exact hx.2)

theorem isOpen_oband (z : Space d) (r a b : ℝ) : IsOpen (oband .round z r a b) :=
  (isOpen_lt (f := fun _ : Space d => r * a) (g := fun x => ‖x - z‖) (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun x : Space d => ‖x - z‖) (g := fun _ => r * b) (by fun_prop) (by fun_prop))

theorem isPath_sub {D : ExtMetric (Space d)} {P : ℝ → Space d} {u v s t : ℝ} (h : D.IsCurve P u v) (hL : D.len P u v ≠ ∞) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : IsPath D P s t :=
  ⟨⟨hst, h.2.mono (Icc_subset_Icc hs ht)⟩, ne_top_of_le_ne_top hL (eVariationOn.mono _ (Icc_subset_Icc hs ht))⟩

/-- **The annular test is an arc test.** -/
theorem hTestAt_iff {D E : ExtMetric (Space d)} {z : Space d} {r cap b : ℝ} : HTestAt D E z r cap b ↔
    ArcTest D E (oband .round z r (1 / 4) 4) (cband .round z r (1 / 2) 3) (cband .round z r 1 2) (sph z (r * (1 / 2)) (r * 3)) (sph z (r * 1) (r * 2)) (ENNReal.ofReal 2) (ENNReal.ofReal cap) (ENNReal.ofReal b) := by
  constructor
  · intro h P u v hP hL hS hend hq hcap s t hs hst ht hS₁ hend₁
    exact h P u v ⟨⟨hP, hL⟩, hS, hend⟩ ⟨⟨hP, hL⟩, hq⟩ hcap s t hs hst ht ⟨isPath_sub hP hL hs hst ht, hS₁, hend₁⟩
  · intro h P u v h1 h2 h3 s t hs hst ht h4
    exact h P u v h1.curve h1.finite h1.mapsTo h1.ends h2.bound h3 s t hs hst ht h4.mapsTo h4.ends

section P3
variable {z : Space d} {r : ℝ}

theorem cband_subset (hr : 0 < r) : cband .round z r (1 / 2) 3 ⊆ oband .round z r (1 / 4) 4 := fun x hx =>
  ⟨lt_of_lt_of_le (by linarith) hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩

/-- **`StP3`: the annular test is null-measurable** for random metrics. -/
theorem nullMeasurableSet_hTestAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {D E : Ω → LSCMetric (Space d)} (hDm : AEMeasurable D P) (hEm : AEMeasurable E P)
    (hD : ∀ᵐ ω ∂P, Reg (D ω).toExtMetric) (hE : ∀ᵐ ω ∂P, Reg (E ω).toExtMetric) (hr : 0 < r) (cap b : ℝ) :
    NullMeasurableSet {ω | HTestAt (D ω).toExtMetric (E ω).toExtMetric z r cap b} P := by
  simp only [hTestAt_iff]
  exact nullMeasurableSet_arcTest hDm hEm hD hE (isOpen_oband _ _ _ _) (cband_subset hr) (isCompact_cband _ _ _ _) (isClosed_cband _ _ _ _) (isClosed_sph _ _ _)
    (ne_of_mem_sph (by linarith)) (isClosed_sph _ _ _) ENNReal.ofReal_ne_top _ _

/-- **`StP3`: the annular test is local.** `m` is the σ-algebra of the field in the open annulus; the hypotheses `hDm`, `hEm` are `StA4` for the countably many compact sets `exh _ n`. The conclusion is `Sep.Loc P m {ω | HTestAt …}`. -/
theorem hTestAt_local {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {D E : Ω → ExtMetric (Space d)} (hD : ∀ᵐ ω ∂P, Reg (D ω)) (hE : ∀ᵐ ω ∂P, Reg (E ω))
    (hr : 0 < r) (cap b : ℝ)
    (hDm : ∀ n, ∃ e : Ω → LSCOn (exhC (isOpen_oband z r (1 / 4) 4) n), Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : exhC (isOpen_oband z r (1 / 4) 4) n × exhC (isOpen_oband z r (1 / 4) 4) n,
      e ω p = intDist (D ω) (exh (isOpen_oband z r (1 / 4) 4) n) p.1 p.2)
    (hEm : ∀ n, ∃ e : Ω → LSCOn (exhC (isOpen_oband z r (1 / 4) 4) n), Measurable[m] e ∧ ∀ᵐ ω ∂P, ∀ p : exhC (isOpen_oband z r (1 / 4) 4) n × exhC (isOpen_oband z r (1 / 4) 4) n,
      e ω p = intDist (E ω) (exh (isOpen_oband z r (1 / 4) 4) n) p.1 p.2) :
    Sep.Loc P m {ω | HTestAt (D ω) (E ω) z r cap b} := by
  obtain ⟨A, hA, h⟩ := arcTest_local_codes hm hD hE (isOpen_oband z r (1 / 4) 4) (cband_subset hr) (isCompact_cband _ _ _ _) (isClosed_cband z r 1 2) (isClosed_sph z (r * (1 / 2)) (r * 3))
    (ne_of_mem_sph (by linarith)) (isClosed_sph z (r * 1) (r * 2)) (ENNReal.ofReal_ne_top (r := 2)) (ENNReal.ofReal cap) (ENNReal.ofReal b) hDm hEm
  refine ⟨A, hA, ?_⟩
  filter_upwards [h] with ω h1
  exact propext (hTestAt_iff.trans h1)

end P3

/-! ### Weighted lengths of codes -/

theorem continuousOn_of_mono {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hm : MonotoneOn φ (Icc a b)) (h : φ '' Icc a b = Icc 0 1) : ContinuousOn φ (Icc a b) := by
  let ψ : ℝ → Icc (0 : ℝ) 1 := fun t => ⟨φ (projIcc a b hab t), h ▸ mem_image_of_mem φ (projIcc a b hab t).2⟩
  have h1 : Monotone ψ := fun s t hst => hm (projIcc a b hab s).2 (projIcc a b hab t).2 (monotone_projIcc hab hst)
  have h2 : Function.Surjective ψ := fun y => by
    obtain ⟨t, ht, hty⟩ : (y : ℝ) ∈ φ '' Icc a b := by rw [h]; exact y.2
    exact ⟨t, Subtype.ext (by simp only [ψ, projIcc_of_mem hab ht, hty])⟩
  have h3 := continuous_subtype_val.comp (h1.continuous_of_surjective h2)
  refine h3.continuousOn.congr fun t ht => ?_
  simp only [Function.comp_apply, ψ, projIcc_of_mem hab ht]

variable {D : ExtMetric (Space d)} {w : Space d → ℝ} {U : Set (Space d)} {x y : Space d}

theorem wlen_eq_weightedLen (hD : Reg D) (hw : ContinuousOn w U) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) (hU : MapsTo P (Icc u v) U) : wlen D w P u v = D.weightedLen w P u v := by
  rw [wlen, dite_eq_left hP, weightedLen_eq_arcIntegral hP.curve hP.finite (hw.comp (Proofs.isCurve_continuousOn hD hP.curve) hU)]

theorem IsCode.isPath {f : C(I, Space d)} {ℓ : ℝ} (h : IsCode (fun p => D p) f ℓ) : IsPath D (ext f) 0 1 := ⟨h.isCurve, by rw [h.len_total]; exact ENNReal.ofReal_ne_top⟩

theorem mapsTo_ext {f : C(I, Space d)} (h : ∀ r, f r ∈ U) : MapsTo (ext f) (Icc 0 1) U := fun r hr => by rw [ext, IccExtend_of_mem _ _ hr]; exact h _

theorem wlen_code (hD : Reg D) (hw : ContinuousOn w U) {f : C(I, Space d)} {ℓ : ℝ} (h : IsCode (fun p => D p) f ℓ) (hU : ∀ r, f r ∈ U) : wlen D w (ext f) 0 1 = cWLen (fun p => D p) w f 0 1 := by
  rw [wlen_eq_weightedLen hD hw h.isPath (mapsTo_ext hU), cWLen_metric]

/-- **Every path has a code with the same ends, the same image and the same weighted length.** Also if the parameter interval is a point. -/
theorem exists_code_wlen (hD : Reg D) (hw : ContinuousOn w U) {P : ℝ → Space d} {u v : ℝ} (hP : IsPath D P u v) (hU : MapsTo P (Icc u v) U) :
    ∃ (f : C(I, Space d)) (ℓ : ℝ), IsCode (fun p => D p) f ℓ ∧ (∀ r, f r ∈ U) ∧ f 0 = P u ∧ f 1 = P v ∧ cWLen (fun p => D p) w f 0 1 = wlen D w P u v := by
  rcases hP.curve.1.eq_or_lt with rfl | huv
  · have hu : P u ∈ U := hU (left_mem_Icc.2 le_rfl)
    refine ⟨ContinuousMap.const I (P u), 0, isCode_const D _, fun _ => hu, rfl, rfl, ?_⟩
    have h0 : ∀ {Q : ℝ → Space d} {a b : ℝ} (h : IsPath D Q a b), D.len Q a b = 0 → wlen D w Q a b = 0 := fun {Q a b} h hL => by
      rw [wlen, dite_eq_left h, arcIntegral]
      have h1 : curveArclengthMeasure (D.pt ∘ Q) h.curve.1 h.curve.2 h.finite = 0 := by
        exact Measure.measure_univ_eq_zero.1 ((curveArclengthMeasure_univ (D.pt ∘ Q) h.curve.1 h.curve.2 h.finite).trans hL)
      rw [h1, lintegral_zero_measure]
    rw [← wlen_code hD hw (isCode_const D _) (fun _ => hu), h0 (isCode_const D (P u)).isPath (by rw [(isCode_const D (P u)).len_total, ENNReal.ofReal_zero]), h0 hP]
    exact eVariationOn.subsingleton _ (by rw [Icc_self]; exact subsingleton_singleton)
  · obtain ⟨f, φ, hf, hφ, him, hφu, hφv, hPf, -⟩ := exists_code hD huv hP.curve hP.finite
    have hfP : ∀ r : I, ∃ r' ∈ Icc u v, f r = P r' := fun r => by
      obtain ⟨r', h2, h3⟩ : (r : ℝ) ∈ φ '' Icc u v := him ▸ r.2
      exact ⟨r', h2, by rw [hPf h2, Function.comp_apply, h3, ext, IccExtend_val]⟩
    have h0 := hPf (left_mem_Icc.2 huv.le)
    have h1 := hPf (right_mem_Icc.2 huv.le)
    simp only [Function.comp_apply, hφu, hφv, ext, IccExtend_left, IccExtend_right] at h0 h1
    refine ⟨f, _, hf, fun r => by obtain ⟨r', h2, h3⟩ := hfP r; exact h3 ▸ hU h2, h0.symm, h1.symm, ?_⟩
    rw [wlen_eq_weightedLen hD hw hP hU, S17.weightedLen_eq_weightedLengthWith, cWLen]
    have h2 := weightedLengthWith_comp (fun x y => D (x, y)) w (ext f) huv.le (continuousOn_of_mono huv.le hφ him) hφ
    rw [hφu, hφv] at h2
    rw [← h2]
    refine partitionSup_congr fun s t hs hst ht => ?_
    have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hs ht
    refine congrArg₂ (· * ·) (infAlong_congr fun r hr => by rw [hPf (hsub hr)]) (partitionSup_congr fun a b ha hab hb => ?_)
    rw [hPf (hsub ⟨ha, hab.trans hb⟩), hPf (hsub ⟨ha.trans hab, hb⟩)]

/-- the codes of the paths in `U` from `x` to `y` for the record `(M, x, y)` -/
def codesIn (U : Set (Space d)) : Set ((LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ)) :=
  {q | IsCode (fun p => q.1.1 p) q.2.1 q.2.2 ∧ (∀ r, q.2.1 r ∈ U) ∧ q.2.1 0 = q.1.2.1 ∧ q.2.1 1 = q.1.2.2}

theorem measurableSet_codesIn (hU : IsOpen U) : MeasurableSet (codesIn U) := by
  let Z := (LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ)
  have hf : Measurable fun q : Z => q.2.1 := by fun_prop
  have hM : Measurable fun q : Z => q.1.1 := by fun_prop
  refine (measurableSet_isCode (rdist_metric hM) hf (by fun_prop : Measurable fun q : Z => q.2.2)).inter ((measurableSet_mapsTo_open hU hf).inter (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_eq_fun ((continuous_eval_const (0 : I)).measurable.comp hf) (by fun_prop)
  · exact measurableSet_eq_fun ((continuous_eval_const (1 : I)).measurable.comp hf) (by fun_prop)

open Classical in
/-- the weighted length of a code, `∞` if it leaves `U` -/
def codeCost (w : Space d → ℝ) (U : Set (Space d)) (q : (LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ)) : ℝ≥0∞ :=
  if ∀ r, q.2.1 r ∈ U then cWLen (fun p => q.1.1 p) w q.2.1 0 1 else ∞

theorem measurable_codeCost (hU : IsOpen U) (hw : ContinuousOn w U) : Measurable (codeCost w U) := by
  have hM : Measurable fun q : (LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ) => q.1.1 := by fun_prop
  exact measurable_cWLen_on (rdist_metric hM) hU hw (by fun_prop) measurable_const measurable_const

theorem codeCost_of {q : (LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ)} (h : ∀ r, q.2.1 r ∈ U) :
    codeCost w U q = cWLen (fun p => q.1.1.toExtMetric p) w q.2.1 0 1 := ite_eq_left h

theorem codeCost_eq (hw : ContinuousOn w U) {q : (LSCMetric (Space d) × (Space d × Space d)) × (C(I, Space d) × ℝ)} (hD : Reg q.1.1.toExtMetric) (hq : q ∈ codesIn U) :
    codeCost w U q = wlen q.1.1.toExtMetric w (ext q.2.1) 0 1 := by
  rw [codeCost_of hq.2.1, wlen_code hD hw hq.1 hq.2.1]

/-- **The penalized distance is an infimum over codes.** -/
theorem wdist_eq_iInf_codes (hw : ContinuousOn w U) (r : LSCMetric (Space d) × (Space d × Space d)) (hD : Reg r.1.toExtMetric) :
    ⨅ t, ⨅ _ : (r, t) ∈ codesIn U, codeCost w U (r, t) = wdist r.1.toExtMetric w U r.2.1 r.2.2 := by
  refine le_antisymm (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_) (le_iInf₂ fun t ht => ?_)
  · obtain ⟨f, ℓ, hf, hfU, hf0, hf1, hc⟩ := exists_code_wlen hD hw hP hm
    have hq : (r, (f, ℓ)) ∈ codesIn U := ⟨hf, hfU, hf0.trans h0, hf1.trans h1⟩
    refine iInf₂_le_of_le (f, ℓ) hq ?_
    rw [← hc, codeCost_of hfU]
  · rw [codeCost_eq hw hD ht]
    have hp : IsPath r.1.toExtMetric (ext t.1) 0 1 := ht.1.isPath
    exact iInf₂_le_of_le (ext t.1) 0 <| iInf₂_le_of_le 1 hp <| iInf₂_le_of_le (mapsTo_ext ht.2.1) ((IccExtend_left _ _).trans ht.2.2.1) <| iInf_le_of_le ((IccExtend_right _ _).trans ht.2.2.2) le_rfl

/-- **The penalized distance of a random metric between random points is a.e. measurable.** -/
theorem aemeasurable_wdist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {D : Ω → LSCMetric (Space d)} (hD : AEMeasurable D P) (hreg : ∀ᵐ ω ∂P, Reg (D ω).toExtMetric) (hU : IsOpen U)
    (hw : ContinuousOn w U) {x y : Ω → Space d} (hx : AEMeasurable x P) (hy : AEMeasurable y P) : AEMeasurable (fun ω => wdist (D ω).toExtMetric w U (x ω) (y ω)) P := by
  refine (aemeasurable_iInf_exists (hD.prodMk (hx.prodMk hy)) (measurableSet_codesIn hU) (measurable_codeCost hU hw)).congr ?_
  filter_upwards [hreg] with ω h
  exact wdist_eq_iInf_codes hw _ h

/-! ### `StR5`: the selection -/

/-- **One Borel choice of a minimizing path for finitely many laws of the record `(M, x, y)`.** The path is a function of the record only, on `[0,1]` and of constant `M`-speed. The hypothesis of existence is only on the single record (it is `StA6`). -/
theorem exists_sel (hU : IsOpen U) (hw : ContinuousOn w U) {ι : Type*} [Finite ι] (μ : ι → Measure (LSCMetric (Space d) × (Space d × Space d))) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ sel : LSCMetric (Space d) × (Space d × Space d) → C(I, Space d), Measurable sel ∧ ∀ i, ∀ᵐ r ∂μ i, Reg r.1.toExtMetric →
      (∃ P u v, IsMin r.1.toExtMetric w U P u v ∧ P u = r.2.1 ∧ P v = r.2.2) →
        IsMin r.1.toExtMetric w U (ext (sel r)) 0 1 ∧ ext (sel r) 0 = r.2.1 ∧ ext (sel r) 1 = r.2.2 ∧ ∃ ℓ, IsCode (fun p => r.1 p) (sel r) ℓ := by
  have := Fintype.ofFinite ι
  obtain ⟨V, hV, hVe⟩ := exists_version_iInf (Y := id) measurable_id (measurableSet_codesIn hU) (measurable_codeCost hU hw) (∑ i, μ i)
  have hB : MeasurableSet (codesIn U ∩ {q | codeCost w U q ≤ V q.1}) := (measurableSet_codesIn hU).inter (measurableSet_le (measurable_codeCost hU hw) (hV.comp measurable_fst))
  obtain ⟨s, hs, hsB⟩ := exists_selection_finite hB μ
  refine ⟨fun r => (s r).1, hs.fst, fun i => ?_⟩
  filter_upwards [hsB i, ae_mono (Measure.sum_fintype μ ▸ Measure.le_sum μ i) hVe] with r h1 h2 hD ⟨P, u, v, hP, hu, hv⟩
  simp only [id] at h2
  rw [wdist_eq_iInf_codes hw r hD] at h2
  obtain ⟨f, ℓ, hf, hfU, hf0, hf1, hc⟩ := exists_code_wlen hD hw hP.toIsPath hP.mapsTo
  have hq : (r, (f, ℓ)) ∈ codesIn U := ⟨hf, hfU, hf0.trans hu, hf1.trans hv⟩
  have h3 := h1 ⟨(f, ℓ), hq, by
    change codeCost w U (r, (f, ℓ)) ≤ V r
    rw [codeCost_of (q := (r, (f, ℓ))) hfU]
    exact (hc.trans (by rw [hP.eq, hu, hv, h2])).le⟩
  have h4 : codeCost w U (r, s r) ≤ V r := h3.2
  rw [codeCost_eq hw hD h3.1, ← h2] at h4
  have h5 : ext (s r).1 0 = r.2.1 := (IccExtend_left _ _).trans h3.1.2.2.1
  have h6 : ext (s r).1 1 = r.2.2 := (IccExtend_right _ _).trans h3.1.2.2.2
  have hp : IsPath r.1.toExtMetric (ext (s r).1) 0 1 := h3.1.1.isPath
  have hm := mapsTo_ext h3.1.2.1
  refine ⟨⟨hp, hm, le_antisymm (by rw [h5, h6]; exact h4) ?_⟩, h5, h6, _, h3.1.1⟩
  exact iInf₂_le_of_le (ext (s r).1) 0 <| iInf₂_le_of_le 1 hp <| iInf₂_le_of_le hm rfl <| iInf_le_of_le rfl le_rfl

/-! ### First and last visits -/

theorem hitAfter_eq_sInf_visits {A : Set (Space d)} (hA : IsClosed A) {f : C(I, Space d)} (h : (visits (ext f) 0 1 A).Nonempty) : hitAfter A f 0 = sInf (visits (ext f) 0 1 A) := by
  obtain ⟨s, hs, hsA⟩ := h
  have hs' : f ⟨s, hs⟩ ∈ A := by rwa [ext, IccExtend_of_mem _ _ hs] at hsA
  have h1 := hitAfter_spec (u := 0) hA (s := ⟨s, hs⟩) hs.1 hs'
  have hl : IsLeast (visits (ext f) 0 1 A) (hitAfter A f 0) := ⟨⟨hitAfter_mem_I hA, by rw [ext, IccExtend_of_mem _ _ (hitAfter_mem_I hA)]; exact h1.2⟩, fun t ht => hitAfter_le (s := ⟨t, ht.1⟩) ht.1.1 (by have := ht.2; rwa [ext, IccExtend_of_mem _ _ ht.1] at this)⟩
  exact hl.csInf_eq.symm

theorem hitBefore_eq_sSup_visits {A : Set (Space d)} (hA : IsClosed A) {f : C(I, Space d)} (h : (visits (ext f) 0 1 A).Nonempty) : hitBefore A f 1 = sSup (visits (ext f) 0 1 A) := by
  obtain ⟨s, hs, hsA⟩ := h
  have hs' : f ⟨s, hs⟩ ∈ A := by rwa [ext, IccExtend_of_mem _ _ hs] at hsA
  have h1 := hitBefore_spec (v := 1) hA (s := ⟨s, hs⟩) hs.2 hs'
  have hl : IsGreatest (visits (ext f) 0 1 A) (hitBefore A f 1) := ⟨⟨hitBefore_mem_I hA, by rw [ext, IccExtend_of_mem _ _ (hitBefore_mem_I hA)]; exact h1.2⟩, fun t ht => le_hitBefore (s := ⟨t, ht.1⟩) ht.1.2 (by have := ht.2; rwa [ext, IccExtend_of_mem _ _ ht.1] at this)⟩
  exact hl.csSup_eq.symm

end ChargeContinuity.A5
