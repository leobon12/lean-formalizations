import StrongConfluence.TktDefs

/-!
# Toolkit, clauses (a) and (e): `D^{[S]}` and `D_U` as metrics; one notion of set distance; geodesics in constrained metrics

`S` is any set (compact or open). `D` is any separating extended metric, unless `Reg D` or `D.IsLength` is a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Tkt
variable {d : ℕ} {D : ExtMetric (Space d)} {S T V A B : Set (Space d)} {x y : Space d} {P K : ℝ → Space d} {L a b : ℝ}

/-! ### The metric `inMet D S` -/

theorem inMet_of_ne (h : x ≠ y) : inMet D S (x, y) = intDist D S x y := ite_eq_right h

theorem inMet_of_mem (hx : x ∈ S) : inMet D S (x, y) = intDist D S x y := by
  by_cases h : x = y
  · subst h; rw [intDist_self hx]; exact (inMet D S).self x
  · exact inMet_of_ne h

theorem inMet_of_mem' (hy : y ∈ S) : inMet D S (x, y) = intDist D S x y := by rw [ExtMetric.comm, inMet_of_mem hy, intDist_comm]

theorem inMet_le_intDist : inMet D S (x, y) ≤ intDist D S x y := by
  by_cases h : x = y
  · subst h; rw [ExtMetric.self]; exact zero_le
  · exact (inMet_of_ne h).le

/-- On `S × S` this is the internal metric of the library. -/
theorem inMet_eq_internal (p : S × S) : inMet D S (p.1, p.2) = D.internal S p := inMet_of_mem p.1.2

theorem le_inMet : D (x, y) ≤ inMet D S (x, y) := by
  by_cases h : x = y
  · subst h; rw [D.self]; exact zero_le
  · rw [inMet_of_ne h]; exact le_intDist

theorem inMet_anti (h : S ⊆ T) (x y : Space d) : inMet D T (x, y) ≤ inMet D S (x, y) := by
  by_cases hxy : x = y
  · subst hxy; rw [ExtMetric.self]; exact zero_le
  · rw [inMet_of_ne hxy, inMet_of_ne hxy]; exact intDist_anti h x y

theorem inMet_univ (hD : D.IsLength) : inMet D univ = D := ExtMetric.ext fun p => (inMet_of_mem (mem_univ p.1)).trans (intDist_univ hD _ _)

/-- Points outside the constraint are at infinite distance from all other points. -/
theorem inMet_eq_top (hx : x ∉ S) (h : x ≠ y) : inMet D S (x, y) = ∞ := by
  by_contra h'
  rw [inMet_of_ne h] at h'
  exact hx (mem_of_intDist_lt_top (lt_top_iff_ne_top.2 h')).1

theorem continuous_val_inMet : Continuous (D.pt ∘ (inMet D S).val) :=
  (LipschitzWith.of_edist_le (f := D.pt ∘ (inMet D S).val) fun _ _ => le_inMet (S := S)).continuous

/-- A curve of `D^{[S]}` is a curve of `D`. -/
theorem isCurve_of_inMet (h : (inMet D S).IsCurve P a b) : D.IsCurve P a b := ⟨h.1, continuous_val_inMet.comp_continuousOn h.2⟩

theorem len_le_inMet : D.len P a b ≤ (inMet D S).len P a b := by
  refine iSup_le fun p => (Finset.sum_le_sum fun i _ => ?_).trans (le_iSup (fun p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b} =>
    ∑ i ∈ Finset.range p.1, edist (((inMet D S).pt ∘ P) (p.2.1 (i + 1))) (((inMet D S).pt ∘ P) (p.2.1 i))) p)
  exact le_inMet

/-- **Clause (e), lengths.** The length of a curve in `S` is the same for `D` and for `D^{[S]}`. The curve is continuous for `D`; its length may be infinite. -/
theorem len_inMet (hP : D.IsCurve P a b) (hS : MapsTo P (Icc a b) S) : (inMet D S).len P a b = D.len P a b := by
  refine le_antisymm (iSup_le fun p => ?_) len_le_inMet
  have hm := p.2.2.1
  have hI := p.2.2.2
  refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i ∈ Finset.range p.1, D.len P (p.2.1 i) (p.2.1 (i + 1))).trans ?_
  · change inMet D S (P (p.2.1 (i + 1)), P (p.2.1 i)) ≤ _
    rw [ExtMetric.comm]
    exact inMet_le_intDist.trans (intDist_le_len' hP hS (hI i).1 (hm (Nat.le_succ i)) (hI _).2)
  · have h1 : ∀ n, ∑ i ∈ Finset.range n, D.len P (p.2.1 i) (p.2.1 (i + 1)) = D.len P (p.2.1 0) (p.2.1 n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, D.len_add P (hm (Nat.zero_le n)) (hm (Nat.le_succ n))]
    rw [h1]
    exact eVariationOn.mono _ (Icc_subset_Icc (hI 0).1 (hI _).2)

/-- **Clause (e), curves.** A curve of finite length in `S` is continuous for `D^{[S]}`. -/
theorem isCurve_inMet (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hS : MapsTo P (Icc a b) S) : (inMet D S).IsCurve P a b := by
  refine ⟨hP.1, continuousOn_iff_continuous_domRestrict.2 ?_⟩
  have h := S17.continuous_into_internal_of_finite_len D hP.1 hP.2 hL S hS
  have hi : Isometry fun z : (D.internalMetric S).Space => (inMet D S).pt ((D.internalMetric S).val z : Space d) := fun z w => inMet_of_mem z.2
  exact hi.continuous.comp h

theorem isArc_inMet_iff : IsArc (inMet D S) S P L ↔ IsArc D S P L := by
  constructor
  · intro h
    have hc := isCurve_of_inMet h.isCurve
    refine ⟨h.1, h.2, fun s t hs hst ht => ?_⟩
    rw [← h.3 s t hs hst ht]
    exact (len_inMet ⟨hst, hc.2.mono (Icc_subset_Icc hs ht)⟩ (h.2.mono_left (Icc_subset_Icc hs ht))).symm
  · intro h
    refine ⟨h.1, h.2, fun s t hs hst ht => ?_⟩
    rw [← h.3 s t hs hst ht]
    exact len_inMet ⟨hst, h.isCurve.2.mono (Icc_subset_Icc hs ht)⟩ (h.2.mono_left (Icc_subset_Icc hs ht))

/-- An arc of `D^{[T]}` in `S ⊆ T` is an arc of `D` in `S`. -/
theorem isArc_inMet_iff_of_subset (hST : S ⊆ T) : IsArc (inMet D T) S P L ↔ IsArc D S P L :=
  ⟨fun h => (isArc_inMet_iff.1 (h.mono hST)).of_mapsTo h.2, fun h => (isArc_inMet_iff.2 (h.mono hST)).of_mapsTo h.2⟩

theorem intDist_le_of_arcs {E : ExtMetric (Space d)} (h : ∀ (P : ℝ → Space d) (L : ℝ), IsArc E S P L → IsArc D T P L) : intDist D T x y ≤ intDist E S x y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨P, L, hP, rfl, rfl, hL⟩ := exists_arc_lt hc
  have hP' := h P L hP
  refine (hP'.intDist_le (left_mem_Icc.2 hP.1) (right_mem_Icc.2 hP.1)).trans_lt ?_
  rwa [zero_sub, abs_neg, abs_of_nonneg hP.1]

/-- **Internal metrics of internal metrics**: for `S ⊆ T`, `(D^{[T]})^{[S]} = D^{[S]}`. So every statement for `D` with a constraint `F ⊆ U` holds for `D_U`. -/
theorem intDist_inMet (hST : S ⊆ T) (x y : Space d) : intDist (inMet D T) S x y = intDist D S x y :=
  le_antisymm (intDist_le_of_arcs fun _ _ => (isArc_inMet_iff_of_subset hST).2) (intDist_le_of_arcs fun _ _ => (isArc_inMet_iff_of_subset hST).1)

theorem inMet_inMet (hST : S ⊆ T) : inMet (inMet D T) S = inMet D S := ExtMetric.ext fun p => by
  by_cases h : p.1 = p.2
  · obtain ⟨u, v⟩ := p; simp only at h; subst h; rw [ExtMetric.self, ExtMetric.self]
  · exact (inMet_of_ne h).trans ((intDist_inMet hST _ _).trans (inMet_of_ne h).symm)

theorem intSetDist_inMet (hST : S ⊆ T) (A B : Set (Space d)) : intSetDist (inMet D T) S A B = intSetDist D S A B := by
  simp only [intSetDist, intDist_inMet hST]

/-- `D^{[S]}` is again a length metric. -/
theorem inMet_isLength : (inMet D S).IsLength := by
  intro x y
  have hu : (inMet D S).pt '' univ = univ := image_univ_of_surjective fun z => ⟨z, rfl⟩
  refine le_antisymm ?_ (edist_le_internalEDist univ ((inMet D S).pt x) ((inMet D S).pt y))
  by_cases h : x = y
  · subst h; exact (internalEDist_self (mem_univ _)).le.trans zero_le
  · rw [inMet_of_ne h, ← intDist_inMet Subset.rfl, ← hu]
    exact intDist_anti (subset_univ S) x y

theorem continuous_val_inMet' (hD : Reg D) : Continuous (inMet D S).val := hD.continuous_val.comp (continuous_val_inMet (S := S))

/-! ### Clause (a): one notion of set distance -/

/-- `D^{[S]}(A,B)` is the infimum over arcs. -/
theorem intSetDist_le_len (h : IsArc D S P L) (hA : P 0 ∈ A) (hB : P L ∈ B) : intSetDist D S A B ≤ ENNReal.ofReal L := by
  refine (iInf₂_le _ hA).trans ((iInf₂_le _ hB).trans ((h.intDist_le (left_mem_Icc.2 h.1) (right_mem_Icc.2 h.1)).trans ?_))
  rw [zero_sub, abs_neg, abs_of_nonneg h.1]

theorem exists_arc_set_lt {c : ℝ≥0∞} (h : intSetDist D S A B < c) : ∃ (P : ℝ → Space d) (L : ℝ), IsArc D S P L ∧ P 0 ∈ A ∧ P L ∈ B ∧ ENNReal.ofReal L < c := by
  simp only [intSetDist, iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  obtain ⟨P, L, hP, h0, h1, hL⟩ := exists_arc_lt h
  exact ⟨P, L, hP, h0 ▸ hx, h1 ▸ hy, hL⟩

theorem intSetDist_comm (A B : Set (Space d)) : intSetDist D S A B = intSetDist D S B A := by
  simp only [intSetDist]; rw [iInf₂_comm]; exact iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => intDist_comm _ _

theorem intSetDist_anti (h : S ⊆ T) (A B : Set (Space d)) : intSetDist D T A B ≤ intSetDist D S A B :=
  iInf₂_mono fun x _ => iInf₂_mono fun y _ => intDist_anti h x y

theorem intSetDist_mono_sets {A' B' : Set (Space d)} (hA : A ⊆ A') (hB : B ⊆ B') : intSetDist D S A' B' ≤ intSetDist D S A B :=
  le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le x (hA hx)).trans (iInf₂_le y (hB hy))

theorem intSetDist_singleton (x : Space d) (B : Set (Space d)) : intSetDist D S {x} B = ⨅ y ∈ B, intDist D S x y := iInf_singleton

theorem intSetDist_singletons (x y : Space d) : intSetDist D S {x} {y} = intDist D S x y := by simp [intSetDist]

/-- The set distance, `D(A,B) = inf D(x,y)`. -/
theorem intSetDist_univ (hD : D.IsLength) (A B : Set (Space d)) : intSetDist D univ A B = setDist D A B := by
  simp only [intSetDist, setDist, intDist_univ hD]

theorem setDist_inMet (hA : A ⊆ S) : setDist (inMet D S) A B = intSetDist D S A B :=
  iInf_congr fun _ => iInf_congr fun hx => iInf_congr fun _ => iInf_congr fun _ => inMet_of_mem (hA hx)

theorem s21SetDist_eq (A B : Set (Space d)) : s21SetDist D S A B = intSetDist D S A B := rfl

theorem internalSetDist_eq (A B : Set S) : D.internalSetDist S A B = intSetDist D S ((↑) '' A) ((↑) '' B) := by
  simp only [intSetDist, iInf_image]; rfl

/-- The infimum of the lengths of crossings. -/
theorem cross_eq_iInf : cross D S A B = ⨅ (P : ℝ → Space d) (a : ℝ) (b : ℝ) (_ : IsCrossing D S A B P a b), D.len P a b := by
  refine le_antisymm (le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_) (le_of_forall_gt fun c hc => ?_)
  · exact (iInf₂_le _ h.left).trans ((iInf₂_le _ h.right).trans (intDist_le_len h.curve h.mapsTo))
  · obtain ⟨P, L, hP, h0, h1, hL⟩ := exists_arc_set_lt hc
    have hc : IsCrossing D S A B P 0 L := ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top, hP.mapsTo, h0, h1⟩
    simp only [iInf_lt_iff]
    exact ⟨P, 0, L, hc, by rwa [hP.len]⟩

/-! ### Clause (e): geodesics -/

theorem IsGeo.isArc (h : IsGeo D P L) : IsArc D univ P L := by
  refine ⟨h.1, mapsTo_univ _ _, fun s t hs hst ht => ?_⟩
  have h1 : LipschitzOnWith 1 (D.pt ∘ P) (Icc s t) := (lip_iff.2 fun u hu v hv => (h.2 u hu v hv).le).mono (Icc_subset_Icc hs ht)
  have hle := h1.comp_eVariationOn_le (mapsTo_id (Icc s t))
  rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul] at hle
  refine le_antisymm hle ?_
  have h2 := D.le_len P hst
  rwa [h.2 s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)] at h2

theorem IsGeo.isArc_of (h : IsGeo D P L) (hS : MapsTo P (Icc 0 L) S) : IsArc D S P L := h.isArc.of_mapsTo hS

/-- An arc which realizes the distance of its ends is a geodesic. -/
theorem IsArc.isGeo (h : IsArc D S P L) (hL : ENNReal.ofReal L ≤ D (P 0, P L)) : IsGeo D P L := by
  have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → D (P s, P t) = ENNReal.ofReal |s - t| := by
    intro s t hs hst ht
    refine le_antisymm (h.dist_le ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩) ?_
    have h1 := h.dist_le (left_mem_Icc.2 h.1) ⟨hs, hst.trans ht⟩
    have h2 := h.dist_le ⟨hs.trans hst, ht⟩ (right_mem_Icc.2 h.1)
    rw [zero_sub, abs_neg, abs_of_nonneg hs] at h1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht)] at h2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    by_contra hlt
    have hlt := not_le.1 hlt
    have hfin : D (P s, P t) ≠ ∞ := hlt.ne_top
    refine absurd (hL.trans ((D.triangle _ (P s) _).trans (add_le_add h1 ((D.triangle _ (P t) _).trans (add_le_add le_rfl h2))))) (not_le.2 ?_)
    calc ENNReal.ofReal s + (D (P s, P t) + ENNReal.ofReal (L - t)) < ENNReal.ofReal s + (ENNReal.ofReal (t - s) + ENNReal.ofReal (L - t)) :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt)
      _ = ENNReal.ofReal L := by
          rw [← ENNReal.ofReal_add (sub_nonneg.2 hst) (sub_nonneg.2 ht), ← ENNReal.ofReal_add hs (by linarith)]; congr 1; ring
  refine ⟨h.1, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hst
  · exact key s t hs.1 hst ht.2
  · rw [D.comm, abs_sub_comm]; exact key t s ht.1 hst hs.2

theorem IsGeo.sub (h : IsGeo D P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) : IsGeo D (fun u => P (s + u)) (t - s) := by
  refine ⟨sub_nonneg.2 hst, fun u hu v hv => ?_⟩
  rw [h.2 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
  congr 2; ring

theorem IsGeo.reverse (h : IsGeo D P L) : IsGeo D (fun u => P (L - u)) L := by
  refine ⟨h.1, fun u hu v hv => ?_⟩
  rw [h.2 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩, abs_sub_comm]
  congr 2; ring

theorem IsGeo.injOn (h : IsGeo D P L) : InjOn P (Icc 0 L) := fun s hs t ht he => by
  have h1 := h.2 s hs t ht
  rw [he, D.self] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ENNReal.ofReal_eq_zero.1 h1.symm))

/-- **Clause (e), geodesics.** A geodesic of `D` which stays in `S` is a geodesic of `D^{[S]}` (so of `D_U` for open `U`). -/
theorem IsGeo.inMet (h : IsGeo D P L) (hS : MapsTo P (Icc 0 L) S) : IsGeo (inMet D S) P L := by
  refine ⟨h.1, fun s hs t ht => le_antisymm ?_ ((h.2 s hs t ht).symm.le.trans le_inMet)⟩
  exact inMet_le_intDist.trans ((h.isArc_of hS).intDist_le hs ht)

/-- A geodesic of a larger constraint which stays in the smaller one is a geodesic of the smaller one. -/
theorem IsGeo.inMet_of_subset (h : IsGeo (Tkt.inMet D T) P L) (hST : S ⊆ T) (hS : MapsTo P (Icc 0 L) S) : IsGeo (Tkt.inMet D S) P L := by
  have := h.inMet hS; rwa [inMet_inMet hST] at this

/-- A nonconstant geodesic of `D^{[S]}` lies in `S`. -/
theorem IsGeo.mapsTo_of_inMet (h : IsGeo (Tkt.inMet D S) P L) (hL : 0 < L) : MapsTo P (Icc 0 L) S := fun t ht => by
  by_contra hS
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc 0 L, t ≠ s := by
    rcases eq_or_ne t 0 with rfl | h0
    · exact ⟨L, ⟨hL.le, le_rfl⟩, hL.ne⟩
    · exact ⟨0, ⟨le_rfl, hL.le⟩, h0⟩
  have h1 := h.2 t ht s hs
  rw [inMet_eq_top hS fun he => hst (h.injOn ht hs he)] at h1
  exact ENNReal.ofReal_ne_top h1.symm

/-- **Clause (e), minimizing paths.** An arc in `S` which realizes `D(x,y)` is a geodesic of `D`, of `D^{[S]}`, and of `D^{[T]}` for every `T ⊇ S`. -/
theorem IsArc.isGeo_inMet (h : IsArc D S P L) (hL : ENNReal.ofReal L ≤ D (P 0, P L)) (hST : S ⊆ T) : IsGeo (Tkt.inMet D T) P L :=
  (h.isGeo hL).inMet (h.mapsTo.mono_right hST)

/-- An arc in `S` which realizes `D^{[T]}(x,y)`, `S ⊆ T`, is a geodesic of `D^{[T]}` and of `D^{[S]}`. -/
theorem IsArc.isGeo_constrained (h : IsArc D S P L) (hST : S ⊆ T) (hL : ENNReal.ofReal L ≤ intDist D T (P 0) (P L)) :
    IsGeo (Tkt.inMet D T) P L ∧ IsGeo (Tkt.inMet D S) P L := by
  have h1 : IsGeo (Tkt.inMet D T) P L := ((isArc_inMet_iff_of_subset hST).2 h).isGeo (by
    rwa [inMet_of_mem (hST (h.mapsTo (left_mem_Icc.2 h.1)))])
  exact ⟨h1, h1.inMet_of_subset hST h.mapsTo⟩

end StrongConfluence.Tkt
