import StrongConfluence.TktMin
import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S11CntN

/-!
# Toolkit, clause (f): the weighted metric `w·D`

`w` is Euclidean continuous and positive on `ℝ^d`. Bounds `λ ≤ w ≤ Λ` are only needed on the constraint `S`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Tkt
variable {d : ℕ} {D : ExtMetric (Space d)} {S : Set (Space d)} {x y : Space d} {P : ℝ → Space d} {L a b l Λ : ℝ} {w v : Space d → ℝ}

/-! ### The class, curves and lengths -/

/-- **Clause (f)**: `w·D` is again in the class. -/
theorem Reg.weyl (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) : Reg (weylMet D w) := weylMet_isLocallyRegular hD hw hpos

/-- The values of `w·D`: the infimum of `∫ w dℓ_D` over curves of finite length. -/
theorem weylMet_val (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (p : Space d × Space d) : weylMet D w p = NonposCharge.weyl D w p := hD.weylMet_apply hw hpos p

/-- `w·D` and `D` have the same curves of finite length. -/
theorem weylMet_curve (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ((weylMet D w).IsCurve P a b ∧ (weylMet D w).len P a b ≠ ∞) ↔ (D.IsCurve P a b ∧ D.len P a b ≠ ∞) := weylMet_curve_iff hD hw hpos P a b

/-- **Clause (f), lengths**: `ℓ_{wD}(P) = ∫_P w dℓ_D`. -/
theorem len_weylMet (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) :
    (weylMet D w).len P a b = arcIntegral D w P hP hL := weylMet_len hD hw hpos P a b hP hL

/-- Bounds of the length from bounds of the weight on the curve; the curve needs only finite `D`-length or finite `wD`-length (`weylMet_curve`). -/
theorem len_weylMet_bounds (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞)
    (hl : ∀ t ∈ Icc a b, l ≤ w (P t)) (hΛ : ∀ t ∈ Icc a b, w (P t) ≤ Λ) :
    ENNReal.ofReal l * D.len P a b ≤ (weylMet D w).len P a b ∧ (weylMet D w).len P a b ≤ ENNReal.ofReal Λ * D.len P a b := by
  rw [len_weylMet hD hw hpos hP hL]
  exact ⟨NonposCharge.Proofs.Bind.le_arcIntegral hP hL hl, NonposCharge.Proofs.Bind.arcIntegral_le hP hL hΛ⟩

/-! ### Constrained distances of `w·D` -/

/-- A comparison of the lengths of arcs gives a comparison of constrained distances. -/
theorem intDist_le_mul {E : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c)
    (h : ∀ (P : ℝ → Space d) (L : ℝ), IsArc D S P L → E.IsCurve P 0 L ∧ E.len P 0 L ≤ ENNReal.ofReal c * ENNReal.ofReal L) (x y : Space d) :
    intDist E S x y ≤ ENNReal.ofReal c * intDist D S x y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  refine le_of_forall_gt fun e he => ?_
  rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)] at he
  obtain ⟨P, L, hP, rfl, rfl, hL⟩ := exists_arc_lt he
  obtain ⟨h1, h2⟩ := h P L hP
  refine ((intDist_le_len h1 hP.mapsTo).trans h2).trans_lt ?_
  rwa [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)]

/-- **Bounds**: `w ≤ Λ` on `S` gives `(wD)^{[S]} ≤ Λ D^{[S]}`. -/
theorem intDist_weylMet_le (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hΛ : 0 < Λ) (h : ∀ z ∈ S, w z ≤ Λ) (x y : Space d) :
    intDist (weylMet D w) S x y ≤ ENNReal.ofReal Λ * intDist D S x y := by
  refine intDist_le_mul hΛ (fun P L hP => ?_) x y
  have hfin : D.len P 0 L ≠ ∞ := by rw [hP.len]; exact ENNReal.ofReal_ne_top
  refine ⟨((weylMet_curve hD hw hpos).2 ⟨hP.isCurve, hfin⟩).1, ?_⟩
  rw [← hP.len]
  exact (len_weylMet hD hw hpos hP.isCurve hfin).trans_le (NonposCharge.Proofs.Bind.arcIntegral_le _ _ fun t ht => h _ (hP.mapsTo ht))

/-- `l ≤ w` on `S` gives `l D^{[S]} ≤ (wD)^{[S]}`. -/
theorem le_intDist_weylMet (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hl : 0 < l) (h : ∀ z ∈ S, l ≤ w z) (x y : Space d) :
    ENNReal.ofReal l * intDist D S x y ≤ intDist (weylMet D w) S x y := by
  have h1 := intDist_le_mul (D := weylMet D w) (E := D) (S := S) (inv_pos.2 hl) (fun P L hP => ?_) x y
  · rw [ENNReal.ofReal_inv_of_pos hl, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hl).ne') (Or.inl ENNReal.ofReal_ne_top)] at h1
    rwa [mul_comm]
  · have hc := (weylMet_curve hD hw hpos).1 ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
    refine ⟨hc.1, ?_⟩
    have h2 := (NonposCharge.Proofs.Bind.le_arcIntegral hc.1 hc.2 fun t ht => h _ (hP.mapsTo ht)).trans_eq (len_weylMet hD hw hpos hc.1 hc.2).symm
    rw [hP.len] at h2
    rw [ENNReal.ofReal_inv_of_pos hl, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hl).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2

/-- `l D ≤ wD ≤ Λ D`. -/
theorem weylMet_bounds (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hl : 0 < l) (hwl : ∀ z, l ≤ w z) (hwΛ : ∀ z, w z ≤ Λ) (x y : Space d) :
    ENNReal.ofReal l * D (x, y) ≤ weylMet D w (x, y) ∧ weylMet D w (x, y) ≤ ENNReal.ofReal Λ * D (x, y) := by
  rw [← intDist_univ hD.isLength, ← intDist_univ (hD.weyl hw hpos).isLength]
  exact ⟨le_intDist_weylMet hD hw hpos hl (fun z _ => hwl z) x y, intDist_weylMet_le hD hw hpos (hl.trans_le ((hwl x).trans (hwΛ x))) (fun z _ => hwΛ z) x y⟩

/-- `w·D` and `D` have the same finite distances (`w` need not be bounded). -/
theorem weylMet_lt_top_iff (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (x y : Space d) : weylMet D w (x, y) < ∞ ↔ D (x, y) < ∞ := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos]
  exact D.finiteDist_weighted_iff hD.isLength w _ hpos x y

/-! ### Locality -/

theorem isArc_weylMet_of_eqOn (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hv : Continuous v) (hpos' : ∀ x, 0 < v x) (h : EqOn w v S)
    (hP : IsArc (weylMet D w) S P L) : IsArc (weylMet D v) S P L := by
  refine ⟨hP.1, hP.2, fun s t hs hst ht => ?_⟩
  have hsub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs ht
  have hc := (weylMet_curve (P := P) hD hw hpos).1 ⟨⟨hst, hP.isCurve.2.mono hsub⟩, by rw [hP.3 s t hs hst ht]; exact ENNReal.ofReal_ne_top⟩
  rw [← hP.3 s t hs hst ht, len_weylMet hD hw hpos hc.1 hc.2, len_weylMet hD hv hpos' hc.1 hc.2]
  exact NonposCharge.Proofs.Cnt.arcIntegral_congr hc.1 hc.2 fun u hu => (h (hP.2 (hsub hu))).symm

/-- **Locality in the weight**: `(wD)^{[S]}` depends only on `w` on `S`. -/
theorem inMet_weylMet_congr (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hv : Continuous v) (hpos' : ∀ x, 0 < v x) (h : EqOn w v S) :
    inMet (weylMet D w) S = inMet (weylMet D v) S := ExtMetric.ext fun p => by
  by_cases hp : p.1 = p.2
  · obtain ⟨x, y⟩ := p; simp only at hp; subst hp; rw [ExtMetric.self, ExtMetric.self]
  · refine (inMet_of_ne hp).trans (Eq.trans ?_ (inMet_of_ne hp).symm)
    exact le_antisymm (intDist_le_of_arcs fun _ _ => isArc_weylMet_of_eqOn hD hv hpos' hw hpos h.symm) (intDist_le_of_arcs fun _ _ => isArc_weylMet_of_eqOn hD hw hpos hv hpos' h)

/-- `w = 1` on `S`: the weighted metric in `S` is `D^{[S]}`. -/
theorem inMet_weylMet_of_eq_one (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (h : ∀ z ∈ S, w z = 1) : inMet (weylMet D w) S = inMet D S := by
  rw [inMet_weylMet_congr hD hw hpos continuous_const (fun _ => one_pos) h]
  congr 1
  refine ExtMetric.ext fun p => ?_
  rw [weylMet_val hD continuous_const (fun _ => one_pos), weyl_const D hD.isLength one_pos, ENNReal.ofReal_one, one_mul]

/-- The arclength measure is determined by the lengths of the pieces. -/
theorem arclength_congr {Y Z : Type*} [EMetricSpace Y] [EMetricSpace Z] {P : ℝ → Y} {Q : ℝ → Z} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    (hQ : ContinuousOn Q (Icc a b)) (hLP : curveLength P a b ≠ ∞) (hLQ : curveLength Q a b ≠ ∞)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → curveLength P s t = curveLength Q s t) : curveArclengthMeasure P hab hP hLP = curveArclengthMeasure Q hab hQ hLQ := by
  have hfin : IsFiniteMeasure (curveArclengthMeasure P hab hP hLP) := ⟨by rw [curveArclengthMeasure_univ]; exact lt_top_iff_ne_top.2 hLP⟩
  refine Measure.ext_of_Ioc _ _ fun s t _ => ?_
  have h1 : curveArclengthMeasure P hab hP hLP (Ioc s t) = curveArclengthMeasure P hab hP hLP (Ioc s t ∩ Ioc a b) := by
    rw [curveArclengthMeasure, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc), inter_assoc, inter_self]
  have h2 : curveArclengthMeasure Q hab hQ hLQ (Ioc s t) = curveArclengthMeasure Q hab hQ hLQ (Ioc s t ∩ Ioc a b) := by
    rw [curveArclengthMeasure, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc), inter_assoc, inter_self]
  rw [h1, h2, Ioc_inter_Ioc]
  rcases le_total (min t b) (max s a) with h3 | h3
  · rw [Ioc_eq_empty (not_lt.2 h3), measure_empty, measure_empty]
  · have h4 : max s a ∈ Icc a b := ⟨le_max_right _ _, h3.trans (min_le_right _ _)⟩
    have h5 : min t b ∈ Icc a b := ⟨(le_max_right _ _).trans h3, min_le_right _ _⟩
    rw [curveArclengthMeasure_Ioc _ _ _ _ h4 h5 h3, curveArclengthMeasure_Ioc _ _ _ _ h4 h5 h3]
    exact h _ _ h4.1 h3 h5.2

/-- `∫_P w dℓ` is the same for `D` and `D^{[S]}`, for curves in `S`. -/
theorem arcIntegral_inMet (hc : D.IsCurve P a b) (hf : D.len P a b ≠ ∞) (hS : MapsTo P (Icc a b) S) (hP : (inMet D S).IsCurve P a b)
    (hL : (inMet D S).len P a b ≠ ∞) : arcIntegral (inMet D S) w P hP hL = arcIntegral D w P hc hf :=
  congrArg (fun μ => ∫⁻ t, ENNReal.ofReal (w (P t)) ∂μ) (arclength_congr (P := (inMet D S).pt ∘ P) (Q := D.pt ∘ P) hP.1 hP.2 hc.2 hL hf fun _ _ hs hst ht =>
    len_inMet ⟨hst, hc.2.mono (Icc_subset_Icc hs ht)⟩ (hS.mono_left (Icc_subset_Icc hs ht)))

/-- **`(wD)_S = w·(D_S)`**: the constrained metric of `w·D` is the weighted metric of the constrained one, so it is determined by `D^{[S]}` and `w` on `S`. -/
theorem inMet_weylMet (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (S : Set (Space d)) : inMet (weylMet D w) S = weylMet (inMet D S) w := by
  have hv : Continuous (w ∘ (inMet D S).val) := hw.comp (continuous_val_inMet' hD)
  refine ExtMetric.ext fun p => ?_
  by_cases hp : p.1 = p.2
  · obtain ⟨x, y⟩ := p; simp only at hp; subst hp; rw [ExtMetric.self, ExtMetric.self]
  obtain ⟨x, y⟩ := p
  refine (inMet_of_ne hp).trans (le_antisymm ?_ ?_)
  · rw [NonposCharge.weylMet_apply hv hpos]
    refine le_weyl fun P a b hP hL ha hb => ?_
    simp only at ha hb hp
    have hS : MapsTo P (Icc a b) S := fun t ht => by
      by_contra hS
      have h1 : inMet D S (P t, P a) ≠ ∞ := by
        rw [ExtMetric.comm]
        exact ne_top_of_le_ne_top hL (((inMet D S).le_len P ht.1).trans (eVariationOn.mono _ (Icc_subset_Icc le_rfl ht.2)))
      have h2 : inMet D S (P t, P b) ≠ ∞ := ne_top_of_le_ne_top hL (((inMet D S).le_len P ht.2).trans (eVariationOn.mono _ (Icc_subset_Icc ht.1 le_rfl)))
      by_cases h3 : P t = P a
      · exact h2 (inMet_eq_top hS fun h4 => hp (by rw [← ha, ← hb, ← h3, h4]))
      · exact h1 (inMet_eq_top hS h3)
    have hc := isCurve_of_inMet hP
    have hf : D.len P a b ≠ ∞ := by rwa [← len_inMet hc hS]
    have h1 := arcIntegral_inMet (w := w) hc hf hS hP hL
    rw [h1, ← len_weylMet hD hw hpos hc hf, ← ha, ← hb]
    exact intDist_le_len ((weylMet_curve hD hw hpos).2 ⟨hc, hf⟩).1 hS
  · refine le_of_forall_gt fun c hc => ?_
    obtain ⟨P, L, hP, h0, h1, hL⟩ := exists_arc_lt hc
    simp only at h0 h1
    have hc := (weylMet_curve hD hw hpos).1 ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
    have hi := isCurve_inMet hc.1 hc.2 hP.2
    have hf : (inMet D S).len P 0 L ≠ ∞ := by rw [len_inMet hc.1 hP.2]; exact hc.2
    rw [NonposCharge.weylMet_apply hv hpos, ← h0, ← h1]
    refine (weyl_le _ w hi hf).trans_lt ?_
    rw [arcIntegral_inMet hc.1 hc.2 hP.2 hi hf, ← len_weylMet hD hw hpos hc.1 hc.2, hP.len]
    exact hL

/-! ### Quasigeodesics -/

theorem IsArc.isQuasi {C : ℝ} (h : IsArc D S P L) (hC : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → ENNReal.ofReal (v - u) ≤ ENNReal.ofReal C * D (P u, P v)) : IsQuasi D C P 0 L :=
  ⟨h.isCurve, by rw [h.len]; exact ENNReal.ofReal_ne_top, fun u v hu huv hv => (h.3 u v hu huv hv).trans_le (hC u v hu huv hv)⟩

theorem IsGeo.isQuasi (h : IsGeo D P L) : IsQuasi D 1 P 0 L := h.isArc.isQuasi fun u v hu huv hv => by
  rw [ENNReal.ofReal_one, one_mul, h.2 u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]

/-- **Clause (f), geodesics**: a geodesic of `(wD)^{[S]}`, `l ≤ w ≤ Λ` on `S`, is a `Λ/l`-quasigeodesic of `D^{[S]}`. The clock on `[0,L]` is that of `wD`. -/
theorem IsGeo.isQuasi_weylMet (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hl : 0 < l) (hwl : ∀ z ∈ S, l ≤ w z) (hwΛ : ∀ z ∈ S, w z ≤ Λ)
    (h : IsGeo (Tkt.inMet (weylMet D w) S) P L) : IsQuasi (Tkt.inMet D S) (Λ / l) P 0 L := by
  rcases h.1.eq_or_lt with h0 | h0
  · subst h0
    refine ⟨⟨le_rfl, by rw [Icc_self]; exact continuousOn_singleton _ _⟩, by simp, fun u v hu huv hv => ?_⟩
    have hu' : u = 0 := le_antisymm (huv.trans hv) hu
    have hv' : v = 0 := le_antisymm hv (hu.trans huv)
    rw [hu', hv', ExtMetric.len_self]; exact zero_le
  have hS := h.mapsTo_of_inMet h0
  have hΛ : 0 < Λ := hl.trans_le ((hwl _ (hS (left_mem_Icc.2 h.1))).trans (hwΛ _ (hS (left_mem_Icc.2 h.1))))
  have hP : IsArc (weylMet D w) S P L := isArc_inMet_iff.1 (h.isArc_of hS)
  have hc := (weylMet_curve hD hw hpos).1 ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
  refine ⟨isCurve_inMet hc.1 hc.2 hS, by rw [len_inMet hc.1 hS]; exact hc.2, fun u v hu huv hv => ?_⟩
  have hsub : Icc u v ⊆ Icc 0 L := Icc_subset_Icc hu hv
  have hcu : D.IsCurve P u v := ⟨huv, hc.1.2.mono hsub⟩
  have hfu : D.len P u v ≠ ∞ := ne_top_of_le_ne_top hc.2 (eVariationOn.mono _ hsub)
  have hSu := hS.mono_left hsub
  have h1 := (len_weylMet_bounds (Λ := Λ) hD hw hpos hcu hfu (fun t ht => hwl _ (hSu ht)) fun t ht => hwΛ _ (hSu ht)).1
  have hPu := hSu (left_mem_Icc.2 huv)
  have h2 := intDist_weylMet_le hD hw hpos hΛ hwΛ (P u) (P v)
  have h3 := h.2 u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv), inMet_of_mem hPu] at h3
  rw [hP.3 u v hu huv hv, ← h3] at h1
  rw [len_inMet hcu hSu, inMet_of_mem hPu, ENNReal.ofReal_div_of_pos hl, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hl).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1.trans h2

/-- For `S = univ`: a geodesic of `w·D`, `l ≤ w ≤ Λ`, is a `Λ/l`-quasigeodesic of `D`. -/
theorem IsGeo.isQuasi_of_weylMet (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hl : 0 < l) (hwl : ∀ z, l ≤ w z) (hwΛ : ∀ z, w z ≤ Λ)
    (h : IsGeo (weylMet D w) P L) : IsQuasi D (Λ / l) P 0 L := by
  have h1 := IsGeo.isQuasi_weylMet (S := univ) (P := P) (L := L) hD hw hpos hl (fun z _ => hwl z) (fun z _ => hwΛ z)
    (by rwa [inMet_univ (hD.weyl hw hpos).isLength])
  rwa [inMet_univ hD.isLength] at h1

/-- **Successive weights multiply.** -/
theorem weylMet_mul (hD : Reg D) (hw : Continuous w) (hpos : ∀ x, 0 < w x) (hv : Continuous v) (hpos' : ∀ x, 0 < v x) :
    weylMet (weylMet D w) v = weylMet D fun x => v x * w x := weylMet_weylMet hD hw hpos hv hpos'

end StrongConfluence.Tkt
