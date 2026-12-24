import ChargeContinuity.A6Clear
import ChargeContinuity.SkelPDef

/-!
# `StA6`, part 4: `M(x,y) = (w·D)(x,y;U)` is lower semicontinuous on `U × U`, and finite values are attained

* `wdist_self`, `wdist_comm`, `wdist_triangle` for every set `U` and every positive continuous weight on `U`.
* `IsCS D w U P L`: `P : [0,1] → U` has constant speed `L` for `w·D`. `exists_cs_of_path`: every path in `U` has such a parametrization.
* `exists_core_eq`: for `M` below a level the constraint `U` may be replaced by a compact `core U κ`, uniformly in `D` with the same `m`.
* `exists_minimizer`: finite values are attained. `lowerSemicontinuousOn_wdist`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight IsMin)
open scoped ENNReal

namespace ChargeContinuity.A6
variable {d : ℕ} {D : ExtMetric (Space d)} {U V S K : Set (Space d)} {w w' : Space d → ℝ} {P Q : ℝ → Space d} {u v s t κ p m b₁ L M : ℝ} {x y z : Space d} {Pl : Set (Space d)}

/-! ### `(w·D)(·,·;U)` is a metric on `U` -/

theorem isPath_const (D : ExtMetric (Space d)) (x : Space d) : IsPath D (fun _ => x) 0 0 := ⟨⟨le_rfl, by rw [Icc_self]; exact continuousOn_singleton _ _⟩, by simp⟩

theorem wdist_self (D : ExtMetric (Space d)) (w : Space d → ℝ) (hx : x ∈ U) : wdist D w U x x = 0 := by
  refine le_antisymm ((wdist_le (P := fun _ => x) (isPath_const D x) fun _ _ => hx).trans ?_) zero_le
  refine (wlen_le (c := w x) (isPath_const D x) fun _ _ => le_rfl).trans ?_
  rw [D.len_self, mul_zero]

theorem wdist_comm (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (x y : Space d) : wdist D w U x y = wdist D w U y x := by
  have key : ∀ x y, wdist D w U y x ≤ wdist D w U x y := fun x y => le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => by
    have hK : IsCompact (P '' Icc u v) := isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)
    obtain ⟨w', c1, c2, c3⟩ := exists_ext hK.isClosed (hw.mono hm.image_subset) fun x hx => hpos x (hm.image_subset hx)
    rw [← h0, ← h1]
    refine (wdist_anti hm.image_subset _ _).trans ?_
    rw [wdist_eq_intDist hD c1 c2 c3, Tkt.intDist_comm, ← wdist_eq_intDist hD c1 c2 c3]
    exact wdist_le hP (mapsTo_image _ _)
  exact le_antisymm (key y x) (key x y)

theorem wdist_triangle (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (x y z : Space d) : wdist D w U x z ≤ wdist D w U x y + wdist D w U y z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨hf1, hf2⟩ := ENNReal.add_lt_top.1 hfin
  have he : ((ε : ℝ≥0∞) / 2) ≠ 0 := by simp [hε.ne']
  obtain ⟨P, u, v, hP, hm, rfl, h1, hPl⟩ := wdist_lt_iff.1 (ENNReal.lt_add_right hf1.ne he)
  obtain ⟨Q, u', v', hQ, hm', h0', rfl, hQl⟩ := wdist_lt_iff.1 (ENNReal.lt_add_right hf2.ne he)
  have hK : IsCompact (P '' Icc u v ∪ Q '' Icc u' v') := (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)).union (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hQ.curve))
  have hKU := union_subset hm.image_subset hm'.image_subset
  obtain ⟨w', c1, c2, c3⟩ := exists_ext hK.isClosed (hw.mono hKU) fun x hx => hpos x (hKU hx)
  have h2 := wdist_le (w := w) hP ((mapsTo_image P (Icc u v)).mono_right (subset_union_left (t := Q '' Icc u' v')))
  have h3 := wdist_le (w := w) hQ ((mapsTo_image Q (Icc u' v')).mono_right (subset_union_right (s := P '' Icc u v)))
  rw [h1] at h2; rw [h0'] at h3
  have h4 := wdist_anti (D := D) (w := w) hKU (P u) (Q v')
  rw [wdist_eq_intDist hD c1 c2 c3] at h2 h3 h4
  refine (h4.trans (Tkt.intDist_triangle _ y _)).trans ((add_le_add (h2.trans hPl.le) (h3.trans hQl.le)).trans_eq ?_)
  rw [add_add_add_comm, ENNReal.add_halves]

/-! ### Paths of constant speed for `w·D` -/

/-- **`P : [0,1] → U` has constant speed `L` for `w·D`**: `∫_{P[s,t]} w ds_D = L (t - s)` -/
structure IsCS (D : ExtMetric (Space d)) (w : Space d → ℝ) (U : Set (Space d)) (P : ℝ → Space d) (L : ℝ) : Prop extends IsPath D P 0 1 where
  nonneg : 0 ≤ L
  mapsTo : MapsTo P (Icc 0 1) U
  speed : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → wlen D w P s t = ENNReal.ofReal (L * (t - s))

theorem IsCS.total (h : IsCS D w U P L) : wlen D w P 0 1 = ENNReal.ofReal L := by rw [h.speed 0 1 le_rfl zero_le_one le_rfl, sub_zero, mul_one]

theorem IsCS.wdist_le (h : IsCS D w U P L) (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    wdist D w U (P s) (P t) ≤ ENNReal.ofReal (L * |s - t|) := by
  have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → wdist D w U (P s) (P t) ≤ ENNReal.ofReal (L * (t - s)) := fun s t hs hst ht => by
    rw [← h.speed s t hs hst ht]; exact A6.wdist_le (A7.isPath_sub h.toIsPath hs hst ht) (h.mapsTo.mono_left (Icc_subset_Icc hs ht))
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]; exact key s t hs.1 hst ht.2
  · rw [abs_of_nonneg (sub_nonneg.2 hst), wdist_comm hD hw hpos]; exact key t s ht.1 hst hs.2

/-- an arc for `w'·D` on which `w = w'`, run with constant speed on `[0,1]` -/
theorem isCS_of_arc (hD : Reg D) (hw' : Continuous w') (hpos' : ∀ x, 0 < w' x) (h : EqOn w w' S) (hSU : S ⊆ U) (hP : IsArc (weylMet D w') S P L) : IsCS D w U (fun s => P (L * s)) L := by
  have hL := hP.nonneg
  have hmap : MapsTo (fun s : ℝ => L * s) (Icc 0 1) (Icc 0 L) := fun s hs => ⟨mul_nonneg hL hs.1, mul_le_of_le_one_right hL hs.2⟩
  have hlen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (weylMet D w').len (fun s => P (L * s)) s t = ENNReal.ofReal (L * (t - s)) := fun s t hs hst ht => by
    have h1 : (weylMet D w').len (fun s => P (L * s)) s t = (weylMet D w').len P (L * s) (L * t) :=
      curveLength_comp_of_continuousOn_monotoneOn ((weylMet D w').pt ∘ P) (φ := fun s => L * s) hst (by fun_prop) fun a _ b _ hab => mul_le_mul_of_nonneg_left hab hL
    rw [h1, hP.len_eq _ _ (mul_nonneg hL hs) (mul_le_mul_of_nonneg_left hst hL) (mul_le_of_le_one_right hL ht), mul_sub]
  have hc : (weylMet D w').IsCurve (fun s => P (L * s)) 0 1 := ⟨zero_le_one, hP.isCurve.2.comp (by fun_prop) hmap⟩
  have h2 := (Tkt.weylMet_curve hD hw' hpos').1 ⟨hc, by rw [hlen 0 1 le_rfl zero_le_one le_rfl]; exact ENNReal.ofReal_ne_top⟩
  have h3 : IsPath D (fun s => P (L * s)) 0 1 := ⟨h2.1, h2.2⟩
  refine ⟨h3, hL, fun s hs => hSU (hP.mapsTo (hmap hs)), fun s t hs hst ht => ?_⟩
  rw [wlen_eq_len hD hw' hpos' h3 (fun t ht => h (hP.mapsTo (hmap ht))) hs hst ht, hlen s t hs hst ht]

/-- every path in `U` can be run on `[0,1]` with constant speed for `w·D` -/
theorem exists_cs_of_path (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) :
    ∃ Q : ℝ → Space d, IsCS D w U Q (wlen D w P u v).toReal ∧ Q 0 = P u ∧ Q 1 = P v ∧ Q '' Icc 0 1 = P '' Icc u v := by
  have hK : IsCompact (P '' Icc u v) := isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)
  obtain ⟨w', c1, c2, c3⟩ := exists_ext hK.isClosed (hw.mono hPU.image_subset) fun x hx => hpos x (hPU.image_subset hx)
  have h1 := (Tkt.weylMet_curve hD c1 c2).2 ⟨hP.curve, hP.finite⟩
  have h2 : wlen D w P u v = (weylMet D w').len P u v := wlen_eq_len hD c1 c2 hP (fun t ht => c3 (mem_image_of_mem P ht)) le_rfl hP.curve.1 le_rfl
  obtain ⟨Q, hQ, h3, h4, h5⟩ := Tkt.exists_arc_of_curve h1.1 h1.2 (mapsTo_image P (Icc u v))
  rw [← h2] at hQ h4 h5
  set L := (wlen D w P u v).toReal
  refine ⟨fun s => Q (L * s), isCS_of_arc hD c1 c2 c3 hPU.image_subset hQ, by simpa using h3, by simpa using h4, ?_⟩
  rw [← h5]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩; exact ⟨L * s, ⟨mul_nonneg hQ.nonneg hs.1, mul_le_of_le_one_right hQ.nonneg hs.2⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases hQ.nonneg.eq_or_lt with h0 | h0
    · have : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
      exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [this]⟩
    · exact ⟨s / L, ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hs.2⟩, by simp only; rw [mul_div_cancel₀ _ h0.ne']⟩

/-! ### Reduction to a compact constraint -/

/-- **Uniform reduction to a compact constraint.** `κ` depends on `U`, `w`, `p`, `b₁`, `K`, `m`, `M` only: paths in `U` of `w`-length `≤ M` which meet `K` stay in the compact set `core U κ`, and `(w·D)(x,y;U) = (w·D)(x,y;core U κ)` if one of the points is in `K` and the
left side is `< M`. -/
theorem exists_core_eq (hU : IsOpen U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hK : IsCompact K) (hKU : K ⊆ U) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ExtMetric (Space d), Reg D → LowB D U m b₁ →
      (∀ (P : ℝ → Space d) (u v : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → wlen D w P u v ≤ ENNReal.ofReal M → (∃ s ∈ Icc u v, P s ∈ K) → MapsTo P (Icc u v) (core U κ)) ∧
      ∀ x y, (x ∈ K ∨ y ∈ K) → wdist D w U x y < ENNReal.ofReal M → wdist D w (core U κ) x y = wdist D w U x y := by
  obtain ⟨C, hC, h⟩ := clearance_compact hU hw hb hbp hK hKU
  refine ⟨(C * (1 + M / m) ^ C)⁻¹, by positivity, fun D hD hlow => ?_⟩
  have h1 : ∀ (P : ℝ → Space d) (u v : ℝ), IsPath D P u v → MapsTo P (Icc u v) U → wlen D w P u v ≤ ENNReal.ofReal M → (∃ s ∈ Icc u v, P s ∈ K) →
      MapsTo P (Icc u v) (core U (C * (1 + M / m) ^ C)⁻¹) := fun P u v hP hPU hL hs t ht => h D m hD hm hlow P u v M hP hPU hM hL hs t ht
  refine ⟨h1, fun x y hxy hlt => le_antisymm (le_of_forall_gt fun c hc => ?_) (wdist_anti (core_subset (by positivity)) x y)⟩
  obtain ⟨P, u, v, hP, hPU, rfl, rfl, hL⟩ := wdist_lt_iff.1 (lt_min hc hlt)
  refine (wdist_le hP (h1 P u v hP hPU (hL.le.trans (min_le_right _ _)) ?_)).trans_lt (hL.trans_le (min_le_left _ _))
  rcases hxy with h2 | h2
  · exact ⟨u, left_mem_Icc.2 hP.curve.1, h2⟩
  · exact ⟨v, right_mem_Icc.2 hP.curve.1, h2⟩

theorem exists_ext_core (hw : IsBdyWeight U w p Pl) (hκ : 0 < κ) : ∃ w' : Space d → ℝ, Continuous w' ∧ (∀ x, 0 < w' x) ∧ EqOn w w' (core U κ) :=
  exists_ext (isClosed_core U κ) ((bdy_cont hw).mono (core_subset hκ)) fun x hx => (bdy_pos hw) x (core_subset hκ hx)

/-! ### Attainment -/

/-- **Finite values of `(w·D)(·,·;U)` are attained**, by a path in `U` of constant speed. -/
theorem exists_minimizer (hU : IsOpen U) (hbd : Bornology.IsBounded U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hD : Reg D) (hm : 0 < m) (hlow : LowB D U m b₁)
    (h : wdist D w U x y < ∞) : ∃ P : ℝ → Space d, IsCS D w U P (wdist D w U x y).toReal ∧ P 0 = x ∧ P 1 = y := by
  obtain ⟨κ, hκ, hc⟩ := exists_core_eq (M := (wdist D w U x y).toReal + 1) hU hw hb hbp (isCompact_singleton (x := x)) (singleton_subset_iff.2 (mem_of_wdist_lt_top h).1) hm (by positivity)
  have hlt : wdist D w U x y < ENNReal.ofReal ((wdist D w U x y).toReal + 1) := (ENNReal.lt_ofReal_iff_toReal_lt h.ne).2 (lt_add_one _)
  have he := (hc D hD hlow).2 x y (Or.inl rfl) hlt
  obtain ⟨w', c1, c2, c3⟩ := exists_ext_core hw hκ
  rw [wdist_eq_intDist hD c1 c2 c3] at he
  obtain ⟨P, L, hP, h0, h1, hL⟩ := Tkt.exists_geo_compact (hD.weyl c1 c2) (isCompact_core hbd hκ) (by rw [he]; exact h)
  have hL' : (wdist D w U x y).toReal = L := by rw [← he, ← hL, ENNReal.toReal_ofReal hP.nonneg]
  rw [hL']
  exact ⟨_, isCS_of_arc hD c1 c2 c3 (core_subset hκ) hP, by simpa using h0, by simpa using h1⟩

/-- the attained infimum in the words of `SkelPDef` -/
theorem exists_isMin (hU : IsOpen U) (hbd : Bornology.IsBounded U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hD : Reg D) (hm : 0 < m) (hlow : LowB D U m b₁)
    (h : wdist D w U x y < ∞) : ∃ P : ℝ → Space d, IsMin D w U P 0 1 ∧ P 0 = x ∧ P 1 = y := by
  obtain ⟨P, hP, h0, h1⟩ := exists_minimizer hU hbd hw hb hbp hD hm hlow h
  exact ⟨P, ⟨hP.toIsPath, hP.mapsTo, by rw [hP.total, h0, h1, ENNReal.ofReal_toReal h.ne]⟩, h0, h1⟩

/-- subpaths of minimizing paths are minimizing -/
theorem isMin_sub (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (h : IsMin D w U P u v) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : IsMin D w U P s t := by
  have h1 := A7.isPath_sub h.toIsPath hs hst ht
  have hm : ∀ {a b}, u ≤ a → b ≤ v → MapsTo P (Icc a b) U := fun ha hb => h.mapsTo.mono_left (Icc_subset_Icc ha hb)
  refine ⟨h1, hm hs ht, le_antisymm ?_ (wdist_le h1 (hm hs ht))⟩
  have h2 := wlen_add hD hw hpos h.toIsPath h.mapsTo le_rfl hs (hst.trans ht) le_rfl
  have h3 := wlen_add hD hw hpos h.toIsPath h.mapsTo hs hst ht le_rfl
  have ha := wdist_le (w := w) (A7.isPath_sub h.toIsPath le_rfl hs (hst.trans ht)) (hm le_rfl (hst.trans ht))
  have hb := wdist_le (w := w) (A7.isPath_sub h.toIsPath (hs.trans hst) ht le_rfl) (hm (hs.trans hst) le_rfl)
  have h4 : wlen D w P u s + (wlen D w P s t + wlen D w P t v) ≤ wlen D w P u s + (wdist D w U (P s) (P t) + wlen D w P t v) := by
    rw [h3, h2, h.eq]
    exact (wdist_triangle hD hw hpos _ (P s) _).trans (add_le_add ha ((wdist_triangle hD hw hpos _ (P t) _).trans (add_le_add le_rfl hb)))
  have f1 := (wlen_lt_top hD hw (A7.isPath_sub h.toIsPath le_rfl hs (hst.trans ht)) (hm le_rfl (hst.trans ht))).ne
  have f2 := (wlen_lt_top hD hw (A7.isPath_sub h.toIsPath (hs.trans hst) ht le_rfl) (hm (hs.trans hst) le_rfl)).ne
  exact (ENNReal.add_le_add_iff_right f2).1 ((ENNReal.add_le_add_iff_left f1).1 h4)

/-! ### Lower semicontinuity -/

/-- **`(x,y) ↦ (w·D)(x,y;U)` is lower semicontinuous on `U × U`.** (At a boundary point `(x,x)` it is not: the value there is `∞`.) -/
theorem lowerSemicontinuousOn_wdist (hU : IsOpen U) (hbd : Bornology.IsBounded U) (hw : IsBdyWeight U w p Pl) (hb : 0 ≤ b₁) (hbp : b₁ < p) (hD : Reg D) (hm : 0 < m) (hlow : LowB D U m b₁) :
    LowerSemicontinuousOn (fun q : Space d × Space d => wdist D w U q.1 q.2) (U ×ˢ U) := by
  rintro ⟨x₀, y₀⟩ ⟨hx, hy⟩ c hc
  simp only at hx hy hc
  obtain ⟨q, hq1, hq2, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨κ, hκ, h⟩ := exists_core_eq (M := q) hU hw hb hbp hK hKU hm hq1
  obtain ⟨w', c1, c2, c3⟩ := exists_ext_core hw hκ
  have hlsc := Tkt.lowerSemicontinuous_intDist (hD.weyl c1 c2) (isCompact_core hbd hκ) (x₀, y₀) c (by
    simp only; rw [← wdist_eq_intDist hD c1 c2 c3]; exact hc.trans_le (wdist_anti (core_subset hκ) _ _))
  refine nhdsWithin_le_nhds ?_
  filter_upwards [hlsc, continuous_fst.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hxK)] with z hz hzK
  rcases lt_or_ge (wdist D w U z.1 z.2) (ENNReal.ofReal q) with h2 | h2
  · rwa [← (h D hD hlow).2 _ _ (Or.inl hzK) h2, wdist_eq_intDist hD c1 c2 c3]
  · exact hq2.trans_le h2

end ChargeContinuity.A6
