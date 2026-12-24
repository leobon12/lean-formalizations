import ChargeContinuity.A7Skel

/-!
# `StA6`, part 1: words, the weighted length of a path in `U`, extension of the weight from a closed subset of `U`

* `clr U x` is the clearance `d_U(x)`, the distance of `x` to the complement of `U`; `core U κ = {d_U ≥ κ}`.
* `LowB D S m b₁` is the Hölder lower bound `D(x,y) ≥ m (|x-y| ∧ 1)^{b₁}` on `S`.
* `exists_ext`: a positive weight which is continuous on `U` agrees on a closed subset of `U` with a positive continuous weight on the whole space. So all facts about `w·D` for continuous weights apply to paths in `U`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open ChargeContinuity.Skel (IsPath wlen wdist IsBdyWeight)
open scoped ENNReal

namespace ChargeContinuity.A6
variable {d : ℕ} {D : ExtMetric (Space d)} {U V S K : Set (Space d)} {w w' : Space d → ℝ} {P : ℝ → Space d} {u v s t κ p m b₁ : ℝ} {x y z : Space d} {Pl : Set (Space d)}

/-- the clearance `d_U(x)`: the distance to the complement -/
abbrev clr (U : Set (Space d)) (x : Space d) : ℝ := Metric.infDist x Uᶜ

/-- the points of clearance at least `κ` -/
def core (U : Set (Space d)) (κ : ℝ) : Set (Space d) := {x | κ ≤ clr U x}

/-- **the Hölder lower bound** `D(x,y) ≥ m (|x-y| ∧ 1)^{b₁}` for `x, y ∈ S` -/
def LowB (D : ExtMetric (Space d)) (S : Set (Space d)) (m b₁ : ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, ENNReal.ofReal (m * min ‖x - y‖ 1 ^ b₁) ≤ D (x, y)

theorem LowB.mono (h : LowB D S m b₁) (hV : V ⊆ S) : LowB D V m b₁ := fun x hx y hy => h x (hV hx) y (hV hy)

theorem continuous_clr (U : Set (Space d)) : Continuous (clr U) := Metric.continuous_infDist_pt _

theorem clr_nonneg (U : Set (Space d)) (x : Space d) : 0 ≤ clr U x := Metric.infDist_nonneg

theorem clr_le_add (U : Set (Space d)) (x y : Space d) : clr U x ≤ clr U y + ‖x - y‖ := by
  rw [← dist_eq_norm]; exact Metric.infDist_le_infDist_add_dist

theorem mem_of_clr_pos (h : 0 < clr U x) : x ∈ U := by
  by_contra hx
  exact h.ne' (Metric.infDist_zero_of_mem hx)

theorem isClosed_core (U : Set (Space d)) (κ : ℝ) : IsClosed (core U κ) := isClosed_le continuous_const (continuous_clr U)

theorem core_subset (hκ : 0 < κ) : core U κ ⊆ U := fun _ hx => mem_of_clr_pos (hκ.trans_le hx)

theorem isCompact_core (hb : Bornology.IsBounded U) (hκ : 0 < κ) : IsCompact (core U κ) := Metric.isCompact_of_isClosed_isBounded (isClosed_core U κ) (hb.subset (core_subset hκ))

theorem core_anti {κ' : ℝ} (h : κ ≤ κ') : core U κ' ⊆ core U κ := fun _ hx => h.trans hx

/-- the points of `U` have positive clearance, if `U` is not the whole space -/
theorem clr_pos (hU : IsOpen U) (hne : (Uᶜ).Nonempty) (hx : x ∈ U) : 0 < clr U x :=
  (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx

/-- with a weight which blows up at the boundary the clearance is positive on `U` (so `U` is not the whole space) -/
theorem clr_pos' (hU : IsOpen U) (hp : p ≠ 0) (hw : IsBdyWeight U w p Pl) (hx : x ∈ U) : 0 < clr U x := by
  rcases (Uᶜ).eq_empty_or_nonempty with h | h
  · exfalso
    obtain ⟨ε, hε, hb⟩ := hw.boundary
    have h0 : Metric.infDist x Uᶜ = 0 := by rw [h]; exact Metric.infDist_empty
    have h1 := hb x hx (by rw [h0]; exact hε)
    rw [h0, Real.zero_rpow (neg_ne_zero.2 hp)] at h1
    linarith [hw.one_le x hx]
  · exact clr_pos hU h hx

/-- a compact subset of `U` has a positive clearance -/
theorem exists_core (hpos : ∀ x ∈ U, 0 < clr U x) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ κ : ℝ, 0 < κ ∧ K ⊆ core U κ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, empty_subset _⟩
  · obtain ⟨x, hx, h⟩ := hK.exists_isMinOn hne (continuous_clr U).continuousOn
    exact ⟨clr U x, hpos x (hKU hx), fun y hy => h hy⟩

/-! ### Extension of the weight -/

theorem exists_ext (hK : IsClosed K) (hw : ContinuousOn w K) (hpos : ∀ x ∈ K, 0 < w x) : ∃ w' : Space d → ℝ, Continuous w' ∧ (∀ x, 0 < w' x) ∧ EqOn w w' K := by
  have hc : Continuous fun x : K => Real.log (w x) := (continuousOn_iff_continuous_domRestrict.1 (hw.log fun x hx => (hpos x hx).ne'))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hc⟩
  refine ⟨fun x => Real.exp (g x), Real.continuous_exp.comp g.continuous, fun x => Real.exp_pos _, fun x hx => ?_⟩
  have h1 : g x = Real.log (w x) := congrArg (fun f : C(K, ℝ) => f ⟨x, hx⟩) hg
  change w x = Real.exp (g x)
  rw [h1, Real.exp_log (hpos x hx)]

/-! ### The weighted length -/

theorem wlen_congr (hP : IsPath D P u v) (h : ∀ t ∈ Icc u v, w (P t) = w' (P t)) : wlen D w P u v = wlen D w' P u v := by
  rw [wlen, wlen, dite_eq_left hP, dite_eq_left hP]; exact Cnt.arcIntegral_congr hP.curve hP.finite h

theorem le_wlen (hP : IsPath D P u v) {c : ℝ} (h : ∀ t ∈ Icc u v, c ≤ w (P t)) : ENNReal.ofReal c * D.len P u v ≤ wlen D w P u v := by
  rw [wlen, dite_eq_left hP]; exact Bind.le_arcIntegral hP.curve hP.finite h

theorem wlen_le (hP : IsPath D P u v) {c : ℝ} (h : ∀ t ∈ Icc u v, w (P t) ≤ c) : wlen D w P u v ≤ ENNReal.ofReal c * D.len P u v := by
  rw [wlen, dite_eq_left hP]; exact Bind.arcIntegral_le hP.curve hP.finite h

/-- on the subpaths of a path on which `w = w'`, `w'` continuous and positive on the whole space, the weighted length is the length for `w'·D` -/
theorem wlen_eq_len (hD : Reg D) (hw' : Continuous w') (hpos' : ∀ x, 0 < w' x) (hP : IsPath D P u v) (h : ∀ t ∈ Icc u v, w (P t) = w' (P t)) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) :
    wlen D w P s t = (weylMet D w').len P s t := by
  have h1 := A7.isPath_sub hP hs hst ht
  rw [wlen_congr h1 fun r hr => h r ⟨hs.trans hr.1, hr.2.trans ht⟩, A7.wlen_eq hD hw' hpos' h1]

/-- for a path in `U` there is a positive continuous weight on the whole space with the same weighted lengths -/
theorem exists_ext_path (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) :
    ∃ w' : Space d → ℝ, Continuous w' ∧ (∀ x, 0 < w' x) ∧ ∀ t ∈ Icc u v, w (P t) = w' (P t) := by
  have hK : IsCompact (P '' Icc u v) := isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)
  obtain ⟨w', h1, h2, h3⟩ := exists_ext hK.isClosed (hw.mono hPU.image_subset) fun x hx => hpos x (hPU.image_subset hx)
  exact ⟨w', h1, h2, fun t ht => h3 (mem_image_of_mem P ht)⟩

/-- **additivity** of the weighted length, for a path in `U` -/
theorem wlen_add (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) {r : ℝ} (hs : u ≤ s) (hst : s ≤ t) (htr : t ≤ r) (hr : r ≤ v) :
    wlen D w P s t + wlen D w P t r = wlen D w P s r := by
  obtain ⟨w', h1, h2, h3⟩ := exists_ext_path hD hw hpos hP hPU
  rw [wlen_eq_len hD h1 h2 hP h3 hs hst (htr.trans hr), wlen_eq_len hD h1 h2 hP h3 (hs.trans hst) htr hr, wlen_eq_len hD h1 h2 hP h3 hs (hst.trans htr) hr]
  exact (weylMet D w').len_add P hst htr

/-- a subpath has a smaller weighted length -/
theorem wlen_sub_le (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) :
    wlen D w P s t ≤ wlen D w P u v := by
  obtain ⟨w', h1, h2, h3⟩ := exists_ext_path hD hw hpos hP hPU
  rw [wlen_eq_len hD h1 h2 hP h3 hs hst ht, wlen_eq_len hD h1 h2 hP h3 le_rfl hP.curve.1 le_rfl]
  exact eVariationOn.mono _ (Icc_subset_Icc hs ht)

/-- the weighted length of a path in `U` is finite -/
theorem wlen_lt_top (hD : Reg D) (hw : ContinuousOn w U) (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) : wlen D w P u v < ∞ := by
  have hK : IsCompact (P '' Icc u v) := isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)
  obtain ⟨c, hc⟩ := (hK.image_of_continuousOn (hw.mono hPU.image_subset)).bddAbove
  exact (wlen_le hP fun t ht => hc (mem_image_of_mem w (mem_image_of_mem P ht))).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hP.finite))

/-! ### The weighted distance -/

theorem wdist_le (hP : IsPath D P u v) (hPU : MapsTo P (Icc u v) U) : wdist D w U (P u) (P v) ≤ wlen D w P u v :=
  iInf₂_le_of_le P u <| iInf₂_le_of_le v hP <| iInf₂_le_of_le hPU rfl <| iInf_le_of_le rfl le_rfl

theorem wdist_lt_iff {c : ℝ≥0∞} : wdist D w U x y < c ↔ ∃ P u v, IsPath D P u v ∧ MapsTo P (Icc u v) U ∧ P u = x ∧ P v = y ∧ wlen D w P u v < c := by
  simp only [wdist, iInf_lt_iff, exists_prop]

theorem wdist_anti (h : V ⊆ U) (x y : Space d) : wdist D w U x y ≤ wdist D w V x y :=
  le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => by
    rw [← h0, ← h1]; exact wdist_le hP (hm.mono_right h)

theorem mem_of_wdist_lt_top (h : wdist D w U x y < ∞) : x ∈ U ∧ y ∈ U := by
  obtain ⟨P, u, v, hP, hm, rfl, rfl, -⟩ := wdist_lt_iff.1 h
  exact ⟨hm (left_mem_Icc.2 hP.curve.1), hm (right_mem_Icc.2 hP.curve.1)⟩

/-- `w ≥ 1`: the weighted distance is at least `D(x,y;U)`, so at least `D(x,y)` -/
theorem intDist_le_wdist (h1 : ∀ x ∈ U, 1 ≤ w x) (x y : Space d) : intDist D U x y ≤ wdist D w U x y :=
  le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h2 => by
    rw [← h0, ← h2]
    refine (Tkt.intDist_le_len' hP.curve hm le_rfl hP.curve.1 le_rfl).trans ?_
    simpa using le_wlen (c := 1) hP fun t ht => h1 _ (hm ht)

theorem le_wdist (h1 : ∀ x ∈ U, 1 ≤ w x) (x y : Space d) : D (x, y) ≤ wdist D w U x y := Tkt.le_intDist.trans (intDist_le_wdist h1 x y)

/-- **on a set where `w = w'`, `w'` continuous and positive, `(w·D)(·,·;S)` is the internal distance of `w'·D`** (any `S`, compact or open) -/
theorem wdist_eq_intDist (hD : Reg D) (hw' : Continuous w') (hpos' : ∀ x, 0 < w' x) (h : EqOn w w' S) (x y : Space d) : wdist D w S x y = intDist (weylMet D w') S x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_)
  · obtain ⟨P, L, hP, h0, h1, hL⟩ := Tkt.exists_arc_lt hc
    have h2 := (Tkt.weylMet_curve hD hw' hpos').1 ⟨hP.isCurve, by rw [hP.len]; exact ENNReal.ofReal_ne_top⟩
    have h3 : IsPath D P 0 L := ⟨h2.1, h2.2⟩
    rw [← h0, ← h1]
    refine (wdist_le h3 hP.mapsTo).trans_lt ?_
    rwa [wlen_eq_len hD hw' hpos' h3 (fun t ht => h (hP.mapsTo ht)) le_rfl hP.nonneg le_rfl, hP.len]
  · rw [← h0, ← h1, wlen_eq_len hD hw' hpos' hP (fun t ht => h (hm ht)) le_rfl hP.curve.1 le_rfl]
    exact Tkt.intDist_le_len' ((Tkt.weylMet_curve hD hw' hpos').2 ⟨hP.curve, hP.finite⟩).1 hm le_rfl hP.curve.1 le_rfl

/-- every path in `U` is in some `core U κ`, so the distance in `U` is the infimum of the distances in the compact sets `{d_U ≥ 1/(n+1)}` (for measurability) -/
theorem wdist_eq_iInf_core (hD : Reg D) (hpos : ∀ x ∈ U, 0 < clr U x) (x y : Space d) : wdist D w U x y = ⨅ n : ℕ, wdist D w (core U (1 / (n + 1))) x y := by
  refine le_antisymm (le_iInf fun n => wdist_anti (core_subset (by positivity)) x y) ?_
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  obtain ⟨κ, hκ, hK⟩ := exists_core hpos (isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hP.curve)) hm.image_subset
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hκ
  rw [← h0, ← h1]
  exact iInf_le_of_le n (wdist_le hP fun t ht => core_anti hn.le (hK (mem_image_of_mem P ht)))

/-! ### The weights -/

theorem bdy_cont (h : IsBdyWeight U w p Pl) : ContinuousOn w U := h.smooth.continuousOn

theorem bdy_pos (h : IsBdyWeight U w p Pl) : ∀ x ∈ U, 0 < w x := fun x hx => one_pos.trans_le (h.one_le x hx)

end ChargeContinuity.A6
