import ChargeContinuity.SkelQDef

/-!
# From the unit scale to `(z,r)` for Proposition 6.1, deterministic part

If `M(z+rx, z+ry) = u_M M'(x,y)` and `N(z+rx, z+ry) = u_N N'(x,y)`, then the conclusion `TwoEnt` for `M'`, `N'` at `(0,1)` with the units `1`, `1` gives `TwoEnt` for `M`, `N` at `(z,r)` with the units `u_M`, `u_N` (`twoEnt_transfer`).
By the scaling and Weyl clauses of Definition 1.1, almost surely `D_t^g(z+rx, z+ry) = s_t(z,r) D_t^{g(z+r·) - m_{z,r}}(x,y)`: this is the hypothesis with `u_M = s_t(z,r)`, `M' = D_t(pinF g z r)`. The time of a path is divided by `u_M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open LQGMetric.MetricGeometry (curveLength)
open scoped ENNReal NNReal Pointwise

namespace ChargeContinuity.Skel

variable {d : ℕ}

/-- `φ` (inverse `ψ`) multiplies the metric by `c`: `M(φx, φy) = c M'(x,y)` -/
structure Smy (M M' : ExtMetric (Space d)) (φ ψ : Space d → Space d) (c : ℝ) : Prop where
  pos : 0 < c
  left : ∀ x, ψ (φ x) = x
  right : ∀ x, φ (ψ x) = x
  eq : ∀ x y, M (φ x, φ y) = ENNReal.ofReal c * M' (x, y)

theorem ofReal_inv_mul {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * a) = a := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
theorem ofReal_inv_mul' {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * a) = a := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- the image of a path, with the time multiplied by `k` -/
def tp (φ : Space d → Space d) (k : ℝ) (P : ℝ → Space d) : ℝ → Space d := fun τ => φ (P (k⁻¹ * τ))

theorem tp_mul {φ : Space d → Space d} {k : ℝ} (hk : 0 < k) (P : ℝ → Space d) (τ : ℝ) : tp φ k P (k * τ) = φ (P τ) := by rw [tp, inv_mul_cancel_left₀ hk.ne']

/-- the arclength of a piece, for any `s`, `t` -/
theorem arcM_Ioc {Y : Type*} [EMetricSpace Y] {P : ℝ → Y} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hL : curveLength P a b ≠ ∞) (s t : ℝ) :
    curveArclengthMeasure P hab hP hL (Ioc s t) = if min t b ≤ max s a then 0 else curveLength P (max s a) (min t b) := by
  have h1 : curveArclengthMeasure P hab hP hL (Ioc s t) = curveArclengthMeasure P hab hP hL (Ioc s t ∩ Ioc a b) := by
    rw [curveArclengthMeasure, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc), inter_assoc, inter_self]
  rw [h1, Ioc_inter_Ioc]
  split_ifs with h
  · rw [Ioc_eq_empty (not_lt.2 h), measure_empty]
  · have h := (not_le.1 h).le
    exact curveArclengthMeasure_Ioc _ _ _ _ ⟨le_max_right _ _, h.trans (min_le_right _ _)⟩ ⟨(le_max_right _ _).trans h, min_le_right _ _⟩ h

namespace Smy
variable {M M' : ExtMetric (Space d)} {φ ψ : Space d → Space d} {c : ℝ}

theorem symm (H : Smy M M' φ ψ c) : Smy M' M ψ φ c⁻¹ where
  pos := inv_pos.2 H.pos
  left := H.right
  right := H.left
  eq x y := by
    have h := H.eq (ψ x) (ψ y)
    rw [H.right, H.right] at h
    rw [h, ofReal_inv_mul' H.pos]

theorem lip (H : Smy M M' φ ψ c) : LipschitzWith (Real.toNNReal c) (fun q : M'.Space => M.pt (φ (M'.val q))) := fun p q => (H.eq (M'.val p) (M'.val q)).le

theorem len_le (H : Smy M M' φ ψ c) {k : ℝ} (hk : 0 < k) (P : ℝ → Space d) (u v : ℝ) : M.len (tp φ k P) (k * u) (k * v) ≤ ENNReal.ofReal c * M'.len P u v := by
  have h1 : M.len (tp φ k P) (k * u) (k * v) ≤ M.len (fun τ => φ (P τ)) u v :=
    eVariationOn.comp_le_of_monotoneOn (fun τ => M.pt (φ (P τ))) (φ := fun τ => k⁻¹ * τ) (t := Icc (k * u) (k * v)) (s := Icc u v) (fun x _ y _ h => mul_le_mul_of_nonneg_left h (inv_pos.2 hk).le)
      fun x hx => ⟨by have := mul_le_mul_of_nonneg_left hx.1 (inv_pos.2 hk).le; rwa [inv_mul_cancel_left₀ hk.ne'] at this, by have := mul_le_mul_of_nonneg_left hx.2 (inv_pos.2 hk).le; rwa [inv_mul_cancel_left₀ hk.ne'] at this⟩
  exact h1.trans ((H.lip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := M'.pt ∘ P) (s := Icc u v) (mapsTo_univ _ _))

theorem back (H : Smy M M' φ ψ c) {k : ℝ} (hk : 0 < k) (P : ℝ → Space d) : tp ψ k⁻¹ (tp φ k P) = P := by
  funext τ; simp only [tp, H.left, inv_inv, inv_mul_cancel_left₀ hk.ne']

theorem len_eq (H : Smy M M' φ ψ c) {k : ℝ} (hk : 0 < k) (P : ℝ → Space d) (u v : ℝ) : M.len (tp φ k P) (k * u) (k * v) = ENNReal.ofReal c * M'.len P u v := by
  refine le_antisymm (H.len_le hk P u v) ?_
  have h := H.symm.len_le (inv_pos.2 hk) (tp φ k P) (k * u) (k * v)
  rw [H.back hk, inv_mul_cancel_left₀ hk.ne', inv_mul_cancel_left₀ hk.ne'] at h
  calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * M.len (tp φ k P) (k * u) (k * v)) := by gcongr
    _ = _ := ofReal_inv_mul H.pos _

theorem isPath (H : Smy M M' φ ψ c) {k : ℝ} (hk : 0 < k) {P : ℝ → Space d} {u v : ℝ} (h : IsPath M' P u v) : IsPath M (tp φ k P) (k * u) (k * v) := by
  refine ⟨⟨mul_le_mul_of_nonneg_left h.curve.1 hk.le, ?_⟩, by rw [H.len_eq hk]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite⟩
  refine H.lip.continuous.comp_continuousOn (h.curve.2.comp (f := fun τ => k⁻¹ * τ) (by fun_prop) fun x hx => ⟨?_, ?_⟩)
  · have := mul_le_mul_of_nonneg_left hx.1 (inv_pos.2 hk).le; rwa [inv_mul_cancel_left₀ hk.ne'] at this
  · have := mul_le_mul_of_nonneg_left hx.2 (inv_pos.2 hk).le; rwa [inv_mul_cancel_left₀ hk.ne'] at this

theorem isPath_iff (H : Smy M M' φ ψ c) {k : ℝ} (hk : 0 < k) {P : ℝ → Space d} {u v : ℝ} : IsPath M (tp φ k P) (k * u) (k * v) ↔ IsPath M' P u v := by
  refine ⟨fun h => ?_, H.isPath hk⟩
  have := H.symm.isPath (inv_pos.2 hk) h
  rwa [H.back hk, inv_mul_cancel_left₀ hk.ne', inv_mul_cancel_left₀ hk.ne'] at this

theorem wlen_eq (H : Smy M M' φ ψ c) {k : ℝ} (hk : 0 < k) (w : Space d → ℝ) (P : ℝ → Space d) (u v : ℝ) : wlen M w (tp φ k P) (k * u) (k * v) = ENNReal.ofReal c * wlen M' (fun x => w (φ x)) P u v := by
  by_cases h : IsPath M' P u v
  · have h' := H.isPath hk h
    rw [wlen, wlen, dite_eq_left h, dite_eq_left h', NonposCharge.arcIntegral, NonposCharge.arcIntegral]
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ k hk.ne').toMeasurableEquiv
    have he : ∀ τ, e τ = k * τ := fun _ => rfl
    have hν : curveArclengthMeasure (M.pt ∘ tp φ k P) h'.curve.1 h'.curve.2 h'.finite = ENNReal.ofReal c • (curveArclengthMeasure (M'.pt ∘ P) h.curve.1 h.curve.2 h.finite).map e := by
      have : IsFiniteMeasure (curveArclengthMeasure (M.pt ∘ tp φ k P) h'.curve.1 h'.curve.2 h'.finite) := ⟨(curveArclengthMeasure_univ _ _ _ _).trans_lt (lt_top_iff_ne_top.2 h'.finite)⟩
      refine Measure.ext_of_Ioc _ _ fun s t _ => ?_
      have hpre : e ⁻¹' Ioc s t = Ioc (k⁻¹ * s) (k⁻¹ * t) := by
        ext τ; simp only [mem_preimage, he, mem_Ioc, inv_mul_lt_iff₀ hk, le_inv_mul_iff₀ hk]
      rw [Measure.smul_apply, smul_eq_mul, e.map_apply, hpre]
      refine (arcM_Ioc _ _ _ s t).trans (Eq.trans ?_ (congrArg (ENNReal.ofReal c * ·) (arcM_Ioc h.curve.1 h.curve.2 h.finite (k⁻¹ * s) (k⁻¹ * t)).symm))
      have e1 : max s (k * u) = k * max (k⁻¹ * s) u := by rw [mul_max_of_nonneg _ _ hk.le, mul_inv_cancel_left₀ hk.ne']
      have e2 : min t (k * v) = k * min (k⁻¹ * t) v := by rw [mul_min_of_nonneg _ _ hk.le, mul_inv_cancel_left₀ hk.ne']
      rw [e1, e2]
      simp only [mul_le_mul_iff_right₀ hk]
      split_ifs
      · rw [mul_zero]
      · exact H.len_eq hk P _ _
    rw [hν, lintegral_smul_measure, MeasureTheory.lintegral_map_equiv, smul_eq_mul]
    simp only [he, tp_mul hk]
  · rw [wlen, wlen, dite_eq_right h, dite_eq_right fun h' => h ((H.isPath_iff hk).1 h'), ENNReal.mul_top (ENNReal.ofReal_pos.2 H.pos).ne']

theorem wdist_le (H : Smy M M' φ ψ c) (w : Space d → ℝ) {U V : Set (Space d)} (hUV : ∀ x ∈ U, φ x ∈ V) (x y : Space d) : wdist M w V (φ x) (φ y) ≤ ENNReal.ofReal c * wdist M' (fun x => w (φ x)) U x y := by
  have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 H.pos).ne'
  simp only [wdist, ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  rw [← H.wlen_eq one_pos]
  exact iInf₂_le_of_le (tp φ 1 P) (1 * u) <| iInf₂_le_of_le (1 * v) (H.isPath one_pos hP) <| iInf₂_le_of_le (fun τ hτ => hUV _ (hm (by simpa using hτ))) (by simp [tp, h0]) <| iInf_le_of_le (by simp [tp, h1]) le_rfl

theorem wdist_eq (H : Smy M M' φ ψ c) (w : Space d → ℝ) {U V : Set (Space d)} (hUV : ∀ x, φ x ∈ V ↔ x ∈ U) (x y : Space d) : wdist M w V (φ x) (φ y) = ENNReal.ofReal c * wdist M' (fun x => w (φ x)) U x y := by
  refine le_antisymm (H.wdist_le w (fun x => (hUV x).2) x y) ?_
  have h := H.symm.wdist_le (fun x => w (φ x)) (U := V) (V := U) (fun x hx => by rwa [← hUV, H.right]) (φ x) (φ y)
  simp only [H.left, H.right] at h
  calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * wdist M w V (φ x) (φ y)) := by gcongr
    _ = _ := ofReal_inv_mul H.pos _

end Smy

/-! ### The similarity `x ↦ z + r x` -/

/-- the regions at `(z,r)` and at `(0,1)` -/
theorem reg_iff {z : Space d} {r : ℝ} (hr : 0 < r) (x : Space d) : (z + r • x ∈ insp z r ↔ x ∈ insp 0 1) ∧ (z + r • x ∈ inspC z r ↔ x ∈ inspC 0 1) ∧ ∀ a, (z + r • x ∈ Metric.closedBall z (a * r) ↔ x ∈ Metric.closedBall 0 a) := by
  have h1 : ‖z + r • x - z‖ = r * ‖x‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  refine ⟨?_, ?_, fun a => ?_⟩
  · change (r * (1 / 200) < ‖z + r • x - z‖ ∧ ‖z + r • x - z‖ < r * 12) ↔ (1 * (1 / 200) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * 12)
    rw [h1, mul_lt_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr, sub_zero, one_mul, one_mul]
  · change (r * (1 / 150) ≤ ‖z + r • x - z‖ ∧ ‖z + r • x - z‖ ≤ r * 11) ↔ (1 * (1 / 150) ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 1 * 11)
    rw [h1, mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr, sub_zero, one_mul, one_mul]
  · rw [mem_closedBall_iff_norm, mem_closedBall_zero_iff, h1, mul_comm, mul_le_mul_iff_left₀ hr]

theorem smy_aff {M M' : ExtMetric (Space d)} {z : Space d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (h : ∀ x y, M (z + r • x, z + r • y) = ENNReal.ofReal c * M' (x, y)) : Smy M M' (fun x => z + r • x) (fun x => r⁻¹ • (x - z)) c :=
  ⟨hc, fun x => by rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne'], fun x => by rw [smul_inv_smul₀ hr.ne', add_sub_cancel], h⟩

theorem mvf_aff (f : Space d → ℝ) (z : Space d) {r : ℝ} (hr : 0 < r) (x : Space d) : mvf f z r (z + r • x) = f x := by rw [mvf, add_sub_cancel_left, inv_smul_smul₀ hr.ne']

variable {M M' N N' : ExtMetric (Space d)} {z : Space d} {r uM uN : ℝ}

/-- times: a path at `(z,r)` seen on the unit scale -/
theorem visits_tp (hr : 0 < r) (hu : 0 < uM) (P : ℝ → Space d) (p q a : ℝ) : visits (tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P) (uM⁻¹ * p) (uM⁻¹ * q) (Metric.closedBall 0 a) = uM⁻¹ • visits P p q (Metric.closedBall z (a * r)) := by
  have hi := inv_pos.2 hu
  ext τ
  rw [mem_smul_set_iff_inv_smul_mem₀ hi.ne', smul_eq_mul]
  have h1 : z + r • tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P τ = P (uM⁻¹⁻¹ * τ) := by rw [tp, smul_inv_smul₀ hr.ne', add_sub_cancel]
  simp only [visits, mem_ofPred_eq]
  rw [← h1, (reg_iff hr _).2.2 a, mem_Icc, mem_Icc, inv_inv, inv_mul_le_iff₀ hu, le_inv_mul_iff₀ hu]

theorem isVis_tp (hr : 0 < r) (hu : 0 < uM) (h : ∀ x y, M (z + r • x, z + r • y) = ENNReal.ofReal uM * M' (x, y)) {w w' : Space d → ℝ} (hw : ∀ x, w (z + r • x) = w' x) {P : ℝ → Space d} {p q : ℝ} (hP : IsVis M w z r P p q) :
    IsVis M' w' 0 1 (tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P) (uM⁻¹ * p) (uM⁻¹ * q) := by
  have H := smy_aff hr hu h
  have hi := inv_pos.2 hu
  have ends : ∀ τ, 5 * r ≤ ‖P τ - z‖ → 5 * (1 : ℝ) ≤ ‖tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P (uM⁻¹ * τ) - 0‖ := fun τ hτ => by
    rw [tp_mul hi, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mul_one, le_inv_mul_iff₀ hr]; linarith
  have hw' : (fun x => w' (r⁻¹ • (x - z))) = w := funext fun x => by rw [← hw, smul_inv_smul₀ hr.ne', add_sub_cancel]
  -- a pair of times
  have tm : ∀ s s', uM⁻¹ * p ≤ s → s ≤ s' → s' ≤ uM⁻¹ * q → ∃ σ σ', s = uM⁻¹ * σ ∧ s' = uM⁻¹ * σ' ∧ p ≤ σ ∧ σ ≤ σ' ∧ σ' ≤ q := fun s s' h1 h2 h3 =>
    ⟨uM * s, uM * s', by rw [inv_mul_cancel_left₀ hu.ne'], by rw [inv_mul_cancel_left₀ hu.ne'], by rwa [inv_mul_le_iff₀ hu] at h1, mul_le_mul_of_nonneg_left h2 hu.le, by rwa [le_inv_mul_iff₀ hu] at h3⟩
  have mem : ∀ x, r⁻¹ • (x - z) ∈ insp (0 : Space d) 1 ↔ x ∈ insp z r := fun x => by rw [← (reg_iff (z := z) hr _).1, smul_inv_smul₀ hr.ne', add_sub_cancel]
  refine ⟨mul_le_mul_of_nonneg_left hP.le hi.le, ?_, ends _ hP.left, ends _ hP.right, fun s s' h1 h2 h3 hm => ?_, fun s s' h1 h2 h3 hs hs' => ?_⟩
  · refine Continuous.comp_continuousOn (g := fun x => r⁻¹ • (x - z)) (by fun_prop) (hP.cont.comp (f := fun τ => uM⁻¹⁻¹ * τ) (by fun_prop) fun x hx => ?_)
    rw [inv_inv]
    exact ⟨by rw [← inv_mul_le_iff₀ hu]; exact hx.1, by rw [← le_inv_mul_iff₀ hu]; exact hx.2⟩
  · obtain ⟨σ, σ', rfl, rfl, k1, k2, k3⟩ := tm s s' h1 h2 h3
    rw [H.symm.wlen_eq hi, hw', hP.time σ σ' k1 k2 k3 fun τ hτ => ?_, ← ENNReal.ofReal_mul hi.le, mul_sub]
    have := hm (x := uM⁻¹ * τ) ⟨mul_le_mul_of_nonneg_left hτ.1 hi.le, mul_le_mul_of_nonneg_left hτ.2 hi.le⟩
    rwa [tp_mul hi, mem] at this
  · obtain ⟨σ, σ', rfl, rfl, k1, k2, k3⟩ := tm s s' h1 h2 h3
    rw [tp_mul hi, mem] at hs hs'
    rw [tp_mul hi, tp_mul hi, H.symm.wdist_eq w' (U := insp z r) mem, hw', ← mul_sub, ENNReal.ofReal_mul hi.le]
    gcongr
    exact hP.geo σ σ' k1 k2 k3 hs hs'

theorem fst_lst_tp (hr : 0 < r) (hu : 0 < uM) (P : ℝ → Space d) (p q : ℝ) : fstV (tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P) (uM⁻¹ * p) (uM⁻¹ * q) (Metric.closedBall 0 1) = uM⁻¹ * fstV P p q (Metric.closedBall z r) ∧
    lstV (tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P) (uM⁻¹ * p) (uM⁻¹ * q) (Metric.closedBall 0 1) = uM⁻¹ * lstV P p q (Metric.closedBall z r) := by
  have hi := (inv_pos.2 hu).le
  rw [fstV, lstV, visits_tp hr hu, one_mul, Real.sInf_smul_of_nonneg hi, Real.sSup_smul_of_nonneg hi]
  exact ⟨rfl, rfl⟩

theorem spanLe_tp (hr : 0 < r) (hu : 0 < uM) {P : ℝ → Space d} {p q A : ℝ} (h : SpanLe P p q z r (A * uM)) : SpanLe (tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P) (uM⁻¹ * p) (uM⁻¹ * q) 0 1 (A * 1) := by
  intro s hs s' hs'
  rw [mul_one, visits_tp hr hu] at hs hs'
  obtain ⟨σ, hσ, rfl⟩ := hs
  obtain ⟨σ', hσ', rfl⟩ := hs'
  have := h σ hσ σ' hσ'
  change uM⁻¹ * σ' - uM⁻¹ * σ ≤ A * 1
  rw [← mul_sub, inv_mul_le_iff₀ hu]; linarith

/-- **From the unit scale to `(z,r)`.** -/
theorem twoEnt_transfer (hr : 0 < r) (huM : 0 < uM) (huN : 0 < uN) (hM : ∀ x y, M (z + r • x, z + r • y) = ENNReal.ofReal uM * M' (x, y)) (hN : ∀ x y, N (z + r • x, z + r • y) = ENNReal.ofReal uN * N' (x, y))
    {t s A₀ g₀ b v : ℝ} {𝓛 : Finset (Space d → ℝ)} (h : TwoEnt M' N' t s 𝓛 0 1 1 1 A₀ g₀ b v) : TwoEnt M N t s 𝓛 z r uM uN A₀ g₀ b v := by
  have HM := smy_aff hr huM hM
  have HN := smy_aff hr huN hN
  have hi := inv_pos.2 huM
  have hew : ∀ (t : ℝ) (f : Space d → ℝ) (x : Space d), ew t (mvf f z r) (z + r • x) = ew t (mvf f 0 1) x := fun t f x => by rw [ew, ew, mvf_aff f z hr, mvf_unit]
  have pt : ∀ (P : ℝ → Space d) (τ : ℝ), z + r • tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P (uM⁻¹ * τ) = P τ := fun P τ => by rw [tp_mul hi, smul_inv_smul₀ hr.ne', add_sub_cancel]
  have pt' : ∀ (P : ℝ → Space d) (τ : ℝ), z + r • tp (fun x => r⁻¹ • (x - z)) uM⁻¹ P τ = P (uM * τ) := fun P τ => by rw [← pt P (uM * τ), inv_mul_cancel_left₀ huM.ne']
  -- distances in the compact region
  have dst : ∀ {M M' : ExtMetric (Space d)} {u : ℝ}, Smy M M' (fun x => z + r • x) (fun x => r⁻¹ • (x - z)) u → ∀ (w w' : Space d → ℝ), (∀ x, w (z + r • x) = w' x) → ∀ x y, wdist M w (inspC z r) (z + r • x) (z + r • y) = ENNReal.ofReal u * wdist M' w' (inspC 0 1) x y := fun H w w' hw x y => by
    rw [H.wdist_eq w (U := inspC 0 1) fun x => (reg_iff hr x).2.1]
    simp only [hw]
  intro P p q hP hsp ⟨τ, hτ, hhit⟩
  obtain ⟨f, hf, h1, h2, h3⟩ := h _ _ _ (isVis_tp hr huM hM (fun _ => rfl) hP) (spanLe_tp hr huM hsp) ⟨uM⁻¹ * τ, ⟨mul_le_mul_of_nonneg_left hτ.1 hi.le, mul_le_mul_of_nonneg_left hτ.2 hi.le⟩, by
    rw [tp_mul hi, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]; linarith⟩
  obtain ⟨e1, e2⟩ := fst_lst_tp (z := z) hr huM P p q
  rw [e1, e2, ← mul_sub] at h1 h2
  refine ⟨f, hf, ?_, ?_, fun Q p' q' hQ hsQ => ?_⟩
  · rw [← pt P (fstV P p q (Metric.closedBall z r)), ← pt P (lstV P p q (Metric.closedBall z r)), dst HM _ _ (hew t f)]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul huM.le, mul_sub, mul_inv_cancel_left₀ huM.ne']
    congr 1; ring
  · rw [mul_one, le_inv_mul_iff₀ huM] at h2; linarith
  · have tm : ∀ σ : ℝ, (uM⁻¹ * p' ≤ σ ↔ p' ≤ uM * σ) ∧ (σ ≤ uM⁻¹ * q' ↔ uM * σ ≤ q') := fun σ => ⟨inv_mul_le_iff₀ huM, le_inv_mul_iff₀ huM⟩
    refine (h3 _ _ _ (isVis_tp hr huM hM (hew t f) hQ) (spanLe_tp hr huM hsQ)).imp ?_ ?_
    · rintro ⟨σ, σ', k1, k2, k3, k4, k5, k6⟩
      refine ⟨uM * σ, uM * σ', (tm σ).1.1 k1, mul_le_mul_of_nonneg_left k2 huM.le, (tm σ').2.1 k3, fun τ hτ => ?_, by nlinarith, ?_⟩
      · have := k4 (x := uM⁻¹ * τ) ⟨(le_inv_mul_iff₀ huM).2 hτ.1, (inv_mul_le_iff₀ huM).2 hτ.2⟩
        rw [← pt Q τ]
        exact ⟨by simpa using ((reg_iff (z := z) hr _).2.2 1).2 this.1, (reg_iff hr _).2.1.2 this.2⟩
      · rw [← pt' Q, ← pt' Q, dst HN _ _ (hew s f)]
        refine (mul_le_mul_right k6 _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul huN.le]
        congr 1; field_simp
    · rintro ⟨n, σ, σ', k1, k2, k3, k4, k5⟩
      refine ⟨n, fun i => uM * σ i, fun i => uM * σ' i, k1, fun i => ?_, fun i j hij => mul_le_mul_of_nonneg_left (k3 i j hij) huM.le, ?_, fun τ hτ hn => ?_⟩
      · obtain ⟨l1, l2, l3, l4, l5⟩ := k2 i
        exact ⟨(tm _).1.1 l1, mul_le_mul_of_nonneg_left l2 huM.le, (tm _).2.1 l3, by rw [← pt' Q]; exact (reg_iff hr _).2.1.2 l4, by rw [← pt' Q]; exact (reg_iff hr _).2.1.2 l5⟩
      · simp only [← pt' Q, ← wdist_one, dst HM (fun _ => 1) (fun _ => 1) fun _ => rfl] at k4 ⊢
        rw [← Finset.mul_sum]
        refine (mul_le_mul_right k4 _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul huM.le]
        congr 1; ring
      · have := k5 (uM⁻¹ * τ) ⟨mul_le_mul_of_nonneg_left hτ.1 hi.le, mul_le_mul_of_nonneg_left hτ.2 hi.le⟩ fun i hi' => hn i ⟨(lt_inv_mul_iff₀ huM).1 hi'.1, (inv_mul_lt_iff₀ huM).1 hi'.2⟩
        rwa [mvf_unit, ← mvf_aff f z hr, pt Q τ] at this

end ChargeContinuity.Skel
