import ChargeContinuity.SkelQDef
import ChargeContinuity.A5Wd

/-!
# `StQ10a`, part 1: visiting paths in terms of the internal distances in compact sets

`exh hU n` is the exhaustion of `𝓥 = insp 0 1` of `A5Met`. A visiting path `IsVis M w` (its time is its `w`-length, `Skel.IsVis`) is described WITHOUT lengths by the countably many functions `g n = (w·M)(·,·;F_n)`:

* `isVis_iff`: `IsVis M w 0 1 P u v ↔ VisP g F P u v`, that is: `g_n(P(s),P(s')) ≤ s'-s` if `P([s,s']) ⊆ F_n`, and `s'-s ≤ g_n(P(s),P(s'))` if `P(s), P(s') ∈ F_n`;
* `Rel P u v f ℓ`: the path in the coordinates `x ∈ [0,1]`, `f(x) = P(u + xℓ)`, `ℓ = v - u`; `visP_iff`: then `VisP ↔ VisC` (conditions on `(f,ℓ)`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge StrongConfluence.Tkt
open ChargeContinuity.Skel
open scoped ENNReal unitInterval

namespace ChargeContinuity.Q10a

variable {d : ℕ}

/-- `𝓥` on the unit scale -/
theorem isOpen_insp (z : Space d) (r : ℝ) : IsOpen (insp z r) := A5.isOpen_oband _ _ _ _

/-- the exhaustion of `𝓥` -/
abbrev Fx (d : ℕ) (n : ℕ) : Set (Space d) := A5.exh (isOpen_insp (0 : Space d) 1) n

/-- **a visiting path in terms of distance functions `g n` on compact sets `F n`** -/
structure VisP (g : ℕ → Space d × Space d → ℝ≥0∞) (F : ℕ → Set (Space d)) (P : ℝ → Space d) (u v : ℝ) : Prop where
  le : u ≤ v
  cont : ContinuousOn P (Icc u v)
  left : 5 ≤ ‖P u‖
  right : 5 ≤ ‖P v‖
  lip : ∀ n s s', u ≤ s → s < s' → s' ≤ v → MapsTo P (Icc s s') (F n) → g n (P s, P s') ≤ ENNReal.ofReal (s' - s)
  geo : ∀ n s s', u ≤ s → s ≤ s' → s' ≤ v → P s ∈ F n → P s' ∈ F n → ENNReal.ofReal (s' - s) ≤ g n (P s, P s')

/-- a path which is `1`-Lipschitz for `D` is a curve of length at most the time -/
theorem path_of_lip {D : ExtMetric (Space d)} {P : ℝ → Space d} {s s' : ℝ} (hs : s ≤ s') (h : ∀ a ∈ Icc s s', ∀ b ∈ Icc s s', a < b → D (P a, P b) ≤ ENNReal.ofReal (b - a)) :
    D.IsCurve P s s' ∧ D.len P s s' ≤ ENNReal.ofReal (s' - s) := by
  have h1 : LipschitzOnWith 1 (D.pt ∘ P) (Icc s s') := fun a ha b hb => by
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    change D (P a, P b) ≤ _
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hab)]; exact h a ha b hb hab
    · rw [D.self]; exact zero_le
    · rw [D.comm, abs_of_pos (sub_pos.2 hab)]; exact h b hb a ha hab
  refine ⟨⟨hs, h1.continuousOn⟩, ?_⟩
  have h2 := h1.comp_eVariationOn_le (mapsTo_id (Icc s s'))
  rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul] at h2
  exact h2

/-- **Visiting paths without lengths.** -/
theorem isVis_iff {M : ExtMetric (Space d)} (hM : Reg M) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) {P : ℝ → Space d} {u v : ℝ} :
    IsVis M w 0 1 P u v ↔ VisP (fun n p => wdist M w (Fx d n) p.1 p.2) (Fx d) P u v := by
  have hU := isOpen_insp (0 : Space d) 1
  have hsub : ∀ n, Fx d n ⊆ insp 0 1 := fun n => A5.exh_subset hU n
  constructor
  · intro h
    refine ⟨h.le, h.cont, by simpa using h.left, by simpa using h.right, fun n s s' hs hss hs' hm => ?_, fun n s s' hs hss hs' h1 h2 => ?_⟩
    · have h1 := h.time s s' hs hss.le hs' (hm.mono_right (hsub n))
      have hP : IsPath M P s s' := by
        by_contra hn
        rw [wlen, dite_eq_right hn] at h1
        exact ENNReal.ofReal_ne_top h1.symm
      exact (A6.wdist_le hP hm).trans h1.le
    · exact (h.geo s s' hs hss hs' (hsub n h1) (hsub n h2)).trans (A6.wdist_anti (hsub n) _ _)
  · intro h
    have geo : ∀ s s', u ≤ s → s ≤ s' → s' ≤ v → ENNReal.ofReal (s' - s) ≤ wdist M w (insp 0 1) (P s) (P s') := fun s s' hs hss hs' => by
      rw [A5.wdist_eq_iInf_exh hU hM]
      refine le_iInf fun n => ?_
      by_cases h3 : wdist M w (Fx d n) (P s) (P s') < ∞
      · obtain ⟨h4, h5⟩ := A6.mem_of_wdist_lt_top h3
        exact h.geo n s s' hs hss hs' h4 h5
      · rw [show wdist M w (A5.exh hU n) (P s) (P s') = ∞ from not_lt_top_iff.1 h3]; exact le_top
    refine ⟨h.le, h.cont, by simpa using h.left, by simpa using h.right, fun s s' hs hss hs' hm => ?_, fun s s' hs hss hs' _ _ => geo s s' hs hss hs'⟩
    obtain ⟨n, hn⟩ := A5.exists_subset_exh hU (isCompact_Icc.image_of_continuousOn (h.cont.mono (Icc_subset_Icc hs hs'))) hm.image_subset
    have hD' : ∀ a ∈ Icc s s', ∀ b ∈ Icc s s', a < b → weylMet M w (P a, P b) ≤ ENNReal.ofReal (b - a) := fun a ha b hb hab => by
      refine le_intDist.trans ((A6.wdist_eq_intDist hM hw hpos (eqOn_refl w (Fx d n)) (P a) (P b)).symm.le.trans ?_)
      exact h.lip n a b (hs.trans ha.1) hab (hb.2.trans hs') fun r hr => hn (mem_image_of_mem P ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩)
    obtain ⟨h1, h2⟩ := path_of_lip hss hD'
    have h3 := (weylMet_curve hM hw hpos).1 ⟨h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩
    have hP : IsPath M P s s' := ⟨h3.1, h3.2⟩
    refine le_antisymm ((A7.wlen_eq hM hw hpos hP).trans_le h2) ((geo s s' hs hss hs').trans (A6.wdist_le hP hm))

/-! ### Codes -/

/-- the path `P` on `[u,v]` in the coordinates of `[0,1]` -/
structure Rel (P : ℝ → Space d) (u v : ℝ) (f : C(I, Space d)) (ℓ : ℝ) : Prop where
  le : u ≤ v
  len : ℓ = v - u
  cont : ContinuousOn P (Icc u v)
  eq : ∀ x : I, f x = P (u + x * ℓ)

/-- the conditions on `(f,ℓ)` -/
structure VisC (g : ℕ → Space d × Space d → ℝ≥0∞) (F : ℕ → Set (Space d)) (f : C(I, Space d)) (ℓ : ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  const : ℓ = 0 → ∀ x, f x = f 0
  left : 5 ≤ ‖f 0‖
  right : 5 ≤ ‖f 1‖
  lip : 0 < ℓ → ∀ n, ∀ x y : I, x < y → (∀ r, x ≤ r → r ≤ y → f r ∈ F n) → g n (f x, f y) ≤ ENNReal.ofReal (ℓ * (y - x))
  geo : ∀ n, ∀ x y : I, x ≤ y → f x ∈ F n → f y ∈ F n → ENNReal.ofReal (ℓ * (y - x)) ≤ g n (f x, f y)

variable {P : ℝ → Space d} {u v ℓ : ℝ} {f : C(I, Space d)} {g : ℕ → Space d × Space d → ℝ≥0∞} {F : ℕ → Set (Space d)}

/-- every path has a code -/
theorem exists_rel (hle : u ≤ v) (hc : ContinuousOn P (Icc u v)) : ∃ f : C(I, Space d), Rel P u v f (v - u) := by
  have h : ∀ x : I, u + x * (v - u) ∈ Icc u v := fun x => by
    have h1 := mul_nonneg x.2.1 (sub_nonneg.2 hle)
    have h2 := mul_le_mul_of_nonneg_right x.2.2 (sub_nonneg.2 hle)
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨fun x => P (u + x * (v - u)), hc.comp_continuous (by fun_prop) h⟩, hle, rfl, hc, fun _ => rfl⟩

/-- every code is the code of a path -/
theorem exists_path (h0 : 0 ≤ ℓ) (hc : ℓ = 0 → ∀ x, f x = f 0) : Rel (fun t => A5.ext f (t / ℓ)) 0 ℓ f ℓ := by
  refine ⟨h0, (sub_zero ℓ).symm, (f.continuous.Icc_extend'.comp (by fun_prop)).continuousOn, fun x => ?_⟩
  rcases h0.eq_or_lt with h | h
  · rw [hc h.symm x, ← h, div_zero]; exact (IccExtend_of_mem _ _ ⟨le_rfl, zero_le_one⟩).symm
  · rw [zero_add, mul_div_cancel_right₀ _ h.ne']; exact (IccExtend_of_mem _ _ x.2).symm

namespace Rel

theorem nonneg (h : Rel P u v f ℓ) : 0 ≤ ℓ := h.len ▸ sub_nonneg.2 h.le

theorem time_mem (h : Rel P u v f ℓ) (x : I) : u + x * ℓ ∈ Icc u v := by
  have h1 := mul_nonneg x.2.1 h.nonneg
  have h2 := mul_le_mul_of_nonneg_right x.2.2 h.nonneg
  have h3 := h.len
  exact ⟨by linarith, by linarith⟩

theorem time_mono (h : Rel P u v f ℓ) {x y : I} (hxy : x ≤ y) : u + x * ℓ ≤ u + y * ℓ := by
  have := mul_le_mul_of_nonneg_right (show (x : ℝ) ≤ y from hxy) h.nonneg
  linarith

theorem left (h : Rel P u v f ℓ) : f 0 = P u := by rw [h.eq]; simp

theorem right (h : Rel P u v f ℓ) : f 1 = P v := by rw [h.eq, h.len]; simp

/-- every time between `u + xℓ` and `u + yℓ` has a coordinate between `x` and `y` -/
theorem between (h : Rel P u v f ℓ) {x y : I} (hxy : x ≤ y) {t : ℝ} (ht : t ∈ Icc (u + x * ℓ) (u + y * ℓ)) : ∃ r : I, x ≤ r ∧ r ≤ y ∧ t = u + r * ℓ := by
  rcases h.nonneg.eq_or_lt with h0 | h0
  · refine ⟨x, le_rfl, hxy, ?_⟩
    rw [← h0] at ht ⊢
    exact le_antisymm (ht.2.trans (by simp)) (by simpa using ht.1)
  · have h1 : (x : ℝ) ≤ (t - u) / ℓ := by rw [le_div_iff₀ h0]; linarith [ht.1]
    have h2 : (t - u) / ℓ ≤ y := by rw [div_le_iff₀ h0]; linarith [ht.2]
    exact ⟨⟨(t - u) / ℓ, x.2.1.trans h1, h2.trans y.2.2⟩, h1, h2, by simp only; field_simp; ring⟩

theorem exists_time (h : Rel P u v f ℓ) {t : ℝ} (ht : t ∈ Icc u v) : ∃ r : I, t = u + r * ℓ := by
  have h3 := h.len
  obtain ⟨r, -, -, hr⟩ := h.between (x := 0) (y := 1) zero_le_one (t := t) ⟨by simpa using ht.1, by simp only [Icc.coe_one, one_mul]; linarith [ht.2]⟩
  exact ⟨r, hr⟩

theorem exists_times (h : Rel P u v f ℓ) {s t : ℝ} (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : ∃ x y : I, x ≤ y ∧ s = u + x * ℓ ∧ t = u + y * ℓ := by
  obtain ⟨y, rfl⟩ := h.exists_time ⟨hs.trans hst, ht⟩
  obtain ⟨x, -, h1, h2⟩ := h.between (x := 0) (y := y) y.2.1 (t := s) ⟨by simpa using hs, hst⟩
  exact ⟨x, y, h1, h2, rfl⟩

theorem mapsTo (h : Rel P u v f ℓ) {x y : I} (hxy : x ≤ y) {S : Set (Space d)} : MapsTo P (Icc (u + x * ℓ) (u + y * ℓ)) S ↔ ∀ r, x ≤ r → r ≤ y → f r ∈ S := by
  constructor
  · intro h1 r hr hr'
    rw [h.eq]; exact h1 ⟨h.time_mono hr, h.time_mono hr'⟩
  · intro h1 t ht
    obtain ⟨r, hr, hr', rfl⟩ := h.between hxy ht
    rw [← h.eq]; exact h1 r hr hr'

theorem visP_iff (h : Rel P u v f ℓ) : VisP g F P u v ↔ VisC g F f ℓ := by
  have hd : ∀ x y : I, u + y * ℓ - (u + x * ℓ) = ℓ * (y - x) := fun x y => by ring
  constructor
  · intro H
    refine ⟨h.nonneg, fun h0 x => by rw [h.eq x, h.eq 0, h0]; simp, h.left ▸ H.left, h.right ▸ H.right, fun h0 n x y hxy hm => ?_, fun n x y hxy hx hy => ?_⟩
    · rw [h.eq x, h.eq y, ← hd]
      exact H.lip n _ _ (h.time_mem x).1 (by have := mul_lt_mul_of_pos_right (show (x : ℝ) < y from hxy) h0; linarith) (h.time_mem y).2 ((h.mapsTo hxy.le).2 hm)
    · rw [h.eq x, h.eq y, ← hd]
      exact H.geo n _ _ (h.time_mem x).1 (h.time_mono hxy) (h.time_mem y).2 (h.eq x ▸ hx) (h.eq y ▸ hy)
  · intro H
    refine ⟨h.le, h.cont, h.left ▸ H.left, h.right ▸ H.right, fun n s s' hs hss hs' hm => ?_, fun n s s' hs hss hs' hx hy => ?_⟩
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := h.exists_times hs hss.le hs'
      rw [← h.eq x, ← h.eq y, hd]
      exact H.lip (h.nonneg.lt_of_ne fun e => by rw [← e] at hss; simp at hss) n x y (hxy.lt_of_ne fun e => by rw [e] at hss; exact lt_irrefl _ hss) ((h.mapsTo hxy).1 hm)
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := h.exists_times hs hss hs'
      rw [← h.eq x, ← h.eq y, hd]
      exact H.geo n x y hxy (h.eq x ▸ hx) (h.eq y ▸ hy)

end Rel

end ChargeContinuity.Q10a
