import StrongConfluence.PrpDet
import StrongConfluence.SpnTkt

/-!
# Confinement, part 1: the trap, one realization

* `rad j = 3/2 + 1/(2(j+1))`: radii decreasing from `2` to `3/2`; `thr κ = κ/(1+κ)` is `Spn.factor`.
* `Inner E r s θ b`: the shells `r·A(a_{j+1},a_j)` have short cuts with excess `s y_j`, `Σ θ^j y_j ≤ b`.
* **`trap`**: exterior version of the span bound for paths of excess `s`, and one expensive crossing of `r·A(3,4)`: near-minimizers between subsets of `cbox 0 r` stay in `cbox 0 (4r)`, for all weights between `lo` and `Λ` at once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open StrongConfluence.Tkt
open StrongConfluence.Prp (Short)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace StrongConfluence.Cpt

/-- radii of the inner shells -/
def rad (j : ℕ) : ℝ := 3 / 2 + 1 / (2 * ((j : ℝ) + 1))

theorem rad_zero : rad 0 = 2 := by norm_num [rad]
theorem rad_gt (j : ℕ) : 3 / 2 < rad j := by unfold rad; linarith [show (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) by positivity]
theorem rad_sub (j : ℕ) : rad j - rad (j + 1) = 1 / (2 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  unfold rad; push_cast; field_simp; ring
theorem rad_lt (j : ℕ) : rad (j + 1) < rad j := by
  have h := rad_sub j; have : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by positivity
  linarith
theorem rad_le (j : ℕ) : rad j ≤ 2 := by
  have h : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  unfold rad; linarith

variable {d : ℕ}

/-- **The inner shells of the copy `r·`, in units `s`.** -/
def Inner (E : ExtMetric (Space d)) (r s θ b : ℝ) : Prop :=
  ∃ y : ℕ → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j, Short E 0 r (rad (j + 1)) (rad j) 1 (ENNReal.ofReal (s * y j))) ∧ ∑' j, ENNReal.ofReal (θ ^ j * y j) ≤ ENNReal.ofReal b

theorem Inner.mono {E : ExtMetric (Space d)} {r s θ b b' : ℝ} (h : Inner E r s θ b) (hb : b ≤ b') : Inner E r s θ b' := by
  obtain ⟨y, h1, h2, h3⟩ := h
  exact ⟨y, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal hb)⟩

/-- the series in `ℝ` -/
theorem series {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 ≤ b) {y : ℕ → ℝ} (hy : ∀ j, 0 ≤ y j) (h : ∑' j, ENNReal.ofReal (θ ^ j * y j) ≤ ENNReal.ofReal b) : Summable (fun j => θ ^ j * y j) ∧ ∑' j, θ ^ j * y j ≤ b := by
  have h0 : ∀ j, 0 ≤ θ ^ j * y j := fun j => mul_nonneg (pow_nonneg hθ j) (hy j)
  have h1 : ∑' j, ENNReal.ofReal (θ ^ j * y j) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have h2 : Summable fun j => θ ^ j * y j := by
    have := ENNReal.summable_toReal h1
    simpa only [ENNReal.toReal_ofReal (h0 _)] using this
  refine ⟨h2, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 h

/-- a path from `A` to `B` of length `≤ E(A,B) + e` has excess `≤ e` on every piece -/
theorem excess {E : ExtMetric (Space d)} (hE : E.IsLength) {A B : Set (Space d)} {Q : ℝ → Space d} {L e : ℝ} (hQ : IsArc E univ Q L) (hA : Q 0 ∈ A) (hB : Q L ∈ B)
    (h : ENNReal.ofReal L ≤ intSetDist E univ A B + ENNReal.ofReal e) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) : ENNReal.ofReal (v - u) ≤ E (Q u, Q v) + ENNReal.ofReal e := by
  have h1 : intSetDist E univ A B ≤ ENNReal.ofReal u + E (Q u, Q v) + ENNReal.ofReal (L - v) := by
    refine (iInf₂_le _ hA).trans ((iInf₂_le _ hB).trans ?_)
    rw [intDist_univ hE]
    have a1 : E (Q 0, Q u) ≤ ENNReal.ofReal u := by have := hQ.dist_le (s := 0) (t := u) ⟨le_rfl, hQ.nonneg⟩ ⟨hu, huv.trans hv⟩; rwa [zero_sub, abs_neg, abs_of_nonneg hu] at this
    have a2 : E (Q v, Q L) ≤ ENNReal.ofReal (L - v) := by have := hQ.dist_le (s := v) (t := L) ⟨hu.trans huv, hv⟩ ⟨hQ.nonneg, le_rfl⟩; rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hv)] at this
    exact (E.triangle _ (Q v) _).trans (add_le_add ((E.triangle _ (Q u) _).trans (add_le_add a1 le_rfl)) a2)
  have h2 : ENNReal.ofReal L = ENNReal.ofReal u + ENNReal.ofReal (v - u) + ENNReal.ofReal (L - v) := by
    rw [← ENNReal.ofReal_add hu (sub_nonneg.2 huv), ← ENNReal.ofReal_add (by linarith) (sub_nonneg.2 hv)]; congr 1; ring
  have h3 := h.trans (add_le_add h1 le_rfl)
  rw [h2] at h3
  have h4 : ENNReal.ofReal (v - u) + (ENNReal.ofReal u + ENNReal.ofReal (L - v)) ≤ E (Q u, Q v) + ENNReal.ofReal e + (ENNReal.ofReal u + ENNReal.ofReal (L - v)) := by
    calc _ = ENNReal.ofReal u + ENNReal.ofReal (v - u) + ENNReal.ofReal (L - v) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  exact (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).1 h4

/-- the ends of a curve have finite distance -/
theorem lt_top_of_curve {E : ExtMetric (Space d)} {P : ℝ → Space d} {u v : ℝ} (hP : E.IsCurve P u v) : E (P u, P v) < ∞ := by
  have h1 : IsPreconnected ((E.pt ∘ P) '' Icc u v) := isPreconnected_Icc.image _ hP.2
  have h2 := h1.subset_isClopen (t := Metric.eball (E.pt (P u)) ∞) ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩ ⟨_, ⟨u, left_mem_Icc.2 hP.1, rfl⟩, Metric.mem_eball_self ENNReal.zero_lt_top⟩ ⟨v, right_mem_Icc.2 hP.1, rfl⟩
  have h3 : E (P v, P u) < ∞ := h2
  rwa [E.comm] at h3

/-- **The trap.** -/
theorem trap {E : ExtMetric (Space d)} (hE : Reg E) {r s lo Λ b : ℝ} (hr : 0 < r) (hs : 0 < s) (hlo : 0 < lo) (hΛ : lo ≤ Λ) (hb : 0 ≤ b) (hin : Inner E r s (Spn.factor (Λ / lo)) b)
    (hcr : ENNReal.ofReal (s * ((Λ * b + 1) / lo)) < shCross E 0 r 3 4) {w : Space d → ℝ} (hw : Continuous w) (hwl : ∀ x, lo ≤ w x) (hwΛ : ∀ x, w x ≤ Λ) {A B : Set (Space d)} (hA : A ⊆ cbox 0 r) (hB : B ⊆ cbox 0 r)
    {P : ℝ → Space d} {u v : ℝ} (hP : (weylMet E w).IsCurve P u v) (hPA : P u ∈ A) (hPB : P v ∈ B) (hlen : (weylMet E w).len P u v ≤ intSetDist (weylMet E w) univ A B + ENNReal.ofReal s) :
    MapsTo P (Icc u v) (cbox 0 (r * 4)) := by
  have hpos : ∀ x, 0 < w x := fun x => hlo.trans_le (hwl x)
  have hW : Reg (weylMet E w) := hE.weyl hw hpos
  have hΛ0 : 0 < Λ := hlo.trans_le hΛ
  have hκ : 0 < Λ / lo := by positivity
  have hfin : (weylMet E w).len P u v ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (lt_top_of_curve hP).ne ?_, ENNReal.ofReal_ne_top⟩) hlen
    exact (iInf₂_le _ hPA).trans ((iInf₂_le _ hPB).trans (intDist_univ hW.isLength _ _).le)
  obtain ⟨Q, hQ, hQ0, hQL, him⟩ := exists_arc_of_curve hP hfin (mapsTo_univ P (Icc u v))
  set L : ℝ := ((weylMet E w).len P u v).toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hQlen : ENNReal.ofReal L ≤ intSetDist (weylMet E w) univ A B + ENNReal.ofReal s := by rw [hL, ENNReal.ofReal_toReal hfin]; exact hlen
  have hQA : Q 0 ∈ A := hQ0 ▸ hPA
  have hQB : Q L ∈ B := hQL ▸ hPB
  have hsp := Spn.spanCurve_of_weylMet hE hw hlo hwl hwΛ hQ fun a c ha hac hc => excess hW.isLength hQ hQA hQB hQlen ha hac hc
  obtain ⟨y, y0, y1, y2⟩ := hin
  have hθ : Λ * 1 * (1 / lo) = Λ / lo := by ring
  have hθ0 : 0 ≤ Spn.factor (Λ / lo) := Spn.factor_nonneg hκ.le
  obtain ⟨z1, z2⟩ := series hθ0 hb y0 y2
  have hsum : ∀ j, Spn.factor (Λ / lo) ^ j * (s * y j) = s * (Spn.factor (Λ / lo) ^ j * y j) := fun j => by ring
  have hJ : ∀ j, Spn.Joined E (fun x x' => E (x, x')) (cbox (0 : Space d) (r * rad (j + 1))) (obox 0 (r * rad j)) 1 (s * y j) := fun j =>
    Spn.joined_of_crossings (mul_lt_mul_of_pos_left (rad_lt j) hr) (fun _ _ => Tkt.le_intDist) fun P₁ a₁ b₁ P₂ a₂ b₂ h1 h2 => by
      obtain ⟨q₁, c1, q₂, c2, c3, c4, c5⟩ := y1 j P₁ a₁ b₁ P₂ a₂ b₂ h1 h2
      exact (iInf₂_le_of_le (P₁ q₁) ⟨⟨q₁, c1, rfl⟩, c3⟩ (iInf₂_le_of_le (P₂ q₂) ⟨⟨q₂, c2, rfl⟩, c4⟩ le_rfl)).trans c5
  have hsub : ∀ j, cbox (0 : Space d) r ⊆ cbox 0 (r * rad (j + 1)) := fun j => Nrm.cbox_mono 0 (le_mul_of_one_le_right hr.le (by linarith [rad_gt (j + 1)]))
  have hspan := Spn.span_bound_exterior (z := (0 : Space d)) (a := fun j => r * rad j) (y := fun j => s * y j) hsp (by positivity) hΛ0.le hs.le zero_le_one (fun j => mul_lt_mul_of_pos_left (rad_lt j) hr) (fun j => mul_nonneg hs.le (y0 j)) hJ
    (fun j => hsub j (hA hQA)) (fun j => hsub j (hB hQB)) (by rw [hθ]; simp only [hsum]; exact z1.mul_left s)
  rw [hθ] at hspan
  simp only [hsum, tsum_mul_left] at hspan
  have hspan2 : S15.visitSpan Q L (obox (0 : Space d) (r * 2))ᶜ ≤ s * (Λ * b + 1) := by
    rw [← rad_zero]
    refine hspan.trans ?_
    have c1 : 0 ≤ 1 - Spn.factor (Λ / lo) := by linarith [Spn.factor_lt_one hκ.le]
    have c2 : Λ * (1 - Spn.factor (Λ / lo)) ≤ Λ := mul_le_of_le_one_right hΛ0.le (by linarith)
    have c3 := mul_le_mul c2 (mul_le_mul_of_nonneg_left z2 hs.le) (mul_nonneg hs.le (tsum_nonneg fun j => mul_nonneg (pow_nonneg hθ0 j) (y0 j))) hΛ0.le
    linarith
  -- a path which leaves the big cube pays the crossing
  intro t₀ ht₀
  obtain ⟨t, ht, hQt⟩ : P t₀ ∈ Q '' Icc 0 L := him ▸ mem_image_of_mem P ht₀
  rw [← hQt]
  by_contra hout
  have hcE := (weylMet_curve hE hw hpos (P := Q) (a := 0) (b := t)).1 ⟨⟨ht.1, hQ.isCurve.2.mono (Icc_subset_Icc le_rfl ht.2)⟩, by rw [hQ.len_eq 0 t le_rfl ht.1 ht.2]; exact ENNReal.ofReal_ne_top⟩
  obtain ⟨a, c, ha, hac, hct, hX⟩ := exists_shCrossing (z := (0 : Space d)) hE hcE.1 hcE.2 hr (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4) (Nrm.cbox_mono 0 (by linarith) (hA hQA)) fun h => hout (Nrm.obox_subset_cbox 0 _ h)
  have hcL : c ≤ L := hct.trans ht.2
  have e1 : ENNReal.ofReal lo * E.len Q a c ≤ ENNReal.ofReal (c - a) := by
    rw [← hQ.len_eq a c ha hac hcL]
    exact (len_weylMet_bounds (Λ := Λ) hE hw hpos hX.curve hX.finite (fun t _ => hwl _) (fun t _ => hwΛ _)).1
  have e2 : ENNReal.ofReal (s * (Λ * b + 1)) < ENNReal.ofReal (c - a) := by
    refine lt_of_lt_of_le ?_ e1
    refine lt_of_lt_of_le ?_ (mul_le_mul_right hX.cross_le _)
    have := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hlo).ne' ENNReal.ofReal_ne_top hcr
    rwa [← ENNReal.ofReal_mul hlo.le, show lo * (s * ((Λ * b + 1) / lo)) = s * (Λ * b + 1) by field_simp] at this
  have e3 : s * (Λ * b + 1) < c - a := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 e2
  have hv : ∀ x : Space d, x ∈ Nrm.cshl (0 : Space d) r 3 4 → x ∈ (obox (0 : Space d) (r * 2))ᶜ := fun x hx h => hx.2 (Nrm.obox_mono 0 (by linarith) h)
  have e4 := S15.sub_le_visitSpan (P := Q) (L := L) (K := (obox (0 : Space d) (r * 2))ᶜ) ⟨⟨ha, hac.trans hcL⟩, hv _ (hX.mapsTo (left_mem_Icc.2 hac))⟩ ⟨⟨ha.trans hac, hcL⟩, hv _ (hX.mapsTo (right_mem_Icc.2 hac))⟩
  linarith

end StrongConfluence.Cpt
