import ChargeContinuity.SkelPJoin2
import ChargeContinuity.A6Log
import ChargeContinuity.A6Min

/-!
# `StP5`, part 1: the deterministic step at one good level

`P` minimizes `(w·D)(·,·;U)`; `B(z,4r) ⊆ U`, and there `e^{-σ}λ ≤ w ≤ e^σ λ`. The path starts at `P(q)` near `z` and is at `P(e)` outside `B(z,3r)`. `exists_crossing`: first exit from `B(z,3r)`, last visit of `B(z,r/2)` before it (the parent), a crossing of `1 ≤ |·| ≤ 2` in the parent; the test at `(z,r)` for the parent.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.P5
variable {d : ℕ} {D E : ExtMetric (Space d)} {w : Space d → ℝ} {U F : Set (Space d)} {P : ℝ → Space d} {u v : ℝ}

/-- the weighted distance in `U` is at most `Λ` times the distance in a part `F` on which `w ≤ Λ` -/
theorem wdist_upp (hF : F ⊆ U) {L : ℝ} (hL : 0 < L) (h : ∀ y ∈ F, w y ≤ L) (x y : Space d) : wdist E w U x y ≤ ENNReal.ofReal L * intDist E F x y := by
  have hc : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  rw [← wdist_one, wdist]
  conv_rhs => rw [wdist]
  simp only [ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun Q a => le_iInf₂ fun b hQ => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  refine iInf₂_le_of_le Q a <| iInf₂_le_of_le b hQ <| iInf₂_le_of_le (hm.mono_right hF) h0 <| iInf_le_of_le h1 ?_
  rw [wlen_one hQ]
  exact A6.wlen_le hQ fun t ht => h _ (hm ht)

theorem ofReal_cancel {a : ℝ} (ha : 0 < a) (x : ℝ≥0∞) : ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * x) = x := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le, inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

theorem le_of_mul_le {a b : ℝ} (ha : 0 < a) {x y : ℝ≥0∞} (h : ENNReal.ofReal a * x ≤ ENNReal.ofReal b * y) : x ≤ ENNReal.ofReal (b / a) * y := by
  have h1 := mul_le_mul_right h (ENNReal.ofReal a⁻¹)
  rwa [ofReal_cancel ha, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le, inv_mul_eq_div] at h1

/-- **One good level.** -/
theorem exists_crossing (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsMin D w U P u v) {q e : ℝ} (hq : u ≤ q) (hqe : q ≤ e) (he : e ≤ v)
    {z : Space d} {r lam σ M s bs b' : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hσ' : σ ≤ 1 / 4)
    (hball : ∀ y, ‖y - z‖ < 4 * r → y ∈ U ∧ Real.exp (-σ) * lam ≤ w y ∧ w y ≤ Real.exp σ * lam)
    (hqz : ‖P q - z‖ ≤ r / 2) (hez : 3 * r ≤ ‖P e - z‖)
    (hspan : ∀ q₁ ∈ Icc q e, MapsTo P (Icc q q₁) (Metric.closedBall z (5 * r)) → wlen D w P q q₁ ≤ ENNReal.ofReal (lam / 2 * (M * s)))
    (harm : ENNReal.ofReal (bs * s) ≤ armCost .round D z r 1 2) (htest : HTestAt D E z r (M * s) b') :
    ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ e ∧ wlen D w P q q₁ ≤ ENNReal.ofReal (lam / 2 * (M * s)) ∧ wlen D w P s₁ s₂ ≤ wlen D w P q q₁ ∧
      ENNReal.ofReal (Real.exp (-σ) * lam * (bs * s)) ≤ wlen D w P s₁ s₂ ∧ wdist E w U (P s₁) (P s₂) ≤ ENNReal.ofReal (Real.exp (2 * σ) * b') * wlen D w P s₁ s₂ := by
  have hc : ContinuousOn P (Icc u v) := NonposCharge.Proofs.isCurve_continuousOn hD hP.curve
  have hf : Continuous fun x : Space d => ‖x - z‖ := A7.continuous_gau .round z
  have hlo : 0 < Real.exp (-σ) * lam := by positivity
  have hup : 0 < Real.exp σ * lam := by positivity
  have hratio : Real.exp σ * lam / (Real.exp (-σ) * lam) = Real.exp (2 * σ) := by
    rw [mul_div_mul_right _ _ hlam.ne', ← Real.exp_sub]; ring_nf
  have he2 : Real.exp (2 * σ) ≤ 2 := by
    have h1 : Real.exp (2 * σ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  -- the first exit
  obtain ⟨q₁, hq₁, hq₁3, hbef⟩ := A7.exists_first_level hf (hc.mono (Icc_subset_Icc hq he)) (q := 3 * r) (show ‖P q - z‖ ≤ 3 * r by linarith) ⟨e, right_mem_Icc.2 hqe, hez⟩
  have hin : ∀ x ∈ Icc q q₁, ‖P x - z‖ ≤ 3 * r := fun x hx => by
    rcases hx.2.eq_or_lt with rfl | h
    exacts [hq₁3.le, (hbef x ⟨hx.1, h⟩).le]
  have hq₁v : q₁ ≤ v := hq₁.2.trans he
  -- the parent
  obtain ⟨a, c, ha, hac, hcq, ha2, hc3, hac', -⟩ := A7.exists_arm hf (hc.mono (Icc_subset_Icc hq hq₁v)) hq₁.1 (p := r / 2) (q := 3 * r) (by linarith) hqz hq₁3.ge
  have hau : u ≤ a := hq.trans ha
  have hcv : c ≤ v := hcq.trans hq₁v
  have hacb : ∀ x ∈ Icc a c, r / 2 ≤ ‖P x - z‖ ∧ ‖P x - z‖ ≤ 3 * r := fun x hx => by
    refine ⟨?_, hin x ⟨ha.trans hx.1, hx.2.trans hcq⟩⟩
    rcases hx.1.eq_or_lt with rfl | h1
    · exact ha2.ge
    rcases hx.2.eq_or_lt with rfl | h2
    · rw [hc3]; linarith
    · exact (hac' x ⟨h1, h2⟩).1.le
  -- the crossing in it
  obtain ⟨s₁, s₂, h1, h12, h2, hs1, hs2, hcr, -⟩ := A7.exists_arm hf (hc.mono (Icc_subset_Icc hau hcv)) hac.le (p := r * 1) (q := r * 2) (by linarith) (by rw [ha2]; linarith) (by rw [hc3]; linarith)
  have hpar : IsPath D P a c := A7.isPath_sub hP.toIsPath hau hac.le hcv
  have hwlo : ∀ x y, a ≤ x → x ≤ y → y ≤ c → ENNReal.ofReal (Real.exp (-σ) * lam) * D.len P x y ≤ wlen D w P x y := fun x y hx hxy hy =>
    A6.le_wlen (A7.isPath_sub hpar hx hxy hy) fun t ht => (hball _ (by linarith [(hacb t ⟨hx.trans ht.1, ht.2.trans hy⟩).2])).2.1
  set F : Set (Space d) := oband .round z r (1 / 4) 4 with hFdef
  have hFb : ∀ y ∈ F, ‖y - z‖ < 4 * r := fun y hy => by have : ‖y - z‖ < r * 4 := hy.2; linarith
  have hFU : F ⊆ U := fun y hy => (hball y (hFb y hy)).1
  have hwup : ∀ G : ExtMetric (Space d), ∀ x y, wdist G w U x y ≤ ENNReal.ofReal (Real.exp σ * lam) * intDist G F x y := fun G => wdist_upp hFU hup fun y hy => (hball y (hFb y hy)).2.2
  have hsubE : ∀ x y, u ≤ x → x ≤ y → y ≤ v → wlen D w P x y = wdist D w U (P x) (P y) := fun x y hx hxy hy => (A6.isMin_sub hD hw hpos hP hx hxy hy).eq
  have hmono : ∀ x y x' y', u ≤ x → x ≤ x' → x' ≤ y' → y' ≤ y → y ≤ v → wlen D w P x' y' ≤ wlen D w P x y := fun x y x' y' hx h1 h2 h3 hy =>
    A6.wlen_sub_le hD hw hpos (A7.isPath_sub hP.toIsPath hx (h1.trans (h2.trans h3)) hy) (hP.mapsTo.mono_left (Icc_subset_Icc hx hy)) h1 h2 h3
  have hl := hspan q₁ hq₁ fun x hx => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hin x hx]
  have hArm : IsArm .round D z r (1 / 2) 3 P a c := ⟨hpar, fun x hx => ⟨by have := (hacb x hx).1; change r * (1 / 2) ≤ ‖P x - z‖; linarith, by have := (hacb x hx).2; change ‖P x - z‖ ≤ r * 3; linarith⟩,
    Or.inl ⟨by change ‖P a - z‖ = _; rw [ha2]; ring, by change ‖P c - z‖ = _; rw [hc3]; ring⟩⟩
  have hQ : IsQGeo D F 2 P a c := ⟨hpar, fun x y hx hxy hy _ _ => by
    have h3 := (hwlo x y hx hxy hy).trans ((hsubE x y (hau.trans hx) hxy (hy.trans hcv)).le.trans (hwup D _ _))
    have h4 := le_of_mul_le hlo h3
    rw [hratio] at h4
    exact h4.trans (by gcongr)⟩
  have hcap : D.len P a c ≤ ENNReal.ofReal (M * s) := by
    have h3 : ENNReal.ofReal (Real.exp (-σ) * lam) * D.len P a c ≤ ENNReal.ofReal (lam / 2) * ENNReal.ofReal (M * s) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact (hwlo a c le_rfl hac.le le_rfl).trans ((hmono q q₁ a c hq ha hac.le hcq hq₁v).trans hl)
    refine (le_of_mul_le hlo h3).trans ?_
    refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
    rw [div_le_one hlo]
    have h5 : 1 / 2 ≤ Real.exp (-σ) := by linarith [Real.add_one_le_exp (-σ)]
    nlinarith
  have hCr : IsArm .round D z r 1 2 P s₁ s₂ := ⟨A7.isPath_sub hpar h1 h12.le h2, fun x hx => by
    change r * 1 ≤ ‖P x - z‖ ∧ ‖P x - z‖ ≤ r * 2
    rcases hx.1.eq_or_lt with rfl | g1
    · exact ⟨hs1.ge, by rw [hs1]; linarith⟩
    rcases hx.2.eq_or_lt with rfl | g2
    · exact ⟨by rw [hs2]; linarith, hs2.le⟩
    · exact ⟨(hcr x ⟨g1, g2⟩).1.le, (hcr x ⟨g1, g2⟩).2.le⟩, Or.inl ⟨hs1, hs2⟩⟩
  have hT := htest P a c hArm hQ hcap s₁ s₂ h1 h12.le h2 hCr
  have hlow := hwlo s₁ s₂ h1 h12.le h2
  refine ⟨q₁, s₁, s₂, ha.trans h1, h12.le, h2.trans hcq, hq₁.2, hl, hmono q q₁ s₁ s₂ hq (ha.trans h1) h12.le (h2.trans hcq) hq₁v, ?_, ?_⟩
  · refine le_trans ?_ hlow
    rw [ENNReal.ofReal_mul hlo.le]
    gcongr
    exact harm.trans (iInf₂_le_of_le P s₁ <| iInf₂_le_of_le s₂ hCr le_rfl)
  · have h3 : D.len P s₁ s₂ ≤ ENNReal.ofReal (Real.exp (-σ) * lam)⁻¹ * wlen D w P s₁ s₂ := by
      have := mul_le_mul_right hlow (ENNReal.ofReal (Real.exp (-σ) * lam)⁻¹)
      rwa [ofReal_cancel hlo] at this
    calc _ ≤ ENNReal.ofReal (Real.exp σ * lam) * intDist E F (P s₁) (P s₂) := hwup E _ _
      _ ≤ ENNReal.ofReal (Real.exp σ * lam) * (ENNReal.ofReal b' * (ENNReal.ofReal (Real.exp (-σ) * lam)⁻¹ * wlen D w P s₁ s₂)) := by gcongr; exact hT.trans (by gcongr)
      _ = ENNReal.ofReal (Real.exp σ * lam * (Real.exp (-σ) * lam)⁻¹) * ENNReal.ofReal b' * wlen D w P s₁ s₂ := by rw [ENNReal.ofReal_mul hup.le]; ring
      _ = _ := by rw [← div_eq_mul_inv, hratio, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### The minimizing path is a run for `StD6` -/

/-- the `w`-length of `P` up to a time -/
def wl (D : ExtMetric (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u q : ℝ) : ℝ := (wlen D w P u q).toReal

theorem wl_spec (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsMin D w U P u v) (q e : ℝ) (hq : u ≤ q) (hqe : q ≤ e) (he : e ≤ v) :
    wl D w P u q ≤ wl D w P u e ∧ wlen D w P q e = ENNReal.ofReal (wl D w P u e - wl D w P u q) := by
  have hf : ∀ x y, u ≤ x → x ≤ y → y ≤ v → wlen D w P x y ≠ ∞ := fun x y hx hxy hy => (A6.wlen_lt_top hD hw (A7.isPath_sub hP.toIsPath hx hxy hy) (hP.mapsTo.mono_left (Icc_subset_Icc hx hy))).ne
  have h1 := A6.wlen_add hD hw hpos hP.toIsPath hP.mapsTo le_rfl hq hqe he
  have h2 := hf u q le_rfl hq (hqe.trans he)
  have h3 := hf q e hq hqe he
  have h4 : wl D w P u e = wl D w P u q + (wlen D w P q e).toReal := by rw [wl, ← h1, ENNReal.toReal_add h2 h3]; rfl
  exact ⟨by rw [h4]; linarith [ENNReal.toReal_nonneg (a := wlen D w P q e)], by rw [h4, add_sub_cancel_left, ENNReal.ofReal_toReal h3]⟩

/-- **the whole minimizing path, as `StD6` asks for it** -/
theorem isSpanRun (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsMin D w U P u v) {lam C₄ s₀ A : ℝ} {n i : ℕ} {x : Space d} (hlam : 0 < lam) (hA : 0 < A)
    (hball : ∀ j ∈ Finset.Ioc (i - n / 3) i, ∀ y, ‖y - ctr s₀ A n j x‖ < 8 * Lvl.rad A j → y ∈ U ∧ lam / 2 ≤ w y ∧ w y ≤ 2 * lam)
    (hends : ∀ j ∈ Finset.Ioc (i - n / 3) i, 8 * Lvl.rad A j ≤ ‖P u - ctr s₀ A n j x‖ ∧ 8 * Lvl.rad A j ≤ ‖P v - ctr s₀ A n j x‖)
    (htot : 2 / lam * (wlen D w P u v).toReal ≤ Real.exp (C₄ * n)) :
    IsSpanRun D s₀ A C₄ 8 n i x P (fun q => 2 / lam * wl D w P u q) u v := by
  have hc : ContinuousOn P (Icc u v) := NonposCharge.Proofs.isCurve_continuousOn hD hP.curve
  have hr : ∀ j, 0 < Lvl.rad A j := fun j => zpow_pos hA _
  have hmono : MonotoneOn (fun q => 2 / lam * wl D w P u q) (Icc u v) := fun a ha b hb hab => mul_le_mul_of_nonneg_left (wl_spec hD hw hpos hP a b ha.1 hab hb.2).1 (by positivity)
  refine ⟨hP.curve.1, hc, hmono, hends, fun j hj => ?_, ?_⟩
  · have hb : ∀ y ∈ oband .round (ctr s₀ A n j x) (Lvl.rad A j) (11 / 2) 8, y ∈ U ∧ lam / 2 ≤ w y ∧ w y ≤ 2 * lam := fun y hy => hball j hj y (by have : ‖y - ctr s₀ A n j x‖ < Lvl.rad A j * 8 := hy.2; linarith)
    refine PJoin.isRun_of_isMin hP hc hlam (fun y hy => ?_) (wl_spec hD hw hpos hP) (fun q e hq hqe he => (A6.isMin_sub hD hw hpos hP hq hqe he).eq)
      (fun q e hq hqe he hm => A6.le_wlen (A7.isPath_sub hP.toIsPath hq hqe he) fun t ht => (hb _ (hm ht)).2.1) (wdist_upp (fun y hy => (hb y hy).1) (by positivity) fun y hy => (hb y hy).2.2)
    have h1 : Lvl.rad A j * 6 ≤ gau .round (y - ctr s₀ A n j x) ∧ gau .round (y - ctr s₀ A n j x) ≤ Lvl.rad A j * 7 := hy
    exact ⟨by linarith [hr j, h1.1], by linarith [hr j, h1.2]⟩
  · refine (rspan_le hP.curve.1 hmono _).trans (le_trans (le_of_eq ?_) htot)
    have h0 := A6.wlen_add hD hw hpos hP.toIsPath hP.mapsTo le_rfl le_rfl hP.curve.1 le_rfl
    have hf := (A6.wlen_lt_top hD hw hP.toIsPath hP.mapsTo).ne
    have h1 : wl D w P u u = 0 := by
      have h2 := (wl_spec hD hw hpos hP u v le_rfl hP.curve.1 le_rfl).2
      have h3 := (wl_spec hD hw hpos hP u v le_rfl hP.curve.1 le_rfl).1
      have h4 : wl D w P u v = wl D w P u v - wl D w P u u := by
        conv_lhs => rw [wl, h2]
        exact ENNReal.toReal_ofReal (by linarith)
      linarith
    rw [h1, mul_zero, sub_zero]; rfl

/-- a piece of the path in the ball costs at most the span -/
theorem wlen_le_span (hD : Reg D) (hw : ContinuousOn w U) (hpos : ∀ x ∈ U, 0 < w x) (hP : IsMin D w U P u v) {lam T : ℝ} (hlam : 0 < lam) {B : Set (Space d)}
    (h : rspan P (fun q => 2 / lam * wl D w P u q) u v B ≤ T) {q e : ℝ} (hq : u ≤ q) (hqe : q ≤ e) (he : e ≤ v) (hqB : P q ∈ B) (heB : P e ∈ B) : wlen D w P q e ≤ ENNReal.ofReal (lam / 2 * T) := by
  have hn : (visits P u v B).Nonempty := ⟨q, ⟨hq, hqe.trans he⟩, hqB⟩
  obtain ⟨h1, h2, h3⟩ := visits_bounds hn
  have h4 : sInf (visits P u v B) ≤ q := csInf_le ⟨u, fun _ h => h.1.1⟩ ⟨⟨hq, hqe.trans he⟩, hqB⟩
  have h5 : e ≤ sSup (visits P u v B) := le_csSup ⟨v, fun _ h => h.1.2⟩ ⟨⟨hq.trans hqe, he⟩, heB⟩
  rw [rspan, ite_eq_left hn] at h
  have m1 := (wl_spec hD hw hpos hP _ _ h1 h4 (hqe.trans he)).1
  have m2 := (wl_spec hD hw hpos hP _ _ (hq.trans hqe) h5 h3).1
  rw [(wl_spec hD hw hpos hP q e hq hqe he).2]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : 2 / lam * (wl D w P u e - wl D w P u q) ≤ T := by
    refine le_trans ?_ h
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ = lam / 2 * (2 / lam * (wl D w P u e - wl D w P u q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

end ChargeContinuity.P5
