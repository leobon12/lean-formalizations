import AlmostSureLFPP.SqcStrip
import AlmostSureLFPP.LocMain
import AlmostSureLFPP.LczReg
import AlmostSureLFPP.OrtCurve
import NonposCharge.Proofs.S09LocPath

/-!
# D4, second part: one realization

`tendsto_square`: if the path metrics `T_n` of `φ_n` converge to `D` in the setting `Lim` of J19 with `C = 1`, and `D` has the strip property, then the crossing costs of `[0,1]²` converge.
* Lower bound: limits of curves in the compact square (J19b).
* Upper bound: a `T_n`-partner of the strip curve (J19a) stays in the open strip; the part between the lines `x₀ = 0` and `x₀ = 1` is a crossing of the closed square.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Sqc

/-! ### The square and the crossing cost -/

theorem isCompact_Sq : IsCompact Sq := by
  have h : Sq = cbox (!₂[(1 / 2 : ℝ), 1 / 2] : Space 2) (1 / 2) := by
    ext z
    refine forall_congr' fun i => ?_
    have : (!₂[(1 / 2 : ℝ), 1 / 2] : Space 2) i = 1 / 2 := by fin_cases i <;> rfl
    rw [this, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h]; exact HigherDimLQGMetric.DGZ.isCompact_cbox _ _

theorem convex_Sq : Convex ℝ Sq := fun x hx y hy s t hs ht hst i => by
  have := convex_Icc (0 : ℝ) 1 (hx i) (hy i) hs ht hst
  simpa using this

theorem mem_Sq {z : Space 2} : z ∈ Sq ↔ z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1 := Fin.forall_fin_two

/-- in the closed square the piecewise `C¹` paths and the curves of the path metric give the same distances -/
theorem wdi_eq (ψ : ℝ) (φ : C(Space 2, ℝ)) {x y : Space 2} (hx : x ∈ Sq) (hy : y ∈ Sq) : weightedDistanceIn ψ φ Sq x y = AllChargeCovariance.intDist (pathMet ψ φ) Sq x y := by
  have h1 := S04.weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex ψ φ isCompact_Sq convex_Sq x y
  exact h1.trans (NonposCharge.Proofs.intDist_pathMet ψ φ hx hy).symm

theorem square_eq (ψ : ℝ) (φ : C(Space 2, ℝ)) : squareCrossing (weightedDistanceIn ψ φ) = squareCrossing (AllChargeCovariance.intDist (pathMet ψ φ)) := by
  refine iInf_congr fun x => iInf_congr fun hx => iInf_congr fun y => iInf_congr fun hy => wdi_eq ψ φ ?_ ?_
  · exact mem_Sq.2 ⟨by rw [hx.1]; exact ⟨le_rfl, zero_le_one⟩, hx.2⟩
  · exact mem_Sq.2 ⟨by rw [hy.1]; exact ⟨zero_le_one, le_rfl⟩, hy.2⟩

/-- a crossing curve in the square bounds the crossing cost -/
theorem square_le {D : ExtMetric (Space 2)} {P : ℝ → Space 2} {a b : ℝ} (hP : D.IsCurve P a b) (hS : MapsTo P (Icc a b) Sq) (ha : P a 0 = 0) (hb : P b 0 = 1) : squareCrossing (AllChargeCovariance.intDist D) ≤ D.len P a b :=
  (iInf₂_le_of_le (P a) ⟨ha, (mem_Sq.1 (hS (left_mem_Icc.2 hP.1))).2⟩ (iInf₂_le (P b) ⟨hb, (mem_Sq.1 (hS (right_mem_Icc.2 hP.1))).2⟩)).trans (AllChargeCovariance.Plane.intDist_le_len D hP hS)

/-- an almost optimal crossing curve -/
theorem exists_square_curve {D : ExtMetric (Space 2)} {c : ℝ≥0∞} (h : squareCrossing (AllChargeCovariance.intDist D) < c) : ∃ P : ℝ → Space 2, FinCurve D Sq P 0 1 ∧ P 0 0 = 0 ∧ P 1 0 = 1 ∧ D.len P 0 1 < c := by
  by_contra hcon
  push Not at hcon
  refine h.not_ge (le_iInf₂ fun x hx => le_iInf₂ fun y hy => AllChargeCovariance.Plane.le_intDist D fun P hP hS h0 h1 hL => ?_)
  exact hcon P ⟨hP, hL, hS⟩ (by rw [h0]; exact hx.1) (by rw [h1]; exact hy.1)

/-! ### The two bounds -/

variable {ψ : ℝ} {f : ℕ → C(Space 2, ℝ)} {D : LSCMetric (Space 2)} {φ : ℕ → C(Space 2, ℝ)}

/-- **Lower bound** -/
theorem lower (h : Lim ψ 1 f D φ) : squareCrossing (AllChargeCovariance.intDist D.toExtMetric) ≤ liminf (fun n => squareCrossing (AllChargeCovariance.intDist (pathMet ψ (φ n)))) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  obtain ⟨s, hs, hsc⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)
  choose P hP h0 h1 hl using fun n => exists_square_curve (hsc n)
  obtain ⟨t, Q, a', b', -, hQ, hQl, ha, hb, -⟩ := Loc.main_b 2 le_rfl ψ 1 f D (fun n => φ (s n)) (Lcz.sub h hs.tendsto_atTop) Sq isCompact_Sq P (fun _ => 0) (fun _ => 1) (fun _ => c.toReal) c.toReal tendsto_const_nhds
    fun n => ⟨hP n, by rw [ENNReal.ofReal_toReal hc']; exact (hl n).le⟩
  rw [one_mul, ENNReal.ofReal_toReal hc'] at hQl
  have hcoord : Continuous fun z : Space 2 => z 0 := by fun_prop
  refine (square_le hQ.curve hQ.mapsTo ?_ ?_).trans hQl
  · refine tendsto_nhds_unique ((hcoord.tendsto _).comp ha) ?_
    exact tendsto_const_nhds.congr fun k => (h0 (t k)).symm
  · refine tendsto_nhds_unique ((hcoord.tendsto _).comp hb) ?_
    exact tendsto_const_nhds.congr fun k => (h1 (t k)).symm

/-- the trimming: a curve in the open strip from `x₀ ≤ 0` to `x₀ ≥ 1` contains a crossing of the closed square -/
theorem trim (φ : C(Space 2, ℝ)) {P : ℝ → Space 2} {a b : ℝ} (hP : (pathMet ψ φ).IsCurve P a b) (ha : P a 0 ≤ 0) (hb : 1 ≤ P b 0) (hs : ∀ t ∈ Icc a b, 0 ≤ P t 1 ∧ P t 1 ≤ 1) :
    squareCrossing (AllChargeCovariance.intDist (pathMet ψ φ)) ≤ (pathMet ψ φ).len P a b := by
  have hc := ((NonposCharge.Proofs.pathMet_isCurve_iff ψ φ P a b).1 hP).2
  have hcoord : Continuous fun z : Space 2 => z 0 := by fun_prop
  obtain ⟨u, v, hau, huv, hvb, hu, hv, hm⟩ := Ort.exists_crossing (g := fun t => P t 0) (hcoord.comp_continuousOn hc) hP.1 zero_lt_one ha hb
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  refine (square_le (P := P) (a := u) (b := v) ⟨huv.le, hP.2.mono hsub⟩ (fun t ht => mem_Sq.2 ⟨hm t ht, hs t (hsub ht)⟩) hu hv).trans ?_
  exact LQGMetric.MetricGeometry.curveLength_mono (P := (pathMet ψ φ).pt ∘ P) hau hvb

/-- **Upper bound** -/
theorem upper (h : Lim ψ 1 f D φ) (hD : Strip D.toExtMetric) : limsup (fun n => squareCrossing (AllChargeCovariance.intDist (pathMet ψ (φ n)))) atTop ≤ squareCrossing (AllChargeCovariance.intDist D.toExtMetric) := by
  rcases eq_or_ne (squareCrossing (AllChargeCovariance.intDist D.toExtMetric)) ∞ with hZ | hZ
  · rw [hZ]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ) < η / 2 := by have : (0 : ℝ) < η := hη; positivity
  obtain ⟨G, a, b, hG, ha, hb, hs, hl⟩ := hD hZ (η / 2) hη'
  have hfin : D.toExtMetric.len G a b ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hZ, ENNReal.ofReal_ne_top⟩) hl
  have hGc : ContinuousOn G (Icc a b) := h.cont G a b hG hfin
  have hne : (Icc a b).Nonempty := nonempty_Icc.2 hG.1
  have hc1 : Continuous fun z : Space 2 => z 1 := by fun_prop
  -- the distance of the curve from the two sides of the strip
  obtain ⟨t₁, ht₁, hm₁⟩ := isCompact_Icc.exists_isMinOn hne (hc1.comp_continuousOn hGc)
  obtain ⟨t₂, ht₂, hm₂⟩ := isCompact_Icc.exists_isMaxOn hne (hc1.comp_continuousOn hGc)
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ G t₁ 1 ∧ ρ ≤ 1 - G t₂ 1 ∧ ρ ≤ -(G a 0) ∧ ρ ≤ G b 0 - 1 :=
    ⟨min (min (G t₁ 1) (1 - G t₂ 1)) (min (-(G a 0)) (G b 0 - 1)), by
      have h1 := (hs t₁ ht₁).1; have h2 := (hs t₂ ht₂).2
      exact lt_min (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hρ1, hρ2, hρ3, hρ4⟩ := hρ'
  have hev := Loc.main_a 2 le_rfl ψ 1 f D φ h G a b ρ (η / 2) hρ hη' ⟨hG, hfin, mapsTo_univ _ _⟩
  refine limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn => ?_)
  obtain ⟨P, a', b', hP, h0, h1, h2, h3⟩ := hn
  refine (trim (φ n) hP ?_ ?_ fun t ht => ?_).trans (h3.trans ?_)
  · have := (abs_le.1 (h0 0)).2; linarith
  · have := (abs_le.1 (h1 0)).1; linarith
  · obtain ⟨_, ⟨u, hu, rfl⟩, hy⟩ := h2 (mem_image_of_mem P ht)
    have h4 := abs_le.1 (hy 1)
    have h5 : G t₁ 1 ≤ G u 1 := hm₁ hu
    have h6 : G u 1 ≤ G t₂ 1 := hm₂ hu
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · rw [ENNReal.ofReal_one, one_mul]
    refine (add_le_add_left hl _).trans (le_of_eq ?_)
    rw [add_assoc, ← ENNReal.ofReal_add hη'.le hη'.le, add_halves, ENNReal.ofReal_coe_nnreal]

/-- **one realization**: the crossing costs of the square converge -/
theorem tendsto_square (h : Lim ψ 1 f D φ) (hD : Strip D.toExtMetric) :
    Tendsto (fun n => squareCrossing (weightedDistanceIn ψ (φ n))) atTop (𝓝 (squareCrossing (AllChargeCovariance.intDist D.toExtMetric))) := by
  simp only [square_eq]
  exact tendsto_of_le_liminf_of_limsup_le (lower h) (upper h hD)

/-- the crossing cost of the normalized field -/
theorem square_nfld {a : ℝ} (hψ : 0 < ψ) (ha : 0 < a) (φ : C(Space 2, ℝ)) : squareCrossing (weightedDistanceIn ψ (nfld ψ a φ)) = ENNReal.ofReal a⁻¹ * squareCrossing (weightedDistanceIn ψ φ) := by
  have h0 : ENNReal.ofReal a⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 ha)).ne'
  have h1 : Real.exp (ψ * -(Real.log a / ψ)) = a⁻¹ := by rw [mul_neg, mul_div_cancel₀ _ hψ.ne', Real.exp_neg, Real.exp_log ha]
  have h2 : ∀ (U : Set (Space 2)) (x y : Space 2), weightedDistanceIn ψ (nfld ψ a φ) U x y = ENNReal.ofReal a⁻¹ * weightedDistanceIn ψ φ U x y := fun U x y => by
    have h := PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ φ.continuous (-(Real.log a / ψ)) U x y
    rw [h1] at h; exact h
  unfold squareCrossing
  simp only [h2, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]

end AlmostSureLFPP.Sqc
