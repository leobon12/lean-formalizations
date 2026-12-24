import AlmostSureLFPP.NzrMetric
import AlmostSureLFPP.SkelD2
import SupercriticalLQGUniqueness.B2.Median.Convergence
import SupercriticalLQGUniqueness.B2.Strong.WeakOfStrong

/-!
# D4, first part: a crossing of the open strip which is almost optimal

`ae_strip`: almost surely, if the crossing cost `Z` of `[0,1]²` for `D_h` is finite, then for every `η > 0` a `D_h`-curve in the OPEN strip `0 < x₁ < 1` goes from `x₀ < 0` to `x₀ > 1`, of length `≤ Z + η`.
This is the planar theorem `exists_strip_curve_of_surgery` (`SideRemovable`, `GoodLoops`). Its hypothesis `IsPfeWeakMetric` holds for every strong metric (`pfe_of_strong`), so uniqueness of the metric is not used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (IsNormalizedLGF)
open LQGMetric (DistC)
open SupercriticalLQGUniqueness (IsStrongLQGMetric IsNormalizedWholePlaneGFF)
open SupercriticalLQGUniqueness.B2 (Iface.IsPfeWeakMetric)
open SupercriticalLQGUniqueness.B2.Median
open scoped ENNReal

namespace AlmostSureLFPP.Sqc

/-- **a strong metric satisfies the axioms of Pfeffer**, with the scale constants `c_r = r^{ξQ}` -/
theorem pfe_of_strong {ξ : Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hS : IsStrongLQGMetric ξ Q D) : ∃ c : Ioi (0 : ℝ) → Ioi (0 : ℝ), Iface.IsPfeWeakMetric ξ D c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := SupercriticalLQGUniqueness.B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric hS
  set e : ℝ := (ξ : ℝ) * Q with he
  refine ⟨fun r => ⟨(r : ℝ) ^ e, Real.rpow_pos_of_pos r.2 _⟩, h1, h2, h3, h4, h5, ⟨|e| + 2, by linarith [abs_nonneg e], fun δ r hr => ?_⟩, ?_⟩
  · have hδ : (0 : ℝ) < δ := δ.2.1
    have hr' : (0 : ℝ) < r := Rat.cast_pos.2 hr
    have e1 : ((δ : ℝ) * r) ^ e / (r : ℝ) ^ e = (δ : ℝ) ^ e := by
      rw [Real.mul_rpow hδ.le hr'.le, mul_div_assoc, div_self (Real.rpow_pos_of_pos hr' _).ne', mul_one]
    have hΛ : (1 : ℝ) ≤ |e| + 2 := by linarith [abs_nonneg e]
    change (|e| + 2)⁻¹ * (δ : ℝ) ^ (|e| + 2) ≤ ((δ : ℝ) * r) ^ e / (r : ℝ) ^ e ∧ ((δ : ℝ) * r) ^ e / (r : ℝ) ^ e ≤ (|e| + 2) * (δ : ℝ) ^ (-(|e| + 2))
    rw [e1]
    constructor
    · refine (mul_le_of_le_one_left (Real.rpow_pos_of_pos hδ _).le (inv_le_one_of_one_le₀ hΛ)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hδ δ.2.2.le (by linarith [le_abs_self e])
    · refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_pos_of_pos hδ _).le hΛ)
      exact Real.rpow_le_rpow_of_exponent_ge hδ δ.2.2.le (by linarith [neg_abs_le e])
  · intro Ω _ P _ h hh a ha A
    have e2 : ∀ r : Ioi (0 : ℝ), ((r : ℝ) ^ e)⁻¹ = (r : ℝ) ^ (-((ξ : ℝ) * Q)) := fun r => (Real.rpow_neg r.2.le _).symm
    simp only [e2]
    exact h6 P h hh a ha A

/-! ### The strip property -/

/-- the closed unit square -/
def Sq : Set (Space 2) := {z | ∀ i, z i ∈ Icc (0 : ℝ) 1}

/-- a `D`-curve in the open strip which crosses the square and has length `≤ Z + η`, for every `η > 0`, if the crossing cost `Z` of the square is finite -/
def Strip (D : ExtMetric (Space 2)) : Prop :=
  squareCrossing (AllChargeCovariance.intDist D) ≠ ∞ → ∀ η : ℝ, 0 < η → ∃ (G : ℝ → Space 2) (a b : ℝ), D.IsCurve G a b ∧ G a 0 < 0 ∧ 1 < G b 0 ∧ (∀ t ∈ Icc a b, 0 < G t 1 ∧ G t 1 < 1) ∧
    D.len G a b ≤ squareCrossing (AllChargeCovariance.intDist D) + ENNReal.ofReal η

/-- the same for a metric on `ℂ` -/
def StripC (d : SupercriticalLQGUniqueness.LSCMetric) : Prop :=
  crossingInf d ≠ ∞ → ∀ η : ℝ, 0 < η → ∃ (G : ℝ → ℂ) (a b : ℝ), d.IsCurve G a b ∧ (G a).re < 0 ∧ 1 < (G b).re ∧ (∀ t ∈ Icc a b, 0 < (G t).im ∧ (G t).im < 1) ∧ d.len G a b ≤ crossingInf d + ENNReal.ofReal η

theorem iso_zero (z : ℂ) : planeIso z 0 = z.re := rfl
theorem iso_one (z : ℂ) : planeIso z 1 = z.im := rfl
theorem symm_re (x : Space 2) : (planeIso.symm x).re = x 0 := by rw [← iso_zero, planeIso.apply_symm_apply]
theorem symm_im (x : Space 2) : (planeIso.symm x).im = x 1 := by rw [← iso_one, planeIso.apply_symm_apply]

theorem isCurve_ofPlane {D : DistC → SupercriticalLQGUniqueness.LSCMetric} {g : Distribution 2} {P : ℝ → Space 2} {a b : ℝ} : (ofPlane D g).toExtMetric.IsCurve P a b ↔ (D (toPlane g)).IsCurve (fun t => planeIso.symm (P t)) a b := by
  let e : (ofPlane D g).toExtMetric.Space → (D (toPlane g)).Space := planeIso.symm
  let e' : (D (toPlane g)).Space → (ofPlane D g).toExtMetric.Space := planeIso
  have he : Isometry e := fun a b => rfl
  have hee : ∀ z, e (e' z) = z := planeIso.symm_apply_apply
  have he' : Isometry e' := fun a b => by rw [← he.edist_eq, hee, hee]
  refine ⟨fun h => ⟨h.1, he.continuous.comp_continuousOn h.2⟩, fun h => ⟨h.1, ?_⟩⟩
  refine (he'.continuous.comp_continuousOn h.2).congr fun t _ => ?_
  exact (planeIso.apply_symm_apply (P t)).symm

theorem crossingInf_le (D : DistC → SupercriticalLQGUniqueness.LSCMetric) (g : Distribution 2) :
    crossingInf (D (toPlane g)) ≤ squareCrossing (AllChargeCovariance.intDist (ofPlane D g).toExtMetric) := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => AllChargeCovariance.Plane.le_intDist _ fun P hP hS h0 h1 _ => ?_
  have hx0 : (planeIso.symm (P 0)).re = 0 := by rw [symm_re, h0, hx.1]
  have hy0 : (planeIso.symm (P 1)).re = 1 := by rw [symm_re, h1, hy.1]
  refine compactPathInf_le_of_curve _ _ _ _ (fun t => planeIso.symm (P t)) 0 1 (isCurve_ofPlane.1 hP) (fun t ht => ?_) ⟨hx0, ?_⟩ ⟨hy0, ?_⟩
  · have h2 := hS ht 0
    have h3 := hS ht 1
    exact ⟨(symm_re _).symm ▸ h2.1, (symm_re _).symm ▸ h2.2, (symm_im _).symm ▸ h3.1, (symm_im _).symm ▸ h3.2⟩
  · rw [symm_im, h0]; exact hx.2
  · rw [symm_im, h1]; exact hy.2

theorem strip_of_plane {D : DistC → SupercriticalLQGUniqueness.LSCMetric} {g : Distribution 2} (h : StripC (D (toPlane g))) : Strip (ofPlane D g).toExtMetric := by
  intro hZ η hη
  have hle := crossingInf_le D g
  obtain ⟨G, a, b, hG, ha, hb, hs, hl⟩ := h (ne_top_of_le_ne_top hZ hle) η hη
  have e : (fun t => planeIso.symm (planeIso (G t))) = G := funext fun t => planeIso.symm_apply_apply _
  refine ⟨fun t => planeIso (G t), a, b, ?_, ha, hb, hs, ?_⟩
  · have : (D (toPlane g)).IsCurve (fun t => planeIso.symm (planeIso (G t))) a b := by rw [e]; exact hG
    exact isCurve_ofPlane.2 this
  · have h1 : (ofPlane D g).toExtMetric.len (fun t => planeIso (G t)) a b = (D (toPlane g)).len (fun t => planeIso.symm (planeIso (G t))) a b := rfl
    rw [h1, e]
    exact hl.trans (add_le_add_left hle _)

/-- the strip property does not see a constant factor -/
theorem stripC_scale {d e : SupercriticalLQGUniqueness.LSCMetric} {C : ℝ} (hC : 0 < C) (h : ∀ x y : ℂ, e (x, y) = ENNReal.ofReal C * d (x, y)) (he : StripC e) : StripC d := by
  intro hZ η hη
  have h1 : crossingInf e = ENNReal.ofReal C * crossingInf d := crossingInf_eq_mul_of_dist_scale d e C hC h
  have h0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  obtain ⟨G, a, b, hG, ha, hb, hs, hl⟩ := he (by rw [h1]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ) (C * η) (by positivity)
  have hk : ∀ s t : ℝ, edist (d.pt (G s)) (d.pt (G t)) = ENNReal.ofReal C⁻¹ * edist (e.pt (G s)) (e.pt (G t)) := fun s t => by
    change d (G s, G t) = _ * e (G s, G t)
    rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one, one_mul]
  refine ⟨G, a, b, ⟨hG.1, ?_⟩, ha, hb, hs, ?_⟩
  · let i : e.Space → d.Space := fun z => z
    have hi : LipschitzWith (Real.toNNReal C⁻¹) i := fun x y => by
      change d (x, y) ≤ ENNReal.ofReal C⁻¹ * e (x, y)
      rw [show e (x, y) = _ from h x y, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one, one_mul]
    exact hi.continuous.comp_continuousOn hG.2
  · have h2 : e.len G a b = ENNReal.ofReal C * d.len G a b := by
      have h3 : ∀ s t : ℝ, edist (e.pt (G s)) (e.pt (G t)) = ENNReal.ofReal C * edist (d.pt (G s)) (d.pt (G t)) := fun s t => h _ _
      unfold SupercriticalLQGUniqueness.LSCMetric.len eVariationOn
      simp only [Function.comp_apply, h3, ← Finset.mul_sum, ENNReal.mul_iSup]
    rw [h1, h2, ENNReal.ofReal_mul hC.le, ← mul_add, ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top] at hl
    exact hl

/-- **the strip property of `D_h`, almost surely** -/
theorem ae_strip {ψ q : ℝ} {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, Strip (D (h ω)).toExtMetric := by
  cases hD with
  | higher _ hd _ => omega
  | plane hψ hD =>
    rename_i D
    obtain ⟨c, hw⟩ := pfe_of_strong hD
    have hg := ST.isWholePlaneGFF_toPlane hh.1
    let k : Ω → ℝ := fun ω => -LQGMetric.circleAvg (toPlane (h ω)) 1 0
    have hk : Measurable k := ((LQGMetric.measurable_circleAvg_left 1 0).comp hg.measurable).neg
    have hn : IsNormalizedWholePlaneGFF (fun ω => LQGMetric.addConst (toPlane (h ω)) (k ω)) P := by
      refine ⟨hg.addConst hk, ?_⟩
      filter_upwards [SupercriticalLQGUniqueness.Uniqueness.Toolkit.AnnulusIteration.ae_isCircleAverage_circleAvg hg ⟨1, Set.mem_Ioi.mpr one_pos⟩ 0] with ω hω
      have h1 := SupercriticalLQGUniqueness.Uniqueness.EndSaving.Scaling.isCircleAverage_addConst _ _ _ _ (k ω) hω
      rwa [show LQGMetric.circleAvg (toPlane (h ω)) ((⟨1, Set.mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)) : ℝ) 0 + k ω = 0 from add_neg_cancel _] at h1
    obtain ⟨u₀, hu₀, hR⟩ := exists_ae_sideRemovable ⟨ψ, hψ⟩ D c hw P _ hn
    filter_upwards [hR, ae_goodLoops ⟨ψ, hψ⟩ D c hw P _ hn, ae_addConst_eq_mul_of_pfe P _ (ST.isGFFPlusCont_toPlane hh) ⟨ψ, hψ⟩ D c hw k] with ω h1 h2 h3
    refine strip_of_plane (stripC_scale (Real.exp_pos (ψ * k ω)) (fun x y => h3 (x, y)) fun hZ η hη => ?_)
    obtain ⟨G, a, b, hG, ha, hb, hs, hl⟩ := exists_strip_curve_of_surgery _ u₀ hu₀ h1 h2 hZ η hη
    exact ⟨G, a, b, hG, ha, hb, fun t ht => ⟨(hs t ht).1, (hs t ht).2.1⟩, hl⟩

end AlmostSureLFPP.Sqc
