import AllChargeCovariance.PlaneConjField

/-!
# Conjugating a lower semicontinuous metric of the plane

`conjMetric M (u, v) = M (ū, v̄)`: curves, lengths, internal metrics, Weyl scaling. Model: `SupercriticalConformalCovariance.Rotation.Metric`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
open LQGMetric SupercriticalLQGUniqueness

namespace AllChargeCovariance.Plane

/-- The metric `M(ū, v̄)`. -/
def conjMetric (M : LSCMetric) : LSCMetric :=
  ⟨fun p => M (cj p.1, cj p.2),
    ⟨fun _ => M.isExtMetric.1 _, fun _ _ h => Complex.conjCLE.injective (M.isExtMetric.2.1 _ _ h),
      fun _ _ => M.isExtMetric.2.2.1 _ _, fun _ _ _ => M.isExtMetric.2.2.2 _ _ _⟩,
    M.lowerSemicontinuous.comp (show Continuous fun p : ℂ × ℂ => (cj p.1, cj p.2) from
      (continuous_cj.comp continuous_fst).prodMk (continuous_cj.comp continuous_snd))⟩

theorem conjMetric_apply (M : LSCMetric) (p : ℂ × ℂ) : conjMetric M p = M (cj p.1, cj p.2) := rfl

private def conjPt (M : LSCMetric) : (conjMetric M).Space → M.Space := fun z => M.pt (cj (show ℂ from z))

private theorem isometry_conjPt (M : LSCMetric) : Isometry (conjPt M) := fun _ _ => rfl

private theorem conjPt_comp (M : LSCMetric) (P : ℝ → ℂ) :
    conjPt M ∘ ((conjMetric M).pt ∘ P) = M.pt ∘ fun t => cj (P t) := rfl

theorem isCurve_conjMetric_iff (M : LSCMetric) (P : ℝ → ℂ) (s t : ℝ) :
    (conjMetric M).IsCurve P s t ↔ M.IsCurve (fun v => cj (P v)) s t := by
  refine and_congr_right fun _ => ?_
  rw [(isometry_conjPt M).isEmbedding.continuousOn_iff, conjPt_comp]

theorem len_conjMetric (M : LSCMetric) (P : ℝ → ℂ) (s t : ℝ) :
    (conjMetric M).len P s t = M.len (fun v => cj (P v)) s t := by
  change eVariationOn _ _ = eVariationOn _ _
  rw [← conjPt_comp, SupercriticalLQGUniqueness.B2.WeakStrong.eVariationOn_comp_isometry (isometry_conjPt M)]

theorem hasUnitSpeedOn_conjMetric_iff (M : LSCMetric) (P : ℝ → ℂ) (s : Set ℝ) :
    HasUnitSpeedOn ((conjMetric M).pt ∘ P) s ↔ HasUnitSpeedOn (M.pt ∘ fun v => cj (P v)) s := by
  rw [← conjPt_comp, SupercriticalLQGUniqueness.B2.WeakStrong.hasUnitSpeedOn_comp_isometry_iff (isometry_conjPt M)]

theorem conjMetric_conjMetric (M : LSCMetric) : conjMetric (conjMetric M) = M := by
  apply Subtype.ext
  funext p
  change M (cj (cj p.1), cj (cj p.2)) = M p
  rw [cj_cj, cj_cj]

theorem isLengthSpace_conjMetric {M : LSCMetric} (hM : M.IsLengthSpace) : (conjMetric M).IsLengthSpace := by
  intro x y hxy ε hε
  obtain ⟨Q, s, t, hQ, hQs, hQt, hlen⟩ := hM (cj x) (cj y) hxy ε hε
  refine ⟨fun v => cj (Q v), s, t, ?_, by simp only [hQs, cj_cj], by simp only [hQt, cj_cj], ?_⟩
  · rw [isCurve_conjMetric_iff]; simpa only [cj_cj] using hQ
  · rw [len_conjMetric]; simpa only [cj_cj, conjMetric_apply] using hlen

private theorem internal_conjMetric_le (M : LSCMetric) (Y Y' : Set ℂ) (hY : ∀ z, cj z ∈ Y' ↔ z ∈ Y) (p : Y × Y) :
    M.internal Y' (⟨cj p.1.1, (hY _).2 p.1.2⟩, ⟨cj p.2.1, (hY _).2 p.2.2⟩) ≤ (conjMetric M).internal Y p := by
  refine le_iInf fun P => le_iInf fun s => le_iInf fun t => le_iInf fun hP => le_iInf fun hPY => le_iInf fun hPs =>
    le_iInf fun hPt => ?_
  rw [len_conjMetric]
  exact iInf_le_of_le (fun v => cj (P v)) <| iInf_le_of_le s <| iInf_le_of_le t <|
    iInf_le_of_le ((isCurve_conjMetric_iff M P s t).1 hP) <| iInf_le_of_le (fun v hv => (hY _).2 (hPY v hv)) <|
    iInf_le_of_le (by simp only [hPs]) <| iInf_le_of_le (by simp only [hPt]) le_rfl

/-- Internal distances under conjugation. -/
theorem internal_conjMetric (M : LSCMetric) (Y Y' : Set ℂ) (hY : ∀ z, cj z ∈ Y' ↔ z ∈ Y) (p : Y × Y) :
    (conjMetric M).internal Y p = M.internal Y' (⟨cj p.1.1, (hY _).2 p.1.2⟩, ⟨cj p.2.1, (hY _).2 p.2.2⟩) := by
  refine le_antisymm ?_ (internal_conjMetric_le M Y Y' hY p)
  have hY' : ∀ z, cj z ∈ Y ↔ z ∈ Y' := fun z => by rw [← hY, cj_cj]
  have h := internal_conjMetric_le (conjMetric M) Y' Y hY' (⟨cj p.1.1, (hY _).2 p.1.2⟩, ⟨cj p.2.1, (hY _).2 p.2.2⟩)
  rw [conjMetric_conjMetric] at h
  simpa only [cj_cj, Subtype.coe_eta, Prod.mk.eta] using h

/-- Weyl scaling on a set commutes with conjugation (one inequality). -/
theorem weylScaleOn_conjMetric_le (ξ : ℝ) (M : LSCMetric) {Y Y' : Set ℂ} (hY : ∀ z, cj z ∈ Y' ↔ z ∈ Y) (f : C(Y, ℝ))
    (g : C(Y', ℝ)) (hfg : ∀ z (hz : z ∈ Y), g ⟨cj z, (hY z).2 hz⟩ = f ⟨z, hz⟩) (p : Y × Y) :
    SupercriticalConformalCovariance.weylScaleOn ξ g M (⟨cj p.1.1, (hY _).2 p.1.2⟩, ⟨cj p.2.1, (hY _).2 p.2.2⟩) ≤
      SupercriticalConformalCovariance.weylScaleOn ξ f (conjMetric M) p := by
  refine le_iInf fun P => le_iInf fun L => le_iInf fun hP => le_iInf fun hu => le_iInf fun hPs => le_iInf fun hPt => ?_
  refine iInf_le_of_le (fun t => ⟨cj (P t), (hY _).2 (P t).2⟩) <| iInf_le_of_le L <|
    iInf_le_of_le ((isCurve_conjMetric_iff M _ 0 L).1 hP) <| iInf_le_of_le ((hasUnitSpeedOn_conjMetric_iff M _ _).1 hu) <|
    iInf_le_of_le (by simp only [hPs]) <| iInf_le_of_le (by simp only [hPt]) (le_of_eq ?_)
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  beta_reduce
  rw [hfg]

/-- Weyl scaling on a set commutes with conjugation. -/
theorem weylScaleOn_conjMetric (ξ : ℝ) (M : LSCMetric) {Y Y' : Set ℂ} (hY : ∀ z, cj z ∈ Y' ↔ z ∈ Y) (f : C(Y, ℝ))
    (g : C(Y', ℝ)) (hfg : ∀ z (hz : z ∈ Y), g ⟨cj z, (hY z).2 hz⟩ = f ⟨z, hz⟩) (p : Y × Y) :
    SupercriticalConformalCovariance.weylScaleOn ξ f (conjMetric M) p =
      SupercriticalConformalCovariance.weylScaleOn ξ g M (⟨cj p.1.1, (hY _).2 p.1.2⟩, ⟨cj p.2.1, (hY _).2 p.2.2⟩) := by
  refine le_antisymm ?_ (weylScaleOn_conjMetric_le ξ M hY f g hfg p)
  have hY' : ∀ z, cj z ∈ Y ↔ z ∈ Y' := fun z => by rw [← hY, cj_cj]
  have h := weylScaleOn_conjMetric_le ξ (conjMetric M) hY' g f
    (fun z hz => by rw [← hfg]; congr 1; exact Subtype.ext (cj_cj z))
    (⟨cj p.1.1, (hY _).2 p.1.2⟩, ⟨cj p.2.1, (hY _).2 p.2.2⟩)
  rw [conjMetric_conjMetric] at h
  simpa only [cj_cj, Subtype.coe_eta, Prod.mk.eta] using h

private theorem weylScale_conjMetric_le (ξ : ℝ) (M : LSCMetric) {f g : C(ℂ, ℝ)} (hfg : ∀ z, g (cj z) = f z) (p : ℂ × ℂ) :
    weylScale ξ g M (cj p.1, cj p.2) ≤ weylScale ξ f (conjMetric M) p := by
  refine le_iInf fun P => le_iInf fun L => le_iInf fun hP => le_iInf fun hu => le_iInf fun hPs => le_iInf fun hPt => ?_
  refine iInf_le_of_le (fun t => cj (P t)) <| iInf_le_of_le L <|
    iInf_le_of_le ((isCurve_conjMetric_iff M P 0 L).1 hP) <| iInf_le_of_le ((hasUnitSpeedOn_conjMetric_iff M P _).1 hu) <|
    iInf_le_of_le (by simp only [hPs]) <| iInf_le_of_le (by simp only [hPt]) (le_of_eq ?_)
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  beta_reduce
  rw [hfg]

theorem weylScale_conjMetric (ξ : ℝ) (M : LSCMetric) {f g : C(ℂ, ℝ)} (hfg : ∀ z, g (cj z) = f z) (p : ℂ × ℂ) :
    weylScale ξ f (conjMetric M) p = weylScale ξ g M (cj p.1, cj p.2) := by
  refine le_antisymm ?_ (weylScale_conjMetric_le ξ M hfg p)
  have h := weylScale_conjMetric_le ξ (conjMetric M) (f := g) (g := f) (fun z => by rw [← hfg, cj_cj]) (cj p.1, cj p.2)
  rw [conjMetric_conjMetric] at h
  simpa only [cj_cj, Prod.mk.eta] using h

private def pairConj : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) := Complex.conjCLE.toHomeomorph.prodCongr Complex.conjCLE.toHomeomorph

theorem measurable_conjMetric : Measurable conjMetric := by
  have hc : Continuous conjMetric := by
    rw [LSCMetric.isInducing_toLSCFun.continuous_iff]
    have e : (LSCMetric.toLSCFun ∘ conjMetric) =
        SupercriticalLQGUniqueness.B2.WeakStrong.lscPull pairConj ∘ LSCMetric.toLSCFun := rfl
    rw [e]
    exact (SupercriticalLQGUniqueness.B2.WeakStrong.continuous_lscPull _).comp LSCMetric.isInducing_toLSCFun.continuous
  exact hc.measurable

end AllChargeCovariance.Plane
