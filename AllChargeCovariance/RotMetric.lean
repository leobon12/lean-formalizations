import NonposCharge.Defs.Metric

/-!
# Metrics under linear isometries of `ℝ^d`

`pullM B M (x, y) = M (B x, B y)`: internal distances, length metrics, the Weyl action, Borel dependence on `M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace AllChargeCovariance.Rot

variable {d : ℕ}

/-- The metric `M(Bx, By)`. -/
def pullE (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) : ExtMetric (Space d) :=
  ⟨fun p => M (B p.1, B p.2), fun _ => M.self _, fun _ _ h => B.injective ((M.eq_zero_iff _ _).1 h), fun _ _ => M.comm _ _, fun _ _ _ => M.triangle _ _ _⟩

/-- The same for lower semicontinuous metrics. -/
def pullM (B : Space d ≃ₗᵢ[ℝ] Space d) (M : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨fun p => M (B p.1, B p.2), (pullE B M.toExtMetric).isExtMetric,
    M.lowerSemicontinuous.comp ((B.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd))⟩

theorem pullM_apply (B : Space d ≃ₗᵢ[ℝ] Space d) (M : LSCMetric (Space d)) (x y : Space d) : pullM B M (x, y) = M (B x, B y) := rfl

theorem toExtMetric_pullM (B : Space d ≃ₗᵢ[ℝ] Space d) (M : LSCMetric (Space d)) : (pullM B M).toExtMetric = pullE B M.toExtMetric := rfl

/-- `B` as a bijection of the metric spaces; it preserves distances by definition. -/
def eB (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) : (pullE B M).Space ≃ M.Space := B.toEquiv

theorem isometry_eB (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) : Isometry (eB B M) := fun _ _ => rfl

/-- Internal distances. -/
theorem internal_pullE (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    internalEDist ((pullE B M).pt '' U) ((pullE B M).pt x) ((pullE B M).pt y) = internalEDist (M.pt '' (B '' U)) (M.pt (B x)) (M.pt (B y)) := by
  have h := internalEDist_image_of_edist_eq (eB B M) one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; rfl)
    ((pullE B M).pt '' U) ((pullE B M).pt x) ((pullE B M).pt y)
  rw [one_mul] at h
  rw [← h]
  congr 1
  rw [image_image, image_image]
  rfl

theorem setDist_pullE (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) (U K₁ K₂ : Set (Space d)) :
    (⨅ x ∈ K₁, ⨅ y ∈ K₂, internalEDist ((pullE B M).pt '' U) ((pullE B M).pt x) ((pullE B M).pt y)) =
      ⨅ x ∈ B '' K₁, ⨅ y ∈ B '' K₂, internalEDist (M.pt '' (B '' U)) (M.pt x) (M.pt y) := by
  simp only [iInf_image, internal_pullE]

theorem isLength_pullE (B : Space d ≃ₗᵢ[ℝ] Space d) {M : ExtMetric (Space d)} (hM : M.IsLength) : (pullE B M).IsLength := by
  intro x y
  have h := internal_pullE B M univ x y
  have hu : ∀ N : ExtMetric (Space d), N.pt '' univ = univ := fun N => eq_univ_of_forall fun z => ⟨N.val z, mem_univ _, rfl⟩
  rw [image_univ_of_surjective B.surjective, hu, hu] at h
  exact h.trans (hM (B x) (B y))

theorem isCurve_pullE (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) (Q : ℝ → Space d) (a b : ℝ) :
    (pullE B M).IsCurve Q a b ↔ M.IsCurve (fun t => B (Q t)) a b :=
  and_congr_right fun _ => (isometry_eB B M).isEmbedding.continuousOn_iff

theorem len_pullE (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) (Q : ℝ → Space d) (a b : ℝ) :
    (pullE B M).len Q a b = M.len (fun t => B (Q t)) a b := rfl

/-- An isometry does not change the arclength measure of a curve. -/
theorem arclengthMeasure_comp {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {e : X → Y} (he : Isometry e) (Q : ℝ → X) {a b : ℝ} (hab : a ≤ b)
    (hQ : ContinuousOn Q (Icc a b)) (hL : curveLength Q a b ≠ ⊤) (hQ' : ContinuousOn (e ∘ Q) (Icc a b)) (hL' : curveLength (e ∘ Q) a b ≠ ⊤) :
    curveArclengthMeasure (e ∘ Q) hab hQ' hL' = curveArclengthMeasure Q hab hQ hL := by
  have h1 : ∀ s : Set ℝ, eVariationOn (e ∘ Q) s = eVariationOn Q s := fun s => by simp only [eVariationOn, Function.comp_apply, he.edist_eq]
  have h2 : curveArclengthClock (e ∘ Q) hab hQ' hL' = curveArclengthClock Q hab hQ hL := by
    ext t
    change variationOnFromTo (e ∘ Q) _ _ _ = variationOnFromTo Q _ _ _
    simp only [variationOnFromTo, h1]
  unfold curveArclengthMeasure
  rw [h2]

theorem weyl_pullE_ge (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) (w : Space d → ℝ) (x y : Space d) :
    NonposCharge.weyl M (fun z => w (B.symm z)) (B x, B y) ≤ NonposCharge.weyl (pullE B M) w (x, y) := by
  refine NonposCharge.le_weyl fun Q a b hP hL ha hb => ?_
  have h := NonposCharge.weyl_le M (fun z => w (B.symm z)) ((isCurve_pullE B M Q a b).1 hP) (by rwa [← len_pullE])
  dsimp only at ha hb
  rw [ha, hb] at h
  refine h.trans (le_of_eq ?_)
  unfold NonposCharge.arcIntegral
  simp only [B.symm_apply_apply]
  exact congrArg (fun μ : Measure ℝ => ∫⁻ t, ENNReal.ofReal (w (Q t)) ∂μ) (arclengthMeasure_comp (isometry_eB B M) ((pullE B M).pt ∘ Q) hP.1 hP.2 hL _ _)

/-- **The Weyl action** commutes with isometries. -/
theorem weyl_pullE (B : Space d ≃ₗᵢ[ℝ] Space d) (M : ExtMetric (Space d)) (w : Space d → ℝ) (x y : Space d) :
    NonposCharge.weyl (pullE B M) w (x, y) = NonposCharge.weyl M (fun z => w (B.symm z)) (B x, B y) := by
  refine le_antisymm ?_ (weyl_pullE_ge B M w x y)
  have h := weyl_pullE_ge B.symm (pullE B M) (fun z => w (B.symm z)) (B x) (B y)
  have e : pullE B.symm (pullE B M) = M := ExtMetric.ext fun p => by
    change M (B (B.symm p.1), B (B.symm p.2)) = M p
    rw [B.apply_symm_apply, B.apply_symm_apply]
  rw [e] at h
  simpa only [LinearIsometryEquiv.symm_symm, B.symm_apply_apply] using h

/-! ## Borel dependence -/

theorem continuous_pullM (B : Space d ≃ₗᵢ[ℝ] Space d) : Continuous (pullM B) := by
  rw [continuous_iff_seqContinuous]
  intro F f hF
  let e : (Space d × Space d) ≃ₜ (Space d × Space d) := B.toHomeomorph.prodCongr B.toHomeomorph
  obtain ⟨h1, h2⟩ := Appendix.EpigraphFun.tendsto_iff_epiConverges.1 (LSCMetric.isEmbedding_toEpigraph.tendsto_nhds_iff.1 hF)
  refine LSCMetric.isEmbedding_toEpigraph.tendsto_nhds_iff.2 (Appendix.EpigraphFun.tendsto_iff_epiConverges.2 ⟨fun p q hp => ?_, fun q => ?_⟩)
  · exact h1 (fun n => e (p n)) (e q) ((e.continuous.tendsto q).comp hp)
  · obtain ⟨p, hp, hv⟩ := h2 (e q)
    refine ⟨fun n => e.symm (p n), by simpa [Function.comp_def] using (e.symm.continuous.tendsto (e q)).comp hp, ?_⟩
    have h3 : ∀ n, LSCMetric.toEpigraph (pullM B (F n)) (e.symm (p n)) = LSCMetric.toEpigraph (F n) (p n) := fun n =>
      congrArg (LSCMetric.toEpigraph (F n)) (e.apply_symm_apply (p n))
    exact hv.congr fun n => (h3 n).symm

theorem measurable_pullM (B : Space d ≃ₗᵢ[ℝ] Space d) : Measurable (pullM B) := (continuous_pullM B).measurable

end AllChargeCovariance.Rot
