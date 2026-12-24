import StrongConfluence.StatementAssignment
import StrongConfluence.StatementCheckInvariance

/-!
# Metrics under a linear isometry `B : F ≃ E`

`pullM B M (x, y) = M (B x, B y)`: length metrics, curves, the finite component, the action of a weight, Borel dependence on `M`, and the predicate `HasStrongConfluence`.
Model: `AllChargeCovariance/RotMetric.lean`, which treats `E = F = ℝ^d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace StrongConfluence.Plane

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The metric `M(Bx, By)`. -/
def pullE (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) : ExtMetric F :=
  ⟨fun p => M (B p.1, B p.2), fun _ => M.self _, fun _ _ h => B.injective ((M.eq_zero_iff _ _).1 h), fun _ _ => M.comm _ _, fun _ _ _ => M.triangle _ _ _⟩

/-- The same for lower semicontinuous metrics. -/
def pullM (B : F ≃ₗᵢ[ℝ] E) (M : LSCMetric E) : LSCMetric F :=
  ⟨fun p => M (B p.1, B p.2), (pullE B M.toExtMetric).isExtMetric,
    M.lowerSemicontinuous.comp ((B.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd))⟩

theorem pullM_apply (B : F ≃ₗᵢ[ℝ] E) (M : LSCMetric E) (x y : F) : pullM B M (x, y) = M (B x, B y) := rfl

theorem toExtMetric_pullM (B : F ≃ₗᵢ[ℝ] E) (M : LSCMetric E) : (pullM B M).toExtMetric = pullE B M.toExtMetric := rfl

theorem pullE_pullE_symm (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) : pullE B.symm (pullE B M) = M := ExtMetric.ext fun p => by
  change M (B (B.symm p.1), B (B.symm p.2)) = M p
  rw [B.apply_symm_apply, B.apply_symm_apply]

/-- `B` as a bijection of the metric spaces; it preserves distances by definition. -/
def eB (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) : (pullE B M).Space ≃ M.Space := B.toEquiv

theorem isometry_eB (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) : Isometry (eB B M) := fun _ _ => rfl

theorem isLength_pullE (B : F ≃ₗᵢ[ℝ] E) {M : ExtMetric E} (hM : M.IsLength) : (pullE B M).IsLength := by
  intro x y
  have h := internalEDist_image_of_edist_eq (eB B M) one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; rfl) univ ((pullE B M).pt x) ((pullE B M).pt y)
  rw [one_mul, image_univ_of_surjective (eB B M).surjective] at h
  exact h.symm.trans (hM (B x) (B y))

theorem isCurve_pullE (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) (Q : ℝ → F) (a b : ℝ) : (pullE B M).IsCurve Q a b ↔ M.IsCurve (fun t => B (Q t)) a b :=
  and_congr_right fun _ => (isometry_eB B M).isEmbedding.continuousOn_iff

theorem len_pullE (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) (Q : ℝ → F) (a b : ℝ) : (pullE B M).len Q a b = M.len (fun t => B (Q t)) a b := rfl

/-- Finite rectifiable curves stay Euclidean continuous. -/
theorem curves_pullE (B : F ≃ₗᵢ[ℝ] E) {M : ExtMetric E} (hM : ∀ (γ : ℝ → E) (a b : ℝ), M.IsCurve γ a b → M.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b))
    (γ : ℝ → F) (a b : ℝ) (hγ : (pullE B M).IsCurve γ a b) (hL : (pullE B M).len γ a b ≠ ∞) : ContinuousOn γ (Icc a b) := by
  have h := B.symm.continuous.comp_continuousOn (hM _ a b ((isCurve_pullE B M γ a b).1 hγ) hL)
  exact h.congr fun t _ => (B.symm_apply_apply (γ t)).symm

theorem mem_finitePoints_pullE (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) (x : F) : x ∈ finitePoints (pullE B M) ↔ B x ∈ finitePoints M := by
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨B y, B.injective.ne hy, h⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨B.symm y, fun he => hy (by rw [← he, B.apply_symm_apply]), ?_⟩
    change M (B x, B (B.symm y)) < ∞
    rwa [B.apply_symm_apply]

theorem oneFiniteComponent_pullE (B : F ≃ₗᵢ[ℝ] E) {M : ExtMetric E} (hM : OneFiniteComponent M) : OneFiniteComponent (pullE B M) := by
  obtain ⟨x, hx⟩ := hM.nonempty
  refine ⟨⟨B.symm x, (mem_finitePoints_pullE B M _).2 (by rwa [B.apply_symm_apply])⟩, fun x hx y hy => ?_⟩
  exact hM.finite _ ((mem_finitePoints_pullE B M x).1 hx) _ ((mem_finitePoints_pullE B M y).1 hy)

/-! ## The action of a weight -/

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

theorem weyl_pullE_ge (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) (w : F → ℝ) (x y : F) :
    NonposCharge.weyl M (fun z => w (B.symm z)) (B x, B y) ≤ NonposCharge.weyl (pullE B M) w (x, y) := by
  refine NonposCharge.le_weyl fun Q a b hP hL ha hb => ?_
  have h := NonposCharge.weyl_le M (fun z => w (B.symm z)) ((isCurve_pullE B M Q a b).1 hP) (by rwa [← len_pullE])
  dsimp only at ha hb
  rw [ha, hb] at h
  refine h.trans (le_of_eq ?_)
  unfold NonposCharge.arcIntegral
  simp only [B.symm_apply_apply]
  exact congrArg (fun μ : Measure ℝ => ∫⁻ t, ENNReal.ofReal (w (Q t)) ∂μ) (arclengthMeasure_comp (isometry_eB B M) ((pullE B M).pt ∘ Q) hP.1 hP.2 hL _ _)

/-- **The action of a weight** commutes with isometries. -/
theorem weyl_pullE (B : F ≃ₗᵢ[ℝ] E) (M : ExtMetric E) (w : F → ℝ) (x y : F) :
    NonposCharge.weyl (pullE B M) w (x, y) = NonposCharge.weyl M (fun z => w (B.symm z)) (B x, B y) := by
  refine le_antisymm ?_ (weyl_pullE_ge B M w x y)
  have h := weyl_pullE_ge B.symm (pullE B M) (fun z => w (B.symm z)) (B x) (B y)
  rw [pullE_pullE_symm] at h
  simpa only [LinearIsometryEquiv.symm_symm, B.symm_apply_apply] using h

/-! ## The conclusion -/

/-- **`HasStrongConfluence` is invariant under isometries of the plain space**, for the space and for the completion. -/
theorem hasStrongConfluence_pullE (B : F ≃ₗᵢ[ℝ] E) {M : ExtMetric E} (H : HasStrongConfluence M) : HasStrongConfluence (pullE B M) := by
  refine ⟨H.space.of_equiv (eB B M).symm one_pos fun x y => ?_, fun x₀ hx₀ => ?_⟩
  · rw [ENNReal.ofReal_one, one_mul, ← (isometry_eB B M).edist_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have h2 := (mem_finitePoints_pullE B M x₀).1 hx₀
    let _ := M.componentMetricSpace (B x₀)
    let _ := (pullE B M).componentMetricSpace x₀
    let i : M.Component (B x₀) ≃ (pullE B M).Component x₀ :=
      ⟨fun y => ⟨B.symm y.1, (congrArg (fun z => M (B x₀, z)) (B.apply_symm_apply y.1)).trans_lt y.2⟩, fun y => ⟨B y.1, y.2⟩,
        fun y => Subtype.ext (B.apply_symm_apply y.1), fun y => Subtype.ext (B.symm_apply_apply y.1)⟩
    refine Geo.completion_of_equiv i one_pos (fun a b => ?_) (H.completion _ h2)
    rw [one_mul]
    exact congrArg ENNReal.toReal (congrArg₂ (fun z w => M (z, w)) (B.apply_symm_apply a.1) (B.apply_symm_apply b.1))

/-! ## Borel dependence -/

theorem continuous_pullM [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : F ≃ₗᵢ[ℝ] E) : Continuous (pullM B) := by
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ F
  rw [continuous_iff_seqContinuous]
  intro G f hG
  let e : (F × F) ≃ₜ (E × E) := B.toHomeomorph.prodCongr B.toHomeomorph
  obtain ⟨h1, h2⟩ := (LSCMetric.tendsto_iff_epigraphCriterion _ _).1 hG
  refine (LSCMetric.tendsto_iff_epigraphCriterion _ _).2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · exact h1 (fun n => e (p n)) (e q) ((e.continuous.tendsto q).comp hp)
  · obtain ⟨p, hp, hv⟩ := h2 (e q)
    refine ⟨fun n => e.symm (p n), by simpa [Function.comp_def] using (e.symm.continuous.tendsto (e q)).comp hp, ?_⟩
    have h3 : ∀ n, pullM B (G n) (e.symm (p n)) = G n (p n) := fun n => congrArg (G n) (e.apply_symm_apply (p n))
    exact hv.congr fun n => (h3 n).symm

theorem measurable_pullM [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : F ≃ₗᵢ[ℝ] E) : Measurable (pullM B) := (continuous_pullM B).borel_measurable

end StrongConfluence.Plane
