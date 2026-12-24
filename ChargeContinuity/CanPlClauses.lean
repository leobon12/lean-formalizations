import ChargeContinuity.CanPlSim
import ChargeContinuity.CanPlFinite
import ChargeContinuity.CanPlFubini

/-!
# Definition 1.1 in the plane, part 5: the clauses for `ofPlane D`

Each clause is proved on `ℂ` and carried to `ℝ²` along `planeIso`: `ball_finite`, `locality`, `weyl`, `similarity`; `fixed_finite`: fixed points have finite internal distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric AllChargeCovariance StrongConfluence StrongConfluence.Plane
open NonposCharge (Setup)
open SupercriticalLQGUniqueness (IsStrongLQGMetric IsLFPPExponent)
open LQGMetric (DistC IsGFFPlusCont)
open scoped Distributions ENNReal

namespace ChargeContinuity.CanPl

theorem measurePreserving_planeIso : MeasurePreserving planeIso := planeIso.measurePreserving

/-- The field `g ∘ planeIso` on `ℂ` is a whole-plane field plus a continuous function. -/
theorem isGFFPlusCont_planeIso {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr 2} (hg : IsAdmissible g P) : IsGFFPlusCont (fun ω => rot planeIso (g ω)) P :=
  (ST.isAdmissible_iff_GFF _ _).1 (isAdmissible_rot measurePreserving_planeIso hg)

theorem ofPlane_apply (D : DistC → SupercriticalLQGUniqueness.LSCMetric) (g : Distr 2) (x y : Space 2) :
    ofPlane D g (x, y) = D (rot planeIso g) (planeIso.symm x, planeIso.symm y) := rfl

/-- `D_g(x,y;U)` on `ℝ²` is the internal distance on `ℂ`. -/
theorem intDist_ofPlane (D : DistC → SupercriticalLQGUniqueness.LSCMetric) (g : Distr 2) (U : Opens (Space 2)) {x y : Space 2} (hx : x ∈ U) (hy : y ∈ U) :
    AllChargeCovariance.intDist (ofPlane D g).toExtMetric U x y =
      (D (rot planeIso g)).internal (preO planeIso U : Set ℂ) (⟨planeIso.symm x, symm_mem_preO.2 hx⟩, ⟨planeIso.symm y, symm_mem_preO.2 hy⟩) := by
  rw [← LSCMetric.ofPlanar_internal]
  refine (intDist_pullE planeIso.symm (LSCMetric.ofPlanar (D (rot planeIso g))).toExtMetric U x y).trans ?_
  rw [← coe_preO]; rfl

theorem measurable_ofPlane {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : Measurable D) : Measurable[cylinder ⊤] (ofPlane D) := by
  have h1 : Measurable[cylinder ⊤, cylinder ⊤] (rot planeIso) := measurable_rot planeIso
  exact (measurable_pullM planeIso.symm).comp ((Lm2.measurable_ofPlanar.comp hD).comp h1)

/-- The orthogonal map `A⁻¹ O A` of `ℂ`. -/
theorem rot_similarO {r : ℝ} (hr : 0 < r) (O : Space 2 ≃ₗᵢ[ℝ] Space 2) (z : Space 2) (g : Distr 2) :
    rot planeIso (similarO hr O z g) = rot ((planeIso.trans O).trans planeIso.symm) (similar hr (planeIso.symm z) (rot planeIso g)) := by
  have h1 : similarO hr O z g = rot O (similar hr z g) := by
    ext ψ
    change similar hr z g ((ST.isoDiffeo O).pushTest ψ) = similar hr z g (push O ψ)
    congr 1; ext y
    exact Rot.push_iso O ψ y
  rw [h1, ← rot_similar_symm, rot_trans, rot_trans]
  congr 1
  ext1 x
  exact (planeIso.apply_symm_apply _).symm

section Clauses
variable {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} (hQ : IsLFPPExponent ξ Q) {D : DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : IsStrongLQGMetric ξ Q D) {Ω : Type} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr 2} (hg : IsAdmissible g P)
include hD hg

theorem ball_finite {U : Opens (Space 2)} {z₁ z₂ : Space 2} {r₁ r₂ : ℝ} (hb : BallPair U z₁ z₂ r₁ r₂) :
    ∀ᵐ ω ∂P, (⨅ x ∈ Metric.closedBall z₁ r₁, ⨅ y ∈ Metric.closedBall z₂ r₂, AllChargeCovariance.intDist (ofPlane D (g ω)).toExtMetric U x y) < ∞ := by
  have himg : ∀ (z : Space 2) (r : ℝ), planeIso.symm '' Metric.closedBall z r = Metric.closedBall (planeIso.symm z) r := fun z r => planeIso.symm.image_closedBall z r
  have hconn : ∀ (z : ℂ) (r : ℝ), 0 < r → IsConnected (Metric.closedBall z r) := fun z r hr => (convex_closedBall z r).isConnected ⟨z, Metric.mem_closedBall_self hr.le⟩
  have hnt : ∀ (z : ℂ) (r : ℝ), 0 < r → (Metric.closedBall z r).Nontrivial := fun z r hr =>
    ⟨z, Metric.mem_closedBall_self hr.le, z + r, by simp [abs_of_pos hr], by simpa using hr.ne'⟩
  have hsub : ∀ {z : Space 2} {r : ℝ}, Metric.closedBall z r ⊆ U → Metric.closedBall (planeIso.symm z) r ⊆ preO planeIso U := fun h => by
    rw [← himg, coe_preO]; exact image_mono h
  filter_upwards [hD.2.2.2.2.2 P _ (isGFFPlusCont_planeIso hg) (preO planeIso U) (isConnected_preO _ hb.connected) _ _ (isCompact_closedBall (planeIso.symm z₁) r₁) (isCompact_closedBall (planeIso.symm z₂) r₂)
    (hconn _ _ hb.pos₁) (hconn _ _ hb.pos₂) (hnt _ _ hb.pos₁) (hnt _ _ hb.pos₂) (hsub hb.subset₁) (hsub hb.subset₂)
    (by rw [← himg, ← himg]; exact disjoint_image_of_injective planeIso.symm.injective hb.disjoint)] with ω hω
  unfold SupercriticalLQGUniqueness.LSCMetric.internalSetDist at hω
  simp only [iInf_lt_iff] at hω ⊢
  obtain ⟨⟨x, hxU⟩, hx, ⟨y, hyU⟩, hy, hxy⟩ := hω
  have mem : ∀ {z : Space 2} {r : ℝ} {w : ℂ}, w ∈ Metric.closedBall (planeIso.symm z) r → planeIso w ∈ Metric.closedBall z r := fun {z r w} hw => by
    rw [← himg] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rwa [planeIso.apply_symm_apply]
  refine ⟨planeIso x, mem hx, planeIso y, mem hy, ?_⟩
  rw [intDist_ofPlane D (g ω) U (mem_preO.1 hxU) (mem_preO.1 hyU)]
  simpa only [planeIso.symm_apply_apply] using hxy

theorem locality (U : Opens (Space 2)) : ∃ F : 𝓓'(U, ℝ) → (U × U → ℝ≥0∞), Measurable[cylinder U, MeasurableSpace.pi] F ∧
    ∀ᵐ ω ∂P, ∀ x y : U, AllChargeCovariance.intDist (ofPlane D (g ω)).toExtMetric U x y = F (restr U (g ω)) (x, y) := by
  obtain ⟨G, hG, h⟩ := hD.2.2.1 P _ (isGFFPlusCont_planeIso hg) (preO planeIso U)
  let T : U → (preO planeIso U : Set ℂ) := fun x => ⟨planeIso.symm x, symm_mem_preO.2 x.2⟩
  refine ⟨fun k p => G (rotOn planeIso U k) (T p.1, T p.2), ?_, ?_⟩
  · let _ : MeasurableSpace 𝓓'(U, ℝ) := cylinder U
    exact measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp (hG.comp (measurable_rotOn planeIso U))
  · filter_upwards [h] with ω hω x y
    rw [intDist_ofPlane D (g ω) U x.2 y.2, hω]
    exact congrArg (fun k => G k (T x, T y)) (restr_rot planeIso U (g ω))

theorem weyl : ∀ᵐ ω ∂P, ∀ (f : C(Space 2, ℝ)) (x y : Space 2),
    ofPlane D (addF (g ω) f) (x, y) = NonposCharge.weyl (ofPlane D (g ω)).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y) := by
  filter_upwards [ae_smooth hD P (isGFFPlusCont_planeIso hg)] with ω hω f x y
  have h1 := hω (f.comp ⟨planeIso, planeIso.continuous⟩) (planeIso.symm x) (planeIso.symm y)
  rw [ofPlane_apply, rot_addF measurePreserving_planeIso _ f.continuous]
  exact h1.trans (weyl_pullE planeIso.symm (LSCMetric.ofPlanar (D (rot planeIso (g ω)))).toExtMetric (fun z => Real.exp (ξ * f z)) x y).symm

include hQ

theorem similarity (z : Space 2) (r : ℝ) (hr : 0 < r) (O : Space 2 ≃ₗᵢ[ℝ] Space 2) : ∀ᵐ ω ∂P, ∀ x y : Space 2,
    ofPlane D (g ω) (z + r • O x, z + r • O y) = ENNReal.ofReal (r ^ ((ξ : ℝ) * Q)) * ofPlane D (similarO hr O z (g ω)) (x, y) := by
  filter_upwards [ae_similarity hQ hD P (isGFFPlusCont_planeIso hg) (planeIso.symm z) hr ((planeIso.trans O).trans planeIso.symm)] with ω hω x y
  have h1 : ∀ w : Space 2, planeIso.symm (z + r • O w) = planeIso.symm z + r • ((planeIso.trans O).trans planeIso.symm) (planeIso.symm w) := fun w => by
    rw [map_add, map_smul]; simp
  rw [ofPlane_apply, ofPlane_apply, h1, h1, rot_similarO]
  exact hω _ _

theorem fixed_finite {U : Opens (Space 2)} (hU : IsConnected (U : Set (Space 2))) {x y : Space 2} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∀ᵐ ω ∂P, AllChargeCovariance.intDist (ofPlane D (g ω)).toExtMetric U x y < ∞ := by
  filter_upwards [internal_finite ξ Q hQ D hD P _ (isGFFPlusCont_planeIso hg) (preO planeIso U) (isConnected_preO _ hU) ⟨planeIso.symm x, symm_mem_preO.2 hx⟩ ⟨planeIso.symm y, symm_mem_preO.2 hy⟩
    (planeIso.symm.injective.ne hxy)] with ω hω
  rw [intDist_ofPlane D (g ω) U hx hy]; exact hω

end Clauses

end ChargeContinuity.CanPl
