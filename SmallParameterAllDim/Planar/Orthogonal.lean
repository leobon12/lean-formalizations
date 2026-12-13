import SmallParameterAllDim.Planar.Uniqueness
import SmallParameterAllDim.Planar.RotAssign
import Mathlib.Analysis.Complex.Isometry

/-!
# Planar orthogonal covariance, pathwise (packet PR-RT2, item 2)

For `0 < γ < 2`, `Q = 2/γ + γ/2` and `E` with `IsStrongExpMetric 2 ξ_γ Q E`: for **every** linear isometry `O` of `ℝ²`
(rotations and reflections) and every LGF plus a continuous function `h` on `ℝ²`, almost surely, for all `x, y`,
`E_{h∘O}(x, y) = E_h(O x, O y)` (`planar_orthogonal_covariance`; `h∘O = HigherDimLQGContinuity.rotDistRd O h`).

Route (no LFPP and no rotation result of GaussianLQG is used):
1. `rotAssign O E` (`(rotAssign O E)_h(x, y) = E_{h∘O}(O⁻¹x, O⁻¹y)`) is strong again (`isStrongExpMetric_rotAssign`,
   file `RotAssign`), so by planar uniqueness (`planar_uniqueness_base`) it is `C(O)·E` for a deterministic `C(O) > 0`.
2. If `O` is an involution (`O ∘ O = id`, e.g. a reflection), then applying the relation to `h` and to `h∘O` gives
   `E_h(Ox, Oy) = C(O)² E_h(Ox, Oy)`, so `C(O) = 1` (`covariance_of_involutive`).
3. Covariance for `A` and for `B` gives covariance for `B ∘ A` (`Covariant.trans`).
4. Every linear isometry of `ℝ² ≅ ℂ` is `z ↦ a z̄` (an involution) or `z ↦ a z`, which is the composite of the
   involutions `z ↦ conj (a z)` and `z ↦ z̄` (Mathlib's `linear_isometry_complex`; `involutive_or_trans_involutive`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ComplexConjugate
open scoped ENNReal

namespace SmallParameterAllDim.Planar

open HigherDimLFPP (Rd cToR2)
open HigherDimLQGMetric
open HigherDimLQGContinuity (rotDistRd testRotPull rotDistRd_apply testRotPull_apply)

/-! ### Linear isometries of `ℝ²` -/

/-- If `A x = x` for all `x`, then `h ∘ A = h`. -/
theorem rotDistRd_of_forall_eq {d : ℕ} (A : Rd d ≃ₗᵢ[ℝ] Rd d) (hA : ∀ x, A x = x) (g : DistRd d) :
    rotDistRd A g = g := by
  ext φ
  show g (testRotPull A φ) = g φ
  congr 1
  refine TestFunction.ext fun x => ?_
  rw [testRotPull_apply]
  congr 1
  rw [LinearIsometryEquiv.symm_apply_eq, hA]

/-- An isometry of `ℝ²` that reads `z ↦ a z̄` (`|a| = 1`) in the complex coordinate is an involution. -/
theorem involutive_of_conj {O : Rd 2 ≃ₗᵢ[ℝ] Rd 2} {a : ℂ} (ha : conj a * a = 1)
    (hO : ∀ z : ℂ, cToR2.symm (O (cToR2 z)) = a * conj z) (x : Rd 2) : O (O x) = x := by
  have h1 : ∀ z : ℂ, O (cToR2 z) = cToR2 (a * conj z) := fun z => by
    rw [← hO, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨w, rfl⟩ : ∃ w, x = cToR2 w := ⟨cToR2.symm x, (LinearIsometryEquiv.apply_symm_apply _ _).symm⟩
  rw [h1, h1]
  congr 1
  rw [map_mul (starRingEnd ℂ), Complex.conj_conj, ← mul_assoc, mul_comm a (conj a), ha, one_mul]

/-- The reflection `z ↦ z̄` of `ℝ²` in the complex coordinate. -/
def conjR2 : Rd 2 ≃ₗᵢ[ℝ] Rd 2 := cToR2.symm.trans (Complex.conjLIE.trans cToR2)

theorem conjR2_apply_cToR2 (z : ℂ) : conjR2 (cToR2 z) = cToR2 (conj z) := by
  simp [conjR2]

/-- **Every linear isometry of `ℝ²` is an involution or the composite of two involutions.** -/
theorem involutive_or_trans_involutive (O : Rd 2 ≃ₗᵢ[ℝ] Rd 2) :
    (∀ x, O (O x) = x) ∨ ∃ A B : Rd 2 ≃ₗᵢ[ℝ] Rd 2, (∀ x, A (A x) = x) ∧ (∀ x, B (B x) = x) ∧ O = A.trans B := by
  let f : ℂ ≃ₗᵢ[ℝ] ℂ := cToR2.trans (O.trans cToR2.symm)
  have hf : ∀ z, f z = cToR2.symm (O (cToR2 z)) := fun z => rfl
  obtain ⟨a, ha⟩ := linear_isometry_complex f
  have hna : conj (a : ℂ) * a = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rcases ha with ha | ha
  · -- `f z = a z`: `O = (conjR2 ∘ O) then conjR2`
    right
    refine ⟨O.trans conjR2, conjR2, ?_, ?_, ?_⟩
    · refine involutive_of_conj (a := conj (a : ℂ)) (by rw [Complex.conj_conj, mul_comm, hna]) fun z => ?_
      have hz : cToR2.symm (O (cToR2 z)) = a * z := by
        rw [← hf, ha, rotation_apply]
      have hOz : O (cToR2 z) = cToR2 (a * z) := by rw [← hz, LinearIsometryEquiv.apply_symm_apply]
      rw [LinearIsometryEquiv.trans_apply, hOz, conjR2_apply_cToR2, LinearIsometryEquiv.symm_apply_apply,
        map_mul]
    · refine involutive_of_conj (a := 1) (by simp) fun z => ?_
      rw [conjR2_apply_cToR2, LinearIsometryEquiv.symm_apply_apply, one_mul]
    · ext x
      obtain ⟨w, rfl⟩ : ∃ w, x = cToR2 w := ⟨cToR2.symm x, (LinearIsometryEquiv.apply_symm_apply _ _).symm⟩
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
      obtain ⟨v, hv⟩ : ∃ v, O (cToR2 w) = cToR2 v := ⟨_, (LinearIsometryEquiv.apply_symm_apply _ _).symm⟩
      rw [hv, conjR2_apply_cToR2, conjR2_apply_cToR2, Complex.conj_conj]
  · -- `f z = a z̄`: `O` is an involution
    left
    refine involutive_of_conj hna fun z => ?_
    rw [← hf, ha, LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply]

/-! ### Covariance -/

/-- `E` is covariant under `O`: for every LGF plus a continuous function `h` on `ℝ²` (any probability space), a.s.,
`E_{h∘O}(x, y) = E_h(O x, O y)` for all `x, y`. -/
def Covariant (E : DistRd 2 → ContMetric 2) (O : Rd 2 ≃ₗᵢ[ℝ] Rd 2) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
    IsLGFPlusCont h P → ∀ᵐ ω ∂P, ∀ x y : Rd 2, (E (rotDistRd O (h ω))).1 (x, y) = (E (h ω)).1 (O x, O y)

/-- Covariance under `A` and under `B` gives covariance under `B ∘ A = A.trans B`. -/
theorem Covariant.trans {E : DistRd 2 → ContMetric 2} {A B : Rd 2 ≃ₗᵢ[ℝ] Rd 2} (hA : Covariant E A)
    (hB : Covariant E B) : Covariant E (A.trans B) := by
  intro Ω _ P _ h hh
  filter_upwards [hA P _ (isLGFPlusCont_rotDistRd hh B), hB P h hh] with ω hωA hωB x y
  rw [← rotDistRd_rotDistRd, hωA, hωB]
  rfl

/-- **Involutions.** If `O ∘ O = id`, every `E` with `IsStrongExpMetric 2 ξ_γ (2/γ + γ/2)` is covariant under `O`. -/
theorem covariance_of_involutive {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ} (hQ : Q = 2 / γ + γ / 2)
    {E : DistRd 2 → ContMetric 2} (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E)
    {O : Rd 2 ≃ₗᵢ[ℝ] Rd 2} (hO : ∀ x, O (O x) = x) : Covariant E O := by
  obtain ⟨C, hC, hrel⟩ := planar_uniqueness_base hγ0 hγ2 hQ hE (isStrongExpMetric_rotAssign hE O)
  have hOs : ∀ x, O.symm x = O x := fun x => by rw [LinearIsometryEquiv.symm_apply_eq, hO]
  have hrot2 : ∀ g, rotDistRd O (rotDistRd O g) = g := fun g => by
    rw [rotDistRd_rotDistRd]
    exact rotDistRd_of_forall_eq _ (fun x => hO x) g
  -- `C = 1`, tested on the normalized LGF
  have hC1 : C = 1 := by
    have hspec := normLGFLaw_spec 2 le_rfl
    have : IsProbabilityMeasure (normLGFLaw 2) := hspec.1
    have hplus : IsLGFPlusCont (id : DistRd 2 → DistRd 2) (normLGFLaw 2) := hspec.2.1.1.isLGFPlusCont
    have h1 := hrel (normLGFLaw 2) id hplus
    have h2 := hrel (normLGFLaw 2) _ (isLGFPlusCont_rotDistRd hplus O)
    obtain ⟨g, hg1, hg2⟩ := (h1.and h2).exists
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Rd 2)
    have a1 := hg1 (O 0) (O y₀)
    have a2 := hg2 0 y₀
    simp only [id_eq, rotAssign_apply, hrot2, hOs, hO] at a1 a2
    have hpos : 0 < (E g).1 (O 0, O y₀) := by
      refine lt_of_le_of_ne (ContMetric.nonneg _ _ _) fun h0 => hy₀ ?_
      exact (O.injective ((E g).2.eq_of_eq_zero _ _ h0.symm)).symm
    have hCC : C * C = 1 := by
      have : (E g).1 (O 0, O y₀) = (C * C) * (E g).1 (O 0, O y₀) := by
        rw [mul_assoc, ← a1, a2]
      nlinarith
    nlinarith
  intro Ω _ P _ h hh
  filter_upwards [hrel P h hh] with ω hω x y
  have key := hω (O x) (O y)
  rw [hC1, one_mul, rotAssign_apply, hOs, hOs, hO, hO] at key
  exact key

/-- **Planar orthogonal covariance, pathwise.** For `0 < γ < 2`, `Q = 2/γ + γ/2` and every `E` with
`IsStrongExpMetric 2 ξ_γ Q E`: for every linear isometry `O` of `ℝ²` (rotations and reflections) and every LGF plus a
continuous function `h` on `ℝ²` (on any probability space), almost surely, for all `x, y`,
`E_{h∘O}(x, y) = E_h(O x, O y)`. -/
theorem planar_orthogonal_covariance {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ} (hQ : Q = 2 / γ + γ / 2)
    {E : DistRd 2 → ContMetric 2} (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E)
    (O : Rd 2 ≃ₗᵢ[ℝ] Rd 2) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
      IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ x y : Rd 2, (E (rotDistRd O (h ω))).1 (x, y) = (E (h ω)).1 (O x, O y) := by
  rcases involutive_or_trans_involutive O with hO | ⟨A, B, hA, hB, rfl⟩
  · exact covariance_of_involutive hγ0 hγ2 hQ hE hO
  · exact Covariant.trans (covariance_of_involutive hγ0 hγ2 hQ hE hA)
      (covariance_of_involutive hγ0 hγ2 hQ hE hB)

/-- **Planar orthogonal covariance under the pinned field's law**: for every linear isometry `O` of `ℝ²`, for
`normLGFLaw 2`-a.e. `g`, `E_{g∘O}(x, y) = E_g(O x, O y)` for all `x, y`. -/
theorem planar_orthogonal_covariance_normLGFLaw {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Q : ℝ}
    (hQ : Q = 2 / γ + γ / 2) {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) Q E) (O : Rd 2 ≃ₗᵢ[ℝ] Rd 2) :
    ∀ᵐ g ∂(normLGFLaw 2), ∀ x y : Rd 2, (E (rotDistRd O g)).1 (x, y) = (E g).1 (O x, O y) := by
  have hspec := normLGFLaw_spec 2 le_rfl
  have : IsProbabilityMeasure (normLGFLaw 2) := hspec.1
  exact planar_orthogonal_covariance hγ0 hγ2 hQ hE O (normLGFLaw 2) id hspec.2.1.1.isLGFPlusCont

/-- `planar_orthogonal_covariance` at `Q = distExp 2 ξ_γ`, given the planar exponent identity. -/
theorem planar_orthogonal_covariance_distExp (hDX : DistExpTwoStmt) {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E)
    (O : Rd 2 ≃ₗᵢ[ℝ] Rd 2) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
      IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ x y : Rd 2, (E (rotDistRd O (h ω))).1 (x, y) = (E (h ω)).1 (O x, O y) :=
  planar_orthogonal_covariance hγ0 hγ2 (hDX γ hγ0 hγ2) hE O

end SmallParameterAllDim.Planar
