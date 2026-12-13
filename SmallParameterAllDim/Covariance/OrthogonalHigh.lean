import HigherDimLQGContinuity.Rotation.Law
import HigherDimLQGMetric.Metric.WeylAxioms
import HigherDimLQGMetric.Sphere.Scaling
import HigherDimLQGMetric.LGF.Invariance
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Field.SphereAvgBasic
import HigherDimLQGMetric.Frozen.NormLGFLawSpec

/-!
# Pathwise orthogonal covariance and exact similarity covariance in `d ≥ 3` (packet PR-ROT3)

F (1.5) and G (1.1)(iii) use, for a strong exponential metric `E` at `(ξ, Q_d(ξ))`, the exact similarity covariance
`E_h(z + r O x, z + r O y) = r^{ξ Q} e^{ξ h_r(z)} E_{h^{z,r,O}}(x, y)`, `h^{z,r,O} = h(z + r O ·) - h_r(z)`, for every
orthogonal `O` (rotations and reflections), pathwise. The axiom `IsStrongExpMetric` has no rotation clause, and
HigherDimLQGContinuity exports orthogonal covariance only in law (`HigherDimLQGContinuity.strongRotLaw_holds`,
`HDC/Rotation/Law.lean:37`). This file exports the pathwise identity (the internal `hae` of that proof), for every
whole-space LGF on every probability space, and combines it with axiom (IV) (`coord`) and Weyl scaling by constants
(`IsStrongExpMetric.ae_apply_addFun_const`).

Main results (all for `3 ≤ d`, `0 < ξ`, `√(2d) < distExp d ξ`, `IsStrongExpMetric d ξ (distExp d ξ) E`, and every
`O : Rd d ≃ₗᵢ[ℝ] Rd d`):
* `ae_rot_eq` : for every whole-space LGF `h` on every `(Ω, P)`, a.s. `∀ p, E(h∘O)(p) = E(h)(O p.1, O p.2)`;
* `ae_rot_eq_normLGFLaw` : the same under the pinned law `normLGFLaw d` (the `hae` of `strongRotLaw_holds`);
* `simField z r O h := h(z + r O ·) - h_r(z)` and `map_simField` : it has the pinned law if `h` is pinned;
* `ae_similarity_eq` : for fixed `z`, `r > 0`, `O`, a.s. for all `x, y`,
  `E_h(z + r O x, z + r O y) = r^{ξ Q} e^{ξ h_r(z)} E_{h^{z,r,O}}(x, y)` (every whole-space LGF `h`, in particular every
  `IsNormalizedLGF h P`: `ae_similarity_eq_of_normalized`), and `ae_similarity_eq_normLGFLaw` under `normLGFLaw d`;
* `ae_similarity_eq_rho` : the same identity for the mean-log normalized metric `rho E` (F (1.5) literally).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace SmallParameterAllDim

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd)

variable {d : ℕ}

private lemma rot_mem_sqBall' (O : Rd d ≃ₗᵢ[ℝ] Rd d)
    (R : ℝ) (p : Rd d × Rd d) (hp : p ∈ rotSqBall d R) :
    (O p.1, O p.2) ∈ rotSqBall d R := by
  obtain ⟨h1, h2⟩ := hp
  rw [mem_closedBall_zero_iff] at h1 h2
  exact ⟨by simpa only [mem_closedBall_zero_iff, O.norm_map] using h1,
    by simpa only [mem_closedBall_zero_iff, O.norm_map] using h2⟩

/-- **Pathwise orthogonal covariance** (`d ≥ 3`; F (1.5), G (1.1)(iii) with `r = 1`, `z = 0`): for every strong
assignment `E` at `(ξ, distExp d ξ)`, every orthogonal map `O` (rotation or reflection) and every whole-space LGF `h`
on every probability space, almost surely, simultaneously for all pairs `p`, `E_{h∘O}(p) = E_h(O p.1, O p.2)`.
Route of `HigherDimLQGContinuity.strongRotLaw_holds`: LFPP is exactly orthogonally covariant
(`lfppDist_rotDistRd`), its limit (`theorem12`) inherits this (`rot_ae_eq_comp_of_tendstoInProbLU`), and `E` is a
deterministic multiple of the limit (uniqueness in `theorem12`). -/
theorem ae_rot_eq (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ p : Rd d × Rd d, (E (rotDistRd O (h ω))).1 p = (E (h ω)).1 (O p.1, O p.2) := by
  obtain ⟨⟨D₀, hD₀, hconv⟩, huniq⟩ := theorem12 d ξ hd hξ hgap
  have hhO : IsWholeSpaceLGF (fun ω => rotDistRd O (h ω)) P := isWholeSpaceLGF_rotDistRd hh O
  have hcanon : ∀ᵐ ω ∂P, ∀ p : Rd d × Rd d,
      (D₀ (rotDistRd O (h ω))).1 p = (D₀ (h ω)).1 (O p.1, O p.2) := by
    obtain ⟨κ, hκ⟩ := HigherDimLFPP.exists_isLFPPKernel d
    have hX := hconv κ hκ P h hh.isLGFPlusBddCont
    have hX' := hconv κ hκ P (fun ω => rotDistRd O (h ω)) hhO.isLGFPlusBddCont
    have hXX' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
        ∀ p : Rd d × Rd d,
        ((aEps κ ξ ε)⁻¹ • lfppDist κ ξ ε (rotDistRd O (h ω))) p =
        ((aEps κ ξ ε)⁻¹ • lfppDist κ ξ ε (h ω)) (O p.1, O p.2) := by
      exact Eventually.of_forall fun ε => ae_of_all _ fun ω p => by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [lfppDist_rotDistRd]
    exact rot_ae_eq_comp_of_tendstoInProbLU
      (T := fun p : Rd d × Rd d => (O p.1, O p.2))
      (fun R p hp => rot_mem_sqBall' O R p hp) hX hX' hXX'
  obtain ⟨C, -, hrel⟩ := huniq D₀ E hD₀ hE
  have hrel_id : ∀ᵐ ω ∂P, ∀ p : Rd d × Rd d, (E (h ω)).1 p = C * (D₀ (h ω)).1 p := by
    filter_upwards [hrel P h hh.isLGFPlusCont] with ω hω p
    simpa only [addFun_zero] using hω 0 p.1 p.2
  have hrel_rot : ∀ᵐ ω ∂P, ∀ p : Rd d × Rd d,
      (E (rotDistRd O (h ω))).1 p = C * (D₀ (rotDistRd O (h ω))).1 p := by
    filter_upwards [hrel P (fun ω => rotDistRd O (h ω)) hhO.isLGFPlusCont] with ω hω p
    simpa only [addFun_zero] using hω 0 p.1 p.2
  filter_upwards [hcanon, hrel_id, hrel_rot] with ω hω0 hω1 hω2 p
  rw [hω2 p, hω0 p, ← hω1 (O p.1, O p.2)]

/-- **Pathwise orthogonal covariance under the pinned law** (`d ≥ 3`): the internal `hae` of
`HigherDimLQGContinuity.strongRotLaw_holds`, exported. -/
theorem ae_rot_eq_normLGFLaw (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ p : Rd d × Rd d,
      (E (rotDistRd O g)).1 p = (E g).1 (O p.1, O p.2) := by
  have hspec := normLGFLaw_spec d (by omega : 2 ≤ d)
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  exact ae_rot_eq hd hξ hgap hE O (normLGFLaw d) (h := id) hspec.2.1.1

/-- The similarity-rescaled field `h^{z,r,O}(u) = h(z + r O u) - h_r(z)` of F (1.5) and G (1.1)(iii):
`rotDistRd O (h(r · + z) - h_r(z))` (`rotDistRd O k` is `k(O ·)`; `h_r(z) = sphereAvg h r z`). -/
def simField (z : Rd d) (r : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) : DistRd d :=
  rotDistRd O (addConst (affineComp r z h) (-sphereAvg h r z))

theorem measurable_simField (z : Rd d) {r : ℝ} (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    Measurable (simField (d := d) z r O) := by
  have h1 : Measurable fun g : DistRd d => affineComp r z g := Measurable.affineComp measurable_id r z
  have h2 : Measurable fun g : DistRd d => addConst (affineComp r z g) (-sphereAvg g r z) :=
    Measurable.addConst h1 (measurable_sphereAvg_left r z).neg
  exact (measurable_rotDistRd O).comp h2

/-- If `h` is a pinned LGF (`IsNormalizedLGF h P`, `d ≥ 2`), then `h^{z,r,O}` has the pinned law `normLGFLaw d`
(F (1.5), G (1.1)(iii): "`h^{z,r,O}` has the law of `h`"). -/
theorem map_simField (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    (z : Rd d) {r : ℝ} (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    P.map (fun ω => simField z r O (h ω)) = normLGFLaw d := by
  have hspec := normLGFLaw_spec d hd
  have hlaw : P.map h = normLGFLaw d :=
    hspec.2.2 _ inferInstance hh.map_id
  have hb : Measurable fun ω => addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z) :=
    Measurable.addConst (Measurable.affineComp hh.1.measurable r z)
      ((measurable_sphereAvg_left r z).comp hh.1.measurable).neg
  have : (fun ω => simField z r O (h ω)) =
      rotDistRd O ∘ fun ω => addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z) := rfl
  rw [this, ← Measure.map_map (measurable_rotDistRd O) hb,
    hh.map_affineComp_sub_sphereAvg hd hr z, hlaw, map_rotDistRd_normLGFLaw hd O]

/-- **Exact similarity covariance** (`d ≥ 3`; F (1.5), G (1.1)(iii)): for every strong assignment `E` at
`(ξ, Q)`, `Q = distExp d ξ`, every whole-space LGF `h` on every probability space, and fixed `z`, `r > 0` and
orthogonal `O`, almost surely, simultaneously for all `x, y`,
`E_h(z + r O x, z + r O y) = r^{ξ Q} e^{ξ h_r(z)} E_{h^{z,r,O}}(x, y)`. -/
theorem ae_similarity_eq (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (z : Rd d) {r : ℝ} (hr : 0 < r)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d,
      (E (h ω)).1 (z + r • O x, z + r • O y) =
        r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
          (E (simField z r O (h ω))).1 (x, y) := by
  set Q := distExp d ξ
  have ha : IsWholeSpaceLGF (fun ω => affineComp r z (h ω)) P := hh.affineComp hr z
  have hc : Measurable fun ω => -sphereAvg (h ω) r z :=
    ((measurable_sphereAvg_left r z).comp hh.measurable).neg
  have hb : IsWholeSpaceLGF (fun ω => addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z)) P :=
    ha.addConst hc
  filter_upwards [hE.coord P h hh.isLGFPlusCont r hr z,
    hE.ae_apply_addFun_const ha.isLGFPlusCont, ae_rot_eq hd hξ hgap hE O P hb] with ω hcoord hconst hrot x y
  have e1 : (E (h ω)).1 (z + r • O x, z + r • O y) =
      Real.exp (ξ * (Q * Real.log r)) * (E (affineComp r z (h ω))).1 (O x, O y) := by
    rw [add_comm z, add_comm z, hcoord (O x) (O y), ← hconst (Q * Real.log r) (O x) (O y)]
    rfl
  have e2 : (E (simField z r O (h ω))).1 (x, y) =
      Real.exp (ξ * -sphereAvg (h ω) r z) * (E (affineComp r z (h ω))).1 (O x, O y) := by
    rw [simField, hrot (x, y), ← hconst (-sphereAvg (h ω) r z) (O x) (O y)]
    rfl
  have e3 : r ^ (ξ * Q) = Real.exp (ξ * (Q * Real.log r)) := by
    rw [Real.rpow_def_of_pos hr]; ring_nf
  have e4 : Real.exp (ξ * sphereAvg (h ω) r z) * Real.exp (ξ * -sphereAvg (h ω) r z) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [e1, e2, e3]
  linear_combination (-(Real.exp (ξ * (Q * Real.log r)) *
    (E (affineComp r z (h ω))).1 (O x, O y))) * e4

/-- **Exact similarity covariance for the pinned field on any probability space** (`IsNormalizedLGF h P`, the
form of the drafted statements of F and G), with `h^{z,r,O}` again pinned (`map_simField`). -/
theorem ae_similarity_eq_of_normalized (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (z : Rd d) {r : ℝ} (hr : 0 < r)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    P.map (fun ω => simField z r O (h ω)) = normLGFLaw d ∧
    ∀ᵐ ω ∂P, ∀ x y : Rd d,
      (E (h ω)).1 (z + r • O x, z + r • O y) =
        r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
          (E (simField z r O (h ω))).1 (x, y) :=
  ⟨map_simField (by omega) hh z hr O, ae_similarity_eq hd hξ hgap hE P hh.1 z hr O⟩

/-- **Exact similarity covariance under the pinned law** `normLGFLaw d` (`d ≥ 3`). -/
theorem ae_similarity_eq_normLGFLaw (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    (z : Rd d) {r : ℝ} (hr : 0 < r) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ g ∂(normLGFLaw d), ∀ x y : Rd d,
      (E g).1 (z + r • O x, z + r • O y) =
        r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg g r z) * (E (simField z r O g)).1 (x, y) := by
  have hspec := normLGFLaw_spec d (by omega : 2 ≤ d)
  have : IsProbabilityMeasure (normLGFLaw d) := hspec.1
  exact ae_similarity_eq hd hξ hgap hE (normLGFLaw d) (h := id) hspec.2.1.1 z hr O

/-- **F (1.5) for the mean-log normalized metric** `ρ = rho E = e^{-E log E(0,e₁)} E` (`HigherDimLQGContinuity.rho`):
for fixed `z`, `r > 0` and orthogonal `O`, a.s. for all `x, y`,
`ρ_h(z + r O x, z + r O y) = r^{α(ξ)} e^{ξ h_r(z)} ρ_{h^{z,r,O}}(x, y)`, `α(ξ) = ξ Q_d(ξ)`; the deterministic normalizing
factor is the same on both sides ("kept unchanged under field shifts and rescalings", F p. 2). -/
theorem ae_similarity_eq_rho (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ (distExp d ξ) E)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (z : Rd d) {r : ℝ} (hr : 0 < r)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d,
      (rho E (h ω)).1 (z + r • O x, z + r • O y) =
        r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
          (rho E (simField z r O (h ω))).1 (x, y) := by
  filter_upwards [ae_similarity_eq hd hξ hgap hE P hh z hr O] with ω hω x y
  change Real.exp (-logMean E) * (E (h ω)).1 (z + r • O x, z + r • O y) =
    r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
      (Real.exp (-logMean E) * (E (simField z r O (h ω))).1 (x, y))
  rw [hω x y]
  ring

end SmallParameterAllDim
