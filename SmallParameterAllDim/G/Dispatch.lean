import SmallParameterAllDim.Covariance.OrthogonalHigh
import SmallParameterAllDim.Planar.Main
import HigherDimLQGContinuity.Param.Interval
import HigherDimLQGMetric.Frozen.StrongUniqueness

/-!
# Dimension dispatch for G: orthogonal covariance, similarity covariance and uniqueness for every `d ≥ 2`
(packet PG-SIM of `planning/PLAN-G.md`)

G's §§4–10 are proved once with `(hd : 2 ≤ d)`. This file is the first of the four dispatch points (PLAN-G §1 R3):
the statements below hold for every `d ≥ 2` and every `ξ ∈ subcritSet d`, by a case split `d = 2 ∨ 3 ≤ d`:
* `d ≥ 3`: `SmallParameterAllDim.ae_rot_eq` (`Covariance/OrthogonalHigh.lean`) and
  `HigherDimLQGMetric.strongUniqueness` (`HDM/Frozen/StrongUniqueness.lean`);
* `d = 2`: write `ξ = ξ_γ` (`SmallParameterAllDim.exists_xiGamma_eq` after
  `HigherDimLQGContinuity.subcritSet_eq_Ioo`) and use `SmallParameterAllDim.Planar.planar_orthogonal`,
  `SmallParameterAllDim.Planar.planar_uniqueness` (`Planar/Main.lean`).
The similarity covariance (G (1.1)(iii), F (1.5)) is then proved once for every `d ≥ 2`: it is the proof of
`SmallParameterAllDim.ae_similarity_eq` with `ae_rot_eq_all` in place of its only `d ≥ 3` input `ae_rot_eq`.

Main results: `ae_rot_eq_all`, `ae_similarity_eq_all`, `ae_similarity_eq_rho_all`, `strongUniqueness_all`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Pathwise orthogonal covariance, every `d ≥ 2`** (G (1.1)(iii) with `z = 0`, `r = 1`): for every strong
assignment `E` at `(ξ, distExp d ξ)`, `ξ ∈ subcritSet d`, every orthogonal `O` (rotations and reflections) and every
whole-space LGF `h` on every probability space, almost surely, for all pairs `p`, `E_{h∘O}(p) = E_h(O p.1, O p.2)`. -/
theorem ae_rot_eq_all (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ (distExp d ξ) E) (O : Rd d ≃ₗᵢ[ℝ] Rd d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ p : Rd d × Rd d, (E (rotDistRd O (h ω))).1 p = (E (h ω)).1 (O p.1, O p.2) := by
  rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | h3
  · rw [subcritSet_eq_Ioo le_rfl] at hξ
    obtain ⟨γ, hγ0, hγ2, rfl⟩ := SmallParameterAllDim.exists_xiGamma_eq hξ
    filter_upwards [Planar.planar_orthogonal hγ0 hγ2 hE O P h hh.isLGFPlusCont] with ω hω p
    exact hω p.1 p.2
  · exact SmallParameterAllDim.ae_rot_eq h3 hξ.1 hξ.2 hE O P hh

/-- **Exact similarity covariance, every `d ≥ 2`** (G (1.1)(iii), F (1.5)): for fixed `z`, `r > 0` and orthogonal
`O`, almost surely, for all `x, y`, `E_h(z + r O x, z + r O y) = r^{ξ Q} e^{ξ h_r(z)} E_{h^{z,r,O}}(x, y)`,
`Q = distExp d ξ`, `h^{z,r,O} = simField z r O h` (which is again pinned if `h` is: `map_simField`). -/
theorem ae_similarity_eq_all (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ (distExp d ξ) E) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (z : Rd d) {r : ℝ} (hr : 0 < r)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, (E (h ω)).1 (z + r • O x, z + r • O y) =
      r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
        (E (SmallParameterAllDim.simField z r O (h ω))).1 (x, y) := by
  set Q := distExp d ξ
  have ha : IsWholeSpaceLGF (fun ω => affineComp r z (h ω)) P := hh.affineComp hr z
  have hc : Measurable fun ω => -sphereAvg (h ω) r z :=
    ((measurable_sphereAvg_left r z).comp hh.measurable).neg
  have hb : IsWholeSpaceLGF (fun ω => addConst (affineComp r z (h ω)) (-sphereAvg (h ω) r z)) P :=
    ha.addConst hc
  filter_upwards [hE.coord P h hh.isLGFPlusCont r hr z,
    hE.ae_apply_addFun_const ha.isLGFPlusCont, ae_rot_eq_all hd hξ hE O P hb] with ω hcoord hconst hrot x y
  have e1 : (E (h ω)).1 (z + r • O x, z + r • O y) =
      Real.exp (ξ * (Q * Real.log r)) * (E (affineComp r z (h ω))).1 (O x, O y) := by
    rw [add_comm z, add_comm z, hcoord (O x) (O y), ← hconst (Q * Real.log r) (O x) (O y)]
    rfl
  have e2 : (E (SmallParameterAllDim.simField z r O (h ω))).1 (x, y) =
      Real.exp (ξ * -sphereAvg (h ω) r z) * (E (affineComp r z (h ω))).1 (O x, O y) := by
    rw [SmallParameterAllDim.simField, hrot (x, y), ← hconst (-sphereAvg (h ω) r z) (O x) (O y)]
    rfl
  have e3 : r ^ (ξ * Q) = Real.exp (ξ * (Q * Real.log r)) := by
    rw [Real.rpow_def_of_pos hr]; ring_nf
  have e4 : Real.exp (ξ * sphereAvg (h ω) r z) * Real.exp (ξ * -sphereAvg (h ω) r z) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [e1, e2, e3]
  linear_combination (-(Real.exp (ξ * (Q * Real.log r)) *
    (E (affineComp r z (h ω))).1 (O x, O y))) * e4

/-- **Exact similarity covariance for the mean-log normalized metric `rho E`, every `d ≥ 2`** (F (1.5) literally;
G (1.1)(iii) for `ρ`): the deterministic factor `e^{-E log E(0,e₁)}` is the same on both sides. -/
theorem ae_similarity_eq_rho_all (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) {E : DistRd d → ContMetric d}
    (hE : IsStrongExpMetric d ξ (distExp d ξ) E) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (z : Rd d) {r : ℝ} (hr : 0 < r)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, (rho E (h ω)).1 (z + r • O x, z + r • O y) =
      r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
        (rho E (SmallParameterAllDim.simField z r O (h ω))).1 (x, y) := by
  filter_upwards [ae_similarity_eq_all hd hξ hE P hh z hr O] with ω hω x y
  change Real.exp (-logMean E) * (E (h ω)).1 (z + r • O x, z + r • O y) =
    r ^ (ξ * distExp d ξ) * Real.exp (ξ * sphereAvg (h ω) r z) *
      (Real.exp (-logMean E) * (E (SmallParameterAllDim.simField z r O (h ω))).1 (x, y))
  rw [hω x y]
  ring

/-- **Uniqueness of strong assignments, every `d ≥ 2`**: two strong assignments at `(ξ, distExp d ξ)`,
`ξ ∈ subcritSet d`, differ by a deterministic constant `C > 0`, a.s. for every LGF plus a continuous function, for all
added continuous functions and all endpoint pairs. -/
theorem strongUniqueness_all (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d) (E E' : DistRd d → ContMetric d)
    (hE : IsStrongExpMetric d ξ (distExp d ξ) E) (hE' : IsStrongExpMetric d ξ (distExp d ξ) E') :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ f : C(Rd d, ℝ), ∀ u v : Rd d,
          (E' (addFun (h ω) f)).1 (u, v) = C * (E (addFun (h ω) f)).1 (u, v) := by
  rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | h3
  · rw [subcritSet_eq_Ioo le_rfl] at hξ
    obtain ⟨γ, hγ0, hγ2, rfl⟩ := SmallParameterAllDim.exists_xiGamma_eq hξ
    exact Planar.planar_uniqueness hγ0 hγ2 E E' hE hE'
  · exact HigherDimLQGMetric.strongUniqueness d ξ (distExp d ξ) h3 hξ.1 hξ.2 E E' hE hE'

end SmallParameterAllDim.G
