import SmallParameterAllDim.Planar.Orthogonal
import SmallParameterAllDim.Bridge.DistExpTwo

/-!
# Planar uniqueness and orthogonal covariance on the statement surface `IsStrongExpMetric 2 ξ (distExp 2 ξ)`
(packet PR-RT2)

The `distExp` forms of `Uniqueness` and `Orthogonal` with the planar exponent identity discharged by packet PR-DX2
(`SmallParameterAllDim.distExp_two_xiGamma`): no hypothesis beyond `0 < γ < 2` and the predicate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace SmallParameterAllDim.Planar

open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open ConformalDimension.Planar

/-- The planar exponent identity (packet PR-DX2). -/
theorem distExpTwoStmt_holds : DistExpTwoStmt := SmallParameterAllDim.distExp_two_xiGamma

/-- **Planar uniqueness (two assignments), `distExp` form.** For `0 < γ < 2` and `ξ = ξ_γ`, any two `E, E'` with
`IsStrongExpMetric 2 ξ (distExp 2 ξ)` differ by a deterministic `C > 0`: for every LGF plus a continuous function `h`
on `ℝ²` (any probability space), a.s., for every continuous `f` and all `u, v`, `E'_{h+f}(u, v) = C E_{h+f}(u, v)`. -/
theorem planar_uniqueness {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (E E' : DistRd 2 → ContMetric 2)
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E)
    (hE' : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E') :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd 2), IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
          (E' (addFun (h ω) f)).1 (u, v) = C * (E (addFun (h ω) f)).1 (u, v) :=
  planar_strongUniqueness_distExp distExpTwoStmt_holds hγ0 hγ2 E E' hE hE'

/-- **Planar uniqueness against the Gwynne–Miller metric, `distExp` form.** For `0 < γ < 2` there is a strong γ-LQG
metric `D₀` (the LFPP limit of Gwynne–Miller Theorem 1.2) such that every `E` with
`IsStrongExpMetric 2 ξ_γ (distExp 2 ξ_γ)` is `c · transport D₀` for a deterministic `c > 0`, a.s. for every LGF plus a
continuous function on `ℝ²`, simultaneously for all added continuous functions. -/
theorem planar_eq_smul_gm_distExp {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D₀ : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D₀ ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC),
        LQGMetric.IsGFFPlusBddCont h P →
        LQGMetric.TendstoInProbLU P
          (fun ε ω => (LQGMetric.aEps (LQGMetric.xiGamma γ) ε)⁻¹ •
            LQGMetric.lfppDist (LQGMetric.xiGamma γ) ε (h ω))
          (𝓝[>] 0) (fun ω => (D₀ (h ω)).1)) ∧
      ∀ E : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E →
        ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd 2), IsLGFPlusCont h P →
            ∀ᵐ ω ∂P, ∀ f : C(Rd 2, ℝ), ∀ u v : Rd 2,
              (E (addFun (h ω) f)).1 (u, v) = c * (transport D₀ (addFun (h ω) f)).1 (u, v) := by
  obtain ⟨D₀, hD₀, hconv, -⟩ := planar_eq_smul_gm hγ0 hγ2
  exact ⟨D₀, hD₀, hconv, fun E hE =>
    planar_eq_smul_transport_distExp distExpTwoStmt_holds hγ0 hγ2 hD₀ hE⟩

/-- **Planar orthogonal covariance, pathwise, `distExp` form.** For `0 < γ < 2`, every `E` with
`IsStrongExpMetric 2 ξ_γ (distExp 2 ξ_γ)`, every linear isometry `O` of `ℝ²` (rotations and reflections) and every LGF
plus a continuous function `h` on `ℝ²`: almost surely, for all `x, y`, `E_{h∘O}(x, y) = E_h(O x, O y)`. -/
theorem planar_orthogonal {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E)
    (O : Rd 2 ≃ₗᵢ[ℝ] Rd 2) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
      IsLGFPlusCont h P →
        ∀ᵐ ω ∂P, ∀ x y : Rd 2,
          (E (HigherDimLQGContinuity.rotDistRd O (h ω))).1 (x, y) = (E (h ω)).1 (O x, O y) :=
  planar_orthogonal_covariance_distExp distExpTwoStmt_holds hγ0 hγ2 hE O

end SmallParameterAllDim.Planar
