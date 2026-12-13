import HigherDimLQGMetric.Frozen.DistExpSpec
import HigherDimLFPP.Field.Exists
import HigherDimLFPP.TwoD.CoupledGFF
import HigherDimLFPP.TwoD.ExponentTransfer
import GaussianLQG.LQG.Dimension
import HigherDimLQGContinuity.Param.Prop18
import ConformalDimension.Frozen.StrongNonemptyTwo

/-!
# The planar exponent identity and non-vacuity of the planar hypothesis (packet PR-DX2)

* `distExp_two_xiGamma`: for `0 < γ < 2`, `distExp 2 (xiGamma γ) = 2/γ + γ/2`. The white-noise LFPP exponent of
  HigherDimLQGMetric at `d = 2` and Ding–Gwynne's circle-average LFPP exponent are the same limit in probability
  (HigherDimLFPP's exponent transfer in one coupled realization), and Ding–Gwynne Theorem 1.5 (proved in GaussianLQG)
  identifies the latter as `dgLambda γ = 1 − ξ_γ (2/γ + γ/2)`.
* `xiGamma_eq_xiOfGamma`: hence `xiGamma γ = HigherDimLQGContinuity.xiOfGamma 2 γ` on `(0, 2)`.
* `family_nonempty_two`: the `d = 2` case of ST-G's `family_nonempty` (`planning/drafts/ST-G/FamilyNonempty.lean`),
  with `ξ₀ = xiCrit 2`: every `ξ ∈ (0, ξ₀)` is some `xiGamma γ`, and ConformalDimension's `strong_nonempty_two` gives a
  strong assignment there.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace SmallParameterAllDim

open HigherDimLFPP (Rd)
open HigherDimLQGMetric

/-- Limits in probability of the same family toward constants coincide (probability measure, `𝓝[>] 0`). -/
theorem eq_of_tendstoInMeasure_const {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {a b : ℝ}
    (ha : TendstoInMeasure P X (𝓝[>] (0 : ℝ)) (fun _ => a))
    (hb : TendstoInMeasure P X (𝓝[>] (0 : ℝ)) (fun _ => b)) : a = b := by
  have hae : ∀ᵐ _ω : Ω ∂P, a = b := tendstoInMeasure_ae_unique ha hb
  obtain ⟨ω, hω⟩ := hae.exists
  exact hω

/-- **The planar exponent identity.** For `0 < γ < 2`, the white-noise LFPP distance exponent at `d = 2` and
`ξ = ξ_γ = γ/d_γ` is `Q = 2/γ + γ/2`. -/
theorem distExp_two_xiGamma :
    ∀ γ : ℝ, 0 < γ → γ < 2 → distExp 2 (LQGMetric.xiGamma γ) = 2 / γ + γ / 2 := by
  intro γ hγ0 hγ2
  set ξ := LQGMetric.xiGamma γ with hξdef
  have hξ : 0 < ξ := LQGMetric.DG.xiGamma_pos hγ0
  obtain ⟨κ, hκ⟩ := HigherDimLFPP.exists_isLFPPKernel 2
  obtain ⟨Ω, _, P, W, H, h, hW, hH, hh⟩ := HigherDimLFPP.exists_coupledRealization hκ
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  -- the white-noise exponent `1 - ξ Q(ξ)` of the band versions `H`
  have hQ : IsDistanceExponent 2 ξ (distExp 2 ξ) := (distExp_spec 2 le_rfl ξ hξ _).2 rfl
  have h1 : HigherDimLFPP.IsLFPPExponent H P ξ (1 - ξ * distExp 2 ξ) := hQ κ hκ Ω P W hW H hH
  -- transferred to the coupled circle averages `h`
  have h2 : LQGDimension.IsLFPPExponent h P ξ (1 - ξ * distExp 2 ξ) :=
    (HigherDimLFPP.isLFPPExponent_iff_coupled hκ hW hH hh ξ _).1 h1
  -- Ding–Gwynne Theorem 1.5 on the same circle averages
  have hG : LQGDimension.IsGFFCircleAverage h P :=
    HigherDimLFPP.isGFFCircleAverage_of_isCircleVersion hκ hW hh
  have h3 : LQGDimension.IsLFPPExponent h P ξ (LQGMetric.DG.dgLambda γ) :=
    LQGMetric.DG.isLFPPExponent_of_dgThm1_5 GaussianLQG.dgThm1_5_holds hγ0 hγ2 hG
  have heq : 1 - ξ * distExp 2 ξ = LQGMetric.DG.dgLambda γ := eq_of_tendstoInMeasure_const h2 h3
  have hmul : ξ * LQGMetric.Q γ = 1 - LQGMetric.DG.dgLambda γ := LQGMetric.DG.xiGamma_mul_Q hγ0
  have hfin : ξ * distExp 2 ξ = ξ * LQGMetric.Q γ := by linarith
  have := mul_left_cancel₀ hξ.ne' hfin
  rw [this]
  rfl

/-- `√(2·2) = 2`. -/
theorem sqrt_two_mul_two : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- On `(0, 2)` the planar Weyl parameter `ξ_γ = γ/d_γ` is HigherDimLQGContinuity's `Ξ(γ) = Q⁻¹(2/γ + γ/2)` at `d = 2`. -/
theorem xiGamma_eq_xiOfGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    LQGMetric.xiGamma γ = HigherDimLQGContinuity.xiOfGamma 2 γ := by
  have hγ : γ ∈ Ioo 0 (Real.sqrt (2 * ((2 : ℕ) : ℝ))) := by
    rw [sqrt_two_mul_two]; exact ⟨hγ0, hγ2⟩
  refine (HigherDimLQGContinuity.distExp_eq_gammaQ_iff le_rfl hγ (LQGMetric.DG.xiGamma_pos hγ0)).1 ?_
  rw [distExp_two_xiGamma γ hγ0 hγ2, HigherDimLQGContinuity.gammaQ]
  norm_num

/-- Every subcritical planar parameter `ξ ∈ (0, xiCrit 2)` is `ξ_γ` for some `γ ∈ (0, 2)`. -/
theorem exists_xiGamma_eq {ξ : ℝ} (hξ : ξ ∈ Ioo 0 (HigherDimLQGContinuity.xiCrit 2)) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 2 ∧ LQGMetric.xiGamma γ = ξ := by
  rw [← HigherDimLQGContinuity.subcritSet_eq_Ioo le_rfl,
    ← HigherDimLQGContinuity.xiOfGamma_image_Ioo le_rfl, sqrt_two_mul_two] at hξ
  obtain ⟨γ, hγ, rfl⟩ := hξ
  exact ⟨γ, hγ.1, hγ.2, xiGamma_eq_xiOfGamma hγ.1 hγ.2⟩

/-- For `ξ ∈ (0, xiCrit 2)` there is a strong assignment on `ℝ²` at `(ξ, distExp 2 ξ)`. -/
theorem exists_strong_two {ξ : ℝ} (hξ : ξ ∈ Ioo 0 (HigherDimLQGContinuity.xiCrit 2)) :
    ∃ D : DistRd 2 → ContMetric 2, IsStrongExpMetric 2 ξ (distExp 2 ξ) D := by
  obtain ⟨γ, hγ0, hγ2, rfl⟩ := exists_xiGamma_eq hξ
  obtain ⟨-, D, hD⟩ := ConformalDimension.strong_nonempty_two γ hγ0 hγ2
  refine ⟨D, ?_⟩
  rw [distExp_two_xiGamma γ hγ0 hγ2]
  simpa using hD

/-- **Non-vacuity of the planar metric-family hypothesis** (the `d = 2` case of ST-G's `family_nonempty`,
`planning/drafts/ST-G/FamilyNonempty.lean`, statement copied with `d := 2`). -/
theorem family_nonempty_two :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∃ D : ℝ → DistRd 2 → ContMetric 2,
      ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric 2 ξ (distExp 2 ξ) (D ξ) := by
  set ξ₀ := HigherDimLQGContinuity.xiCrit 2
  have hξ₀ : 0 < ξ₀ := HigherDimLQGContinuity.xiCrit_pos le_rfl
  have hmid : ξ₀ / 2 ∈ Ioo 0 ξ₀ := ⟨by positivity, by linarith⟩
  obtain ⟨D₀, -⟩ := exists_strong_two hmid
  have hex : ∀ ξ : ℝ, ∃ D : DistRd 2 → ContMetric 2,
      ξ ∈ Ioo 0 ξ₀ → IsStrongExpMetric 2 ξ (distExp 2 ξ) D := by
    intro ξ
    by_cases hξ : ξ ∈ Ioo 0 ξ₀
    · obtain ⟨D, hD⟩ := exists_strong_two hξ
      exact ⟨D, fun _ => hD⟩
    · exact ⟨D₀, fun h => absurd h hξ⟩
  choose D hD using hex
  exact ⟨ξ₀, hξ₀, D, fun ξ hξ => hD ξ hξ⟩

end SmallParameterAllDim
