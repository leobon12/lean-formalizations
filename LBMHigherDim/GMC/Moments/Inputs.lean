import LBMHigherDim.GMC.Moments.BallBound
import LBMHigherDim.Prototype.GMC
import LBMHigherDim.Prototype.PCAF
import HigherDimLQGMetric.Sphere.Cont

/-!
# MOM's named input and the instantiation for the canonical GMC (packet LBM-MOM)

`MomGMCFacts d α` is the ONE named input of block MOM (packet LBM-MOM, "GMC facts from GMC2"):
* `MomFieldFacts d` — for every normalized LGF `h` and `ε ∈ (0,1]`: the spherical averages `x ↦ h_ε(x)` form a centred
  Gaussian process with continuous covariance (blueprint L1, Lemma L1.2(ii), Lemma L1.3 last sentence, Lemma L1.3b), and the
  covariance is log-correlated uniformly on balls (Lemma L1.3(a));
* GMC2's identification of the canonical map: `IsGMCOf P α h univ (canonGMC α ∘ h)` (prototype `isGMCOf_canonGMC`,
  Cor L1.9(a) / Thm L1.7(iv)), and local finiteness of `canonGMC α g`.

From it: `isLogCorrFamily_sphereAvg` (the family `α h_ε` is `IsLogCorrFamily` with `β = α²`),
`isGMCLimitOf_canonGMC`, and the outputs **`ae_isLocalPowerBound_canonGMC`** (Lemma A.2, `n = ∞`, every `a < a_α`) and
**`exists_lintegral_canonGMC_ball_rpow_le`** (Prop L1.18 upper bound).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The spherical-average facts used by MOM (blueprint L1, Lemmas L1.2(ii), L1.3(a), L1.3b). -/
def MomFieldFacts (d : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P →
    (∀ ε, 0 < ε → ε ≤ 1 → IsGaussianProcess (fun x ω => sphereAvg (h ω) ε x) P ∧
        (∀ x, ∫ ω, sphereAvg (h ω) ε x ∂P = 0) ∧
        Continuous fun p : Rd d × Rd d =>
          cov[fun ω => sphereAvg (h ω) ε p.1, fun ω => sphereAvg (h ω) ε p.2; P]) ∧
    ∀ R : ℝ, ∃ c, 0 ≤ c ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ x y : Rd d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      |cov[fun ω => sphereAvg (h ω) ε x, fun ω => sphereAvg (h ω) ε y; P] - Real.log (1 / max ε ‖x - y‖)| ≤ c

/-- **MOM's named input** (packet LBM-MOM): the field facts and GMC2's identification of the canonical GMC. -/
def MomGMCFacts (d : ℕ) (α : ℝ) : Prop :=
  MomFieldFacts d ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
    IsNormalizedLGF h P → IsGMCOf P α h Set.univ (fun ω => canonGMC α (h ω)) ∧
      ∀ ω, IsLocallyFiniteMeasure (canonGMC α (h ω))

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The family `α h_ε` of a normalized LGF is log-correlated with `β = α²`. -/
theorem isLogCorrFamily_sphereAvg (hin : MomFieldFacts d) (hh : IsNormalizedLGF h P) (α : ℝ) :
    IsLogCorrFamily P (fun ε ω x => α * sphereAvg (h ω) ε x)
      (fun ε x y => α ^ 2 * cov[fun ω => sphereAvg (h ω) ε x, fun ω => sphereAvg (h ω) ε y; P]) (α ^ 2) := by
  obtain ⟨hf, hlog⟩ := hin P h hh
  have hm : Measurable fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2 :=
    measurable_sphereAvg_uncurry hh.1.measurable
  refine ⟨sq_nonneg α, fun ε hε hε1 => ?_, fun ε hε hε1 => ?_, fun R => ?_⟩
  · obtain ⟨hg, hc, -⟩ := hf ε hε hε1
    have hm2 : Measurable (Function.uncurry fun ω x => sphereAvg (h ω) ε x) := by
      have h3 : Measurable fun p : Ω × Rd d => ((p.1, ε, p.2) : Ω × ℝ × Rd d) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      exact Measurable.comp (g := fun p : Ω × ℝ × Rd d => sphereAvg (h p.1) p.2.1 p.2.2)
        (f := fun p : Ω × Rd d => ((p.1, ε, p.2) : Ω × ℝ × Rd d)) hm h3
    have hbase : IsCGField P (fun ω x => sphereAvg (h ω) ε x)
        (fun x y => cov[fun ω => sphereAvg (h ω) ε x, fun ω => sphereAvg (h ω) ε y; P]) :=
      { gaussian := hg, measurable := hm2, centred := hc, cov_eq := fun _ _ => rfl }
    exact hbase.const_mul α
  · obtain ⟨-, -, hcont⟩ := hf ε hε hε1
    exact continuous_const.mul hcont
  · obtain ⟨c, hc, hb⟩ := hlog R
    refine ⟨α ^ 2 * c, by positivity, fun ε hε hε1 x y hx hy => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg α)]
    exact mul_le_mul_of_nonneg_left (hb ε hε hε1 x y hx hy) (sq_nonneg α)

omit [IsProbabilityMeasure P] in
/-- The canonical GMC is the GMC limit of the family `α h_ε` (from `IsGMCOf`). -/
theorem isGMCLimitOf_canonGMC {α : ℝ} (hgmc : IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω)) :
    IsGMCLimitOf P (fun ε ω x => α * sphereAvg (h ω) ε x) (α ^ 2) fun ω => canonGMC α (h ω) :=
  fun ψ hc hs => hgmc ψ hc hs (subset_univ _)

/-- **Lemma A.2 for the canonical GMC (`n = ∞`; GMC-6)**: for every normalized LGF, almost surely,
`IsLocalPowerBound (canonGMC α h) a` for every `a < a_α = d + α²/2 − √(2d) α`. -/
theorem ae_isLocalPowerBound_canonGMC {α : ℝ} (hin : MomGMCFacts d α) (hα : 0 < α) (hα' : α < Real.sqrt (2 * d))
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + α ^ 2 / 2 - Real.sqrt (2 * d) * α → IsLocalPowerBound (canonGMC α (h ω)) a := by
  obtain ⟨hgmc, hlf⟩ := hin.2 P h hh
  have hβd : α ^ 2 < (2 : ℝ) * d := by
    have h0 : (0 : ℝ) ≤ 2 * d := by positivity
    calc α ^ 2 < Real.sqrt (2 * d) ^ 2 := by gcongr
      _ = (2 : ℝ) * d := Real.sq_sqrt h0
  have hb := (isGMCLimitOf_canonGMC hgmc).ae_ballBound (isLogCorrFamily_sphereAvg hin.1 hh α) hlf
    (by positivity) hβd
  filter_upwards [hb] with ω hω a ha R hR
  have heq : Real.sqrt (2 * d * α ^ 2) = Real.sqrt (2 * d) * α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
  exact hω a (by rw [heq]; exact ha) R hR

/-- **Prop L1.18 (upper bound) for the canonical GMC** (GMC-5): `E µ(B(z,r))^q ≤ K r^{ξ(q)}`, `1 ≤ q < 2d/α²`. -/
theorem exists_lintegral_canonGMC_ball_rpow_le {α : ℝ} (hin : MomGMCFacts d α) (hh : IsNormalizedLGF h P)
    {q : ℝ} (hq : 1 ≤ q) (hqα : α ^ 2 * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      AEMeasurable (fun ω => canonGMC α (h ω) (ball z r)) P ∧
        ∫⁻ ω, canonGMC α (h ω) (ball z r) ^ q ∂P ≤ ENNReal.ofReal (K * r ^ xiExp d (α ^ 2) q) := by
  obtain ⟨hgmc, hlf⟩ := hin.2 P h hh
  exact (isGMCLimitOf_canonGMC hgmc).exists_lintegral_ball_rpow_le (isLogCorrFamily_sphereAvg hin.1 hh α) hlf
    hq hqα R

end LBMHigherDim
