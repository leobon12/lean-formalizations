import LBMHigherDim.LBM.Approx
import LBMHigherDim.GMC.Martingale

/-!
# The approximation instances of target (a3) (Theorem 5.12 (B2), Lemma 5.11, Proposition 5.10 (G1))

* `lbm_a3_gs_of`: the covariance Gram–Schmidt densities `ϱ_{(k)}` of (5.9) satisfy the hypotheses of (a3), from LBM-MOM's
  input `BallBoundGS` (Lemma A.2 uniformly over `n`) and GMC2's vague convergence (Prop L1.10).
* `lbm_a3_mart_of`: the same for every Gaussian martingale approximation, from `MartApproxInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- Uniform Kato control of a vaguely convergent sequence with a uniform ball bound of every exponent `a < a_α`. -/
theorem hasUniformKato_of_ballBound {γ : ℝ} (hγ : Subcritical d γ) {νs : ℕ → Measure (Euc d)} {ν : Measure (Euc d)}
    (hlf : ∀ k, IsLocallyFiniteMeasure (νs k)) (hv : IsVagueLimitSeq νs ν)
    (hb : ∀ a : ℝ, a < d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ →
      ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ closedBall (0 : Euc d) R, ∀ r ∈ Ioc (0 : ℝ) 1,
        νs n (ball x r) ≤ ENNReal.ofReal (C * r ^ a)) : HasUniformKato νs := by
  obtain ⟨a, ha1, ha2⟩ := exists_between hγ.sub_two_lt_aAlpha
  exact hasUniformKato_of_uniformBound hγ.two_le ha1 (fun R hR => hb a ha2 R hR)
    (fun R => exists_mass_bound_of_vague hlf hv R)

/-- The Gram–Schmidt density is continuous. -/
theorem continuous_gsDensity (hd : 2 ≤ d) (α : ℝ) (n : ℕ) (g : DistRd d) : Continuous (gsDensity α n g) := by
  show Continuous fun x => gmcWeight d α x * Real.exp (α * gsField n g x - α ^ 2 / 2 * gsVar d n x)
  exact (continuous_gmcWeight hd α).mul (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_gsField hd n g)).sub (continuous_const.mul (continuous_gsVar hd n))))

theorem gsDensity_nonneg (α : ℝ) (n : ℕ) (g : DistRd d) (x : Rd d) : 0 ≤ gsDensity α n g x :=
  mul_nonneg (gmcWeight_pos d α x).le (Real.exp_pos _).le

/-- **Target `lbm_a3_gs`** from `BallBoundGS` (LBM-MOM2). -/
theorem lbm_a3_gs_of {γ : ℝ} (hγ : Subcritical d γ) (hGS : BallBoundGS d (GMCTilings.alpha d γ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ k, Continuous (gsDensity (GMCTilings.alpha d γ) k (h ω))) ∧
      (∀ k y, 0 ≤ gsDensity (GMCTilings.alpha d γ) k (h ω) y) ∧
      IsVagueLimitSeq (fun k => gsGMC (GMCTilings.alpha d γ) k (h ω)) (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => gsGMC (GMCTilings.alpha d γ) k (h ω)) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hb := ae_of_normLGFLaw hd hh (hGS (normLGFLaw d) id (isNormalizedLGF_normLGFLaw hd))
  filter_upwards [hb, ae_isVagueLimitSeq_gsGMC' hd hγ.alpha_pos hγ.alpha_lt_sqrt hh] with ω hbω hvω
  have hlf : ∀ k, IsLocallyFiniteMeasure (gsGMC (GMCTilings.alpha d γ) k (h ω)) := fun k =>
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_gsDensity hd _ k _)
  exact ⟨fun k => continuous_gsDensity hd _ k _, fun k y => gsDensity_nonneg _ k _ y, hvω,
    hasUniformKato_of_ballBound hγ hlf hvω hbω⟩

/-- The density of a Gaussian martingale approximation is continuous. -/
theorem continuous_martDensity (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ} (happ : IsGaussMartApprox P h ℱ hn) (α : ℝ) (n : ℕ)
    (ω : Ω) : Continuous (martDensity P α hn n ω) := by
  have hv : Continuous fun x : Rd d => ∫ ω', hn n ω' x ^ 2 ∂P := by
    have e : (fun x : Rd d => ∫ ω', hn n ω' x ^ 2 ∂P) =
        (fun p : Rd d × Rd d => ∫ ω', hn n ω' p.1 * hn n ω' p.2 ∂P) ∘ fun x => (x, x) := by
      funext x; simp only [Function.comp_apply, sq]
    rw [e]
    exact (happ.continuous_cov n).comp (continuous_id.prodMk continuous_id)
  show Continuous fun x => gmcWeight d α x * Real.exp (α * hn n ω x - α ^ 2 / 2 * ∫ ω', hn n ω' x ^ 2 ∂P)
  exact (continuous_gmcWeight hd α).mul (Real.continuous_exp.comp
    ((continuous_const.mul (happ.continuous n ω)).sub (continuous_const.mul hv)))

/-- **Target `lbm_a3_mart`** from `MartApproxInput`. -/
theorem lbm_a3_mart_of {γ : ℝ} (hγ : Subcritical d γ) (hM : MartApproxInput.{u} d (GMCTilings.alpha d γ))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ}
    (happ : IsGaussMartApprox P h ℱ hn) :
    ∀ᵐ ω ∂P, (∀ k, Continuous (martDensity P (GMCTilings.alpha d γ) hn k ω)) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal
        (martDensity P (GMCTilings.alpha d γ) hn k ω y)) (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal
        (martDensity P (GMCTilings.alpha d γ) hn k ω y)) := by
  have hd := hγ.two_le
  filter_upwards [hM hh happ] with ω hω
  have hlf : ∀ k, IsLocallyFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal
      (martDensity P (GMCTilings.alpha d γ) hn k ω y)) := fun k =>
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_martDensity hd happ _ k ω)
  exact ⟨fun k => continuous_martDensity hd happ _ k ω, hω.1, hasUniformKato_of_ballBound hγ hlf hω.1 hω.2⟩

end LBMHigherDim
