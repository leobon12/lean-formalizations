import LBMHigherDim.GMC.Moments.KahaneIntegral
import LBMHigherDim.GMC.Moments.Juxtapose

/-!
# Log-correlated Gaussian families and the scaling relation (blueprint L1, Lemma L1.3(a), Lemma L1.15)

`IsLogCorrFamily P X C β`: for every `ε ∈ (0,1]`, `X ε` is a centred Gaussian field on `ℝ^d` with continuous covariance
`C ε`, and on every ball `B̄(0,R)`, `|C ε x y − β log(1/max(ε, |x−y|))| ≤ c_R` (blueprint Lemma L1.3(a), with
`X ε = γ h_ε`, `β = γ²`). The spherical-average field of the normalized LGF is such a family (input `MomGMCFacts`).

* `chaosMass_map`: `I^X(φ_*ν) = I^{X∘φ}(ν)`;
* `IsLogCorrFamily.lintegral_chaosMass_map_rpow_le` (**Lemma L1.15, upper bound**, `q ≥ 1`):
  `E I^{X_ε}(φ_{z,r*}ν)^q ≤ e^{q(q−1)(β log(1/r) + c)/2} E I^{X_{ε/r}}(ν)^q` for `φ_{z,r}(u) = z + r u`, `ε ≤ r ≤ 1`;
* `IsLogCorrFamily.lintegral_chaosMass_map_rpow_neg_le` (the same for negative moments, `e^{q(q+1)(…)/2}`);
* `IsLogCorrFamily.integral_exp_neg_chaosMass_map_le` (Laplace form).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A log-correlated Gaussian family** with parameter `β` (blueprint L1, Lemma L1.3(a)). -/
structure IsLogCorrFamily (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) : Prop where
  nonneg : 0 ≤ β
  field : ∀ ε, 0 < ε → ε ≤ 1 → IsCGField P (X ε) (C ε)
  cont : ∀ ε, 0 < ε → ε ≤ 1 → Continuous (Function.uncurry (C ε))
  logBound : ∀ R, ∃ c, 0 ≤ c ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → ‖y‖ ≤ R →
    |C ε x y - β * Real.log (1 / max ε ‖x - y‖)| ≤ c

/-- The affine map `φ_{z,r}(u) = z + r u`. -/
def affMap (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z + r • u

theorem continuous_affMap (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Continuous (affMap z r) := by
  unfold affMap; fun_prop

theorem measurable_affMap (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Measurable (affMap z r) :=
  (continuous_affMap z r).measurable

variable {E : Type*} [MeasurableSpace E]

theorem chaosMass_map {E' : Type*} [MeasurableSpace E'] {ν : Measure E'} {φ : E' → E} (hφ : Measurable φ)
    {X : Ω → E → ℝ} {C : E → E → ℝ} (hX : IsCGField P X C) (ω : Ω) :
    chaosMass (ν.map φ) C (X ω) = chaosMass ν (fun u v => C (φ u) (φ v)) (fun u => X ω (φ u)) := by
  unfold chaosMass chaosMassAt
  rw [lintegral_map _ hφ]
  · rfl
  · exact ENNReal.measurable_ofReal.comp ((hX.measurable_wick_uncurry measurable_id).comp
      (measurable_const.prodMk measurable_id))

theorem log_one_div_max_mul {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Real.log (1 / max ε (r * t)) = Real.log (1 / r) + Real.log (1 / max (ε / r) t) := by
  have h1 : max ε (r * t) = r * max (ε / r) t := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_div_cancel₀ _ hr.ne']
  have h2 : 0 < max (ε / r) t := lt_max_of_lt_left (div_pos hε hr)
  rw [h1, one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv, Real.log_mul hr.ne' h2.ne']
  ring

namespace IsLogCorrFamily

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ}

/-- The covariance comparison behind Lemma L1.15: on `B̄(0,ρ₀)`, `C_ε(z + ru, z + rv) ≤ C_{ε/r}(u,v) + β log(1/r) + c`. -/
theorem cov_affMap_le (hX : IsLogCorrFamily P X C β) (R ρ₀ : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → ∀ ε, 0 < ε → ε ≤ r →
      ∀ u v : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ ρ₀ → ‖v‖ ≤ ρ₀ →
        C ε (affMap z r u) (affMap z r v) ≤ C (ε / r) u v + (β * Real.log (1 / r) + c) := by
  obtain ⟨c₁, hc₁, h₁⟩ := hX.logBound (R + ρ₀)
  obtain ⟨c₂, hc₂, h₂⟩ := hX.logBound ρ₀
  refine ⟨c₁ + c₂, by positivity, fun z hz r hr hr1 ε hε hεr u v hu hv => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hεr' : 0 < ε / r := div_pos hε hr
  have hεr1 : ε / r ≤ 1 := (div_le_one hr).2 hεr
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ ρ₀ → ‖affMap z r w‖ ≤ R + ρ₀ := fun w hw => by
    unfold affMap
    calc ‖z + r • w‖ ≤ ‖z‖ + ‖r • w‖ := norm_add_le _ _
      _ = ‖z‖ + r * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ ≤ R + 1 * ρ₀ := add_le_add hz (mul_le_mul hr1 hw (norm_nonneg _) zero_le_one)
      _ = R + ρ₀ := by ring
  have e1 := abs_le.1 (h₁ ε hε hε1 _ _ (hnorm u hu) (hnorm v hv))
  have e2 := abs_le.1 (h₂ (ε / r) hεr' hεr1 u v hu hv)
  have hdist : ‖affMap z r u - affMap z r v‖ = r * ‖u - v‖ := by
    unfold affMap
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  rw [hdist, log_one_div_max_mul hε hr] at e1
  nlinarith

/-- **Lemma L1.15 (upper bound, `q ≥ 1`)**: `E I^{X_ε}(φ_{z,r*}ν)^q ≤ e^{q(q−1)(β log(1/r) + c)/2} E I^{X_{ε/r}}(ν)^q`
for every finite `ν` carried by `B̄(0,ρ₀)`. -/
theorem lintegral_chaosMass_map_rpow_le (hX : IsLogCorrFamily P X C β) (R ρ₀ : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν],
      ν (closedBall 0 ρ₀)ᶜ = 0 → ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      ∀ ε, 0 < ε → ε ≤ r →
        ∫⁻ ω, chaosMass (ν.map (affMap z r)) (C ε) (X ε ω) ^ q ∂P ≤
          ENNReal.ofReal (Real.exp (q * (q - 1) * (β * Real.log (1 / r) + c) / 2)) *
            ∫⁻ ω, chaosMass ν (C (ε / r)) (X (ε / r) ω) ^ q ∂P := by
  obtain ⟨c, hc, hcov⟩ := hX.cov_affMap_le R ρ₀
  refine ⟨c, hc, fun {q} hq ν _ hν z hz r hr hr1 ε hε hεr => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hF := hX.field ε hε hε1
  have hF' := hX.field (ε / r) (div_pos hε hr) ((div_le_one hr).2 hεr)
  have hφ := measurable_affMap z r
  simp_rw [chaosMass_map hφ hF]
  have hlog : 0 ≤ β * Real.log (1 / r) + c :=
    add_nonneg (mul_nonneg hX.nonneg (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))) hc
  have h := lintegral_chaosMass_rpow_le hq (isCompact_closedBall 0 ρ₀) hν (hF.comp hφ) hF'
    ((hX.cont ε hε hε1).comp ((continuous_affMap z r).prodMap (continuous_affMap z r)))
    (hX.cont _ (div_pos hε hr) ((div_le_one hr).2 hεr)) ⟨_, hlog⟩ fun u hu v hv =>
      hcov z hz r hr hr1 ε hε hεr u v (by simpa using hu) (by simpa using hv)
  exact h

/-- **Lemma L1.15 for negative moments** (`q > 0`; blueprint L1, R3-L1#03 and L1B, Lemma L1B.2):
`E I^{X_ε}(φ_{z,r*}ν)^{−q} ≤ e^{q(q+1)(β log(1/r) + c)/2} E I^{X_{ε/r}}(ν)^{−q}`. -/
theorem lintegral_chaosMass_map_rpow_neg_le (hX : IsLogCorrFamily P X C β) (R ρ₀ : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ {q : ℝ}, 0 < q → ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν],
      ν (closedBall 0 ρ₀)ᶜ = 0 → ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      ∀ ε, 0 < ε → ε ≤ r →
        ∫⁻ ω, chaosMass (ν.map (affMap z r)) (C ε) (X ε ω) ^ (-q) ∂P ≤
          ENNReal.ofReal (Real.exp (q * (q + 1) * (β * Real.log (1 / r) + c) / 2)) *
            ∫⁻ ω, chaosMass ν (C (ε / r)) (X (ε / r) ω) ^ (-q) ∂P := by
  obtain ⟨c, hc, hcov⟩ := hX.cov_affMap_le R ρ₀
  refine ⟨c, hc, fun {q} hq ν _ hν z hz r hr hr1 ε hε hεr => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hF := hX.field ε hε hε1
  have hF' := hX.field (ε / r) (div_pos hε hr) ((div_le_one hr).2 hεr)
  have hφ := measurable_affMap z r
  simp_rw [chaosMass_map hφ hF]
  have hlog : 0 ≤ β * Real.log (1 / r) + c :=
    add_nonneg (mul_nonneg hX.nonneg (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))) hc
  exact lintegral_chaosMass_rpow_neg_le hq (isCompact_closedBall 0 ρ₀) hν (hF.comp hφ) hF'
    ((hX.cont ε hε hε1).comp ((continuous_affMap z r).prodMap (continuous_affMap z r)))
    (hX.cont _ (div_pos hε hr) ((div_le_one hr).2 hεr)) ⟨_, hlog⟩ fun u hu v hv =>
      hcov z hz r hr hr1 ε hε hεr u v (by simpa using hu) (by simpa using hv)

end IsLogCorrFamily

end LBMHigherDim
