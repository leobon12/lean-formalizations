import LBMHigherDim.LBM.CoordBase
import LBMHigherDim.LBM.Kato
import LBMHigherDim.Field.GMCScaling
import LBMHigherDim.Field.Similarity

/-!
# Target (a9): the coordinate change (Proposition 3.10, Lemma L2.14 = Proposition 5.1′, Proposition 5.2)

For `ϕ(y) = z + cUy`: (i) the measure (FIELD's Prop 3.10 with `Q_α`, transferred from the canonical field); (ii) the
clock, `F_h[B](c² t) = F_{h∘ϕ + Q log c}[B'](t) = c^{αQ} e^{α h_c(z)} F_{h∘ϕ − h_c(z)}[B'](t)` (Lemma L2.14), annealed under
`P ⊗ P_x`; (iii) the LBM path, `ϕ^{-1}(X_t) = X'_t` (Proposition 5.2), on the event of Theorem 5.12.

Deterministic core (`map_scaleMeasure_canonGMC`, `canonGMC_g1_eq_smul`): with `N = Ψ_α(h^ϕ)`, `µ(ϕ A) = c^{d+α²/2}e^{αh_c(z)} N(A)`
(Prop 3.10) and `Ψ_α(h∘ϕ + a) = e^{α(h_c(z) + a)} N`, the rotated scaled measure `c^{2−d} µ(z + cU ·)` equals
`Ψ_α(h∘ϕ + Q log c)` since `αQ = 2 + α²/2` (Lemma L0.2(b)). Products: the identity at rational times and the existence of
`Λ` are jointly measurable events (`JointMeas.lean`); a continuous function and a monotone one agreeing at rationals agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `Ψ_α(h∘ϕ + a) = e^{α(h_c(z) + a)} Ψ_α(h^ϕ)` where the sphere averages of `h^ϕ` converge. -/
theorem canonGMC_addConst_simComp (α c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {g : DistRd d}
    (hg : ∀ b, sphereAvg (addConst (simNorm c U z g) b) 1 0 = sphereAvg (simNorm c U z g) 1 0 + b) (a : ℝ) :
    canonGMC α (addConst (simComp c U z g) a) =
      ENNReal.ofReal (Real.exp (α * (sphereAvg g c z + a))) • canonGMC α (simNorm c U z g) := by
  rw [simComp_eq_addConst_simNorm, addConst_addConst, canonGMC_addConst' α _ hg]

/-- `c^{2−d}·c^{d+α²/2} e^{αh} = e^{α(h + Q log c)}` when `αQ = 2 + α²/2`. -/
theorem rpow_mul_exp_eq {α Q c hcz : ℝ} (hc : 0 < c) (hαQ : α * Q = 2 + α ^ 2 / 2) :
    c ^ (2 - (d : ℝ)) * (c ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * hcz)) = Real.exp (α * (hcz + Q * Real.log c)) := by
  rw [← mul_assoc, ← Real.rpow_add hc, show 2 - (d : ℝ) + (d + α ^ 2 / 2) = α * Q by rw [hαQ]; ring,
    Real.rpow_def_of_pos hc, ← Real.exp_add]
  congr 1; ring

theorem rpow_mul_exp_eq' {α Q c hcz : ℝ} (hc : 0 < c) :
    c ^ (α * Q) * Real.exp (α * hcz) = Real.exp (α * (hcz + Q * Real.log c)) := by
  rw [Real.rpow_def_of_pos hc, ← Real.exp_add]; congr 1; ring

/-- **The scaled, rotated GMC** (proof of Lemma L2.14): `c^{2−d} µ(z + cU ·) = Ψ_α(h∘ϕ + Q log c)`. -/
theorem map_scaleMeasure_canonGMC {α Q : ℝ} (hαQ : α * Q = 2 + α ^ 2 / 2) {c : ℝ≥0} (hc : 0 < c)
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) {g : DistRd d}
    (hsim : ∀ A : Set (Rd d), MeasurableSet A → canonGMC α g ((fun y => z + (c : ℝ) • U y) '' A) =
      ENNReal.ofReal ((c : ℝ) ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * sphereAvg g c z)) *
        canonGMC α (simNorm c U z g) A)
    (hg : ∀ b, sphereAvg (addConst (simNorm c U z g) b) 1 0 = sphereAvg (simNorm c U z g) 1 0 + b) :
    (GMCTilings.scaleMeasure z c (canonGMC α g)).map (fun y => U.symm (y - 0)) =
      canonGMC α (addConst (simComp c U z g) (Q * Real.log c)) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hf : Measurable fun y : Euc d => U.symm (y - 0) := by fun_prop
  have hs : Measurable fun x : Euc d => (c : ℝ)⁻¹ • (x - z) := by fun_prop
  ext A hA
  rw [Measure.map_apply hf hA, GMCTilings.scaleMeasure, Measure.smul_apply, Measure.map_apply hs (hf hA),
    canonGMC_addConst_simComp α c U z hg, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have e : (fun x : Euc d => (c : ℝ)⁻¹ • (x - z)) ⁻¹' ((fun y : Euc d => U.symm (y - 0)) ⁻¹' A) =
      (fun y => z + (c : ℝ) • U y) '' A := by
    rw [show (fun y => z + (c : ℝ) • U y) '' A = simInv (c : ℝ) U z ⁻¹' A from image_simMap hc'.ne' U z A]
    ext x; simp [simInv]
  rw [e, hsim A hA, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), rpow_mul_exp_eq hc' hαQ]

/-- **The two forms of the clock's measure** (Lemma L2.14): `Ψ_α(h∘ϕ + Q log c) = c^{αQ} e^{αh_c(z)} Ψ_α(h∘ϕ − h_c(z))`. -/
theorem canonGMC_g1_eq_smul (α Q : ℝ) {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) {g : DistRd d}
    (hg : ∀ b, sphereAvg (addConst (simNorm c U z g) b) 1 0 = sphereAvg (simNorm c U z g) 1 0 + b) :
    canonGMC α (addConst (simComp c U z g) (Q * Real.log c)) =
      ENNReal.ofReal ((c : ℝ) ^ (α * Q) * Real.exp (α * sphereAvg g c z)) •
        canonGMC α (addConst (simComp c U z g) (-sphereAvg g c z)) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [canonGMC_addConst_simComp α c U z hg, canonGMC_addConst_simComp α c U z hg, add_neg_cancel, mul_zero,
    Real.exp_zero, ENNReal.ofReal_one, one_smul, rpow_mul_exp_eq' hc']

/-- The a.s. facts on the field used for (a9) (canonical field, then transferred). -/
def CoordGood (d : ℕ) (γ : ℝ) (c : ℝ≥0) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d) (g : DistRd d) : Prop :=
  IsKatoPB (lbmGMC d γ g) ∧
  (∀ A : Set (Rd d), MeasurableSet A → canonGMC (GMCTilings.alpha d γ) g ((fun y => z + (c : ℝ) • U y) '' A) =
    ENNReal.ofReal ((c : ℝ) ^ ((d : ℝ) + GMCTilings.alpha d γ ^ 2 / 2) *
      Real.exp (GMCTilings.alpha d γ * sphereAvg g c z)) * canonGMC (GMCTilings.alpha d γ) (simNorm c U z g) A) ∧
  (∀ b, sphereAvg (addConst (simNorm c U z g) b) 1 0 = sphereAvg (simNorm c U z g) 1 0 + b)

theorem ae_coordGood {γ : ℝ} (hγ : Subcritical d γ) (hF : MomFieldFacts d)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {c : ℝ≥0} (hc : 0 < c) (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, CoordGood d γ c U z (h ω) := by
  have hd := hγ.two_le
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  have hN := hn.1.isNormalizedLGF_simNorm hd hc' U z
  have hin : CanonIsGMCOfInput.{0} d (GMCTilings.alpha d γ) := canonIsGMCOfInput_of_subcritical hd hL1
  refine ae_of_normLGFLaw hd hh ?_
  filter_upwards [ae_isKatoPB_lbmGMC hγ hF hL1 hn, ae_canonGMC_image_sim hin hd hn hc' U z,
    hN.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0] with g h1 h2 h3
  exact ⟨h1, h2, fun b => sphereAvg_addConst_of_tendsto (by omega) (tendsto_sphereAvgSeq_sphereAvg h3) b⟩

/-- **Target (a9)(i)** (Proposition 3.10 with `Q_α`). -/
theorem lbm_a9_measure {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    {c : ℝ≥0} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Euc d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ A : Set (Euc d), MeasurableSet A →
      lbmGMC d γ (h ω) ((fun y => z + (c : ℝ) • U y) '' A) =
        canonGMC (GMCTilings.alpha d γ)
          (addConst (simComp c U z (h ω)) (gmcQ d (GMCTilings.alpha d γ) * Real.log c)) A ∧
      lbmGMC d γ (h ω) ((fun y => z + (c : ℝ) • U y) '' A) =
        ENNReal.ofReal ((c : ℝ) ^ ((d : ℝ) + GMCTilings.alpha d γ ^ 2 / 2) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg (h ω) c z)) *
        lbmGMC d γ (addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) A := by
  have hd := hγ.two_le
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have := isProbabilityMeasure_normLGFLaw hd
  have hin : CanonIsGMCOfInput.{0} d (GMCTilings.alpha d γ) := canonIsGMCOfInput_of_subcritical hd hL1
  exact ae_of_normLGFLaw hd hh (ae_canonGMC_image_sim_addConst hγ.alpha_pos.ne' hin hd
    (isNormalizedLGF_normLGFLaw hd) hc' U z)

end LBMHigherDim
