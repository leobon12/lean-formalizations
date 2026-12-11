import LBMHigherDim.Field.Similarity
import LBMHigherDim.GMC.Inputs
import LBMHigherDim.GMC.FirstMoment
import LBMHigherDim.GMC.Canon
import LBMHigherDim.GMC.VagueSeq

/-!
# The coordinate change of the canonical GMC map (blueprint L1, Proposition 3.10(a), Theorem L1.22(d); L0 Remark L0.3)

For `ϕ(y) = z + cUy` (`c > 0`, `U` a linear isometry) and a normalized LGF `h`, almost surely, for every Borel `A`,
`Ψ_α(h)(ϕ(A)) = c^{αQ_α} e^{α h_c(z)} Ψ_α(h^ϕ)(A) = Ψ_α(h ∘ ϕ + Q_α log c)(A)`, `αQ_α = d + α²/2`
(`ae_canonGMC_image_sim`, `ae_canonGMC_image_sim_addConst`). The proof is the blueprint's: the spherical-average approximations
of `Ψ_α(h^ϕ)` are, by Lemma 3.3 and the change of variables `y = ϕ(x)`, a fixed random multiple of those of `Ψ_α(h)` at scale
`cε`; limits in probability are a.s. unique (along a subsequence), and a countable family of `C_c` functions determines a
locally finite measure (`ext_of_integral_vagueFam_eq`).

The identification "`Ψ_α` is the spherical-average GMC of every normalized LGF" is GMC2's named input `CanonIsGMCOfInput d α`
(`GMC/Inputs.lean`, prototype `isGMCOf_canonGMC`); it is the only hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### A countable family of `C_c` functions determines a locally finite measure -/

/-- Two locally finite measures on `ℝ^d` with the same integrals of GMCTilings' countable family `vagueFam` are equal. -/
theorem ext_of_integral_vagueFam_eq {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ n k, ∫ x, vagueFam d n k x ∂μ = ∫ x, vagueFam d n k x ∂ν) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  obtain ⟨n, hn⟩ := exists_vagueFam_approx f.continuous f.hasCompactSupport
  have hcut := continuous_cutoffBall (d := d) (n + 1)
  have hcutc := hasCompactSupport_cutoffBall (d := d) (n + 1)
  set M := ∫ x, cutoffBall d (n + 1) x ∂μ + ∫ x, cutoffBall d (n + 1) x ∂ν with hM
  have hM0 : 0 ≤ M := add_nonneg (integral_nonneg fun x => cutoffBall_nonneg _ x)
    (integral_nonneg fun x => cutoffBall_nonneg _ x)
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨k, hk⟩ := hn (η / (M + 1)) (div_pos hη (by linarith))
  have h1 := abs_integral_sub_le_of_le (μ := μ) f.continuous f.hasCompactSupport (continuous_vagueFam n k)
    (hasCompactSupport_vagueFam n k) hcut hcutc hk
  have h2 := abs_integral_sub_le_of_le (μ := ν) f.continuous f.hasCompactSupport (continuous_vagueFam n k)
    (hasCompactSupport_vagueFam n k) hcut hcutc hk
  rw [Real.dist_eq]
  have e : ∫ x, f x ∂μ - ∫ x, f x ∂ν = (∫ x, f x ∂μ - ∫ x, vagueFam d n k x ∂μ) -
      (∫ x, f x ∂ν - ∫ x, vagueFam d n k x ∂ν) := by rw [h n k]; ring
  rw [e]
  calc |(∫ x, f x ∂μ - ∫ x, vagueFam d n k x ∂μ) - (∫ x, f x ∂ν - ∫ x, vagueFam d n k x ∂ν)|
      ≤ |∫ x, f x ∂μ - ∫ x, vagueFam d n k x ∂μ| + |∫ x, f x ∂ν - ∫ x, vagueFam d n k x ∂ν| := abs_sub _ _
    _ ≤ η / (M + 1) * ∫ x, cutoffBall d (n + 1) x ∂μ + η / (M + 1) * ∫ x, cutoffBall d (n + 1) x ∂ν :=
        add_le_add h1 h2
    _ = η / (M + 1) * M := by rw [hM]; ring
    _ ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

/-! ### The similarity and its inverse -/

/-- `ϕ(y) = z + cUy`. -/
def simMap (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (y : Rd d) : Rd d := z + c • U y

/-- `ϕ⁻¹(y) = U⁻¹(c⁻¹(y − z))`. -/
def simInv (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (y : Rd d) : Rd d := U.symm (c⁻¹ • (y - z))

theorem simInv_simMap {c : ℝ} (hc : c ≠ 0) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z y : Rd d) : simInv c U z (simMap c U z y) = y := by
  simp [simInv, simMap, smul_smul, inv_mul_cancel₀ hc]

theorem simMap_simInv {c : ℝ} (hc : c ≠ 0) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z y : Rd d) : simMap c U z (simInv c U z y) = y := by
  simp [simInv, simMap, smul_smul, mul_inv_cancel₀ hc]

theorem continuous_simMap (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : Continuous (simMap c U z) := by
  unfold simMap; fun_prop

theorem continuous_simInv (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : Continuous (simInv c U z) := by
  unfold simInv; fun_prop

theorem image_simMap {c : ℝ} (hc : c ≠ 0) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (A : Set (Rd d)) :
    simMap c U z '' A = simInv c U z ⁻¹' A :=
  congrFun (Set.image_eq_preimage_of_inverse (simInv_simMap hc U z) (simMap_simInv hc U z)) A

/-- Change of variables `y = ϕ(x)`: `∫ G(ϕ(x)) dx = c^{−d} ∫ G(y) dy` (`c > 0`). -/
theorem integral_comp_simMap {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (G : Rd d → ℝ) :
    ∫ x, G (simMap c U z x) = (c ^ d)⁻¹ * ∫ y, G y := by
  have e : (fun x => G (simMap c U z x)) = fun x => (fun w => G (c • w + z)) (U x) := by
    funext x; simp [simMap, add_comm]
  rw [e, integral_comp_isom U (fun w => G (c • w + z)), integral_comp_affinePt G hc z]

/-- `ϕ⁻¹` as a homeomorphism (`c ≠ 0`). -/
def simInvHomeo {c : ℝ} (hc : c ≠ 0) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) : Rd d ≃ₜ Rd d where
  toFun := simInv c U z
  invFun := simMap c U z
  left_inv := simMap_simInv hc U z
  right_inv := simInv_simMap hc U z
  continuous_toFun := continuous_simInv c U z
  continuous_invFun := continuous_simMap c U z

theorem coe_simInvHomeo {c : ℝ} (hc : c ≠ 0) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    (simInvHomeo hc U z : Rd d → Rd d) = simInv c U z := rfl

/-! ### The spherical-average approximations under the similarity -/

/-- The approximation `∫ ψ ε^{α²/2} e^{α g_ε}` of Definition L0.5. -/
def sphApprox (α : ℝ) (g : DistRd d) (ψ : Rd d → ℝ) (ε : ℝ) : ℝ :=
  ∫ x, ψ x * (ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg g ε x))

/-- If `k_ε(x) = g_{cε}(ϕ(x)) − m` for all `ε > 0` and `x`, then the approximations of `k` at `ε` are
`e^{−αm} c^{−d} c^{−α²/2}` times those of `g` at `cε`, for the test function `ψ ∘ ϕ⁻¹`. -/
theorem sphApprox_of_eq {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (α m : ℝ) {g k : DistRd d}
    (hk : ∀ ε : ℝ, 0 < ε → ∀ x, sphereAvg k ε x = sphereAvg g (c * ε) (simMap c U z x) - m)
    (ψ : Rd d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    sphApprox α k ψ ε = Real.exp (-(α * m)) * (c ^ d)⁻¹ * (c ^ (α ^ 2 / 2))⁻¹ *
      sphApprox α g (fun y => ψ (simInv c U z y)) (c * ε) := by
  unfold sphApprox
  set a := α ^ 2 / 2
  have hca : (c * ε) ^ a = c ^ a * ε ^ a := Real.mul_rpow hc.le hε.le
  have hca0 : 0 < c ^ a := Real.rpow_pos_of_pos hc a
  have e1 : (fun x => ψ x * (ε ^ a * Real.exp (α * sphereAvg k ε x))) = fun x =>
      (fun y => Real.exp (-(α * m)) * (c ^ a)⁻¹ *
        (ψ (simInv c U z y) * ((c * ε) ^ a * Real.exp (α * sphereAvg g (c * ε) y)))) (simMap c U z x) := by
    funext x
    simp only [simInv_simMap hc.ne', hk ε hε x, hca]
    rw [mul_sub, Real.exp_sub, Real.exp_neg]
    field_simp
  rw [e1, integral_comp_simMap hc U z (fun y => Real.exp (-(α * m)) * (c ^ a)⁻¹ *
        (ψ (simInv c U z y) * ((c * ε) ^ a * Real.exp (α * sphereAvg g (c * ε) y)))), integral_const_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `ε ↦ cε` maps `𝓝[>] 0` to itself (`c > 0`). -/
theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun ε : ℝ => c * ε) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hc hε

universe u

/-- The random factor `K = e^{−α h_c(z)} c^{−d} c^{−α²/2}`. -/
def simFactor (d : ℕ) (α c : ℝ) (m : ℝ) : ℝ := Real.exp (-(α * m)) * (c ^ d)⁻¹ * (c ^ (α ^ 2 / 2))⁻¹

theorem simFactor_pos (d : ℕ) (α : ℝ) {c : ℝ} (hc : 0 < c) (m : ℝ) : 0 < simFactor d α c m := by
  unfold simFactor
  have := Real.rpow_pos_of_pos hc (α ^ 2 / 2)
  positivity

/-- **Proposition 3.10, one test function**: a.s. `∫ ψ dΨ_α(h^ϕ) = K ∫ ψ ∘ ϕ⁻¹ dΨ_α(h)`, from `CanonIsGMCOfInput d α`. -/
theorem ae_integral_canonGMC_simNorm {α : ℝ} (hin : CanonIsGMCOfInput.{u} d α) (hd : 2 ≤ d) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) {ψ : Rd d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, ∫ x, ψ x ∂(canonGMC α (simNorm c U z (h ω))) =
      simFactor d α c (sphereAvg (h ω) c z) * ∫ y, ψ (simInv c U z y) ∂(canonGMC α (h ω)) := by
  have hN := hh.1.isNormalizedLGF_simNorm hd hc U z
  have hL := hin hN ψ hψ hψc (subset_univ _)
  have hψ' : Continuous (fun y => ψ (simInv c U z y)) := hψ.comp (continuous_simInv c U z)
  have hψ'c : HasCompactSupport (fun y => ψ (simInv c U z y)) := hψc.comp_homeomorph (simInvHomeo hc.ne' U z)
  have hR := hin hh _ hψ' hψ'c (subset_univ _)
  have hRc := hR.comp (tendsto_const_mul_nhdsGT_zero hc)
  obtain ⟨ns, hns, hae⟩ := hRc.exists_seq_tendsto_ae'
  have hLn := hL.comp hns
  obtain ⟨ms, hms, hae2⟩ := hLn.exists_seq_tendsto_ae
  have hrel := hh.1.ae_sphereAvg_simNorm hd hc U z
  filter_upwards [hae, hae2, hrel] with ω h1 h2 h3
  have hpos : ∀ᶠ i in atTop, 0 < ns (ms i) :=
    (hns.comp hms.tendsto_atTop).eventually self_mem_nhdsWithin
  refine tendsto_nhds_unique h2 ?_
  have h1' := (h1.comp hms.tendsto_atTop).const_mul (simFactor d α c (sphereAvg (h ω) c z))
  refine h1'.congr' ?_
  filter_upwards [hpos] with i hi
  exact (sphApprox_of_eq hc U z α (sphereAvg (h ω) c z) (fun ε hε x => h3 ε hε x) ψ hi).symm

/-- **Proposition 3.10 / Theorem L1.22(d), measure form**: a.s. `Ψ_α(h^ϕ) = K · (ϕ⁻¹)_* Ψ_α(h)`. -/
theorem ae_canonGMC_simNorm_eq {α : ℝ} (hin : CanonIsGMCOfInput.{u} d α) (hd : 2 ≤ d) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    ∀ᵐ ω ∂P, canonGMC α (simNorm c U z (h ω)) =
      ENNReal.ofReal (simFactor d α c (sphereAvg (h ω) c z)) • (canonGMC α (h ω)).map (simInv c U z) := by
  have hall : ∀ᵐ ω ∂P, ∀ n k, ∫ x, vagueFam d n k x ∂(canonGMC α (simNorm c U z (h ω))) =
      simFactor d α c (sphereAvg (h ω) c z) * ∫ y, vagueFam d n k (simInv c U z y) ∂(canonGMC α (h ω)) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    exact ae_integral_canonGMC_simNorm hin hd hh hc U z (continuous_vagueFam n k) (hasCompactSupport_vagueFam n k)
  filter_upwards [hall] with ω hω
  haveI := isLocallyFiniteMeasure_canonGMC hd α (simNorm c U z (h ω))
  haveI := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  haveI : IsFiniteMeasureOnCompacts ((canonGMC α (h ω)).map (simInv c U z)) := by
    rw [← coe_simInvHomeo hc.ne' U z]
    exact Measure.IsFiniteMeasureOnCompacts.map _ _
  haveI := isLocallyFiniteMeasure_smul_ofReal (simFactor d α c (sphereAvg (h ω) c z))
    ((canonGMC α (h ω)).map (simInv c U z))
  refine ext_of_integral_vagueFam_eq fun n k => ?_
  rw [hω n k, integral_smul_measure, ENNReal.toReal_ofReal (simFactor_pos d α hc _).le, smul_eq_mul,
    integral_map (continuous_simInv c U z).aemeasurable (continuous_vagueFam n k).aestronglyMeasurable]

/-- **Proposition 3.10(a) / Theorem L1.22(d)** (`α`-GMC, `Q_α`): a.s., for every Borel `A`,
`Ψ_α(h)(ϕ(A)) = c^{d + α²/2} e^{α h_c(z)} Ψ_α(h^ϕ)(A)`. -/
theorem ae_canonGMC_image_sim {α : ℝ} (hin : CanonIsGMCOfInput.{u} d α) (hd : 2 ≤ d) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P)
    {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ A : Set (Rd d), MeasurableSet A →
      canonGMC α (h ω) ((fun y => z + c • U y) '' A) =
        ENNReal.ofReal (c ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) c z)) *
          canonGMC α (simNorm c U z (h ω)) A := by
  filter_upwards [ae_canonGMC_simNorm_eq hin hd hh hc U z] with ω hω A hA
  rw [hω, Measure.smul_apply, Measure.map_apply (continuous_simInv c U z).measurable hA, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have e : (fun y => z + c • U y) '' A = simInv c U z ⁻¹' A := image_simMap hc.ne' U z A
  rw [e]
  have hK : c ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) c z) *
      simFactor d α c (sphereAvg (h ω) c z) = 1 := by
    unfold simFactor
    rw [Real.rpow_add hc, Real.rpow_natCast, Real.exp_neg]
    have h1 : c ^ d ≠ 0 := pow_ne_zero _ hc.ne'
    have h2 : c ^ (α ^ 2 / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have h3 : Real.exp (α * sphereAvg (h ω) c z) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [hK, ENNReal.ofReal_one, one_mul]

/-- `h ∘ ϕ = h^ϕ + h_c(z)`. -/
theorem simComp_eq_addConst_simNorm (c : ℝ) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) (g : DistRd d) :
    simComp c U z g = addConst (simNorm c U z g) (sphereAvg g c z) := by
  rw [simNorm, addConst_addConst, neg_add_cancel, addConst_zero]

/-- **Proposition 3.10(a) with `Q_α`** (the measure part of target (a9), `α ≠ 0`): a.s., for every Borel `A`,
`Ψ_α(h)(ϕ(A)) = Ψ_α(h ∘ ϕ + Q_α log c)(A) = c^{d+α²/2} e^{α h_c(z)} Ψ_α(h ∘ ϕ − h_c(z))(A)`. -/
theorem ae_canonGMC_image_sim_addConst {α : ℝ} (hα : α ≠ 0) (hin : CanonIsGMCOfInput.{u} d α) (hd : 2 ≤ d)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {c : ℝ} (hc : 0 < c) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ A : Set (Rd d), MeasurableSet A →
      canonGMC α (h ω) ((fun y => z + c • U y) '' A) =
        canonGMC α (addConst (simComp c U z (h ω)) (gmcQ d α * Real.log c)) A ∧
      canonGMC α (h ω) ((fun y => z + c • U y) '' A) =
        ENNReal.ofReal (c ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * sphereAvg (h ω) c z)) *
          canonGMC α (addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) A := by
  have hN := hh.1.isNormalizedLGF_simNorm hd hc U z
  filter_upwards [ae_canonGMC_image_sim hin hd hh hc U z, hN.1.ae_exists_tendsto_sphereAvgSeq hd one_pos 0]
    with ω hω hconv A hA
  refine ⟨?_, hω A hA⟩
  rw [hω A hA, simComp_eq_addConst_simNorm, addConst_addConst,
    canonGMC_addConst' α _ (fun b => sphereAvg_addConst_of_tendsto (by omega) (tendsto_sphereAvgSeq_sphereAvg hconv) b),
    Measure.smul_apply, smul_eq_mul]
  congr 1
  congr 1
  have e : α * (sphereAvg (h ω) c z + gmcQ d α * Real.log c) =
      Real.log c * ((d : ℝ) + α ^ 2 / 2) + α * sphereAvg (h ω) c z := by
    unfold gmcQ; field_simp; ring
  rw [e, Real.exp_add, Real.rpow_def_of_pos hc]

end LBMHigherDim
