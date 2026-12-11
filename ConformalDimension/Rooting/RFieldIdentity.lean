import ConformalDimension.Rooting.RFieldCoarse
import ConformalDimension.Field.FieldShift
import LBMHigherDim.Field.Zoom

/-!
# The rooted field in environment coordinates (blueprint C §C.7.3.2, (7.7′); packet PC7a item 1)

White noise `W` on `(Ω, P)`, `h = lgfReal P W`, `h̄ = hbar P W = h − h₁(0)`, `Z_x = coarsePt P W x` (the coarse field at
`x`, `W(wnsPt 1 x)`), `W^x = wnTranslate W x`, `Env(W^x) = envMap P W^x a (·, ϑ)`, `H` the canonical field of an environment
(`envH a Q`, PB5), `R_x = h̄ + γK̄(x,·)` (`insF γ x = γK̄(x,·)`), `τ_x = affineComp 1 x`.

* `wnShift_kVec_add_smul_wnsPt` (vector identity): `wnShift x k^φ + (∫φ) wnsPt 1 x = gramVec (φ(· − x) − (∫φ)θ)`.
* **`ae_affineComp_hbar`**: for every `x`, a.s. `τ_x h̄ = h^{(3.1)}(W^x) + (Z_x + ⟨h̄, θ⟩)` as distributions.
* `affineComp_insF_apply`: `⟨τ_x(γK̄(x,·)), φ⟩ = ∫ φ(z) γ(−log|z| + sphLog x + sphLog(x + z) + κ_d) dz`.
* **`ae_affineComp_rooted_eq`** (C.7.3.2): for every `x`, a.s., for every phase `ϑ`,
  `τ_x R_x = H(Env(W^x)) + f_x` with `f_x(z) = κ_x + γ(sphLog(x + z) − sphLog(x))` (`fX`) and
  `κ_x = Z_x + ⟨h̄, θ⟩ + γ(2 sphLog(x) + κ_d) + a c_K` (`kappaX`), provided `Q = a + γ`.
  Blueprint form (`ae_cPrime_eq`, `ae_kappaX_eq`): `c'_x = ⟨h^{(3.1)}(W^x) − τ_x h, θ⟩ = −Z_x` a.s. and
  `κ_x = −c'_x − h₁(0) + γ(2 sphLog(x) + κ_d) + a c_K` a.s. (`h₁(0) = −⟨h̄, θ⟩` a.s.).
* `fX_sub_fX_zero`: `f_x(z) − f_x(0) = γ(sphLog(x + z) − sphLog(x))` (deterministic, continuous);
  **`exists_N0`**: for every compact `K` a deterministic `N₀ ≥ 1` with `|f_x(z) − f_x(0)| ≤ 1` for `x ∈ K`, `|z| ≤ 3/N₀`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace Pointwise

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim ConformalDimension.Chaos ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise scaleKernel)

variable {d : ℕ}

/-! ### Translation of the white-noise vectors -/

theorem measurePreserving_shiftSnd (x : Rd d) :
    MeasurePreserving (fun p : ℝ × Rd d => (p.1, p.2 - x)) volume volume := by
  have e : (fun p : ℝ × Rd d => (p.1, p.2 - x)) = fun p => p + (0, -x) := by
    funext p; ext <;> simp [sub_eq_add_neg]
  rw [e]
  exact measurePreserving_shift x

/-- `∫ K_t(z − (y − x)) φ(z) dz = ∫ K_t(z − y) φ(z − x) dz`. -/
theorem wnsConv_sub_eq (t : ℝ) (x y : Rd d) (φ : TestRd d) :
    wnsConv t (y - x) (φ : Rd d → ℝ) = wnsConv t y (testAffinePull 1 x φ : Rd d → ℝ) := by
  simp only [wnsConv, testAffinePull_one_apply]
  rw [← integral_add_right_eq_self (fun z => scaleKernel (kappa0 d) t (z - y) * φ (z - x)) x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [add_sub_cancel_right]
  congr 2
  abel

/-- **Translation of `k^φ`**: `wnShift x k^φ + (∫φ) wnsPt 1 x = gramVec (φ(· − x) − (∫φ)θ)`. -/
theorem wnShift_kVec_add_smul_wnsPt [NeZero d] (x : Rd d) (φ : TestRd d) :
    wnShift x (kVec φ) + (∫ z, φ z) • wnsPt 1 x = gramVec (subTheta (testAffinePull 1 x φ)) := by
  set ψ : TestRd d := testAffinePull 1 x φ with hψ
  have hψint : ∫ z, ψ z = ∫ z, φ z := by
    simp only [hψ, testAffinePull_one_apply]
    exact integral_sub_right_eq_self (fun z => φ z) x
  have hφi : Integrable (ψ : Rd d → ℝ) := integrable_testOn ψ
  have hθi : Integrable (theta d : Rd d → ℝ) := integrable_testOn (theta d)
  have hk : (fun p : ℝ × Rd d => (kVec φ : ℝ × Rd d → ℝ) (p.1, p.2 - x)) =ᵐ[volume]
      fun p => kFun φ (p.1, p.2 - x) :=
    (measurePreserving_shiftSnd x).quasiMeasurePreserving.ae_eq_comp (coeFn_kVec φ)
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (wnShift x (kVec φ)) ((∫ z, φ z) • wnsPt 1 x),
    Lp.coeFn_smul (∫ z, φ z) (wnsPt 1 x), coeFn_wnShift x (kVec φ), hk, coeFn_wnsPt one_pos x,
    wns_coeFn_gramVec_subTheta ψ] with p h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul]
  obtain ⟨t, y⟩ := p
  dsimp only
  have hsub : wnsConv t y (subTheta ψ) = wnsConv t y (ψ : Rd d → ℝ) - (∫ z, φ z) * wnsConv t y (theta d : Rd d → ℝ) := by
    rw [show subTheta ψ = fun z => ψ z - (∫ y, ψ y) * theta d z from rfl, wnsConv_sub_mul t y hφi hθi, hψint]
  have hconv : wnsConv t (y - x) (φ : Rd d → ℝ) = wnsConv t y (ψ : Rd d → ℝ) := wnsConv_sub_eq t x y φ
  have hxy : (0 : Rd d) - (y - x) = x - y := by abel
  simp only [kFun, wnsPtRep, wnsFn, hxy]
  rcases le_or_gt t 0 with ht0 | ht0
  · have h1' : t ∉ Ioi (0 : ℝ) := fun h => absurd (mem_Ioi.1 h) (not_lt.2 ht0)
    have h2' : t ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (by linarith)
    have h3' : t ∉ Ioo (0 : ℝ) 1 := fun h => absurd h.1 (not_lt.2 ht0)
    simp only [indicator_of_notMem h1', indicator_of_notMem h2', indicator_of_notMem h3']
    ring
  rcases lt_or_ge t 1 with ht1 | ht1
  · have h1' : t ∈ Ioi (0 : ℝ) := ht0
    have h2' : t ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (not_le.2 ht1)
    have h3' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
    simp only [indicator_of_mem h1', indicator_of_notMem h2', indicator_of_mem h3', hconv, hsub]
    ring
  · have h1' : t ∈ Ioi (0 : ℝ) := ht0
    have h2' : t ∈ Ici (1 : ℝ) := ht1
    have h3' : t ∉ Ioo (0 : ℝ) 1 := fun h => absurd h.2 (not_lt.2 ht1)
    simp only [indicator_of_mem h1', indicator_of_mem h2', indicator_of_notMem h3', hconv, hsub]
    ring

/-! ### The translated normalized field -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The translate of `h̄` in the coordinates of `W^x`**: for every `x`, almost surely
`τ_x h̄ = h^{(3.1)}(W^x) + (Z_x + ⟨h̄, θ⟩)` as distributions (`Z_x = W(wnsPt 1 x)`). -/
theorem ae_affineComp_hbar [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) :
    ∀ᵐ ω ∂P, affineComp 1 x (hbar P W ω) =
      addConst (field31 P (wnTranslate W x) ω) (coarsePt P W x ω + hbar P W ω (theta d)) := by
  have key : ∀ φ : TestRd d, ∀ᵐ ω ∂P, affineComp 1 x (hbar P W ω) φ =
      addConst (field31 P (wnTranslate W x) ω) (coarsePt P W x ω + hbar P W ω (theta d)) φ := by
    intro φ
    have hψint : ∫ z, testAffinePull 1 x φ z = ∫ z, φ z := by
      simp only [testAffinePull_one_apply]
      exact integral_sub_right_eq_self (fun z => φ z) x
    have hvec := wnShift_kVec_add_smul_wnsPt x φ
    filter_upwards [lgfReal_ae hW (testAffinePull 1 x φ),
      hW.add_ae (wnShift x (kVec φ)) ((∫ z, φ z) • wnsPt 1 x), hW.smul_ae (∫ z, φ z) (wnsPt 1 x),
      field31_wnTranslate_ae hW x φ, coarsePt_ae hW x, sphereAvg_lgfReal_ae_eq_neg_hbar_theta hW]
      with ω h1 h2 h3 h4 h5 h6
    rw [affineComp_one_apply, hbar_apply, addConst_apply, h1, ← hvec, h2, h3, h4, h5, h6, hψint]
    ring
  have hj := fun j : ℕ × ℕ => key (distGen ⊤ j)
  filter_upwards [ae_all_iff.2 hj] with ω hω
  exact injective_distOn_pairings ⊤ (funext hω)

end Field

/-! ### The translated insertion -/

/-- `⟨τ_x(γK̄(x,·)), φ⟩ = ∫ φ(z) γ(−log|z| + sphLog x + sphLog(x + z) + κ_d) dz`. -/
theorem affineComp_insF_apply (hd : 2 ≤ d) (γ : ℝ) (x : Rd d) (φ : TestRd d) :
    affineComp 1 x (GMCTilings.Normalizer.insF γ x) φ =
      ∫ z, φ z * (γ * (-Real.log ‖z‖ + sphLog d x + sphLog d (x + z) + GMCTilings.kappaSphere d)) := by
  rw [affineComp_one_apply, GMCTilings.Normalizer.insF,
    GMCTilings.distOfFun_apply (GMCTilings.Normalizer.locallyIntegrable_insFun hd γ x),
    ← integral_add_right_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [testAffinePull_one_apply, add_sub_cancel_right, GMCTilings.Normalizer.insFun,
    GMCTilings.Normalizer.covKer, sphLog_eq_neg_sphPot]
  rw [show x - (z + x) = -z by abel, norm_neg, add_comm z x]
  ring

/-! ### The rooted field in environment coordinates -/

section Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The random constant** `κ_x = Z_x + ⟨h̄, θ⟩ + γ(2 sphLog(x) + κ_d) + a c_K` of C.7.3.2
(`= −c'_x − h₁(0) + γ(2 sphLog(x) + κ_d) + a c_K` a.s.). -/
def kappaX (γ a : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) [NeZero d] (x : Rd d) (ω : Ω) : ℝ :=
  coarsePt P W x ω + hbar P W ω (theta d) + γ * (2 * sphLog d x + GMCTilings.kappaSphere d) + a * cK d

/-- **`h^{(3.1)}(W^x) − τ_x h` is a.s. the constant `−Z_x`** (blueprint C §C.7.3.2: the random constant `c'_x`). -/
theorem ae_field31_sub_affineComp_eq [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) :
    ∀ᵐ ω ∂P, field31 P (wnTranslate W x) ω - affineComp 1 x (lgfReal P W ω) =
      ofCont (ContinuousMap.const (Rd d) (-coarsePt P W x ω)) := by
  filter_upwards [ae_affineComp_hbar hW x, sphereAvg_lgfReal_ae_eq_neg_hbar_theta hW] with ω h1 h2
  have e : affineComp 1 x (hbar P W ω) =
      addConst (affineComp 1 x (lgfReal P W ω)) (-sphereAvg (lgfReal P W ω) 1 0) := by
    rw [hbar, affineComp_addConst one_pos]
  rw [e] at h1
  ext φ
  have h3 := congrArg (fun g : DistRd d => g φ) h1
  simp only [addConst_apply] at h3
  rw [sub_apply, ofCont_apply]
  simp only [ContinuousMap.const_apply]
  rw [integral_mul_const]
  rw [h2] at h3
  linarith

/-- **The random constant `c'_x`** of C.7.3.2: `c'_x = ⟨h^{(3.1)}(W^x) − τ_x h, θ⟩ = −Z_x` almost surely (so `c'_x` is
Gaussian jointly with `h̄` (`isJointField_coarse`) and has the continuous version `−Z_x`). -/
theorem ae_cPrime_eq [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) :
    ∀ᵐ ω ∂P, (field31 P (wnTranslate W x) ω - affineComp 1 x (lgfReal P W ω)) (theta d) = -coarsePt P W x ω := by
  filter_upwards [ae_field31_sub_affineComp_eq hW x] with ω h
  rw [h, ofCont_apply]
  simp only [ContinuousMap.const_apply, integral_mul_const, integral_theta, one_mul]

/-- The blueprint's form of `κ_x`: almost surely `κ_x = −c'_x − h₁(0) + γ(2 sphLog(x) + κ_d) + a c_K`. -/
theorem ae_kappaX_eq [NeZero d] (hW : IsWhiteNoise P W) (γ a : ℝ) (x : Rd d) :
    ∀ᵐ ω ∂P, kappaX γ a P W x ω =
      -(field31 P (wnTranslate W x) ω - affineComp 1 x (lgfReal P W ω)) (theta d) - sphereAvg (lgfReal P W ω) 1 0 +
        γ * (2 * sphLog d x + GMCTilings.kappaSphere d) + a * cK d := by
  filter_upwards [ae_cPrime_eq hW x, sphereAvg_lgfReal_ae_eq_neg_hbar_theta hW] with ω h1 h2
  rw [h1, h2, kappaX]
  ring

/-- **The correction** `f_x(z) = κ_x + γ(sphLog(x + z) − sphLog(x))` of C.7.3.2 (as a continuous map; the
`contOf` is inactive for `d ≥ 2`, `fX_apply`). -/
def fX (γ a : ℝ) (P : Measure Ω) (W : WN d → Ω → ℝ) [NeZero d] (x : Rd d) (ω : Ω) : C(Rd d, ℝ) :=
  ContinuousMap.const (Rd d) (kappaX γ a P W x ω) + contOf fun z => γ * (sphLog d (x + z) - sphLog d x)

theorem continuous_sphLog_shift (hd : 2 ≤ d) (γ : ℝ) (x : Rd d) :
    Continuous fun z : Rd d => γ * (sphLog d (x + z) - sphLog d x) :=
  continuous_const.mul (((continuous_sphLog hd).comp (continuous_const.add continuous_id)).sub continuous_const)

theorem fX_apply [NeZero d] (hd : 2 ≤ d) (γ a : ℝ) (x : Rd d) (ω : Ω) (z : Rd d) :
    fX γ a P W x ω z = kappaX γ a P W x ω + γ * (sphLog d (x + z) - sphLog d x) := by
  rw [fX, ContinuousMap.add_apply, ContinuousMap.const_apply, contOf_apply (continuous_sphLog_shift hd γ x)]

theorem fX_zero [NeZero d] (hd : 2 ≤ d) (γ a : ℝ) (x : Rd d) (ω : Ω) : fX γ a P W x ω 0 = kappaX γ a P W x ω := by
  rw [fX_apply hd, add_zero, sub_self, mul_zero, add_zero]

/-- `f_x − f_x(0)` is deterministic: `f_x(z) − f_x(0) = γ(sphLog(x + z) − sphLog(x))`. -/
theorem fX_sub_fX_zero [NeZero d] (hd : 2 ≤ d) (γ a : ℝ) (x : Rd d) (ω : Ω) (z : Rd d) :
    fX γ a P W x ω z - fX γ a P W x ω 0 = γ * (sphLog d (x + z) - sphLog d x) := by
  rw [fX_apply hd, fX_zero hd]; ring

/-- Linearity of three integrals against a test function. -/
theorem integral_test_three (φ : TestRd d) {f g : Rd d → ℝ} (hf : Integrable fun z => φ z * f z)
    (hg : Integrable fun z => φ z * g z) (a b c : ℝ) :
    ∫ z, φ z * (a * f z + b + c * g z) = a * (∫ z, φ z * f z) + b * (∫ z, φ z) + c * ∫ z, φ z * g z := by
  have hφ : Integrable fun z => φ z := integrable_testOn φ
  have e : (fun z => φ z * (a * f z + b + c * g z)) =
      fun z => (a * (φ z * f z) + b * φ z) + c * (φ z * g z) := by
    funext z; ring
  have h1 : Integrable fun z => a * (φ z * f z) := hf.const_mul a
  have h2 : Integrable fun z => b * φ z := hφ.const_mul b
  have h3 : Integrable fun z => c * (φ z * g z) := hg.const_mul c
  rw [e, integral_add (f := fun z => a * (φ z * f z) + b * φ z) (h1.add h2) h3,
    integral_add (f := fun z => a * (φ z * f z)) h1 h2, integral_const_mul, integral_const_mul, integral_const_mul]

/-- **The rooted field in environment coordinates** (blueprint C §C.7.3.2, (7.7′)): for every `x`, almost surely,
for every phase `ϑ`, `τ_x(h̄ + γK̄(x,·)) = H(Env(W^x)) + f_x` as distributions, where `H = envH a Q` is the canonical
field of the environment and `Q = a + γ`. -/
theorem ae_affineComp_rooted_eq [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {γ a Q : ℝ} (hQ : Q = a + γ)
    (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      affineComp 1 x (hbar P W ω + GMCTilings.Normalizer.insF γ x) =
        addFun (envH a Q (envMap P (wnTranslate W x) a (ω, ϑ))) (fX γ a P W x ω) := by
  have hd1 : 1 ≤ d := by omega
  have hQ' : Q - a = γ := by rw [hQ]; ring
  filter_upwards [ae_affineComp_hbar hW x] with ω hω ϑ
  ext φ
  have hlog : Integrable fun z => φ z * Real.log ‖z‖ := by
    have h := (GMCTilings.integrable_mul_log hd1 φ 0).neg
    refine h.congr (ae_of_all _ fun z => ?_)
    show -(-Real.log ‖0 - z‖ * φ z) = φ z * Real.log ‖z‖
    rw [zero_sub, norm_neg]
    ring
  have hsph : Integrable fun z => φ z * sphLog d (x + z) :=
    integrable_testOn_mul φ ((continuous_sphLog hd).comp (continuous_const.add continuous_id))
  rw [affineComp_add, add_apply, hω, addConst_apply, affineComp_insF_apply hd, addFun_apply,
    envH_eq Q (envMap_mem_goodSet P (wnTranslate W x) a (ω, ϑ)), envField_envMap_wnTranslate, addConst_apply,
    sub_apply, smul_apply, logDist_apply hd1, smul_eq_mul, hQ']
  have e1 : (fun z => φ z * (γ * (-Real.log ‖z‖ + sphLog d x + sphLog d (x + z) + GMCTilings.kappaSphere d))) =
      fun z => φ z * ((-γ) * Real.log ‖z‖ + γ * (sphLog d x + GMCTilings.kappaSphere d) + γ * sphLog d (x + z)) := by
    funext z; ring
  have e2 : (fun z => φ z * fX γ a P W x ω z) =
      fun z => φ z * (0 * Real.log ‖z‖ + (kappaX γ a P W x ω - γ * sphLog d x) + γ * sphLog d (x + z)) := by
    funext z; rw [fX_apply hd]; ring
  have e3 : (fun z => φ z * Real.log ‖z - 0‖) = fun z => φ z * Real.log ‖z‖ := by
    funext z; rw [sub_zero]
  rw [e1, e2, e3, integral_test_three φ hlog hsph, integral_test_three φ hlog hsph, kappaX]
  ring

/-! ### The deterministic localization scale `N₀(K)` -/

/-- **`N₀(K)`** (C.7.3.2): for every compact `K` there is a deterministic `N₀ ≥ 1` with
`|γ(sphLog(x + z) − sphLog(x))| ≤ 1` (i.e. `|f_x(z) − f_x(0)| ≤ 1`) for `x ∈ K`, `|z| ≤ 3/N₀`. -/
theorem exists_N0 (hd : 2 ≤ d) (γ : ℝ) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ x ∈ K, ∀ z : Rd d, ‖z‖ ≤ 3 / N₀ → |γ * (sphLog d (x + z) - sphLog d x)| ≤ 1 := by
  have hK' : IsCompact (K + closedBall (0 : Rd d) 3) := hK.add (isCompact_closedBall 0 3)
  have huc := Metric.uniformContinuousOn_iff.1
    (hK'.uniformContinuousOn_of_continuous (continuous_sphLog hd).continuousOn)
  obtain ⟨δ, hδ, hδc⟩ := huc (1 / (|γ| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / δ)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  refine ⟨N, hN0, fun x hx z hz => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hzδ : ‖z‖ < δ := by
    calc ‖z‖ ≤ 3 / N := hz
      _ < δ := by rw [div_lt_iff₀ hNr]; rw [div_lt_iff₀ hδ] at hN; linarith
  have hz3 : ‖z‖ ≤ 3 := hz.trans (by
    rw [div_le_iff₀ hNr]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    linarith)
  have hxK : x ∈ K + closedBall (0 : Rd d) 3 := ⟨x, hx, 0, mem_closedBall_self (by norm_num), add_zero x⟩
  have hxzK : x + z ∈ K + closedBall (0 : Rd d) 3 :=
    ⟨x, hx, z, by rw [mem_closedBall, dist_zero_right]; exact hz3, rfl⟩
  have hdist : dist (x + z) x < δ := by rw [dist_eq_norm, add_sub_cancel_left]; exact hzδ
  have h := hδc (x + z) hxzK x hxK hdist
  rw [Real.dist_eq] at h
  rw [abs_mul]
  calc |γ| * |sphLog d (x + z) - sphLog d x| ≤ |γ| * (1 / (|γ| + 1)) := by gcongr
    _ ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith

end Rooted

end ConformalDimension.Rooting
