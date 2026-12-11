import MinkowskiContent.Field.Pairings
import HigherDimLFPP.Field.Symmetry

/-!
# (F3): the exact scaling law of the fine fields (blueprint A §A3.2 (F3))

Source: [MC] §3, (3.3)–(3.4) ("`X^{<r}(r · + z)` has the law of `X`"); blueprint `blueprint/A.md` §A3.2 (F3).

For `r > 0` and `z ∈ ℝ^d` let `T u = z + r u` and `V_T` the similarity isometry of `WN d = L²(ℝ × ℝ^d)`
(HigherDimLFPP's `simL2 (refl) z`, `(V_T f)(t, y) = r^{-(d+1)/2} f(t/r, (y − z)/r)`).

* `wnsFn_testAffinePull`, `wnsFine_testAffinePull`: `k^{φ((·−z)/r)}_{(0,r)} = r^d V_T k^φ_{(0,1)}` (substitution
  `w = z + r u` in the inner integral and `K_t(r v) = r^{-(d+1)/2} K_{t/r}(v)`).
* `wnScale W hr z := W ∘ V_T`, a white noise (`isWhiteNoise_wnScale`).
* `fineShift_ae`: `⟨X^{<r}(r · + z), φ⟩ = (W ∘ V_T)(wnsFine 1 φ)` a.s. (`r = e^{-t}`, `t ≥ 0`); hence
  * **(F3)** `map_fineShift`: `law(X^{<e^{-t}}(e^{-t} · + z)) = law(X)` on `𝒟'(ℝ^d)`;
  * `ae_fineShift_eq`: pathwise, a.s. `X^{<e^{-t}}(e^{-t} · + z) = X[W ∘ V_T]` (the fine field built from the white
    noise `W ∘ V_T`);
  * `map_affineComp_fieldX` (stationarity, `t = 0`): `law(X(· + z)) = law(X)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise scaleKernel simL2 simFun simST)
open HigherDimLQGMetric (DistRd TestRd ofCont affineComp testAffinePull wnsFine wnsFn wnsConv kappa0)

namespace MinkowskiContent.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The scaling identity of the fine vectors -/

/-- `K_t(r v) = r^{-(d+1)/2} K_{r⁻¹ t}(v)` for `r, t > 0`. -/
theorem scaleKernel_smul {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (v : Rd d) :
    scaleKernel (kappa0 d) t (r • v) =
      r ^ (-((d : ℝ) + 1) / 2) * scaleKernel (kappa0 d) (r⁻¹ * t) v := by
  have h1 : t⁻¹ • r • v = (r⁻¹ * t)⁻¹ • v := by
    rw [smul_smul, mul_inv, inv_inv, mul_comm]
  have h2 : t ^ (-((d : ℝ) + 1) / 2) =
      r ^ (-((d : ℝ) + 1) / 2) * (r⁻¹ * t) ^ (-((d : ℝ) + 1) / 2) := by
    rw [← Real.mul_rpow hr.le (by positivity), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simp only [scaleKernel, h1, h2, mul_assoc]

/-- `∫ f = r^d ∫ f(r u + z) du` on `ℝ^d` (`r > 0`). -/
theorem integral_eq_pow_mul_integral_affine {r : ℝ} (hr : 0 < r) (z : Rd d) (f : Rd d → ℝ) :
    ∫ w, f w = r ^ d * ∫ u, f (r • u + z) := by
  have h1 : ∫ u, f (r • u + z) = |(r ^ d)⁻¹| * ∫ v, f (v + z) := by
    have := Measure.integral_comp_smul (volume : Measure (Rd d)) (fun v => f (v + z)) r
    rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
    exact this
  rw [h1, integral_add_right_eq_self, abs_of_pos (inv_pos.2 (pow_pos hr d)), ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]

/-- **The fine representatives under similarities**: `wnsFn (0,r) φ((·−z)/r) = r^d · V_T(wnsFn (0,1) φ)`. -/
theorem wnsFn_testAffinePull {r : ℝ} (hr : 0 < r) (z : Rd d) (φ : TestRd d) (p : ℝ × Rd d) :
    wnsFn (Ioo 0 r) (testAffinePull r z φ : Rd d → ℝ) p =
      r ^ d * simFun (LinearIsometryEquiv.refl ℝ (Rd d)) z r (wnsFn (Ioo 0 1) (φ : Rd d → ℝ)) p := by
  obtain ⟨t, y⟩ := p
  have hmem : r⁻¹ * t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo 0 r := by
    simp only [mem_Ioo, inv_mul_eq_div, div_pos_iff_of_pos_right hr, div_lt_one hr]
  have hO : ∀ v : Rd d, (LinearIsometryEquiv.refl ℝ (Rd d)).symm v = v := fun v => rfl
  simp only [simFun, simST, wnsFn, hO]
  by_cases ht : t ∈ Ioo 0 r
  · rw [indicator_of_mem ht, indicator_of_mem (hmem.2 ht)]
    have ht0 : 0 < t := ht.1
    unfold wnsConv
    rw [integral_eq_pow_mul_integral_affine hr z]
    have e : ∀ u : Rd d, scaleKernel (kappa0 d) t (r • u + z - y) * testAffinePull r z φ (r • u + z) =
        r ^ (-((d : ℝ) + 1) / 2) *
          (scaleKernel (kappa0 d) (r⁻¹ * t) (u - r⁻¹ • (y - z)) * φ u) := by
      intro u
      have e1 : r • u + z - y = r • (u - r⁻¹ • (y - z)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      rw [HigherDimLQGMetric.testAffinePull_apply_affinePt hr.ne', e1, scaleKernel_smul hr ht0]
      ring
    simp_rw [e]
    rw [integral_const_mul]
  · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hmem.1 h)), mul_zero, mul_zero]

/-- **The fine vectors under similarities**: `k^{φ((·−z)/r)}_{(0,r)} = r^d V_T k^φ_{(0,1)}`. -/
theorem wnsFine_testAffinePull [NeZero d] {r : ℝ} (hr : 0 < r) (z : Rd d) (φ : TestRd d) :
    wnsFine r (testAffinePull r z φ) =
      r ^ d • simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z hr (wnsFine 1 φ) := by
  refine Lp.ext ?_
  filter_upwards [HigherDimLQGMetric.coeFn_wnsFine hr (testAffinePull r z φ),
    Lp.coeFn_smul (r ^ d) (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z hr (wnsFine 1 φ)),
    HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z hr (wnsFine 1 φ),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Rd d)) z hr
      (HigherDimLQGMetric.coeFn_wnsFine one_pos φ)] with p h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  exact wnsFn_testAffinePull hr z φ p

/-! ## The rescaled white noise and the law of the rescaled fine field -/

/-- The white noise `W ∘ V_T`, `T u = z + r u`. -/
def wnScale (W : WN d → Ω → ℝ) {r : ℝ} (hr : 0 < r) (z : Rd d) : WN d → Ω → ℝ :=
  fun f => W (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z hr f)

theorem isWhiteNoise_wnScale (hW : IsWhiteNoise P W) {r : ℝ} (hr : 0 < r) (z : Rd d) :
    IsWhiteNoise P (wnScale W hr z) :=
  hW.comp_simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z hr

/-- **Pairings of the rescaled fine field**: `⟨X^{<r}(r · + z), φ⟩ = (W ∘ V_T)(wnsFine 1 φ)` a.s. (`r = e^{-t}`,
`t ≥ 0`). -/
theorem fineShift_ae [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d)
    (φ : TestRd d) :
    (fun ω => fineShift P W t z ω φ) =ᵐ[P] wnScale W (Real.exp_pos (-t)) z (wnsFine 1 φ) := by
  have hr0 : 0 < Real.exp (-t) := Real.exp_pos _
  filter_upwards [fineX_ae hW ht (testAffinePull (Real.exp (-t)) z φ),
    hW.smul_ae (Real.exp (-t) ^ d) (simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z hr0 (wnsFine 1 φ))]
    with ω h1 h2
  simp only [fineShift, HigherDimLQGMetric.affineComp_apply]
  rw [h1, wnsFine_testAffinePull hr0 z φ, h2, wnScale, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hr0 d).ne', one_mul]

/-- **(F3), the exact scaling law**: for `t ≥ 0` and every `z`, `X^{<e^{-t}}(e^{-t} · + z)` has the law of `X` on
`𝒟'(ℝ^d)`. -/
theorem map_fineShift [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    P.map (fineShift P W t z) = P.map (fieldX P W) := by
  have hW' := isWhiteNoise_wnScale hW (Real.exp_pos (-t)) z
  refine ConformalDimension.Field.ext_distRd ?_
  rw [Measure.map_map ConformalDimension.Field.measurable_distEval (measurable_fineShift hW t z),
    Measure.map_map ConformalDimension.Field.measurable_distEval (measurable_fieldX hW)]
  exact hW'.map_eq_of_ae_eq hW (fun φ : TestRd d => wnsFine 1 φ)
    (X := fun φ ω => fineShift P W t z ω φ) (X' := fun φ ω => fieldX P W ω φ)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_fineShift hW t z) φ)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_fieldX hW) φ)
    (fineShift_ae hW ht z) (fieldX_ae hW)

/-- **(F3), pathwise form**: a.s., `X^{<e^{-t}}(e^{-t} · + z)` is the fine field `X` of the white noise `W ∘ V_T`. -/
theorem ae_fineShift_eq [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d) :
    ∀ᵐ ω ∂P, fineShift P W t z ω = fieldX P (wnScale W (Real.exp_pos (-t)) z) ω := by
  have hW' := isWhiteNoise_wnScale hW (Real.exp_pos (-t)) z
  have hj : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P, fineShift P W t z ω (HigherDimLQGMetric.distGen ⊤ j) =
      fieldX P (wnScale W (Real.exp_pos (-t)) z) ω (HigherDimLQGMetric.distGen ⊤ j) := fun j => by
    filter_upwards [fineShift_ae hW ht z (HigherDimLQGMetric.distGen ⊤ j),
      fieldX_ae hW' (HigherDimLQGMetric.distGen ⊤ j)] with ω h1 h2
    rw [h1, h2]
  filter_upwards [ae_all_iff.2 hj] with ω hω
  exact HigherDimLQGMetric.injective_distOn_pairings ⊤ (funext hω)

/-- **The law of `X`** (computed on a fixed white noise; `map_fieldX`: it is the law of `fieldX P W` for every white
noise). -/
def fieldXLaw (d : ℕ) [NeZero d] : Measure (DistRd d) :=
  LQGDimension.ExistAsm.stdP.map (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d))

/-- **The law of `X` does not depend on the white noise**: `P.map (fieldX P W) = fieldXLaw d`. -/
theorem map_fieldX [NeZero d] (hW : IsWhiteNoise P W) : P.map (fieldX P W) = fieldXLaw d := by
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  refine ConformalDimension.Field.ext_distRd ?_
  rw [fieldXLaw, Measure.map_map ConformalDimension.Field.measurable_distEval (measurable_fieldX hW),
    Measure.map_map ConformalDimension.Field.measurable_distEval (measurable_fieldX hW₀)]
  exact hW.map_eq_of_ae_eq hW₀ (fun φ : TestRd d => wnsFine 1 φ)
    (X := fun φ ω => fieldX P W ω φ)
    (X' := fun φ ω => fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω φ)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_fieldX hW) φ)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_fieldX hW₀) φ)
    (fieldX_ae hW) (fieldX_ae hW₀)

instance [NeZero d] : IsProbabilityMeasure (fieldXLaw d) := by
  have := (ConformalDimension.Field.isWhiteNoise_stdWN (d := d)).isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fieldX ConformalDimension.Field.isWhiteNoise_stdWN).aemeasurable).2 inferInstance

/-- **(F3) with the fixed law**: `law(X'_{t,z}) = fieldXLaw d` (`t ≥ 0`). -/
theorem map_fineShift_eq_fieldXLaw [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (z : Rd d) : P.map (fineShift P W t z) = fieldXLaw d := by
  rw [map_fineShift hW ht z, map_fieldX hW]

/-- **Stationarity** (`t = 0`): `X(· + z)` has the law of `X`. -/
theorem map_affineComp_fieldX [NeZero d] (hW : IsWhiteNoise P W) (z : Rd d) :
    P.map (fun ω => affineComp 1 z (fieldX P W ω)) = P.map (fieldX P W) := by
  have h := map_fineShift hW le_rfl z
  have e : fineShift P W 0 z = fun ω => affineComp 1 z (fieldX P W ω) := funext (fineShift_zero z)
  rwa [e] at h

end MinkowskiContent.Field
