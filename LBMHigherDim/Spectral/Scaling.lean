import LBMHigherDim.Spectral.Increase

/-!
# Lemma L3.5: scaling at the origin (blueprint L3, Lemma L3.5)

For `c > 0`: `h' = h^{0,c} = h(c·) − h_c(0)` (`originZoom c`), `λ_c = c^ϰ e^{α h_c(0)}` (`zoomFactor`), `ϰ = 2 + α²/2 − αβ`.
* (a) `ae_scaleMeasure_specGMC`: a.s. `(µ̄)^{[c]} = λ_c µ_{h̄'}` (GMCTilings' `scaleMeasure 0 c`: `c^{2−d} µ̄(c ·)`);
* (b) `ae_pcafClock_scale_specGMC`: a.s., for every `x`, `P_x`-a.s. `F̄_{c²t}(ω) = λ_c F̄'_t(ω^{(c)})` for all `t`;
* (c) `map_zoom_prod_scalePath`: under `normLGFLaw ⊗ P_0`, `(h', B^{(c)})` has the law of `(h, B)`.
Random statements are on the canonical field `(DistRd d, normLGFLaw d)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `h^{0,c} = h(c ·) − h_c(0)` (blueprint L3, §Field inputs). -/
noncomputable def originZoom (c : ℝ) (g : DistRd d) : DistRd d :=
  simNorm c (LinearIsometryEquiv.refl ℝ (Rd d)) 0 g

theorem measurable_originZoom (c : ℝ) : Measurable (originZoom (d := d) c) := measurable_simNorm c _ 0

/-- `ϰ = 2 + α²/2 − αβ` (Definition L3.1). -/
noncomputable def specKappa (α β : ℝ) : ℝ := 2 + α ^ 2 / 2 - α * β

/-- `λ_c = c^ϰ e^{α h_c(0)}` (Lemma L3.5). -/
noncomputable def zoomFactor (α β c : ℝ) (g : DistRd d) : ℝ := c ^ specKappa α β * Real.exp (α * sphereAvg g c 0)

theorem zoomFactor_pos (α β : ℝ) {c : ℝ} (hc : 0 < c) (g : DistRd d) : 0 < zoomFactor α β c g :=
  mul_pos (Real.rpow_pos_of_pos hc _) (Real.exp_pos _)

/-- `φ_β(c z) = c^{−αβ} φ_β(z)`. -/
theorem logDensity_smul (α β : ℝ) {c : ℝ} (hc : 0 < c) (z : Euc d) :
    logDensity α β (c • z) = ENNReal.ofReal (c ^ (-(α * β))) * logDensity α β z := by
  by_cases hz : z = 0
  · subst hz; simp [logDensity_zero]
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [logDensity_of_ne hcz, logDensity_of_ne hz, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), norm_smul,
      Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _)]

/-- **The deterministic core of Lemma L3.5(a)**: if `µ = K · (c ·)_* µ'`, then
`(φ_β µ)^{[c]} = c^{2−d} K c^{−αβ} · φ_β µ'`. -/
theorem scaleMeasure_withDensity_logDensity {μ μ' : Measure (Euc d)} {c : ℝ≥0} (hc : 0 < c) {K : ℝ≥0∞}
    (hμ : μ = K • μ'.map (fun z => (c : ℝ) • z)) (α β : ℝ) :
    GMCTilings.scaleMeasure 0 c (μ.withDensity (logDensity α β)) =
      (ENNReal.ofReal ((c : ℝ) ^ (2 - (d : ℝ))) * K * ENNReal.ofReal ((c : ℝ) ^ (-(α * β)))) •
        μ'.withDensity (logDensity α β) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hsm : Measurable fun z : Euc d => (c : ℝ) • z := measurable_const_smul _
  have hinv : Measurable fun x : Euc d => (c : ℝ)⁻¹ • (x - 0) := (measurable_const_smul _).comp (measurable_id.sub_const _)
  have hfm := measurable_logDensity (d := d) α β
  ext A hA
  rw [GMCTilings.scaleMeasure, Measure.smul_apply, Measure.map_apply hinv hA, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, withDensity_apply _ (hinv hA), withDensity_apply _ hA, hμ, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map (hinv hA) hfm hsm]
  have hpre : (fun z : Euc d => (c : ℝ) • z) ⁻¹' ((fun x : Euc d => (c : ℝ)⁻¹ • (x - 0)) ⁻¹' A) = A := by
    ext z; simp [smul_smul, inv_mul_cancel₀ hc'.ne']
  rw [hpre]
  simp_rw [logDensity_smul α β hc']
  rw [lintegral_const_mul _ hfm]
  ring

/-- `µ_h = K · (c ·)_* µ_{h'}` from Proposition 3.10(a) (FIELD's `ae_canonGMC_image_sim`). -/
theorem measure_eq_smul_map_of_image {μ μ' : Measure (Euc d)} {c : ℝ} (hc : c ≠ 0) {K : ℝ≥0∞}
    (h : ∀ A : Set (Euc d), MeasurableSet A → μ ((fun y => (0 : Euc d) + c • (LinearIsometryEquiv.refl ℝ (Rd d)) y) '' A) =
      K * μ' A) :
    μ = K • μ'.map (fun z => c • z) := by
  have hsm : Measurable fun z : Euc d => c • z := measurable_const_smul _
  ext B hB
  rw [Measure.smul_apply, Measure.map_apply hsm hB, smul_eq_mul, ← h _ (hsm hB)]
  congr 1
  ext y
  simp only [LinearIsometryEquiv.coe_refl, id_eq, zero_add, mem_image, mem_preimage]
  constructor
  · intro hy; exact ⟨c⁻¹ • y, by rwa [smul_smul, mul_inv_cancel₀ hc, one_smul], by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  · rintro ⟨z, hz, rfl⟩; exact hz

/-- **Lemma L3.5(a)** (blueprint L3), on the canonical field: a.s. `c^{2−d} µ̄(c ·) = λ_c µ_{h̄'}`. -/
theorem ae_scaleMeasure_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) (β : ℝ) {c : ℝ≥0}
    (hc : 0 < c) :
    ∀ᵐ g ∂(normLGFLaw d), GMCTilings.scaleMeasure 0 c (specGMC d γ β g) =
      ENNReal.ofReal (zoomFactor (GMCTilings.alpha d γ) β c g) • specGMC d γ β (originZoom c g) := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  set α := GMCTilings.alpha d γ with hα
  have hin : CanonIsGMCOfInput.{0} d α := canonIsGMCOfInput_of_subcritical hd hL1
  filter_upwards [ae_canonGMC_image_sim hin hd hh hc' (LinearIsometryEquiv.refl ℝ (Rd d)) 0] with g hg
  have hμ := measure_eq_smul_map_of_image hc'.ne' (μ := lbmGMC d γ g) (μ' := lbmGMC d γ (originZoom c g)) hg
  rw [specGMC_eq, specGMC_eq, scaleMeasure_withDensity_logDensity hc hμ]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc'.le _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold zoomFactor specKappa
  simp only [id_eq, ← hα]
  have e : (c : ℝ) ^ (2 - (d : ℝ)) * (c ^ ((d : ℝ) + α ^ 2 / 2) * Real.exp (α * sphereAvg g c 0)) *
      c ^ (-(α * β)) = (c ^ (2 - (d : ℝ)) * c ^ ((d : ℝ) + α ^ 2 / 2) * c ^ (-(α * β))) *
        Real.exp (α * sphereAvg g c 0) := by ring
  rw [e, ← Real.rpow_add hc', ← Real.rpow_add hc']
  congr 2
  ring

/-- **Lemma L3.5(b)** (blueprint L3): a.s., if `µ̄ ∈ 𝒦_pb` then for every `x`, `P_x`-a.s.,
`F̄_{c²t}(ω) = λ_c F̄'_t(ω^{(c)})` for all `t`, where `F̄'` is the clock of `µ_{h̄'}` and `ω^{(c)} = c^{−1} ω(c² ·)`. -/
theorem ae_pcafClock_scale_specGMC {γ : ℝ} (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ)) (β : ℝ) {c : ℝ≥0}
    (hc : 0 < c) :
    ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (specGMC d γ β g) → ∀ x : Euc d, ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0,
      pcafClock (specGMC d γ β g) ω (c ^ 2 * t) =
        ENNReal.ofReal (zoomFactor (GMCTilings.alpha d γ) β c g) *
          pcafClock (specGMC d γ β (originZoom c g)) (GMCTilings.scalePath 0 c ω) t := by
  filter_upwards [ae_scaleMeasure_specGMC hγ hL1 β hc] with g hg hK x
  filter_upwards [kato_scale hγ.two_le hK hc 0 x] with ω hω t
  rw [hω, hg, pcafClock_smul ENNReal.ofReal_ne_top]

/-- **Lemma L3.5(c)** (blueprint L3): under `normLGFLaw d ⊗ P_0`, `(h^{0,c}, B^{(c)})` has the law of `(h, B)`. -/
theorem map_zoom_prod_scalePath (hd : 2 ≤ d) {c : ℝ≥0} (hc : 0 < c) :
    ((normLGFLaw d).prod (bm (0 : Euc d))).map (fun q => (originZoom c q.1, GMCTilings.scalePath 0 c q.2)) =
      (normLGFLaw d).prod (bm 0) := by
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : (normLGFLaw d).map (originZoom c) = normLGFLaw d := by
    have := hh.map_simNorm hd hc' (LinearIsometryEquiv.refl ℝ (Rd d)) 0
    rw [Measure.map_id] at this
    exact this
  have h2 : (bm (0 : Euc d)).map (GMCTilings.scalePath 0 c) = bm 0 := by
    rw [bm_map_scalePath 0 0 hc]; simp
  have e : (fun q : DistRd d × BrownianPath d => (originZoom c q.1, GMCTilings.scalePath 0 c q.2)) =
      Prod.map (originZoom c) (GMCTilings.scalePath 0 c) := rfl
  rw [e, ← Measure.map_prod_map _ _ (measurable_originZoom c) (measurable_scalePath 0 c), h1, h2]

end LBMHigherDim
