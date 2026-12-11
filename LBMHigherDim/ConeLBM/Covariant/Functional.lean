import LBMHigherDim.ConeLBM.Covariant.LocMeas
import LBMHigherDim.GMC.L1Phase.Inputs

/-!
# The exactly covariant GMC functional (blueprint L6, Definition L6.3 (b), Lemmas L6.4 (a), (c), L6.5 (c))

`covGMC α δ f = covLim (k ↦ gmcApprox α f (δ k))`: GMCTilings' mollified GMC along a fixed sequence of scales, localized to
windows, glued, its atoms removed (`LocGMC.lean`). Mollification commutes exactly with translations and additive constants
(`gmcApprox_affineComp_one`, `gmcApprox_addConst`), hence:

* **`isCovGMC_covGMC`**: `IsCovGMC (covGMC α δ)` (CLBM2's structure: measurable, locally finite, `𝔐(f(z + ·)) = transR z (𝔐 f)`);
* **`covGMC_addConst`**: `𝔐(f + c) = e^{αc} 𝔐 f`;
* **`ae_covGMC_eq_canonGMC`**: for a sequence `δ` as in Lemma L6.5 (c), `𝔐 H = Ψ_α(H)` for `normLGFLaw`-a.e. `H`
  (`covLim_of_isVagueLimitSeq` and GMC1's absence of atoms, `canonNoAtomsInput_of_lt_sqrt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Rerooting
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Covariance of the mollified GMC -/

theorem gmcDens_affineComp_one (β : ℝ) (z : Rd d) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    gmcDens β (affineComp 1 z h) δ x = gmcDens β h δ (x + z) := by
  have e := gmcDens_coneMove β 0 z one_pos 0 h hδ x
  simp only [GMCTilings.coneMove, Real.log_one, mul_zero, add_zero, addConst_zero, Real.exp_zero, Real.one_rpow,
    one_mul, one_smul] at e
  exact e

theorem gmcDens_addConst (β : ℝ) (c : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    gmcDens β (addConst h c) δ x = Real.exp (β * c) * gmcDens β h δ x := by
  have e := gmcDens_coneMove β 0 0 one_pos c h hδ x
  simp only [GMCTilings.coneMove, Real.log_one, mul_zero, zero_add, affineComp_one_zero, Real.one_rpow, mul_one,
    one_mul, one_smul, add_zero] at e
  exact e

theorem gmcApprox_affineComp_one (β : ℝ) (z : Rd d) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) :
    gmcApprox β (affineComp 1 z h) δ = transR z (gmcApprox β h δ) := by
  have hvol : (volume : Measure (Rd d)).map (trE z) = volume := by
    have : ⇑(trE z) = fun y : Rd d => y + (-z) := by funext y; simp [sub_eq_add_neg]
    rw [this]
    exact map_add_right_eq_self volume (-z)
  rw [transR_eq_map, gmcApprox_eq, gmcApprox_eq]
  have e := withDensity_map_equiv (trE z) volume (fun x => ENNReal.ofReal (gmcDens β h δ (x + z)))
  rw [hvol] at e
  have e2 : (fun x => ENNReal.ofReal (gmcDens β (affineComp 1 z h) δ x)) =
      fun x => ENNReal.ofReal (gmcDens β h δ (x + z)) := by
    funext x
    rw [gmcDens_affineComp_one β z h hδ]
  have e3 : ((fun x => ENNReal.ofReal (gmcDens β h δ (x + z))) ∘ ⇑(trE z)) =
      fun x => ENNReal.ofReal (gmcDens β h δ x) := by
    funext x
    simp
  rw [e2, e, e3]

theorem gmcApprox_addConst (β c : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) :
    gmcApprox β (addConst h c) δ = ENNReal.ofReal (Real.exp (β * c)) • gmcApprox β h δ := by
  rw [gmcApprox_eq, gmcApprox_eq, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [gmcDens_addConst β c h hδ, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### The functional -/

/-- The mollified GMC of `f` along the scales `δ`. -/
def gmcSeq (α : ℝ) (δ : ℕ → ℝ) (f : DistRd d) (k : ℕ) : Measure (Rd d) := gmcApprox α f (δ k)

/-- **The exactly covariant GMC functional** (blueprint L6, Definition L6.3 (b)). -/
def covGMC (α : ℝ) (δ : ℕ → ℝ) (f : DistRd d) : Measure (Rd d) := covLim (gmcSeq α δ f)

variable {α : ℝ} {δ : ℕ → ℝ}

theorem isLocallyFiniteMeasure_gmcSeq (hδ : ∀ k, 0 < δ k) (f : DistRd d) (k : ℕ) :
    IsLocallyFiniteMeasure (gmcSeq α δ f k) := isLocallyFiniteMeasure_gmcApprox α f (hδ k)

theorem measurable_integral_locSeq_gmcSeq (hδ : ∀ k, 0 < δ k) (j k : ℕ) {ψ : Rd d → ℝ} (hψ : Continuous ψ) :
    Measurable fun p : DistRd d × Rd d => ∫ x, ψ x ∂(locSeq (gmcSeq α δ p.1) p.2 j k) := by
  have e : (fun p : DistRd d × Rd d => ∫ x, ψ x ∂(locSeq (gmcSeq α δ p.1) p.2 j k)) =
      fun p => ∫ x, (winCut p.2 j x * ψ x) * gmcDens α p.1 (δ k) x := by
    funext p
    rw [locSeq, integral_withDensity_ofReal_cont (continuous_winCut p.2 j) (winCut_nonneg p.2 j), gmcSeq,
      integral_gmcApprox α p.1 (hδ k)]
    rfl
  rw [e]
  have hD : Measurable fun q : DistRd d × Rd d => gmcDens α q.1 (δ k) q.2 := by
    unfold gmcDens
    exact measurable_const.mul ((measurable_mollField_uncurry (d := d) (hδ k)).const_mul α).exp
  have hF : Measurable fun q : (DistRd d × Rd d) × Rd d => (winCut q.1.2 j q.2 * ψ q.2) * gmcDens α q.1.1 (δ k) q.2 :=
    ((((continuous_winCut_uncurry j).measurable.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hψ.measurable.comp measurable_snd))).mul
      (Measurable.comp (g := fun q : DistRd d × Rd d => gmcDens α q.1 (δ k) q.2)
        (f := fun q : (DistRd d × Rd d) × Rd d => ((q.1.1, q.2) : DistRd d × Rd d)) hD
        (measurable_fst.fst.prodMk measurable_snd))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_locLim_gmcSeq (hδ : ∀ k, 0 < δ k) (f : DistRd d) (j : ℕ) :
    Measurable fun y => locLim (gmcSeq α δ f) y j :=
  Measurable.comp (g := fun p : DistRd d × Rd d => locLim (gmcSeq α δ p.1) p.2 j)
    (f := fun y : Rd d => ((f, y) : DistRd d × Rd d))
    (measurable_locLim (μs := gmcSeq α δ) (fun f k => isLocallyFiniteMeasure_gmcSeq hδ f k)
      (fun j k ψ hψ _ => measurable_integral_locSeq_gmcSeq hδ j k hψ) j) measurable_prodMk_left

/-- **`IsCovGMC`** (blueprint L6, Lemmas L6.4 (a), (c)). -/
theorem isCovGMC_covGMC (hδ : ∀ k, 0 < δ k) : IsCovGMC (covGMC (d := d) α δ) where
  measurable := measurable_covLim (μs := gmcSeq α δ) (fun f k => isLocallyFiniteMeasure_gmcSeq hδ f k)
    (fun j k ψ hψ _ => measurable_integral_locSeq_gmcSeq hδ j k hψ)
  locFin f := isLocallyFiniteMeasure_covLim _
  transl f z := by
    have e : gmcSeq α δ (affineComp 1 z f) = fun k => transR z (gmcSeq α δ f k) := by
      funext k
      exact gmcApprox_affineComp_one α z f (hδ k)
    rw [covGMC, e, covLim_transR _ z (measurable_locLim_gmcSeq hδ f)]
    rfl

/-- **The additive constants** (blueprint L6, Lemma L6.4 (c)): `𝔐(f + c) = e^{αc} 𝔐(f)`. -/
theorem covGMC_addConst (hδ : ∀ k, 0 < δ k) (f : DistRd d) (c : ℝ) :
    covGMC α δ (addConst f c) = ENNReal.ofReal (Real.exp (α * c)) • covGMC α δ f := by
  have e : gmcSeq α δ (addConst f c) = fun k => ENNReal.ofReal (Real.exp (α * c)) • gmcSeq α δ f k := by
    funext k
    exact gmcApprox_addConst α c f (hδ k)
  rw [covGMC, e, covLim_smul _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
    (measurable_locLim_gmcSeq hδ f)]
  rfl

/-- **Identification** (blueprint L6, Lemma L6.5 (b) with `φ = 0`, (c)): along a sequence `δ` for which the mollified GMC of
the normalized LGF converges vaguely a.s. to `Ψ_α`, `𝔐 = Ψ_α` almost surely. -/
theorem ae_covGMC_eq_canonGMC (hd : 2 ≤ d) (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * d))
    (hconv : ∀ᵐ H ∂normLGFLaw d, IsVagueLimitSeq (gmcSeq α δ H) (canonGMC α H)) :
    ∀ᵐ H ∂normLGFLaw d, covGMC α δ H = canonGMC α H := by
  have := isProbabilityMeasure_normLGFLaw' (d := d) hd
  have hna := canonNoAtomsInput_of_lt_sqrt.{0} hd hα0 hα (normLGFLaw_spec d hd).2.1
  filter_upwards [hconv, hna] with H hH hat
  exact covLim_of_isVagueLimitSeq (by omega) hH hat

end LBMHigherDim
