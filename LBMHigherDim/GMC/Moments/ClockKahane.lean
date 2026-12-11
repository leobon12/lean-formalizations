import LBMHigherDim.GMC.Moments.KahanePieces
import LBMHigherDim.Brownian.Basic

/-!
# Kahane's inequality for the mollified clock along fixed path pieces (blueprint L1B, Thm L1B.8 Step 1, Lemma L1B.9 (a))

For a fixed path `ω` the mollified clock of GMCTilings is `A^δ_ℓ[µ](ω) = clockApprox µ δ ω ℓ = ∫ pathKernel δ ω ℓ dµ`
(`GMCTilings.clockApprox_eq_integral_pathKernel`), the integral against `µ` of the continuous compactly supported
function `pathKernel δ ω ℓ = ∫_0^ℓ ρ_δ(ω_s − ·) ds`. Hence Lemma L1B.2 (Laplace form) applies to it directly at the level
of the GMC limit (`IsGMCLimitOf.integral_exp_neg_pieces_le_fam`), with no approximation of the field along the path:
* `pathKernel_affMap`: `r^d K^δ_ℓ[ω](z + r u) = r² K^{δ/r}_{ℓ/r²}[S_{z,r} ω](u)` (Brownian scaling of the kernel,
  `S_{z,r} ω = r⁻¹(ω(r²·) − z)` = GMCTilings' `scalePath`);
* `pathKernel_eq_zero_of_far`: the kernel of a piece in `B̄(z, ρ)` vanishes off `B̄(z, ρ + δ)`;
* `IsGMCLimitOf.integral_exp_neg_clockApprox_pieces_le`: for `m` pieces `ω_i([0,ℓ_i]) ⊂ B̄(z_i, r/2)`, `‖z_i‖ ≤ 1`,
  `‖z_i − z_j‖ ≥ 3r`, `δ ≤ r/2`: `E exp(−s Σ_i A^δ_{ℓ_i}[µ](ω_i)) ≤ E exp(−s κ r² e^{G − v/2} Σ_i A^{δ/r}_{ℓ_i/r²}[µ^{(i)}](S_{z_i,r} ω_i))`
  with independent copies `µ^{(i)}`, `G ~ N(0,v)`, `v = β log(1/r) + c₀`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### The path kernel: scaling and support -/

/-- **Brownian scaling of the path kernel**: `r^d K^δ_ℓ[ω](z + r u) = r² K^{δ/r}_{ℓ/r²}[S_{z,r} ω](u)`. -/
theorem pathKernel_affMap {δ : ℝ} (hδ : 0 < δ) {r : ℝ≥0} (hr : 0 < r) (z : Euc d) (ω : BrownianPath d) (ℓ : ℝ≥0)
    (u : Euc d) :
    (r : ℝ) ^ d * GMCTilings.pathKernel δ ω ℓ (z + (r : ℝ) • u) =
      (r : ℝ) ^ 2 * GMCTilings.pathKernel (δ / r) (GMCTilings.scalePath z r ω) (ℓ / r ^ 2) u := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hδr : 0 < δ / r := div_pos hδ hr'
  -- the integrand identity
  have hval : ∀ s : ℝ, (r : ℝ) ^ d * GMCTilings.mollTest δ (ω s.toNNReal) (z + (r : ℝ) • u) =
      GMCTilings.mollTest (δ / r) ((r : ℝ)⁻¹ • (ω s.toNNReal - z)) u := by
    intro s
    have h := GMCTilings.mollTest_scale hr' hδr z (ω s.toNNReal) (z + (r : ℝ) • u)
    have e1 : (r : ℝ)⁻¹ • (z + (r : ℝ) • u - z) = u := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
    have e2 : (r : ℝ) * (δ / r) = δ := by field_simp
    rw [e1, e2] at h
    exact h.symm
  unfold GMCTilings.pathKernel
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hval]
  -- substitute `s = r² v`
  have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := ((ℓ / r ^ 2 : ℝ≥0) : ℝ))
    (fun s => GMCTilings.mollTest (δ / r) ((r : ℝ)⁻¹ • (ω s.toNNReal - z)) u) (c := (r : ℝ) ^ 2) (by positivity)
  rw [mul_zero] at h2
  have hb : (r : ℝ) ^ 2 * ((ℓ / r ^ 2 : ℝ≥0) : ℝ) = ℓ := by
    rw [NNReal.coe_div, NNReal.coe_pow]; field_simp
  rw [hb] at h2
  have h3 : ∫ v in (0 : ℝ)..((ℓ / r ^ 2 : ℝ≥0) : ℝ),
      GMCTilings.mollTest (δ / r) (GMCTilings.scalePath z r ω v.toNNReal) u =
      ∫ v in (0 : ℝ)..((ℓ / r ^ 2 : ℝ≥0) : ℝ),
        GMCTilings.mollTest (δ / r) ((r : ℝ)⁻¹ • (ω ((r : ℝ) ^ 2 * v).toNNReal - z)) u := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hv
    simp only [GMCTilings.scalePath_apply]
    have e : r ^ 2 * v.toNNReal = ((r : ℝ) ^ 2 * v).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hv.1, Real.coe_toNNReal _ (mul_nonneg (by positivity) hv.1), NNReal.coe_pow]
    rw [e]
  rw [h3, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The kernel of a piece carried by `B̄(z, ρ)` vanishes off `B̄(z, ρ + δ)`. -/
theorem pathKernel_eq_zero_of_far {δ : ℝ} (hδ : 0 < δ) {ω : BrownianPath d} {ℓ : ℝ≥0} {z : Euc d} {ρ : ℝ}
    (hω : ∀ s ≤ ℓ, ‖ω s - z‖ ≤ ρ) {y : Euc d} (hy : ρ + δ < ‖y - z‖) : GMCTilings.pathKernel δ ω ℓ y = 0 := by
  refine GMCTilings.pathKernel_eq_zero hδ ω ℓ fun hmem => ?_
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ ω '' Set.Iic ℓ, dist y x ≤ δ := by
    have hc : IsCompact (ω '' Set.Iic ℓ) := GMCTilings.isCompact_image_Iic ω ℓ
    unfold GMCTilings.pathNbhd at hmem
    rw [hc.cthickening_eq_biUnion_closedBall hδ.le] at hmem
    simp only [mem_iUnion, mem_closedBall] at hmem
    obtain ⟨x, hx, h⟩ := hmem
    exact ⟨x, hx, h⟩
  obtain ⟨s, hs, rfl⟩ := hx
  have h1 := hω s hs
  have h2 : ‖y - z‖ ≤ ‖y - ω s‖ + ‖ω s - z‖ := by
    have := norm_add_le (y - ω s) (ω s - z)
    rwa [sub_add_sub_cancel] at this
  rw [dist_eq_norm] at hxy
  linarith

/-! ### Lemma L1B.2 along fixed path pieces -/

section Pieces

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Kahane's inequality for the mollified clock along `m` fixed path pieces** (blueprint L1B, Theorem L1B.8 Step 1 and
Lemma L1B.9 (a), at the level `δ` of the mollified clock): for paths `b i` with `b i ([0, ℓ i]) ⊂ B̄(z_i, r/2)`,
`‖z_i‖ ≤ 1`, `‖z_i − z_j‖ ≥ 3r`, `0 < δ ≤ r/2 ≤ 1/2`, `s ≥ 0`:
`E exp(−s Σ_i A^δ_{ℓ_i}[µ](b_i)) ≤ E exp(−s κ r² e^{G − v/2} Σ_i A^{δ/r}_{ℓ_i/r²}[µ^{(i)}](S_{z_i,r} b_i))`, with `m` independent
copies `µ^{(i)}` (`Measure.pi`), `G ~ N(0, v)`, `v = β log(1/r) + c₀`; `c₀ ≥ 0`, `κ > 0` are absolute. -/
theorem IsGMCLimitOf.integral_exp_neg_clockApprox_pieces_le (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (m : ℕ) [NeZero m] (z : Fin m → Euc d), (∀ i, ‖z i‖ ≤ 1) →
      ∀ r : ℝ≥0, 0 < r → r ≤ 1 → (∀ i j, i ≠ j → 3 * (r : ℝ) ≤ ‖z i - z j‖) →
      ∀ (b : Fin m → BrownianPath d) (ℓ : Fin m → ℝ≥0), (∀ i, ∀ s ≤ ℓ i, ‖b i s - z i‖ ≤ (r : ℝ) / 2) →
      ∀ δ : ℝ, 0 < δ → δ ≤ (r : ℝ) / 2 → ∀ s, 0 ≤ s → ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / r) + c₀ →
        ∫ ω, Real.exp (-(s * ∑ i, GMCTilings.clockApprox (μ ω) δ (b i) (ℓ i))) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * (r : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
            ∑ i, GMCTilings.clockApprox (μ (p.1 i)) (δ / r) (GMCTilings.scalePath (z i) r (b i)) (ℓ i / r ^ 2))))
            ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
  obtain ⟨c₀, κ, hc₀, hκ, hmain⟩ := hμ.integral_exp_neg_pieces_le_fam hX 1
  refine ⟨c₀, κ, hc₀, hκ, fun m _ z hz r hr hr1 hsep b ℓ hb δ hδ hδr s hs v hv => ?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set ψ₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun i u =>
    GMCTilings.pathKernel δ (b i) (ℓ i) (z i + (r : ℝ) • u) with hψ₀
  have hψ : ∀ i, Continuous (ψ₀ i) := fun i =>
    (GMCTilings.continuous_pathKernel hδ (b i) (ℓ i)).comp (continuous_const.add (continuous_const_smul (r : ℝ)))
  have hψc : ∀ i, HasCompactSupport (ψ₀ i) := fun i => by
    have e : ψ₀ i = GMCTilings.pathKernel δ (b i) (ℓ i) ∘
        ((Homeomorph.smulOfNeZero (r : ℝ) hr'.ne').trans (Homeomorph.addLeft (z i))) := by
      funext u; rfl
    rw [e]
    exact (GMCTilings.hasCompactSupport_pathKernel hδ (b i) (ℓ i)).comp_homeomorph _
  have hψ0 : ∀ i u, 0 ≤ ψ₀ i u := fun i u => GMCTilings.pathKernel_nonneg hδ _ _ _
  have hψs : ∀ i u, ψ₀ i u ≠ 0 → ‖u‖ ≤ 1 := by
    intro i u hne
    by_contra hlt
    rw [not_le] at hlt
    refine hne (pathKernel_eq_zero_of_far hδ (hb i) ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr'.le]
    nlinarith
  have h := hmain m z hz r hr' (by exact_mod_cast hr1) hsep ψ₀ hψ hψc hψ0 hψs s hs v hv
  -- the left side
  have hL : ∀ ω, ∑ i, ∫ x, pieceFun (ψ₀ i) (z i) r x ∂(μ ω) =
      ∑ i, GMCTilings.clockApprox (μ ω) δ (b i) (ℓ i) := by
    intro ω
    haveI := hlf ω
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GMCTilings.clockApprox_eq_integral_pathKernel (μ ω) hδ (b i) (ℓ i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pieceFun, hψ₀]
    congr 1
    rw [smul_smul, mul_inv_cancel₀ hr'.ne', one_smul, add_sub_cancel]
  -- the right side
  have hR : ∀ ω' : Ω, ∀ i, (r : ℝ) ^ d * ∫ x, ψ₀ i x ∂(μ ω') =
      (r : ℝ) ^ 2 * GMCTilings.clockApprox (μ ω') (δ / r) (GMCTilings.scalePath (z i) r (b i)) (ℓ i / r ^ 2) := by
    intro ω' i
    haveI := hlf ω'
    rw [GMCTilings.clockApprox_eq_integral_pathKernel (μ ω') (div_pos hδ hr') _ _, ← integral_const_mul,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => pathKernel_affMap hδ hr (z i) (b i) (ℓ i) x)
  have hRsum : ∀ p : (Fin m → Ω) × ℝ, κ * (r : ℝ) ^ d * Real.exp (p.2 - v / 2) * ∑ i, ∫ x, ψ₀ i x ∂(μ (p.1 i)) =
      κ * (r : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
        ∑ i, GMCTilings.clockApprox (μ (p.1 i)) (δ / r) (GMCTilings.scalePath (z i) r (b i)) (ℓ i / r ^ 2) := by
    intro p
    have e1 : κ * (r : ℝ) ^ d * Real.exp (p.2 - v / 2) * ∑ i, ∫ x, ψ₀ i x ∂(μ (p.1 i)) =
        κ * Real.exp (p.2 - v / 2) * ∑ i, (r : ℝ) ^ d * ∫ x, ψ₀ i x ∂(μ (p.1 i)) := by
      rw [← Finset.mul_sum]; ring
    have e2 : κ * (r : ℝ) ^ 2 * Real.exp (p.2 - v / 2) *
        ∑ i, GMCTilings.clockApprox (μ (p.1 i)) (δ / r) (GMCTilings.scalePath (z i) r (b i)) (ℓ i / r ^ 2) =
        κ * Real.exp (p.2 - v / 2) * ∑ i, (r : ℝ) ^ 2 *
          GMCTilings.clockApprox (μ (p.1 i)) (δ / r) (GMCTilings.scalePath (z i) r (b i)) (ℓ i / r ^ 2) := by
      rw [← Finset.mul_sum]; ring
    rw [e1, e2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hR (p.1 i) i
  simp_rw [hL, hRsum] at h
  exact h

end Pieces

end LBMHigherDim
