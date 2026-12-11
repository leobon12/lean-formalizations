import LBMHigherDim.GMC.L1Phase.Support
import LBMHigherDim.GMC.Ident.NoAtoms

/-!
# No atoms for every subcritical parameter (packet LBM-GMC1)

Blueprint L1, Theorem L1.7 (iii) in the `L¹` phase: for `α² < 2d`, a.s. `Ψ_α(h)` has no atoms; this is the named input
(N3) `CanonNoAtomsInput d α` (`canonNoAtomsInput_of_sq_lt_two_mul`).

**Route.** GMC2B's proof (`IsNormalizedLGF.ae_canonGMC_singleton_eq_zero_of_sq_lt`: bump functions `b_{z,ρ}`, Fubini over
the centres `z`) with the second moment replaced by a `q`-th moment, `1 < q < 2d/α²`:
`E (∫ b_{z,ρ} dΨ_α(h))^q ≤ K (2ρ)^{ξ(q)}` (`IsNormalizedLGF.exists_lintegral_canonGMC_bumpFn_rpow_le`), from LBM-MOM's
uniform multifractal bound for the mollified field (Prop L1.18), transferred to the Gram–Schmidt martingale
(`IsCovField.lintegral_wickMass_rpow_le_of`) and to the GMC by Fatou (`IsCovField.lintegral_integral_wickGMC_rpow_le`).
Since `ξ(q) − d = (q − 1)(d − α² q/2) > 0`, `E ∫_B (∫ b_{z,ρ} dΨ)^q dz / |B(0,ρ)| = O(ρ^{ξ(q)−d}) → 0`, while an atom of
mass `m` at `x` forces the integrand to be `≥ m^q` on `B̄(x,ρ)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

section Field

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **Fatou from the Gram–Schmidt martingale to the GMC**: if `E µ^δ(f)^q ≤ K` for every `δ ∈ (0,1]`, then
`E (∫ f w_β d𝔐_β(h))^q ≤ K` (`f ≥ 0` in `C_c`, `q ≥ 1`, every real `β`). -/
theorem _root_.GMCTilings.IsCovField.lintegral_integral_wickGMC_rpow_le (hd : 2 ≤ d) (hh : IsCovField h P)
    {β q : ℝ} (hq : 1 ≤ q) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    {K : ℝ≥0∞} (hbd : ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ f) ^ q ∂P ≤ K) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, f x * gmcWeight d β x ∂(wickGMC β (h ω))) ^ q ∂P ≤ K := by
  set F : Rd d → ℝ := fun x => f x * gmcWeight d β x with hFdef
  have hFc : Continuous F := hf.mul (continuous_gmcWeight hd β)
  have hFcs : HasCompactSupport F := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d β x).le
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => wickMass β n (h ω) F ^ q) atTop
      (𝓝 (ENNReal.ofReal (∫ x, F x ∂(wickGMC β (h ω))) ^ q)) := by
    filter_upwards [hh.ae_isVagueLimitSeq_gsWick hd β] with ω hω
    have h1 : Tendsto (fun n => (wickMass β n (h ω) F).toReal) atTop (𝓝 (∫ x, F x ∂(wickGMC β (h ω)))) :=
      (hω.2 F hFc hFcs).congr fun n => integral_gsWick_eq_toReal_wickMass β n (h ω) hFc.measurable hF0
    have h2 := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp h1)
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_toReal (wickMass_lt_top hFc hFcs β n (h ω)).ne]
  have hmeas : ∀ n, AEMeasurable (fun ω => wickMass β n (h ω) F ^ q) P := fun n =>
    (((measurable_wickMass_gsSigma (h := h) β n hFc.measurable).mono (hh.gsSigma_le n) le_rfl).pow_const
      q).aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (∫ x, F x ∂(wickGMC β (h ω))) ^ q ∂P
      = ∫⁻ ω, liminf (fun n => wickMass β n (h ω) F ^ q) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hY] with ω hω
        exact hω.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, wickMass β n (h ω) F ^ q ∂P) atTop := lintegral_liminf_le' hmeas
    _ ≤ K := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
        hh.lintegral_wickMass_rpow_le_of hd hq hf hfc hf0 hbd n)

/-- **`q`-th moments of the canonical map from those of the mollified approximations** (every real `β`, `q ≥ 1`). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.lintegral_lintegral_canonGMC_rpow_le (hH : IsNormalizedLGF h P)
    (hd : 2 ≤ d) {β q : ℝ} (hq : 1 ≤ q) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) {K : ℝ≥0∞}
    (hbd : ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ f) ^ q ∂P ≤ K) :
    ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (f x) ∂(canonGMC β (h ω))) ^ q ∂P ≤ K := by
  have hC := IsNormalizedLGF.isCovField hd hH
  have hFc : Continuous fun x => f x * gmcWeight d β x := hf.mul (continuous_gmcWeight hd β)
  have hFcs : HasCompactSupport fun x => f x * gmcWeight d β x := hfc.mul_right
  have hF0 : ∀ x, 0 ≤ f x * gmcWeight d β x := fun x => mul_nonneg (hf0 x) (gmcWeight_pos d β x).le
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hC.lintegral_integral_wickGMC_rpow_le hd hq hf hfc hf0 hbd)
  filter_upwards [hH.2] with ω hω
  rw [canonGMC_of_sphereAvg_eq_zero β hω, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gmcWeight d β).ennreal_ofReal hf.measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal (hFc.integrable_of_hasCompactSupport hFcs) (ae_of_all _ hF0)]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gmcWeight_pos d β x).le, mul_comm]

/-- **Multifractal bound for the bumps** (Prop L1.18 for GMCTilings' mollifier, uniform in `δ`):
`E µ^δ(b_{z,ρ})^q ≤ K (2ρ)^{ξ(q)}` for `‖z‖ ≤ R`, `2ρ ≤ 1`, `δ ∈ (0,1]` (`1 ≤ q`, `β² q < 2d`). -/
theorem _root_.GMCTilings.IsCovField.exists_lintegral_gmcInt_bumpFn_rpow_le (hd : 2 ≤ d) (hh : IsCovField h P)
    {β q : ℝ} (hq : 1 ≤ q) (hqβ : β ^ 2 * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Rd d, ‖z‖ ≤ R → ∀ ρ, 0 < ρ → 2 * ρ ≤ 1 → ∀ δ, 0 < δ → δ ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ (bumpFn ρ z)) ^ q ∂P ≤
        ENNReal.ofReal (K * (2 * ρ) ^ xiExp d (β ^ 2) q) := by
  obtain ⟨K₀, hK₀, hball⟩ := (hh.isLogCorrFamily_moll hd β).exists_lintegral_chaosMass_ball_rpow_le hq hqβ R
  have hq0 : 0 ≤ q := by linarith
  set N : ℝ := nnKBound d β (R + 1) with hN
  have hN0 : 0 ≤ N := (Real.exp_pos _).le
  refine ⟨N ^ q * K₀, mul_nonneg (Real.rpow_nonneg hN0 q) hK₀, fun z hz ρ hρ h2ρ δ hδ hδ1 => ?_⟩
  have hbS : ∀ x, x ∉ ball z (2 * ρ) → bumpFn ρ z x = 0 := fun x hx => by
    by_contra hne
    exact hx (by rw [mem_ball, dist_eq_norm]; exact norm_sub_lt_of_bumpFn_ne_zero hρ hne)
  have hSR : ∀ x ∈ ball z (2 * ρ), ‖x‖ ≤ R + 1 := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_le_insert' x z
    linarith
  have hpt : ∀ ω, ENNReal.ofReal (gmcInt β (h ω) δ (bumpFn ρ z)) ≤ ENNReal.ofReal (1 * N) *
      chaosMass (volume.restrict (ball z (2 * ρ))) (mollCovFam d β δ) (mollFieldFam β h δ ω) := fun ω =>
    ofReal_gmcInt_le_set hd β (h ω) hδ hδ1 (continuous_bumpFn_right ρ z) (bumpFn_nonneg ρ z) (bumpFn_le_one ρ z)
      isOpen_ball.measurableSet hbS hSR
  calc ∫⁻ ω, ENNReal.ofReal (gmcInt β (h ω) δ (bumpFn ρ z)) ^ q ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (1 * N) * chaosMass (volume.restrict (ball z (2 * ρ))) (mollCovFam d β δ)
          (mollFieldFam β h δ ω)) ^ q ∂P := lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpt ω) hq0
    _ = ENNReal.ofReal N ^ q * ∫⁻ ω, chaosMass (volume.restrict (ball z (2 * ρ))) (mollCovFam d β δ)
          (mollFieldFam β h δ ω) ^ q ∂P := by
        simp_rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal N ^ q * ENNReal.ofReal (K₀ * (2 * ρ) ^ xiExp d (β ^ 2) q) := by
        gcongr
        exact hball z hz (2 * ρ) (by linarith) h2ρ δ hδ hδ1
    _ = ENNReal.ofReal (N ^ q * K₀ * (2 * ρ) ^ xiExp d (β ^ 2) q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hN0 hq0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN0 q), mul_assoc]

end Field

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- `ξ(q) > d` for `1 < q` and `β q < 2d`. -/
theorem lt_xiExp {β q : ℝ} (hq : 1 < q) (hqβ : β * q < 2 * d) : (d : ℝ) < xiExp d β q := by
  unfold xiExp
  have h1 : 0 < q - 1 := by linarith
  have h2 : 0 < (d : ℝ) - β * q / 2 := by linarith
  nlinarith [mul_pos h1 h2]

/-- **Theorem L1.7 (iii), no atoms, every `β² < 2d`**: a.s. the canonical GMC has no atoms. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.ae_canonGMC_singleton_eq_zero_of_sq_lt_two_mul
    (hH : IsNormalizedLGF h P) (hd : 2 ≤ d) {β : ℝ} (hβ : β ^ 2 < 2 * d) :
    ∀ᵐ ω ∂P, ∀ x : Rd d, canonGMC β (h ω) {x} = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hC := IsNormalizedLGF.isCovField hd hH
  obtain ⟨q, hq1, hqβ⟩ := exists_one_lt_of_sq_lt_two_mul hβ
  have hq0 : 0 < q := by linarith
  set ξ : ℝ := xiExp d (β ^ 2) q with hξ
  have hξd : (d : ℝ) < ξ := lt_xiExp hq1 hqβ
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC β (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd β (h ω)
  have hΨm : Measurable fun ω => canonGMC β (h ω) := (measurable_canonGMC' β).comp hC.measurable
  suffices H : ∀ Rn : ℕ, ∀ᵐ ω ∂P, ∀ x : Rd d, ‖x‖ ≤ Rn → canonGMC β (h ω) {x} = 0 by
    filter_upwards [ae_all_iff.2 H] with ω hω x
    exact hω ⌈‖x‖⌉₊ x (Nat.le_ceil _)
  intro Rn
  set R : ℝ := (Rn : ℝ) with hRdef
  have hR0 : 0 ≤ R := Nat.cast_nonneg Rn
  set s : Set (Rd d) := closedBall 0 (R + 3) with hs
  set B : Set (Rd d) := closedBall 0 (R + 1) with hB
  set ρs : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1)) with hρsdef
  have hρpos : ∀ k, 0 < ρs k := fun k => by simp only [hρsdef]; positivity
  have hρ1 : ∀ k, ρs k ≤ 1 := fun k => by
    simp only [hρsdef]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h2ρ : ∀ k, 2 * ρs k ≤ 1 := fun k => by
    simp only [hρsdef]
    rw [mul_one_div, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨K, hK0, hbump⟩ := hC.exists_lintegral_gmcInt_bumpFn_rpow_le hd hq1.le hqβ (R + 1)
  set Gr : ℕ → Ω → Rd d → ℝ := fun k ω z => ∫ x in s, bumpFn (ρs k) z x ∂(canonGMC β (h ω)) with hGr
  have hGr_meas : ∀ k, Measurable fun p : Ω × Rd d => Gr k p.1 p.2 := by
    intro k
    have hcont : ∀ ω, Continuous fun z => Gr k ω z := fun ω => by
      haveI := hlf ω
      exact continuous_parametric_integral_of_continuous (μ := canonGMC β (h ω))
        (f := fun z x => bumpFn (ρs k) z x) (continuous_bumpFn _) (isCompact_closedBall 0 (R + 3))
    have hmeas : ∀ z, Measurable fun ω => Gr k ω z := fun z => by
      have hc : Measurable fun x => ENNReal.ofReal (bumpFn (ρs k) z x) :=
        (continuous_bumpFn_right (ρs k) z).measurable.ennreal_ofReal
      have e : (fun ω => Gr k ω z) = fun ω =>
          (∫⁻ x, s.indicator (fun x => ENNReal.ofReal (bumpFn (ρs k) z x)) x ∂(canonGMC β (h ω))).toReal := by
        funext ω
        haveI := hlf ω
        rw [lintegral_indicator measurableSet_closedBall, ← ofReal_setIntegral_bumpFn,
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall fun x _ => bumpFn_nonneg _ _ _)]
      rw [e]
      exact ((Measure.measurable_lintegral (hc.indicator measurableSet_closedBall)).comp hΨm).ennreal_toReal
    have h1 : Measurable fun p : Rd d × Ω => Gr k p.2 p.1 :=
      measurable_uncurry_of_continuous_of_measurable (u := fun z ω => Gr k ω z) hcont hmeas
    exact Measurable.comp (g := fun p : Rd d × Ω => Gr k p.2 p.1) (f := fun p : Ω × Rd d => (p.2, p.1)) h1
      measurable_swap
  set Y : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ z in B, ENNReal.ofReal (Gr k ω z) ^ q with hY
  have hYm : ∀ k, Measurable (Y k) := fun k =>
    Measurable.lintegral_prod_right' (f := fun p : Ω × Rd d => ENNReal.ofReal (Gr k p.1 p.2) ^ q)
      ((hGr_meas k).ennreal_ofReal.pow_const q)
  set V : ℕ → ℝ≥0∞ := fun k => volume (closedBall (0 : Rd d) (ρs k)) with hV
  have hV0 : ∀ k, V k ≠ 0 := fun k => (measure_closedBall_pos volume 0 (hρpos k)).ne'
  have hVtop : ∀ k, V k ≠ ⊤ := fun k => measure_closedBall_lt_top.ne
  -- lower bound
  have hlow : ∀ k ω (x : Rd d), ‖x‖ ≤ R → canonGMC β (h ω) {x} ^ q ≤ Y k ω / V k := by
    intro k ω x hx
    haveI := hlf ω
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hV0 k)) (Or.inl (hVtop k))]
    have hsub : closedBall x (ρs k) ⊆ B := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have := norm_le_insert' z x
      have h2 := hρ1 k
      rw [sub_zero]
      linarith [norm_sub_rev z x]
    have hkey : ∀ z ∈ closedBall x (ρs k), canonGMC β (h ω) {x} ≤ ENNReal.ofReal (Gr k ω z) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hxs : x ∈ s := by
        rw [hs, mem_closedBall, dist_zero_right]
        linarith
      simp only [hGr]
      rw [ofReal_setIntegral_bumpFn]
      calc canonGMC β (h ω) {x} = ENNReal.ofReal (bumpFn (ρs k) z x) * canonGMC β (h ω) {x} := by
            rw [bumpFn_eq_one (hρpos k) (by rw [norm_sub_rev]; exact hz), ENNReal.ofReal_one, one_mul]
        _ = ∫⁻ y in {x}, ENNReal.ofReal (bumpFn (ρs k) z y) ∂(canonGMC β (h ω)) :=
            (lintegral_singleton (μ := canonGMC β (h ω)) (fun y => ENNReal.ofReal (bumpFn (ρs k) z y)) x).symm
        _ ≤ _ := lintegral_mono_set (singleton_subset_iff.2 hxs)
    calc canonGMC β (h ω) {x} ^ q * V k = ∫⁻ z in closedBall x (ρs k), canonGMC β (h ω) {x} ^ q := by
          rw [setLIntegral_const, volume_closedBall_eq x (ρs k), mul_comm]
      _ ≤ ∫⁻ z in closedBall x (ρs k), ENNReal.ofReal (Gr k ω z) ^ q :=
          setLIntegral_mono' measurableSet_closedBall fun z hz => ENNReal.rpow_le_rpow (hkey z hz) hq0.le
      _ ≤ Y k ω := lintegral_mono_set hsub
  -- expectation bound
  have hE : ∀ k, ∫⁻ ω, Y k ω ∂P ≤ volume B * ENNReal.ofReal (K * (2 * ρs k) ^ ξ) := by
    intro k
    simp only [hY]
    rw [lintegral_lintegral_swap ((hGr_meas k).ennreal_ofReal.pow_const q).aemeasurable]
    refine (setLIntegral_mono' measurableSet_closedBall fun z hz => ?_).trans (setLIntegral_const _ _).le
      |>.trans (le_of_eq (mul_comm _ _))
    rw [mem_closedBall, dist_zero_right] at hz
    calc ∫⁻ ω, ENNReal.ofReal (Gr k ω z) ^ q ∂P
        ≤ ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (bumpFn (ρs k) z x) ∂(canonGMC β (h ω))) ^ q ∂P := by
          refine lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hq0.le
          haveI := hlf ω
          simp only [hGr]
          rw [ofReal_setIntegral_bumpFn]
          exact setLIntegral_le_lintegral _ _
      _ ≤ _ := hH.lintegral_lintegral_canonGMC_rpow_le hd hq1.le (continuous_bumpFn_right (ρs k) z)
          (hasCompactSupport_bumpFn (hρpos k) z) (bumpFn_nonneg _ z) (hbump z hz (ρs k) (hρpos k) (h2ρ k))
  -- the volume of small balls
  set v1 : ℝ≥0∞ := volume (ball (0 : Rd d) 1) with hv1
  have hv10 : v1 ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hv1top : v1 ≠ ⊤ := measure_ball_lt_top.ne
  have hVk : ∀ k, V k = ENNReal.ofReal (ρs k ^ d) * v1 := fun k => by
    simp only [hV, hv1]
    rw [Measure.addHaar_closedBall volume 0 (hρpos k).le, finrank_euclideanSpace_fin]
  have hEZ : ∀ k, ∫⁻ ω, Y k ω / V k ∂P ≤
      volume B * v1⁻¹ * ENNReal.ofReal (K * 2 ^ ξ * ρs k ^ (ξ - d)) := by
    intro k
    have ediv : ∀ ω, Y k ω / V k = Y k ω * (V k)⁻¹ := fun ω => div_eq_mul_inv _ _
    simp_rw [ediv]
    rw [lintegral_mul_const _ (hYm k)]
    have hρd : 0 < ρs k ^ d := pow_pos (hρpos k) d
    have hinv : (V k)⁻¹ = ENNReal.ofReal ((ρs k ^ d)⁻¹) * v1⁻¹ := by
      rw [hVk k, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hρd).ne') (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.ofReal_inv_of_pos hρd]
    have hreal : K * (2 * ρs k) ^ ξ * (ρs k ^ d)⁻¹ = K * 2 ^ ξ * ρs k ^ (ξ - d) := by
      rw [Real.mul_rpow (by norm_num) (hρpos k).le, Real.rpow_sub (hρpos k), Real.rpow_natCast]
      field_simp
    calc (∫⁻ ω, Y k ω ∂P) * (V k)⁻¹
        ≤ volume B * ENNReal.ofReal (K * (2 * ρs k) ^ ξ) * (ENNReal.ofReal ((ρs k ^ d)⁻¹) * v1⁻¹) := by
          rw [hinv]
          gcongr
          exact hE k
      _ = volume B * v1⁻¹ * (ENNReal.ofReal (K * (2 * ρs k) ^ ξ) * ENNReal.ofReal ((ρs k ^ d)⁻¹)) := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hK0 (Real.rpow_nonneg (by linarith [hρpos k]) _)), hreal]
  have hρ0 : Tendsto ρs atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by norm_num) ?_
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine h1.inv_tendsto_atTop.congr fun k => ?_
    simp only [Pi.inv_apply, hρsdef, one_div]
  have hlimE : Tendsto (fun k : ℕ => volume B * v1⁻¹ * ENNReal.ofReal (K * 2 ^ ξ * ρs k ^ (ξ - d)))
      atTop (𝓝 0) := by
    have hfin : volume B * v1⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top measure_closedBall_lt_top.ne (ENNReal.inv_ne_top.2 hv10)
    have hpow : Tendsto (fun k => ρs k ^ (ξ - d)) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (ξ - d) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at hc
      exact hc.comp hρ0
    have h2 : Tendsto (fun k => ENNReal.ofReal (K * 2 ^ ξ * ρs k ^ (ξ - d))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp (hpow.const_mul (K * 2 ^ ξ))
      rw [mul_zero, ENNReal.ofReal_zero] at this
      exact this
    have := ENNReal.Tendsto.const_mul h2 (Or.inr hfin)
    simpa using this
  have hliminf : ∫⁻ ω, liminf (fun k => Y k ω / V k) atTop ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ ω, liminf (fun k => Y k ω / V k) atTop ∂P ≤ liminf (fun k => ∫⁻ ω, Y k ω / V k ∂P) atTop :=
          lintegral_liminf_le (f := fun k ω => Y k ω / V k) fun k => (hYm k).div_const _
      _ ≤ liminf (fun k : ℕ => volume B * v1⁻¹ * ENNReal.ofReal (K * 2 ^ ξ * ρs k ^ (ξ - d))) atTop :=
          liminf_le_liminf (Eventually.of_forall hEZ)
      _ = 0 := hlimE.liminf_eq
  have hae0 : ∀ᵐ ω ∂P, liminf (fun k => Y k ω / V k) atTop = 0 :=
    (lintegral_eq_zero_iff (Measurable.liminf fun k => (hYm k).div_const _)).1 hliminf
  filter_upwards [hae0] with ω hω x hx
  have h1 : canonGMC β (h ω) {x} ^ q ≤ liminf (fun k => Y k ω / V k) atTop :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k => hlow k ω x hx)
  rw [hω] at h1
  have h2 : canonGMC β (h ω) {x} ^ q = 0 := le_antisymm h1 bot_le
  rcases ENNReal.rpow_eq_zero_iff.1 h2 with h3 | h3
  · exact h3.1
  · exact absurd h3.2 (not_lt.2 hq0.le)

end Normalized

/-- **The named input (N3), Theorem L1.7 (iii), every `α² < 2d`**: a.s. `Ψ_α(h)` has no atoms. -/
theorem canonNoAtomsInput_of_sq_lt_two_mul (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < 2 * d) :
    CanonNoAtomsInput.{u} d α :=
  fun hh => hh.ae_canonGMC_singleton_eq_zero_of_sq_lt_two_mul hd hα

end LBMHigherDim
