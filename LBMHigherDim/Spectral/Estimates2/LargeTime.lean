import LBMHigherDim.Spectral.Estimates2.Gauss
import LBMHigherDim.GMC.Moments.Remaining

/-!
# Lemma L3.11, the probabilistic part: `J < ∞` a.s. from (NEG) (packet LBM-SPEC3)

Blueprint L3, Lemma L3.11 (`d = 2`, large times): it suffices that a.s.
`J = ∫_1^∞ E_0[min(1, F̄_{t/2}^{−1})] dt/t < ∞` (SPEC2's `SpecLargeTimeStatement`). We prove it for every `d ≥ 2` from
MOM3's `NEGStatement` (Theorem L1B.10; only `q = 1`, `t = 1` is used):
* `J ≤ 1 + 3 Σ_m E_0[min(1, F̄_{4^m}^{−1})]` (the clock is nondecreasing; `SpecEst2.setLIntegral_Ioi_one_le_tsum`);
* `F̄_{4^m}(ω) = λ_{2^m} F̄'_1(ω^{(2^m)})` (Lemma L3.5(b), SPEC1's `ae_pcafClock_scale_specGMC`), and
  `min(1,(λY)^{−1}) ≤ 1{λ < v_m} + v_m^{−1} Y^{−1}` with `v_m = 2^{mϰ/2}`;
* `(h', B^{(c)}) ∼ (h, B)` (Lemma L3.5(c), `map_zoom_prod_scalePath`), so
  `E E_0[min(1, F̄_{4^m}^{−1})] ≤ P(λ_{2^m} < v_m) + v_m^{−1} E E_0[F̄_1^{−1}]`;
* `P(λ_{2^m} < v_m) ≤ C ρ^m` (`SpecEst2.normLGFLaw_zoomFactor_lt_le`), so `E Σ_m < ∞`.
The blueprint's route (`∫ du/u` against the law of `Y`, `log₊`) is replaced by this dyadic sum; no joint measurability in
`t` is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {γ : ℝ}

namespace SpecEst2

/-- `min(1,(λY)^{-1}) ≤ 1_S(x) + v^{-1} Y^{-1}` whenever `λ < v` forces `x ∈ S`. -/
theorem min_inv_mul_le_indicator {X : Type*} (S : Set X) (x : X) {l v : ℝ} (hv : 0 < v) (hS : l < v → x ∈ S)
    (Y : ℝ≥0∞) : min 1 (ENNReal.ofReal l * Y)⁻¹ ≤ S.indicator 1 x + ENNReal.ofReal v⁻¹ * Y⁻¹ := by
  refine (min_inv_mul_le hv Y).trans (add_le_add ?_ le_rfl)
  by_cases h : l < v
  · rw [indicator_of_mem (show l ∈ {x : ℝ | x < v} from h), indicator_of_mem (hS h)]; rfl
  · rw [indicator_of_notMem (show l ∉ {x : ℝ | x < v} from h)]; exact zero_le

/-- `(2·4^m)₊ / 2 = (2^m)² · 1` in `ℝ≥0`. -/
theorem toNNReal_two_mul_four_pow_div_two (m : ℕ) :
    (2 * 4 ^ m : ℝ).toNNReal / 2 = ((2 : ℝ≥0) ^ m) ^ 2 * 1 := by
  ext
  rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

/-- `Σ_m ofReal(K r^m) < ∞` for `0 ≤ r < 1`. -/
theorem tsum_ofReal_mul_pow_lt_top {K r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, ENNReal.ofReal (K * r ^ m) < ⊤ := by
  have hle : ∀ m : ℕ, ENNReal.ofReal (K * r ^ m) ≤ ENNReal.ofReal K * ENNReal.ofReal r ^ m := fun m => by
    rw [ENNReal.ofReal_mul' (pow_nonneg hr0 m), ENNReal.ofReal_pow hr0]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 ?_))
  exact ENNReal.ofReal_lt_one.2 hr1

end SpecEst2

/-- **Lemma L3.11, its probabilistic part** (blueprint L3), on the canonical field, for every `d ≥ 2`, from (NEG)
(MOM3's `NEGStatement`, Theorem L1B.10): a.s. `J = ∫_1^∞ E_0[min(1, F̄_{t/2}^{−1})] dt/t < ∞`. -/
theorem ae_lintegral_min_inv_pcafClock_lt_top (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hNEG : NEGStatement d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ g ∂(normLGFLaw d),
      ∫⁻ t in Ioi (1 : ℝ), (∫⁻ ω, min 1 (pcafClock (specGMC d γ β g) ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d))) *
        ENNReal.ofReal t⁻¹ < ⊤ := by
  have hd := hγ.two_le
  have hP := (normLGFLaw_spec d hd).1
  set P := normLGFLaw d with hPdef
  set Q := P.prod (bm (0 : Euc d)) with hQdef
  set α := GMCTilings.alpha d γ with hα
  set κ := specKappa α β with hκdef
  have hκ : 0 < κ := specKappa_pos hγ hβ
  have hαpos : 0 < α := hγ.alpha_pos
  set Mf : DistRd d → Measure (Euc d) := locFinCut (specGMC d γ β) with hMf
  have hMm := measurable_specGMC d γ β
  set Y : DistRd d × BrownianPath d → ℝ≥0∞ := fun q => (pcafClock (Mf q.1) q.2 1)⁻¹ with hYdef
  have hY : Measurable Y := (measurable_pcafClock_locFinCut hMm 1).inv
  set c : ℕ → ℝ≥0 := fun m => 2 ^ m with hcdef
  have hc : ∀ m, 0 < c m := fun m => by positivity
  have hcR : ∀ m, ((c m : ℝ≥0) : ℝ) = (2 : ℝ) ^ m := fun m => by simp [hcdef]
  set T : ℕ → DistRd d × BrownianPath d → DistRd d × BrownianPath d :=
    fun m q => (originZoom (c m) q.1, GMCTilings.scalePath 0 (c m) q.2) with hTdef
  have hT : ∀ m, Measurable (T m) := fun m =>
    ((measurable_originZoom _).comp measurable_fst).prodMk ((measurable_scalePath 0 _).comp measurable_snd)
  have hTQ : ∀ m, Q.map (T m) = Q := fun m => map_zoom_prod_scalePath hd (hc m)
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos hγ.alpha_lt_sqrt
  have hK : ∀ᵐ g ∂P, IsKatoPB (specGMC d γ β g) := (ae_isKatoPB_specGMC hγ hL1 hA4 hβ).mono fun g hg => hg.1
  have hKZ : ∀ m, ∀ᵐ g ∂P, IsKatoPB (specGMC d γ β (originZoom (c m) g)) := fun m =>
    ae_originZoom hd (by exact_mod_cast hc m) hK
  -- (NEG) with `q = 1`, `t = 1`
  have hN : ∫⁻ q, Y q ∂Q < ⊤ := by
    have h := hNEG P id (isNormalizedLGF_normLGFLaw hd) β hβ 1 one_pos 1 one_pos
    rw [hQdef, lintegral_prod _ hY.aemeasurable]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [hK] with g hg
    simp only [hYdef, hMf, locFinCut_of_isLocallyFinite hg.1, ENNReal.rpow_neg_one, id]
    rfl
  -- the per-scale terms
  set φ : ℕ → DistRd d → ℝ≥0∞ := fun m g =>
    ∫⁻ ω, min 1 (pcafClock (specGMC d γ β g) ω (c m ^ 2 * 1))⁻¹ ∂(bm (0 : Euc d)) with hφdef
  set φ' : ℕ → DistRd d → ℝ≥0∞ := fun m g =>
    ∫⁻ ω, min 1 (pcafClock (Mf g) ω (c m ^ 2 * 1))⁻¹ ∂(bm (0 : Euc d)) with hφ'def
  have hφ'm : ∀ m, Measurable (φ' m) := fun m =>
    (measurable_const.min (measurable_pcafClock_locFinCut hMm _).inv).lintegral_prod_right'
  have hφφ' : ∀ m, φ m =ᵐ[P] φ' m := fun m => by
    filter_upwards [hK] with g hg
    simp only [hφdef, hφ'def, hMf, locFinCut_of_isLocallyFinite hg.1]
  set v : ℕ → ℝ := fun m => Real.exp (m * Real.log 2 * κ / 2) with hvdef
  have hvpos : ∀ m, 0 < v m := fun m => Real.exp_pos _
  set bad : ℕ → Set (DistRd d) := fun m => {g | zoomFactor α β (c m) g < v m} with hbad
  have hbadm : ∀ m, MeasurableSet (bad m) := fun m =>
    measurableSet_lt (measurable_zoomFactor α β _) measurable_const
  have hstep : ∀ m, ∫⁻ g, φ' m g ∂P ≤ P (bad m) + ENNReal.ofReal (v m)⁻¹ * ∫⁻ q, Y q ∂Q := by
    intro m
    have hYT : Measurable fun q => Y (T m q) := hY.comp (hT m)
    have hpt : ∀ᵐ g ∂P, φ' m g ≤
        (bad m).indicator 1 g + ENNReal.ofReal (v m)⁻¹ * ∫⁻ ω, Y (T m (g, ω)) ∂(bm (0 : Euc d)) := by
      filter_upwards [hK, hKZ m, ae_pcafClock_scale_specGMC hγ hL1 β (hc m)] with g hg hgZ hsc
      have hYg : Measurable fun ω => Y (T m (g, ω)) := hYT.comp measurable_prodMk_left
      have hlin : ∫⁻ ω, ((bad m).indicator 1 g + ENNReal.ofReal (v m)⁻¹ * Y (T m (g, ω))) ∂(bm (0 : Euc d)) =
          (bad m).indicator 1 g + ENNReal.ofReal (v m)⁻¹ * ∫⁻ ω, Y (T m (g, ω)) ∂(bm (0 : Euc d)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hYg]
      rw [← hlin]
      simp only [hφ'def, hMf, locFinCut_of_isLocallyFinite hg.1]
      refine lintegral_mono_ae ?_
      filter_upwards [hsc hg 0] with ω hω
      rw [hω 1]
      have e : Y (T m (g, ω)) =
          (pcafClock (specGMC d γ β (originZoom (c m) g)) (GMCTilings.scalePath 0 (c m) ω) 1)⁻¹ := by
        simp only [hYdef, hTdef, hMf, locFinCut_of_isLocallyFinite hgZ.1]
      rw [e]
      exact SpecEst2.min_inv_mul_le_indicator (bad m) g (hvpos m) (fun h => h) _
    have e1 : ∫⁻ q, Y (T m q) ∂Q = ∫⁻ q, Y q ∂Q := by rw [← lintegral_map hY (hT m), hTQ m]
    have e2 : ∫⁻ q, Y (T m q) ∂Q = ∫⁻ g, ∫⁻ ω, Y (T m (g, ω)) ∂(bm (0 : Euc d)) ∂P :=
      lintegral_prod _ hYT.aemeasurable
    calc ∫⁻ g, φ' m g ∂P ≤ ∫⁻ g, ((bad m).indicator 1 g +
            ENNReal.ofReal (v m)⁻¹ * ∫⁻ ω, Y (T m (g, ω)) ∂(bm (0 : Euc d))) ∂P := lintegral_mono_ae hpt
      _ = P (bad m) + ENNReal.ofReal (v m)⁻¹ * ∫⁻ q, Y q ∂Q := by
          rw [lintegral_add_left (measurable_one.indicator (hbadm m)), lintegral_indicator_one (hbadm m),
            lintegral_const_mul _ hYT.lintegral_prod_right', ← e2, e1]
  -- the sum over scales
  set s : ℝ := κ ^ 2 / (8 * α ^ 2) with hs
  set K : ℝ := Real.exp ((2 * sphEnergy d + 2 * Real.log 2) * s) with hK'
  have hbadle : ∀ m, P (bad m) ≤ ENNReal.ofReal (K * Real.exp (-(s * Real.log 2)) ^ m) := by
    intro m
    have h := SpecEst2.normLGFLaw_zoomFactor_lt_le hd hαpos hκ m
    have e : bad m = {g | zoomFactor α β ((2 : ℝ) ^ m) g < Real.exp (m * Real.log 2 * specKappa α β / 2)} := by
      ext g; simp only [hbad, hcR, hvdef, hκdef, mem_ofPred_eq]
    rw [e]; exact h
  have hvinv : ∀ m, ENNReal.ofReal (v m)⁻¹ = ENNReal.ofReal (1 * Real.exp (-(Real.log 2 * κ / 2)) ^ m) := by
    intro m
    rw [one_mul, ← Real.exp_nat_mul, hvdef, ← Real.exp_neg]
    congr 2; ring
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∫⁻ g, ∑' m, φ m g ∂P < ⊤ := by
    rw [lintegral_tsum fun m => (hφ'm m).aemeasurable.congr (hφφ' m).symm]
    have hle : ∀ m, ∫⁻ g, φ m g ∂P ≤ ENNReal.ofReal (K * Real.exp (-(s * Real.log 2)) ^ m) +
        ENNReal.ofReal (1 * Real.exp (-(Real.log 2 * κ / 2)) ^ m) * ∫⁻ q, Y q ∂Q := fun m => by
      rw [lintegral_congr_ae (hφφ' m), ← hvinv]
      exact (hstep m).trans (add_le_add (hbadle m) le_rfl)
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    refine ENNReal.add_lt_top.2 ⟨SpecEst2.tsum_ofReal_mul_pow_lt_top (Real.exp_pos _).le ?_,
      ENNReal.mul_lt_top (SpecEst2.tsum_ofReal_mul_pow_lt_top (Real.exp_pos _).le ?_) hN⟩
    · rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by rw [neg_lt_zero]; positivity)
    · rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by rw [neg_lt_zero]; positivity)
  have hSm : AEMeasurable (fun g => ∑' m, φ m g) P :=
    (Measurable.tsum hφ'm).aemeasurable.congr (by
      filter_upwards [ae_all_iff.2 hφφ'] with g hg
      exact tsum_congr fun m => (hg m).symm)
  filter_upwards [hK, ae_lt_top' hSm hsum.ne] with g hg hS
  have := hg.1
  set a : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ ω, min 1 (pcafClock (specGMC d γ β g) ω (t.toNNReal / 2))⁻¹ ∂(bm (0 : Euc d)) with hadef
  have ha : ∀ s t : ℝ, 1 < s → s ≤ t → a t ≤ a s := fun s t _ hst => lintegral_mono fun ω =>
    min_le_min le_rfl (ENNReal.inv_le_inv.2 (PCAF.monotone_pcafClock ω
      (div_le_div_of_nonneg_right (Real.toNNReal_le_toNNReal hst) zero_le)))
  have ha1 : ∀ t, a t ≤ 1 := fun t => (lintegral_mono fun ω => min_le_left _ _).trans (by simp)
  have e : ∀ m : ℕ, a (2 * 4 ^ m) = φ m g := fun m => by
    simp only [hadef, hφdef, SpecEst2.toNNReal_two_mul_four_pow_div_two, hcdef]
  refine lt_of_le_of_lt (SpecEst2.setLIntegral_Ioi_one_le_tsum a ha ha1)
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (by norm_num) ?_⟩)
  rw [tsum_congr e]
  exact hS

/-- **`SpecLargeTimeStatement` from (NEG)** (blueprint L3, Lemma L3.11 with Theorem L1B.10). -/
theorem specLargeTimeStatement_of_NEG (hγ : Subcritical d γ)
    (hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ))
    (hNEG : NEGStatement d γ) : SpecLargeTimeStatement d γ :=
  fun _ _ hβ => ae_lintegral_min_inv_pcafClock_lt_top hγ hL1 hNEG hβ

end LBMHigherDim
