import PositiveQMetric.S07.ConvolutionModel
import PositiveQMetric.S03.Unconditional
import PositiveQMetric.Prelim.E21PolynomialOscillationPairs
import PositiveQMetric.Prelim.E21LocalSupMomentBridge
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.Prelim.E21StationaryMoment
import PositiveQMetric.Prelim.E21LocalMomentAll
import PositiveQMetric.Prelim.E21StationaryLocalMoment
import PositiveQMetric.Prelim.E21StationaryCoupling

/-!
# §2 and §3 inputs of §7, discharged for the actual field

The §7 theorems take the §2/§3 facts they use as named inputs (`S07/Inputs.lean`,
`S04/Inputs.lean`, `S04/B_Inputs.lean`). This module proves them for the actual
fields of the paper on the given white-noise space (packet F-0, as used by §3 in
`S03/SourceBridge.lean`):

* `srcH`: the continuous sharp fields `H_n` (`IsSharpVersion`), `n ∈ ℕ`;
* `srcX`: the stationary convolution field `X_n = H_{(0,∞)} * ρ_{2^{-n}}`;
* `srcG j m = H_m * ρ_{2^{-(j+m)}}` and `srcF j m = X^f_{m,j+m}`: the exact split of
  `X_{j+m}` after deleting `m` scales ((2.10), `fine_convolution_*_unconditional`).

Producers used: E-21 (Lemma 2.5 for the sharp and stationary fields), F-0 and
§3 (`S03/Unconditional.lean`, Proposition 3.3 with no inputs). Each adapter only
rewrites forms (dyadic scales, index shifts, box/ball suprema, one-sided
mollifier bounds).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

section Fields

variable {d : ℕ} {Ω : Type*}

/-- The sharp fields `H_n`, `n ∈ ℕ`, of the actual source realization. -/
def srcH (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  sourceSharp Hs hc n ω

/-- The stationary convolution fields `X_n`, `n ∈ ℕ`. -/
def srcX (ρ : Mollifier d) (Fd : Ω → Distribution d) (n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  sourceStationary ρ Fd n ω

/-- The coarse part `G_{j,m} = H_m * ρ_{2^{-(j+m)}}` of `X_{j+m}`. -/
def srcG (ρ : Mollifier d) (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (j m : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  coarseConvolution ρ (fun t => sourceSharp Hs hc t ω) (m : ℝ≥0) ((j + m : ℕ) : ℝ≥0)

/-- The fine part `X^f_{m,j+m}` of `X_{j+m}`. -/
def srcF (ρ : Mollifier d) (Fd : Ω → Distribution d) (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (j m : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  sourceFine ρ Fd Hs hc (natCutoffs m (j + m) (Nat.le_add_left m j)) ω

end Fields

section Adapters

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {Fd : Ω → Distribution d}
  {Hs : ℝ≥0 → Space d → Ω → ℝ}

theorem sharpVersion_nat_band {K : NoiseKernel d} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    (m : ℕ) :
    HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(m : ℝ))) 1 (Hs m) := by
  have h := hH (m : ℝ≥0)
  simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] using h

/-- **`E21PolynomialOscillationInput`** for the actual sharp field (E-21, (2.14)). -/
theorem e21PolynomialOscillationInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    E21PolynomialOscillationInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) :=
  sharp_field_polynomial_oscillation_pairs K.2 hW (H := fun n => Hs n)
    (sharpVersion_nat_band hH)

/-- **`E21LocalSupMomentInput`** for the actual sharp and stationary fields (E-21, (2.13)). -/
theorem e21LocalSupMomentInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    E21LocalSupMomentInput P (fun k x ω => srcH Hs (fun k => (hH k).continuous) k ω x)
      (fun k x ω => srcX ρ Fd k ω x) :=
  local_sup_moment_sharp_stationary K ρ hW hF (H := fun k => Hs k) (fun k => hH k)

/-- A supremum of a function over a nonempty bounded-above set is at most the supremum of
its absolute value. -/
theorem iSup_le_iSup_abs_box {d : ℕ} (f : C(Space d, ℝ)) (x₀ : Space d) {R : ℝ} (hR : 0 ≤ R) :
    (⨆ z : HigherDimLFPP.Osc.box x₀ R, f z) ≤ ⨆ z : HigherDimLFPP.Osc.box x₀ R, |f z| := by
  letI : CompactSpace (HigherDimLFPP.Osc.box x₀ R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x₀ _)
  haveI : Nonempty (HigherDimLFPP.Osc.box x₀ R) :=
    ⟨⟨x₀, fun i => by simpa only [sub_self, abs_zero] using hR⟩⟩
  have hb : BddAbove (range fun z : HigherDimLFPP.Osc.box x₀ R => |f z|) :=
    (isCompact_range ((continuous_abs.comp f.continuous).comp continuous_subtype_val)).bddAbove
  exact ciSup_mono hb (fun z => le_abs_self _)

theorem measurable_iSup_abs_box {d : ℕ} (x₀ : Space d) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun f : C(Space d, ℝ) => ⨆ z : HigherDimLFPP.Osc.box x₀ R, |f z|) := by
  letI : CompactSpace (HigherDimLFPP.Osc.box x₀ R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x₀ _)
  letI : Nonempty (HigherDimLFPP.Osc.box x₀ R) :=
    ⟨⟨x₀, fun i => by simpa only [sub_self, abs_zero] using hR⟩⟩
  exact LQGMetric.DDDF.measurable_iSup_of_continuous
    (fun f => continuous_abs.comp (f.continuous.comp continuous_subtype_val))
    (fun z => continuous_abs.measurable.comp (continuous_eval_const z.1).measurable)

/-- From an exponential moment of `sup |f|` to one of `sup f`. -/
theorem exp_sup_moment_of_abs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(Space d, ℝ)} (hY : Measurable Y) {R u B : ℝ} (hR : 0 ≤ R) (hu : 0 < u)
    (hint : Integrable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R,
      |Y ω z|)) P)
    (hle : (∫ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |Y ω z|) ∂P) ≤ B) :
    Integrable (fun ω => Real.exp (u * s07_globalSup (Y ω) R)) P ∧
      (∫ ω, Real.exp (u * s07_globalSup (Y ω) R) ∂P) ≤ B := by
  have hpt : ∀ ω, Real.exp (u * s07_globalSup (Y ω) R) ≤
      Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |Y ω z|) := fun ω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (iSup_le_iSup_abs_box (Y ω) 0 hR) hu.le)
  have hm : Measurable (fun ω => Real.exp (u * s07_globalSup (Y ω) R)) :=
    (((measurable_s07_globalSup hR).comp hY).const_mul u).exp
  have hI : Integrable (fun ω => Real.exp (u * s07_globalSup (Y ω) R)) P :=
    hint.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  exact ⟨hI, (integral_mono hI hint hpt).trans hle⟩

/-- **`S02GlobalSupMomentInput`** for the actual sharp and stationary fields (E-21, 2.5(1)). -/
theorem s02GlobalSupMomentInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02GlobalSupMomentInput P (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd) := by
  intro u R hu hR
  obtain ⟨C1, hC1, h1⟩ := sharp_field_exp_sup_abs K.2 hR.le hu
  obtain ⟨C2, hC2, h2⟩ := stationary_field_exp_sup_abs K ρ hW hF
    (HigherDimLFPP.Osc.box (0 : Space d) R)
    (HigherDimLFPP.Osc.isCompact_box (0 : Space d) R).isBounded u hu
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C1 * Real.log 2 + C1 + C2, by positivity, fun k => ⟨?_, ?_⟩⟩
  · have hk := h1 hW (a := (2 : ℝ) ^ (-(k : ℝ))) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) (sharpVersion_nat_band hH k) 0
    have hlog : Real.log (1 / (2 : ℝ) ^ (-(k : ℝ))) = k * Real.log 2 := by
      rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
    rw [hlog] at hk
    have hHm : Measurable (srcH Hs (fun k => (hH k).continuous) k) :=
      measurable_continuousMap_of_eval (fun x => (hH k).measurable x)
    refine exp_sup_moment_of_abs hHm hR.le hu hk.1 (hk.2.trans (Real.exp_le_exp.mpr ?_))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hC1.le hk0, mul_nonneg hC2.le hk0]
  · obtain ⟨hi, hb⟩ := h2 k
    have hXm : Measurable (srcX ρ Fd k) := measurable_sourceStationary ρ hF.measurable k
    refine exp_sup_moment_of_abs hXm hR.le hu hi (hb.trans (Real.exp_le_exp.mpr ?_))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hC1.le hk0, mul_nonneg hL2.le hk0, mul_nonneg (mul_nonneg hC1.le hL2.le) hk0]

/-- **`S02ExactIndependentSplitInput`** for the actual stationary field (F-0 / §3, (2.10)). -/
theorem s02ExactIndependentSplitInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02ExactIndependentSplitInput P (fun n x ω => srcX ρ Fd n ω x)
      (fun n ω => (srcX ρ Fd n ω).continuous)
      (srcG ρ Hs (fun k => (hH k).continuous)) (srcF ρ Fd Hs (fun k => (hH k).continuous)) := by
  have hFm : ∀ j m, Measurable (srcF ρ Fd Hs (fun k => (hH k).continuous) j m) := fun j m =>
    measurable_sourceFine ρ hF.measurable (fun k => (hH k).continuous) (fun k => (hH k).measurable) _
  have hsplit : ∀ j m ω x, srcX ρ Fd (j + m) ω x =
      srcG ρ Hs (fun k => (hH k).continuous) j m ω x +
        srcF ρ Fd Hs (fun k => (hH k).continuous) j m ω x := by
    intro j m ω x
    exact fine_convolution_split_unconditional (Fd := Fd) ρ hH ω m (j + m) (Nat.le_add_left m j) x
  refine ⟨fun j m => ⟨?_, hFm j m⟩, fun j m => ae_of_all _ fun ω x => hsplit j m ω x,
    fun j m => ?_, fun j m z => ?_⟩
  · refine measurable_continuousMap_of_eval (fun x => ?_)
    have hX : Measurable fun ω => srcX ρ Fd (j + m) ω x :=
      (ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hF.measurable _)
    have hFx : Measurable fun ω => srcF ρ Fd Hs (fun k => (hH k).continuous) j m ω x :=
      (ContinuousMap.measurable_eval x).comp (hFm j m)
    have heq : (fun ω => srcG ρ Hs (fun k => (hH k).continuous) j m ω x) =
        fun ω => srcX ρ Fd (j + m) ω x - srcF ρ Fd Hs (fun k => (hH k).continuous) j m ω x := by
      funext ω; rw [hsplit]; ring
    rw [heq]; exact hX.sub hFx
  · exact fine_convolution_independent_unconditional hW K hF ρ hH (Nat.le_add_left m j)
  · have h := fine_convolution_scaling_unconditional hW K hF ρ hH (Nat.le_add_left m j) z
    rw [Nat.add_sub_cancel] at h
    have hl : (fun ω => (srcF ρ Fd Hs (fun k => (hH k).continuous) j m ω).comp
        ⟨fun x => z + ((2 : ℝ) ^ m)⁻¹ • x, by fun_prop⟩) =
        fun ω => fieldPullback (rscale m) z
          (sourceFine ρ Fd Hs (fun k => (hH k).continuous)
            (natCutoffs m (j + m) (Nat.le_add_left m j)) ω) := by
      funext ω; ext x
      simp only [srcF, fieldPullback, ContinuousMap.comp_apply, ContinuousMap.coe_mk, rscale,
        inv_pow]
    have hr : (fun ω => (⟨fun x => srcX ρ Fd j ω x, (srcX ρ Fd j ω).continuous⟩ :
        C(Space d, ℝ))) = sourceStationary ρ Fd ((j : ℕ) : ℝ≥0) := by
      funext ω; rfl
    rw [hl, hr]
    exact h

/-- **`S02FineFiniteRangeInput`** for the actual fine field: compact supports of `K` and `ρ`
give the finite range `R_f = ⌈2(2+R_K+Rρ)⌉` (F-0 locality, `fineRestrictionInput_source`, and
the white-noise product bound `productBound_of_noise_local`). -/
theorem s02FineFiniteRangeInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    S02FineFiniteRangeInput P (srcF ρ Fd Hs (fun k => (hH k).continuous)) := by
  have hloc := fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ
  refine ⟨⌈2 * (2 + R_K + Rρ)⌉₊, fun j m E hE => ?_⟩
  apply productBound_of_noise_local hW E (rscale_pos m) (R := 2 + R_K + Rρ)
  · exact_mod_cast Nat.le_ceil _
  · intro z
    obtain ⟨Fj, hFj⟩ : ∃ Fj : Ω → C(Space d, ℝ),
        Fj = srcF ρ Fd Hs (fun k => (hH k).continuous) j m := ⟨_, rfl⟩
    let mb := HigherDimLQGMetric.wnsSigma P W
      (cbox (latPt (rscale m) z) ((2 + R_K + Rρ) * rscale m)) (rscale m)
    have hx : ∀ x : cbox (latPt (rscale m) z) (2 * rscale m),
        Measurable[mb] (fun ω => Fj ω x) := by
      rw [hFj]
      intro x
      have h := hloc (natCutoffs m (j + m) (Nat.le_add_left m j)) (latPt (rscale m) z)
        (2 * rscale m) (mul_nonneg (by norm_num) (rscale_pos m).le) x x.2
      have hscale : (dyadicScale (natCutoffs m (j + m) (Nat.le_add_left m j)).1.1).1 =
          rscale m := dyadicScale_nat m
      have hr : 2 * rscale m + (R_K + Rρ) * rscale m = (2 + R_K + Rρ) * rscale m := by ring
      rw [hscale, hr] at h
      exact h
    have hm : Measurable[mb]
        (fun ω (x : cbox (latPt (rscale m) z) (2 * rscale m)) => Fj ω x) := by
      letI : MeasurableSpace Ω := mb
      exact measurable_pi_iff.mpr hx
    have hE' := hE z
    rw [← hFj] at hE'
    exact hm.comap_le _ hE'

omit [NeZero d] in
/-- One-sided form of the mollifier bound: a positive unit-mass mollification of `f` at `x`
is at most any upper bound of `f` on the support of the mollifier at `x`. -/
theorem mollified_ofCont_le_of_bound (ρ : Mollifier d) (ε : Scale) (f : C(Space d, ℝ))
    (x : Space d) {T : ℝ} (h : ∀ y, mollifierTest ρ ε x y ≠ 0 → f y ≤ T) :
    mollifiedField ρ ε (HigherDimLQGMetric.ofCont f) x ≤ T := by
  let k := mollifierTest ρ ε x
  have hk : Integrable k := k.contDiff.continuous.integrable_of_hasCompactSupport k.hasCompactSupport
  have hkf : Integrable (fun y => k y * f y) :=
    (k.contDiff.continuous.mul f.continuous).integrable_of_hasCompactSupport
      k.hasCompactSupport.mul_right
  have he : mollifiedField ρ ε (HigherDimLQGMetric.ofCont f) x = ∫ y, k y * f y := by
    change HigherDimLQGMetric.ofCont f k = _
    rw [HigherDimLQGMetric.ofCont_apply]
  rw [he]
  calc (∫ y, k y * f y) ≤ ∫ y, k y * T := integral_mono hkf (hk.mul_const T) (fun y => by
        by_cases hy : k y = 0
        · change mollifierTest ρ ε x y = 0 at hy
          simp [k, hy]
        · exact mul_le_mul_of_nonneg_left (h y hy) (mollifierTest_nonneg ρ ε x y))
    _ = T := by rw [integral_mul_const, show (∫ y, k y) = 1 from integral_mollifierTest ρ ε x,
        one_mul]

omit [NeZero d] in
/-- A Euclidean support radius from a topological support bound. -/
theorem mollifier_support_radius (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    ∀ z, Rρ + 1 ≤ ‖z‖ → ρ.1 z = 0 := by
  intro z hz
  apply image_eq_zero_of_notMem_tsupport
  intro hzt
  have := hρ hzt
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

omit [NeZero d] [MeasurableSpace Ω] in
/-- The coarse part is bounded by the sharp field on the mollifier neighbourhood. -/
theorem srcG_le_of_bound (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (j m : ℕ) (ω : Ω) (x : Space d) {T : ℝ}
    (h : ∀ y, ‖x - y‖ < (Rρ + 1) * rscale (j + m) → Hs m y ω ≤ T) :
    srcG ρ Hs hc j m ω x ≤ T := by
  apply mollified_ofCont_le_of_bound
  intro y hy
  have h1 := S07.norm_sub_lt_of_mollifierTest_ne_zero ρ _ (mollifier_support_radius ρ hρ) hy
  rw [dyadicScale_nat] at h1
  exact h y h1

omit [NeZero d] [MeasurableSpace Ω] in
/-- The coarse part deviates from the sharp field by at most the oscillation of the sharp
field on the mollifier neighbourhood. -/
theorem srcG_sub_le_of_osc (ρ : Mollifier d) {Rρ : ℝ}
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (j m : ℕ) (ω : Ω) (x : Space d) {b : ℝ}
    (h : ∀ y, ‖x - y‖ < (Rρ + 1) * rscale (j + m) → |Hs m y ω - Hs m x ω| ≤ b) :
    |srcG ρ Hs hc j m ω x - Hs m x ω| ≤ b := by
  have := S07.mollified_ofCont_deviation_le (d := d) ρ (dyadicScale ((j + m : ℕ) : ℝ≥0))
    (sourceSharp Hs hc m ω) x (b := b) (fun y hy => by
      have h1 := S07.norm_sub_lt_of_mollifierTest_ne_zero ρ _ (mollifier_support_radius ρ hρ) hy
      rw [dyadicScale_nat] at h1
      exact h y h1)
  exact this

omit [NeZero d] in
/-- `∃ w` in a closed box with `c < |f w|` is the event `c < sup |f|`. -/
theorem measurableSet_exists_box_lt_abs {Y : Ω → C(Space d, ℝ)} (hY : Measurable Y)
    {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    MeasurableSet {ω | ∃ w ∈ cbox (0 : Space d) R, c < |Y ω w|} := by
  letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box (0 : Space d) _)
  haveI : Nonempty (HigherDimLFPP.Osc.box (0 : Space d) R) :=
    ⟨⟨0, fun i => by simpa only [sub_self, abs_zero] using hR⟩⟩
  have heq : {ω | ∃ w ∈ cbox (0 : Space d) R, c < |Y ω w|} =
      {ω | c < ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |Y ω z|} := by
    ext ω
    simp only [mem_setOf_eq]
    have hb : BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) R => |Y ω z|) :=
      (isCompact_range ((continuous_abs.comp (Y ω).continuous).comp
        continuous_subtype_val)).bddAbove
    constructor
    · rintro ⟨w, hw, hlt⟩
      exact hlt.trans_le (le_ciSup hb ⟨w, hw⟩)
    · intro hlt
      obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨z.1, z.2, hz⟩
  rw [heq]
  exact measurableSet_lt measurable_const ((measurable_iSup_abs_box 0 hR).comp hY)

theorem measurable_srcG (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (j m : ℕ) :
    Measurable (srcG ρ Hs (fun k => (hH k).continuous) j m) :=
  ((s02ExactIndependentSplitInput_source hW K hF ρ hH).1 j m).1

/-- **`S02CoarseSharpDeviationInput`** for the actual coarse convolution and sharp fields
(E-21 (2.14) on the mollifier neighbourhood). -/
theorem s02CoarseSharpDeviationInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    S02CoarseSharpDeviationInput P (srcG ρ Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) := by
  intro t ht
  obtain ⟨C, c, hC, hc, m0, hosc⟩ := e21PolynomialOscillationInput_source hW K hH
    (3 + Rρ) (Rρ + 1) 0 (by positivity) (by positivity) le_rfl t ht
  refine ⟨C, c, hC, hc, m0, fun j m hm => ⟨?_, ?_⟩⟩
  · have hY : Measurable (fun ω => srcG ρ Hs (fun k => (hH k).continuous) j m ω -
        srcH Hs (fun k => (hH k).continuous) m ω) :=
      measurable_continuousMap_of_eval (fun x =>
        ((ContinuousMap.measurable_eval x).comp (measurable_srcG hW K hF ρ hH j m)).sub
          ((hH m).measurable x))
    exact measurableSet_exists_box_lt_abs hY (by norm_num) (t * m)
  · refine (measure_mono ?_).trans (hosc m hm).2
    rintro ω ⟨w, hw, hlt⟩
    by_contra hno
    have hb : ∀ y, ‖w - y‖ < (Rρ + 1) * rscale (j + m) →
        |Hs m y ω - Hs m w ω| ≤ t * m := by
      intro y hy
      by_contra hy'
      apply hno
      have hyw : ‖y - w‖ ≤ (Rρ + 1) * (1 + (m : ℝ)) ^ (0:ℝ) * rscale m := by
        rw [Real.rpow_zero, mul_one, norm_sub_rev]
        refine hy.le.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m j)
      have hr1 : rscale (j + m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine ⟨y, fun i => ?_, w, fun i => ?_, hyw, lt_of_not_ge hy'⟩
      · have h1 := (PiLp.norm_apply_le (w - y) i).trans_lt hy
        have h2 := hw i
        simp only [PiLp.sub_apply, Real.norm_eq_abs, PiLp.zero_apply, sub_zero] at h1 h2 ⊢
        have h3 := abs_sub_abs_le_abs_sub (y i) (w i)
        rw [abs_sub_comm] at h1
        nlinarith
      · have h2 := hw i
        simp only [PiLp.zero_apply, sub_zero] at h2 ⊢
        linarith
    have := srcG_sub_le_of_osc ρ hρ (fun k => (hH k).continuous) j m ω w hb
    exact (not_lt.mpr this) hlt

omit [NeZero d] [MeasurableSpace Ω] in
theorem iSup_box_le {f : C(Space d, ℝ)} {x : Space d} {a T : ℝ} (ha : 0 ≤ a)
    (h : ∀ z ∈ HigherDimLFPP.Osc.box x a, f z ≤ T) :
    (⨆ z : HigherDimLFPP.Osc.box x a, f z) ≤ T := by
  haveI : Nonempty (HigherDimLFPP.Osc.box x a) :=
    ⟨⟨x, fun i => by simpa only [sub_self, abs_zero] using ha⟩⟩
  exact ciSup_le fun z => h z.1 z.2

omit [NeZero d] [MeasurableSpace Ω] in
theorem le_iSup_closedBall' (f : Space d → ℝ) (hf : Continuous f) {g z : Space d} {r : ℝ}
    (hz : z ∈ closedBall g r) : f z ≤ ⨆ w : closedBall g r, f w := by
  have hb : BddAbove (range fun w : closedBall g r => f w) :=
    (isCompact_closedBall g r).bddAbove_image hf.continuousOn |>.mono (by
      rintro _ ⟨w, rfl⟩; exact ⟨w.1, w.2, rfl⟩)
  exact le_ciSup hb ⟨z, hz⟩

/-- **`S02CoarseSupGrowthInput`** for the actual coarse convolution (E-21, 2.5(1)). -/
theorem s02CoarseSupGrowthInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    S02CoarseSupGrowthInput P (srcG ρ Hs (fun k => (hH k).continuous)) := by
  intro u hu
  obtain ⟨C1, hC1, h1⟩ := sharp_field_exp_sup_abs K.2 (R := 3 + Rρ) (by positivity) hu
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C1 * Real.log 2 + C1, by positivity, fun j m => ?_⟩
  have hk := h1 hW (a := (2 : ℝ) ^ (-(m : ℝ))) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) (sharpVersion_nat_band hH m) 0
  have hlog : Real.log (1 / (2 : ℝ) ^ (-(m : ℝ))) = m * Real.log 2 := by
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
  rw [hlog] at hk
  have hpt : ∀ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
      srcG ρ Hs (fun k => (hH k).continuous) j m ω z) ≤
      Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) (3 + Rρ), |Hs m z ω|) := by
    intro ω
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu.le
    apply iSup_box_le (by norm_num)
    intro z hz
    apply srcG_le_of_bound ρ hρ _ j m ω z
    intro y hy
    have hr1 : rscale (j + m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hyb : y ∈ HigherDimLFPP.Osc.box (0 : Space d) (3 + Rρ) := by
      intro i
      have h1 := (PiLp.norm_apply_le (z - y) i).trans_lt hy
      have h2 := hz i
      simp only [PiLp.sub_apply, Real.norm_eq_abs, PiLp.zero_apply, sub_zero] at h1 h2 ⊢
      have h3 := abs_sub_abs_le_abs_sub (y i) (z i)
      rw [abs_sub_comm] at h1
      nlinarith
    have hcont : Continuous fun x => |Hs m x ω| := continuous_abs.comp ((hH m).continuous ω)
    letI : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) (3 + Rρ)) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box (0 : Space d) _)
    have hb : BddAbove (range fun w : HigherDimLFPP.Osc.box (0 : Space d) (3 + Rρ) =>
        |Hs m w ω|) := (isCompact_range (hcont.comp continuous_subtype_val)).bddAbove
    exact (le_abs_self _).trans (le_ciSup hb ⟨y, hyb⟩)
  have hm : Measurable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
      srcG ρ Hs (fun k => (hH k).continuous) j m ω z)) :=
    (((measurable_s07_globalSup (by norm_num)).comp
      (measurable_srcG hW K hF ρ hH j m)).const_mul u).exp
  have hI := hk.1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hI, (integral_mono hI hk.1 hpt).trans (hk.2.trans (Real.exp_le_exp.mpr ?_))⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg hC1.le hm0, mul_nonneg (mul_nonneg hC1.le hL2.le) hm0]

/-- **`S02BoundedCoarseSupInput`** for the actual coarse convolution. -/
theorem s02BoundedCoarseSupInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    S02BoundedCoarseSupInput P (srcG ρ Hs (fun k => (hH k).continuous)) := by
  intro u hu M
  obtain ⟨C, hC, h⟩ := s02CoarseSupGrowthInput_source hW K hF ρ hH hRρ hρ u hu
  refine ⟨Real.exp (C * ((M : ℝ) + 1)), Real.exp_pos _, fun j m hm => ⟨(h j m).1, ?_⟩⟩
  refine (h j m).2.trans (Real.exp_le_exp.mpr ?_)
  have : (m : ℝ) ≤ M := by exact_mod_cast hm
  nlinarith

/-- **`S02FixedCutoffLocalMomentInput`** for the actual coarse convolution and stationary
field: the fixed-enlargement case of (2.13), with the exact Gaussian factor (E-21). -/
theorem s02FixedCutoffLocalMomentInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    S02FixedCutoffLocalMomentInput P (fun n x ω => srcX ρ Fd n ω x)
      (srcG ρ Hs (fun k => (hH k).continuous)) := by
  intro u A hu hA
  set R1 : ℝ := Real.sqrt d * A + (Rρ + 1) with hR1
  obtain ⟨C1, hC1, h1⟩ := sharp_field_enlarged_exp_sup K.2 (R := R1) (by positivity) hu
  obtain ⟨C2, hC2, h2⟩ := stationary_field_enlarged_exp_sup K ρ (R := Real.sqrt d * A)
    (by positivity) hu
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (Real.exp C1) (Real.exp C2), lt_max_of_lt_left (Real.exp_pos _), ?_, ?_⟩
  · intro j k x
    have hrk : rscale k = (2 : ℝ) ^ (-(k : ℝ)) := by rw [rscale_eq_pow2_neg]; rfl
    have hk := h1 hW (a := (2 : ℝ) ^ (-(k : ℝ))) (b := (2 : ℝ) ^ (-(k : ℝ))) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) le_rfl
      (sharpVersion_nat_band hH k) x
    have hpt : ∀ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale k),
        srcG ρ Hs (fun k => (hH k).continuous) j k ω z) ≤
        Real.exp (u * ⨆ z : closedBall x (R1 * (2 : ℝ) ^ (-(k : ℝ))), Hs k z ω) := by
      intro ω
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hu.le
      apply iSup_box_le (by have := rscale_pos k; positivity)
      intro z hz
      apply srcG_le_of_bound ρ hρ _ j k ω z
      intro y hy
      apply le_iSup_closedBall' (fun w => Hs k w ω) ((hH k).continuous ω)
      rw [mem_closedBall, dist_eq_norm, ← hrk]
      have hzx := HigherDimLFPP.Osc.norm_sub_le_of_mem_box
        (by have := rscale_pos k; positivity) hz
      have hjk : rscale (j + k) ≤ rscale k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k j)
      have hyz : ‖y - z‖ < (Rρ + 1) * rscale k := by
        rw [norm_sub_rev]; exact hy.trans_le (mul_le_mul_of_nonneg_left hjk (by linarith))
      calc ‖y - x‖ ≤ ‖y - z‖ + ‖z - x‖ := norm_sub_le_norm_sub_add_norm_sub y z x
        _ ≤ (Rρ + 1) * rscale k + Real.sqrt d * (A * rscale k) := by linarith
        _ = R1 * rscale k := by rw [hR1]; ring
    have hm : Measurable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale k),
        srcG ρ Hs (fun k => (hH k).continuous) j k ω z)) :=
      (((s07_measurable_iSup_box x (by have := rscale_pos k; positivity)).comp
        (measurable_srcG hW K hF ρ hH j k)).const_mul u).exp
    have hI := hk.1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
    refine ⟨hI, (integral_mono hI hk.1 hpt).trans (hk.2.trans ?_)⟩
    rw [div_self (by positivity), Real.log_one, zero_add, mul_one, Real.exp_add]
    have hlog : Real.log (1 / (2 : ℝ) ^ (-(k : ℝ))) = k * Real.log 2 := by
      rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
    rw [hlog]
    have h2k : Real.exp (u ^ 2 * (k * Real.log 2) / 2) = (2 : ℝ) ^ (u ^ 2 * k / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    rw [h2k]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro n x
    have hrn : rscale n = (dyadicScale (n : ℝ≥0)).1 := (dyadicScale_nat n).symm
    have hk := h2 hW hF (n : ℝ≥0) (b := (dyadicScale (n : ℝ≥0)).1) le_rfl x
    have hpt : ∀ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale n),
        srcX ρ Fd n ω z) ≤
        Real.exp (u * ⨆ z : closedBall x (Real.sqrt d * A * (dyadicScale (n : ℝ≥0)).1),
          stationaryField ρ (n : ℝ≥0) (Fd ω) z) := by
      intro ω
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hu.le
      apply iSup_box_le (by have := rscale_pos n; positivity)
      intro z hz
      apply le_iSup_closedBall' (fun w => stationaryField ρ (n : ℝ≥0) (Fd ω) w)
        (srcX ρ Fd n ω).continuous
      rw [mem_closedBall, dist_eq_norm, ← hrn]
      have hzx := HigherDimLFPP.Osc.norm_sub_le_of_mem_box
        (by have := rscale_pos n; positivity) hz
      linarith
    have hm : Measurable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale n),
        srcX ρ Fd n ω z)) :=
      (((s07_measurable_iSup_box x (by have := rscale_pos n; positivity)).comp
        (measurable_sourceStationary ρ hF.measurable _)).const_mul u).exp
    have hI := hk.1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
    refine ⟨hI, (integral_mono hI hk.1 hpt).trans (hk.2.trans ?_)⟩
    rw [div_self (by have := (dyadicScale (n : ℝ≥0)).2; positivity), Real.log_one,
      zero_add, mul_one, Real.exp_add]
    have h2k : Real.exp (u ^ 2 * (((n : ℝ≥0) : ℝ) * Real.log 2) / 2) =
        (2 : ℝ) ^ (u ^ 2 * n / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num), NNReal.coe_natCast]; congr 1; ring
    rw [h2k]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **`S02TerminalResidualInput`** for the actual stationary and sharp fields: the terminal
residual `sup |Xₙ - Hₙ|` on a fixed box is `O(√(n+1)) = o(n)` in probability (E-21, (2.15)). -/
theorem s02TerminalResidualInput_source (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02TerminalResidualInput P (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd) := by
  intro R t hR ht
  have hY : ∀ n : ℕ, Measurable (fun ω => srcX ρ Fd n ω - srcH Hs (fun k => (hH k).continuous) n ω) :=
    fun n => measurable_continuousMap_of_eval (fun x =>
      ((ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hF.measurable _)).sub
        ((hH n).measurable x))
  refine ⟨fun n => measurableSet_exists_box_lt_abs (hY n) hR.le (t * n), ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨0, fun n _ => htop ▸ le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨C, hC, hcoup⟩ := stationary_sharp_coupling K ρ hW hF (H := fun n => Hs n)
    (fun n => hH n) (cbox (0 : Space d) R) (HigherDimLFPP.Osc.isCompact_box 0 R).isBounded
    ε.toReal hεr
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * C ^ 2 / t ^ 2 + 1 ≤ N := exists_nat_ge _
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 ≤ 2 * C ^ 2 / t ^ 2 := by positivity
    linarith
  have hkey : C * Real.sqrt ((n : ℝ) + 1) ≤ t * n := by
    have h2 : 2 * C ^ 2 ≤ t ^ 2 * n := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < t ^ 2)).mp (show 2 * C ^ 2 / t ^ 2 ≤ n by linarith)
      linarith
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ t * n), ← Real.sqrt_sq hC.le,
      ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hc := hcoup n 0 zero_le_one
  rw [add_zero] at hc
  refine (measure_mono ?_).trans (hc.trans_eq (ENNReal.ofReal_toReal htop))
  rintro ω ⟨z, hz, hlt⟩
  exact ⟨z, hz, lt_of_le_of_lt hkey hlt⟩

end Adapters

/-- Reindexing the tail of a nonnegative summable series. -/
theorem tsum_ite_ge_eq_tsum_add {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (N : ℕ) :
    (∑' i : ℕ, if N ≤ i then a i else 0) = ∑' k : ℕ, a (k + N) := by
  have hs' : Summable (fun i : ℕ => if N ≤ i then a i else 0) :=
    hs.of_nonneg_of_le (fun i => by split_ifs <;> simp [ha i]) (fun i => by
      split_ifs <;> simp [ha i])
  rw [← hs'.sum_add_tsum_nat_add N]
  have h0 : ∑ i ∈ Finset.range N, (if N ≤ i then a i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [if_neg (by simpa using Finset.mem_range.mp hi)]
  rw [h0, zero_add]
  congr 1
  funext k
  rw [if_pos (by omega)]

/-- **`SV03RawSuccessiveMeshInput`** (Proposition 3.3, (3.4)–(3.5)) for the actual fields on
the working box `cbox z R`, with `C₀ = 1`, from `proposition_3_3_unconditional` (§3, no inputs). -/
theorem s07_sv03RawSuccessiveMeshInput_source {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type}
    [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    SV03RawSuccessiveMeshInput P ξ (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd)
      (cbox z R) 1 := by
  have := hW.isProbabilityMeasure
  obtain ⟨q₀, c, C, hq₀, hq₀1, hc, hC, h33⟩ :=
    proposition_3_3_unconditional hd hW K hF ρ hH hK hRρ hρ z R
  set Cm : ℝ := max C (rawChainConstant d) with hCm
  have hCmpos : 0 < Cm := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨q₀, Cm, c, rawTubeConstant Rρ, hq₀, hq₀1, hCmpos, hc,
    by unfold rawTubeConstant; linarith, fun q hq₀q hq1 => ?_⟩
  have hq0 : 0 < q := hq₀.trans hq₀q
  let Ev : ℕ → ℕ → Set Ω := fun m n =>
    sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
      (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) m n
  refine ⟨fun m n => if m ≤ n then Ev m n else univ, fun m n => ?_, fun m n hmn => ?_,
    fun m n hmn ω hω => ?_⟩
  · by_cases hmn : m ≤ n
    · simp only [if_pos hmn]; exact (h33 ξ q hξ hq₀q hq1 m n hmn).1
    · simp only [if_neg hmn]; exact MeasurableSet.univ
  · simp only [if_pos hmn]
    obtain ⟨-, hfail, -⟩ := h33 ξ q hξ hq₀q hq1 m n hmn
    have hs := s04_summable_mesh_failure d hc
    have ha : ∀ i : ℕ, 0 ≤ (2 : ℝ) ^ (d * i) * Real.exp (-c * (1 + (i : ℝ)) ^ 2) :=
      fun i => by positivity
    rw [tsum_ite_ge_eq_tsum_add ha hs (m - 1)] at hfail
    have hs' := (summable_nat_add_iff (m - 1)).mpr hs
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    calc ENNReal.ofReal (P (Ev m n)ᶜ).toReal
        ≤ ENNReal.ofReal (Cm * ∑' k : ℕ, (2 : ℝ) ^ (d * (k + (m - 1))) *
            Real.exp (-c * (1 + ((k + (m - 1) : ℕ) : ℝ)) ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          refine hfail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
          exact tsum_nonneg fun k => ha _
      _ = ENNReal.ofReal Cm * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (d * (k + (m - 1))) *
            Real.exp (-c * (1 + ((k + (m - 1) : ℕ) : ℝ)) ^ 2)) := by
          rw [ENNReal.ofReal_mul hCmpos.le, ENNReal.ofReal_tsum_of_nonneg (fun k => ha _) hs']
  · simp only [if_pos hmn] at hω
    intro r hmr hrn S U hU hS hb htube x hx y hy hxy
    have h := (h33 ξ q hξ hq₀q hq1 m n hmn).2.2 ω hω |>.1 r hmr hrn S U (cbox z R) hU hS hb
      subset_rfl htube x hx y hy (by simpa only [one_mul] using hxy)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hbq : ∀ j, 0 ≤ pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q j := fun j =>
      (point_quantile_unconditional hd hW K hF ρ ξ q hq0 hq1 j).1.le
    have hbud : 0 ≤ rawChainBudget ξ (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
        (fun j => sourceStationary ρ Fd j ω)
        (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q) (rawTubeConstant Rρ) S r n := by
      unfold rawChainBudget
      apply add_nonneg (Finset.sum_nonneg fun j _ => ?_) (by have := rscale_pos n; positivity)
      have := rscale_pos j; have := hbq (n - j); positivity
    calc rawChainConstant d * rawChainBudget ξ _ _ _ (rawTubeConstant Rρ) S r n
        ≤ Cm * rawChainBudget ξ (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
          (fun j => sourceStationary ρ Fd j ω)
          (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q) (rawTubeConstant Rρ) S r n :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hbud
      _ = _ := by
          unfold rawChainBudget
          have hX : srcX ρ Fd = fun k : ℕ => sourceStationary ρ Fd (k : ℝ≥0) := rfl
          rw [hX]
          simp only [srcH, srcX]
          ring

end PositiveQMetric

#print axioms PositiveQMetric.e21PolynomialOscillationInput_source
#print axioms PositiveQMetric.e21LocalSupMomentInput_source
#print axioms PositiveQMetric.s02GlobalSupMomentInput_source
#print axioms PositiveQMetric.s02ExactIndependentSplitInput_source
#print axioms PositiveQMetric.s02FineFiniteRangeInput_source
#print axioms PositiveQMetric.s02CoarseSharpDeviationInput_source
#print axioms PositiveQMetric.s02CoarseSupGrowthInput_source
#print axioms PositiveQMetric.s02BoundedCoarseSupInput_source
#print axioms PositiveQMetric.s02FixedCutoffLocalMomentInput_source
#print axioms PositiveQMetric.s02TerminalResidualInput_source
#print axioms PositiveQMetric.s07_sv03RawSuccessiveMeshInput_source
