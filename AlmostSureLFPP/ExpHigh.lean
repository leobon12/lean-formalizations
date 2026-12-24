import AlmostSureLFPP.ExqTail
import AlmostSureLFPP.ExpMedian

/-!
# The exponent for `d ≥ 3`

`high_exponent`: for every radial nonnegative mollifier `ϱ` with integral one and all `0 < a < b`, `log Med(crossing of C_b \ C_a for h ∗ ϱ_ε) / log ε → 1 - ψ q` as `ε ↓ 0` through all reals, `q = setCharge K ψ` of any sign.
The proof is that of Lemma 15.7 of `NonposCharge` (`mollCross_compare`, `mollCross_exponent`), with the radii `a < b` in the place of `1 < 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (normLGFLaw)
open AlmostSureLFPP.Exq (cross measurable_cross)
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Exp

variable {d : ℕ}

theorem dyadicScale_cutT (ε : Scale) (h : ε.1 ≤ 1) : dyadicScale (cutT ε.1) = ε := Subtype.ext (two_rpow_cutT ε.2 h)

theorem cross_eq (ψ : ℝ) (ϱ : Mollifier d) (a b : ℝ) (ε : Scale) (g : Distribution d) : cross ψ ϱ a b ε g = crossT (fun p => plDist ψ (mollifiedField ϱ ε g) p.1 p.2) a b := by
  simp only [cross, crossT, plDist_eq ψ (mollifiedField ϱ ε g).continuous]
  rfl

theorem tendsto_val : Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun ε => ε.2⟩

variable [NeZero d] {K : NoiseKernel d}

theorem cross_compare (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (φ : Mollifier d) {a b : ℝ} (hab : a < b) {δ : ℝ} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : Scale in Assembly.smallScales, P {ω | ¬ (cross ξ φ a b ε (S.h ω) ≤ ENNReal.ofReal (ε.1 ^ (-δ)) * crossT (S.distE .sphere ξ ε.1 ω) a b ∧
      crossT (S.distE .sphere ξ ε.1 ω) a b ≤ ENNReal.ofReal (ε.1 ^ (-δ)) * cross ξ φ a b ε (S.h ω))} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, hP⟩ := cutoff_mollification hd S φ (isCompact_cbox (0 : Space d) b) hη
  have hc : 0 < δ * Real.log 2 := mul_pos hδ (Real.log_pos one_lt_two)
  have hT := tendsto_cutT.comp tendsto_val
  filter_upwards [eventually_scale_lt one_pos, hT.eventually_ge_atTop 1, hT.eventually_ge_atTop (2 * (ξ * C) ^ 2 / (δ * Real.log 2) ^ 2)] with ε hε1 h1 h2
  have hnum := S15Ker.sqrt_le_mul hc h1 h2
  simp only [Function.comp] at hnum
  have hexp : ENNReal.ofReal (Real.exp (ξ * (C * √((cutT ε.1 : ℝ) + 1)))) ≤ ENNReal.ofReal (ε.1 ^ (-δ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [rpow_eq_cutT ε.2 hε1.le, Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by linarith)
  refine (measure_mono fun ω hω => ?_).trans (hP (cutT ε.1))
  by_contra hno
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt, dyadicScale_cutT ε hε1.le] at hno
  refine hω ?_
  rw [cross_eq]
  refine ⟨(S15Ker.crossT_le_of_abs_le hξ.le hab fun x hx => ?_).trans (mul_le_mul_left hexp _),
    (S15Ker.crossT_le_of_abs_le hξ.le hab fun x hx => ?_).trans (mul_le_mul_left hexp _)⟩
  · rw [abs_sub_comm]; exact hno x hx
  · exact hno x hx

theorem cross_tails (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (φ : Mollifier d) {a b : ℝ} (ha : 0 < a) (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : Scale in Assembly.smallScales, P {ω | cross ξ φ a b ε (S.h ω) < ENNReal.ofReal (ε.1 ^ (chi K ξ + δ))} < 2⁻¹ ∧
      P {ω | ENNReal.ofReal (ε.1 ^ (chi K ξ - δ)) < cross ξ φ a b ε (S.h ω)} < 2⁻¹ := by
  have hd0 : 0 < d := by omega
  have hq : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.2 (by norm_num)
  have hsum : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 2⁻¹ := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hlow := (setDist_lower_exponent hd hξ S .sphere (isCompact_cbox (0 : Space d) a) (isCompact_lsph 0 b) (cbox_nonempty ha.le)
    (lsph_nonempty hd0 (ha.trans hab).le) (disjoint_cbox_lsph hab) (half_pos hδ)).comp tendsto_val
  filter_upwards [cross_compare hd hξ S φ hab (half_pos hδ) (show (0 : ℝ) < 1 / 4 by norm_num), hlow.eventually_lt_const hq,
    ((S15Ker.crossT_upper_exponent hd hξ S .sphere ha hab (half_pos hδ)).comp tendsto_val).eventually_lt_const hq] with ε h1 h2 h3
  simp only [Function.comp] at h2 h3
  have hpos : ∀ s : ℝ, 0 < ε.1 ^ s := Real.rpow_pos_of_pos ε.2
  have hE0 : ENNReal.ofReal (ε.1 ^ (-(δ / 2))) ≠ 0 := (ENNReal.ofReal_pos.2 (hpos _)).ne'
  have hmul : ∀ s : ℝ, ENNReal.ofReal (ε.1 ^ (-(δ / 2))) * ENNReal.ofReal (ε.1 ^ s) = ENNReal.ofReal (ε.1 ^ (s - δ / 2)) := fun s => by
    rw [← ENNReal.ofReal_mul (hpos _).le, ← Real.rpow_add ε.2]; congr 2; ring
  constructor
  · refine lt_of_le_of_lt ((measure_mono ?_).trans (measure_union_le _ _)) (hsum ▸ ENNReal.add_lt_add_of_le_of_lt (h1.trans_lt ENNReal.ofReal_lt_top).ne h1 h2)
    intro ω hω
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨-, h4⟩ := not_not.1 hno.1
    refine hno.2 (h4.trans_lt ?_)
    have h5 := ENNReal.mul_lt_mul_right hE0 ENNReal.ofReal_ne_top (hω : _ < _)
    rwa [hmul, show chi K ξ + δ - δ / 2 = chi K ξ + δ / 2 by ring] at h5
  · refine lt_of_le_of_lt ((measure_mono ?_).trans (measure_union_le _ _)) (hsum ▸ ENNReal.add_lt_add_of_le_of_lt (h1.trans_lt ENNReal.ofReal_lt_top).ne h1 h3)
    intro ω hω
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨h4, -⟩ := not_not.1 hno.1
    refine absurd (hω : _ < _) (not_lt.2 (h4.trans ?_))
    refine (mul_le_mul_right (not_lt.1 hno.2) _).trans (le_of_eq ?_)
    rw [hmul, show chi K ξ - δ / 2 - δ / 2 = chi K ξ - δ by ring]

omit [NeZero d] in
/-- **The exponent for `d ≥ 3`**, every sign of the charge, for the reference law. -/
theorem high_exponent (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) (ϱ : Mollifier d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun ε : Scale => Real.log (lowerMed (normLGFLaw d) (cross ψ ϱ a b ε)).toReal / Real.log ε.1) Assembly.smallScales (𝓝 (1 - ψ * AllChargeCovariance.setCharge K ψ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ω, _, P, ⟨S⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  have := S.isProbabilityMeasure
  have hn := S.isNormalizedLGF_h hd
  have hlaw : P.map S.h = normLGFLaw d := (HigherDimLQGMetric.normLGFLaw_spec d (by omega)).2.2 _ inferInstance hn.map_id
  have hmed : ∀ ε : Scale, lowerMed (normLGFLaw d) (cross ψ ϱ a b ε) = lowerMed P fun ω => cross ψ ϱ a b ε (S.h ω) := fun ε =>
    lowerMed_comp (f := id) measurable_id hn.1.measurable (by rw [Measure.map_id, hlaw]) (measurable_cross ψ ϱ a b ε)
  simp only [hmed]
  exact tendsto_of_tails fun η hη => cross_tails hd hψ S ϱ ha hab hη

end AlmostSureLFPP.Exp
