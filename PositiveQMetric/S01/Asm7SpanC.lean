import PositiveQMetric.S01.T15Conv
import PositiveQMetric.S15.BridgedCappedSpanConsumer

/-!
# ASM-7: the I11 consumer with Lemma 13.14 in the clearance form

FABLE-D4 and T15-CONV recommend retyping `Theorem12OpenInputs6.cappedSpan` from S01's
`ASM5CappedSpanField` (no clearance clause; needs the boundary remainder
`T15ConvBoundarySpanField`, which neither the paper nor S15 has) to the clearance form
`T15ConvCappedSpanFieldC` (S15's `S18CappedSpanEnvelopeInput`: geodesics keeping clearance `ρR`
from the complement of `K_{0,R}`), which T15-CONV proves from the corrected transfer bundle and
`T15ConvCoreMomentsField` (`t15conv_cappedSpanFieldC`). This file threads the clearance form
through the I11 consumer (T15-CONV's recount recipe, `planning/drafts/T15-CONV/ConsumerC.lean`):

* `asm7_s18CappedSpan_mono`: `S18CappedSpanEnvelopeInput` is monotone in the span constant;
* `asm7_capped_density_of_dense_clear`: SV-18.5 (Lemma 13.29) from the dense label input and the
  clearance envelope (T15-CONV's scratch `t15conv_capped_density_of_dense_clear`, verbatim);
* `asm7_s18_forward_scalar_unique`, `asm7_i11_pair_scalarA`, `asm7_i11_holdsA`: S01's
  `asm5_s18_forward_scalar_unique` (`OpenInputs5.lean`), `asm5_i11_pair_scalarA` and
  `asm5_i11_holdsA` (`OpenInputs5A.lean`) with the span inputs in the clearance form; the proofs
  are otherwise verbatim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces

/-- S15's capped span envelope (clearance form) is monotone in the span constant (nonnegative
unit); the clearance analogue of `asm5_cappedSpan_mono`. -/
theorem asm7_s18CappedSpan_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ}
    (hs : ∀ r z ω, 0 ≤ s r z ω) {AH AH' : ℝ} (hle : AH ≤ AH')
    (h : S18CappedSpanEnvelopeInput P A s AH) : S18CappedSpanEnvelopeInput P A s AH' := by
  intro Lcap ρ hρ
  obtain ⟨Cs, as, has, hS⟩ := h Lcap ρ hρ
  refine ⟨Cs, as, has, fun R hR ε hε hε64 => (measure_mono ?_).trans (hS R hR ε hε hε64)⟩
  intro ω hω hall
  apply hω
  intro L Q hgeo hunit hcap hclear t ht h0 hLd
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_ ?_))
    (hall L Q hgeo hunit hcap hclear t ht h0 hLd)
  · intro j hj
    exact ⟨hj.1, fun hgood => hj.2 (asm5_spanGood_mono (fun r z => hs r z ω) hle hgood)⟩
  · exact (HigherDimLQGMetric.s4c_scaleWin_finite hε hR).subset (fun j hj => hj.1)


theorem asm7_capped_density_of_dense_clear {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ aH AH pStar : ℝ} (hC₀ : 0 < C₀) (haH : 0 < aH) (hAH : 0 < AH) (haA : aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y))
    (hlabel : E24DenseLabelConcentrationInput P A B s C₀ aH AH pStar)
    (hspanI : S18CappedSpanEnvelopeInput P A s AH) :
    S18UniformCappedDensityInput P A B (fun R ω => s R 0 ω) C₀ aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := hspanI ABuf (min ρBuf ρEnd) (lt_min hρBuf hρEnd)
  have hc0 : 0 ≤ c := by linarith
  have ha0 : 0 < min ac as := lt_min hac has
  have hM0 : 0 ≤ max Cc 0 + max Cs 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hε₂pos : 0 < min ρBuf ρEnd / (5 * (Real.sqrt d + 1)) :=
    div_pos (lt_min hρBuf hρEnd) (by positivity)
  have hε₁pos : 0 < (64 : ℝ) ^ (-(max 0 (4 * Real.log
      ((max Cc 0 + max Cs 0 + 1) / p) / min ac as) + 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (1 / 64) (min ((64 : ℝ) ^ (-(max 0 (4 * Real.log
      ((max Cc 0 + max Cs 0 + 1) / p) / min ac as) + 1)))
      (min ρBuf ρEnd / (5 * (Real.sqrt d + 1)))),
    lt_min (by norm_num) (lt_min hε₁pos hε₂pos), ?_⟩
  intro R hR hbuf ε hε
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεε₁ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₂ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 hR
  by_contra hdens
  have hdens' : (({j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c} : Set ℤ).ncard : ℝ) <
      (3 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
    unfold S18ScaleDensity at hdens
    exact not_le.mp hdens
  have hJcard := HigherDimLQGMetric.s4c_bad_scale_count hWfin
    (· ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c) hdens'
  set J := HigherDimLQGMetric.scaleWin ε R \ {j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c} with hJ
  have hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R := sdiff_subset
  have hJbad : ∀ j ∈ J, P {ω | CappedWitness (A ω) (B ω) 0 ((64 : ℝ) ^ j) c
      (s ((64 : ℝ) ^ j) 0 ω) AH} < ENNReal.ofReal pStar := by
    intro j hj
    have hjG : j ∉ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c :=
      fun hjG => hj.2 ⟨hj.1, hjG⟩
    exact not_le.mp hjG
  have hLJ := hL R hR ε hε0 hε64 J hJW hJcard hJbad
  have hSW := hS R hR ε hε0 hε64
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hincl : {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R)
      (C₀ - (C₀ - c) * aH / AH / 8) (s R 0 ω) aBuf ABuf (ρBuf * R) (ρEnd * R)} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard} ∪
      {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH ABuf (min ρBuf ρEnd) R ε
        (s R 0 ω)} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact buffered_excluded_of_labels_capped (A ω) (B ω) (fun r z => s r z ω) J hC₀ hc0 hc2 haH hAH
      haA (fun r z => hs r z ω) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 hR hnot.1.2 hnot.2 hω
  have hnull : P {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} = 0 :=
    ae_iff.mp hcomp
  have hupper := (measure_mono (μ := P) hincl).trans ((measure_union_le (μ := P) _ _).trans
    (add_le_add (measure_union_le (μ := P) _ _) le_rfl))
  rw [hnull, add_zero] at hupper
  have hupper' := hupper.trans (add_le_add hLJ hSW)
  have hW0 : (0 : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := Nat.cast_nonneg _
  have hexpJ : Real.exp (-ac * J.ncard) ≤
      Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_left ac as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤ J.ncard)
      (by positivity) hac.le
    linarith
  have hexpW : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤
      Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_right ac as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤
        (HigherDimLQGMetric.scaleWin ε R).ncard) (by positivity) has.le
    linarith
  have hsum : ENNReal.ofReal (Cc * Real.exp (-ac * J.ncard)) +
      ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)) ≤
      ENNReal.ofReal ((max Cc 0 + max Cs 0) *
        Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4))) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cc 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpJ (le_max_right _ _))))
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cs 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpW (le_max_right _ _))))
  have htail := exp_tail_lt hM0 ha0 hp hWlong
  have hfinal := (hbuf.trans hupper').trans hsum
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  linarith

/-- `asm5_s18_forward_scalar_unique` (`S01/OpenInputs5.lean`) with the span envelopes in the
**clearance form** `S18CappedSpanEnvelopeInput` (SV-18.5 through
`asm7_capped_density_of_dense_clear`); everything else verbatim. -/
theorem asm7_s18_forward_scalar_unique {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d)) (ξ : ℝ)
    (hs0 : ∀ r z ω, 0 ≤ s r z ω) (hspos : ∀ R z ω, 0 < R → 0 < s R z ω)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hgeoD : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (D ω))
    (hgeoE : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (E ω))
    (htransDE : S18BufferedTranslationInput P D E s)
    (htransED : S18BufferedTranslationInput P E D s)
    {aUp AUp pUp aRev ARev pRev : ℝ}
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hlabelUp : E24DenseLabelConcentrationInput P D E s (optUpper P D E) aUp AUp pUp)
    (hspanUp : S18CappedSpanEnvelopeInput P D s AUp)
    (hlabelRev : E24DenseLabelConcentrationInput P E D s (optUpper P E D) aRev ARev pRev)
    (hspanRev : S18CappedSpanEnvelopeInput P E s ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput P E s)
    (hoccRev : ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ ASM5CappedParentOccupation (E ω) R η (κ * s R 0 ω) (ARev * s R 0 ω)} ≤
        ENNReal.ofReal (q / 8))
    (hsuppression : ∀ b₂ : ℝ, (optUpper P D E)⁻¹ < b₂ →
      ((optUpper P E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((optUpper P E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput P D E (fun R ω => s R 0 ω) (optUpper P D E)
        AUp pUp ARev pRev b₂)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨hC'pos, hbounds, hupDE, hupED⟩ := optimal_bounds_input hc₀ hlow hup hnd
  have hCpos : 0 < optUpper P D E :=
    lt_of_lt_of_le (inv_pos.mpr hC'pos) hbounds.2.1
  have hoptUp := optimal_buffered_witness P D E s hspos hgeoD htransDE
  have hoptRev : S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ := by
    rw [inv_inv]; exact optimal_buffered_witness P E D s hspos hgeoE htransED
  have hdenUp := asm7_capped_density_of_dense_clear P D E s hCpos haUp (lt_of_lt_of_le haUp haAUp)
    haAUp hs0 hupDE hlabelUp hspanUp
  have hdenRev : S18UniformCappedDensityInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ aRev ARev pRev := by
    rw [inv_inv]
    exact asm7_capped_density_of_dense_clear P E D s hC'pos haRev (lt_of_lt_of_le haRev haARev)
      haARev hs0 hupED hlabelRev hspanRev
  have hbufRev : S18CappedToBufferedInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ ARev pRev :=
    asm5_capped_to_buffered P E D s (lt_of_lt_of_le haRev haARev) hpRev hcrossRev hoccRev
  exact s18_scalar_unique_of_density_and_suppression P D E (fun R ω => s R 0 ω) Df Ef ξ
    hbounds haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev hdenUp hdenRev hbufRev
    hsuppression hDweyl hEweyl

/-- **Proposition 13.31 for one pair of canonical `PreStrong` rules** from IF-11's round-4
per-pair data, with Lemma 2.9's labels in E-24's dense form, Lemma 13.13 / 13.14 in their
capped forms, and SV-18.23's predecessors (`I11SuppressionPredecessorsInput`) in place of
SV-18's scene data. The conversions are those of `e24_i11_pairInputsDense_of_close4`; the scalar
identity is `asm7_s18_forward_scalar_unique`. -/
theorem asm7_i11_pair_scalarA (p : Parameters) (H : XferS11InputsA p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} {aUp AUp pUp aRev ARev pRev : ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c)
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hdDE : I11DensityInput p D E cD cE) (hdED : I11DensityInput p E D cE cD)
    (hlabelUp : E24I11DenseLabelInput p D E c (i11Upper p D E) aUp AUp pUp)
    (hspanUp : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (hlabelRev : E24I11DenseLabelInput p E D c (i11Upper p E D) aRev ARev pRev)
    (hspanRev : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric E) (i11RawUnit p c) ARev)
    (hocc : ASM5I11CappedOccupationInput p E c ARev)
    (hpred : I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ x y, E h (x, y) = ENNReal.ofReal a * D h (x, y) := by
  have hdenseDE := i11_profileDense_of_splitA H hD hDpre hE hEpre
    (i11_denseSplit_of_densityA H est hD hE hdDE)
  have hdenseED := i11_profileDense_of_splitA H hE hEpre hD hDpre
    (i11_denseSplit_of_densityA H est hE hD hdED)
  obtain ⟨htransDE, htransED⟩ := tl_i11BufferedTranslationInput_both p hD hE c
  obtain ⟨C₀, hC₀, hlow, hup, hnd⟩ := i11_comparison hcD hcE hdenseDE hdenseED
    (i11_pointFiniteness_of_xferA H hD) (i11_pointFiniteness_of_xferA H hE)
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hspos : ∀ R z h, 0 < R → 0 < i11RawUnit p c R z h := fun R z h hR =>
    mul_pos (hprof R hR).1 (Real.exp_pos _)
  have hsupp : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ →
      ((i11Upper p E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((i11Upper p E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput (i11Law p) (i11Metric D) (i11Metric E)
        (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp ARev pRev b₂ := by
    intro b₂ h1 h2 h3
    rw [inv_inv] at h2 h3
    obtain ⟨ι, β, L, hP⟩ := hpred b₂ h1 h2 h3
    exact s18_fixed_threshold_suppression_of_predecessors (i11_two_le_dim p) (i11Law p) id
      (i11_isNormalizedLGF_id p) ι β L (i11Metric D) (i11Metric E) _ hpUp hP
  obtain ⟨a, ha, hae⟩ := asm7_s18_forward_scalar_unique (i11Law p) (i11Metric D) (i11Metric E)
    (i11RawUnit p c) _ _ p.ξ.1 hs0 hspos (inv_pos.mpr hC₀) hlow hup hnd
    (i11_unitSpeedGeodesic_of_xferA H hD hDpre) (i11_unitSpeedGeodesic_of_xferA H hE hEpre)
    htransDE htransED haUp haAUp hpUp haRev haARev hpRev hlabelUp hspanUp hlabelRev hspanRev
    (i11_middleCrossing_of_profileA H hprof) hocc hsupp (i11_weyl hDpre) (i11_weyl hEpre)
  exact ⟨a, ha, hae.mono fun _ hh => hh.1⟩

/-- **Assembly row I11** (`CanonicalRigidityStatement`) from XFER-1's bundle, I06 and the six
I11 inputs above: E-24's Lemma 2.9 producers for the density and the dense labels, the capped
span and occupation, and SV-18.23's predecessors. -/
theorem asm7_i11_holdsA (p : Parameters) (H : XferS11InputsA p) (est : UniformEstimates p)
    (hmix : ASM5PairMixedBoundInput p) (hmixLoc : ASM5PairMixedLocalityInput p)
    (hlabLoc : ASM5PairLabelLocalityInput p) (hspan : T15ConvCappedSpanFieldC p)
    (hocc : ASM5CappedOccupationField p) (hpredF : ASM5PairPredecessorField p) :
    CanonicalRigidityStatement p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨c, hc0, hprof⟩ := i11_exists_rescalingProfile p est hE hEpre
  obtain ⟨cD, cE, hcD, hcE, hfullDE, hfullED⟩ := hmix D E hD hDpre hE hEpre
  obtain ⟨a, b, ha, hab, hmixDE, hmixED⟩ := hmixLoc D E hD hDpre hE hEpre
  obtain ⟨a', b', ha', hab', hlabDE, hlabED⟩ := hlabLoc D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨hdDE, hdED, aH₀, pS₀, haH₀, hpS₀, hlab⟩ := e24_i11_pair_lemma29_inputsA p H est hD
    hDpre hE hEpre hc0 hprof hcD hcE hfullDE hfullED ha hab hmixDE hmixED ha' hab' hlabDE hlabED
  obtain ⟨AD, hAD, hspanD⟩ := hspan D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨AE, hAE, hspanE⟩ := hspan E E hE hEpre hE hEpre c hc0 hprof
  obtain ⟨AUp, pUp, ARev, pRev, hAUp, hpUp, hpUp₀, hARev, hpRev, hpRev₀, hX⟩ :=
    hpredF D E hD hDpre hE hEpre c hc0 hprof pS₀ (max AD AE) hpS₀ (lt_max_of_lt_left hAD)
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hADUp : AD ≤ AUp := (le_max_left _ _).trans hAUp
  have hAERev : AE ≤ ARev := (le_max_right _ _).trans hARev
  set aH := min aH₀ (min AD AE) with haH_def
  have haH : 0 < aH := lt_min haH₀ (lt_min hAD hAE)
  have haHUp : aH ≤ AUp := (min_le_right _ _).trans ((min_le_left _ _).trans hADUp)
  have haHRev : aH ≤ ARev := (min_le_right _ _).trans ((min_le_right _ _).trans hAERev)
  have hlabelUp := (hlab aH pUp (i11Upper p D E) AUp haH (min_le_left _ _) hpUp₀).1
  have hlabelRev := (hlab aH pRev (i11Upper p E D) ARev haH (min_le_left _ _) hpRev₀).2
  exact asm7_i11_pair_scalarA p H est hD hDpre hE hEpre hc0 hprof hcD hcE haH haHUp hpUp haH
    haHRev hpRev hdDE hdED hlabelUp (asm7_s18CappedSpan_mono hs0 hADUp hspanD) hlabelRev
    (asm7_s18CappedSpan_mono hs0 hAERev hspanE)
    (hocc E hE hEpre c hprof ARev (hAE.trans_le hAERev)) hX

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.asm7_s18CappedSpan_mono
#print axioms PositiveQMetric.S01.asm7_capped_density_of_dense_clear
#print axioms PositiveQMetric.S01.asm7_s18_forward_scalar_unique
#print axioms PositiveQMetric.S01.asm7_i11_pair_scalarA
#print axioms PositiveQMetric.S01.asm7_i11_holdsA
