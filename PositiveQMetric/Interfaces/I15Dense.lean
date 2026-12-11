import PositiveQMetric.Interfaces.I15Close
import PositiveQMetric.Interfaces.I15Translation
import PositiveQMetric.Prelim.E24DenseLabelsS18

/-!
# I15 with E-24's dense label input (ruling Q26)

`S18LocalLabelConcentrationInput`, which IF-15's `I15LabelConcentrationInput` specializes, asks
for a failure bound decaying in `|J|` for **every** level set `J` of the window. E-24 showed it is
contradictory once far-apart cells decorrelate (`e24_allJ_false`, 17df31b61). The theorems of
`I15StrongRigidity.lean`, `I15WitnessRoute.lean`, `I15Translation.lean` and `I15Close.lean` that
carry it are therefore vacuous. Ruling Q26 asks for a restatement with E-24's dense form
`E24DenseLabelConcentrationInput`: level sets covering more than a quarter of the window, which is
all any consumer uses.

The restatement, all new names and no existing signature changed:
* `I15DenseLabelConcentrationInput`: the dense input for the pair (competitor, canonical) under the
  pinned law with the literal unit `i15UnitAt`; implied by the old one (`i15DenseLabel_of_all`).
* `i15UniformWitness_of_cappedDensity`: Lemma 13.44 at the macro radius `1` from SV-21.5's density
  conclusion `S21UniformCappedDensity` alone. The recentred SV-21.4 witness (`i15_buffered_at_zero`)
  and the radius comparison (`i15_capped_prob_le_one`) are proved and carry no label input.
* `i15UniformWitness_of_dense_envelope`: the same from the dense labels and SV-21.3's envelope, through
  PR-SV-21's dense `s21_uniform_capped_density_dense`.
* `I15DensePairInputs`, `I15DenseSectionInputs`, `I15DenseCloseInputs`, `i15_pair_dense`,
  `i15_holds_dense`, `i15_holds_close_dense`: `I15PairInputs`, `I15SectionInputs`, `I15CloseInputs`,
  `i15_pair`, `i15_holds`, `i15_holds_close` with the dense label input.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Producing step **Lemma 2.9 applied to the local labels of Lemma 13.29, dense form** (E-24's
`E24DenseLabelConcentrationInput`; ruling Q26). Literally `I15LabelConcentrationInput` with the level
sets `J` restricted to those covering more than a quarter of the window `Win(ε,R)`. Producer: E-24
(`e24_denseLabels_of_locality` proves it for a pair of *canonical* rules from the locality of the
label events and SV-13.3's crossing quantile; the pair (strong competitor, canonical) needs the same
two facts for the competitor). Consumer: SV-21.5 (`s21_uniform_capped_density_dense`). -/
def I15DenseLabelConcentrationInput (p : Parameters) (Ecan Dcomp : Rule p)
    (C aH AH pStar : ℝ) : Prop :=
  E24DenseLabelConcentrationInput (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
    (i15UnitAt p) C aH AH pStar

/-- The all-`J` form implies the dense form. -/
theorem i15DenseLabel_of_all {p : Parameters} {Ecan Dcomp : Rule p} {C aH AH pStar : ℝ}
    (h : I15LabelConcentrationInput p Ecan Dcomp C aH AH pStar) :
    I15DenseLabelConcentrationInput p Ecan Dcomp C aH AH pStar :=
  e24_denseLabel_of_all h

/-- **Lemma 13.44 (SV-21.5) at the macro radius `1`, from SV-21.5's density conclusion.** For each
`c ∈ [C/2, C)` the recentred SV-21.4 witness at threshold `C − γ(c)/128`
(`i15_buffered_at_zero`) feeds the density statement, which gives a level `64^j` with capped
probability `≥ p_*`; the radius comparison moves it to radius `1`. No label input. -/
theorem i15UniformWitness_of_cappedDensity (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    {C aH AH pStar : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C)
    (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH) (hp : 0 < pStar)
    (hdens : S21UniformCappedDensity (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
      (fun R g => i15UnitAt p R 0 g) C aH AH pStar) :
    I15UniformWitnessInput p Ecan Dcomp C := by
  obtain ⟨hC, -, hfail⟩ := hopt
  refine ⟨aH, AH, pStar, haH, hAH2, hp, fun c hc1 hc2 => ?_⟩
  -- the recentred SV-21.4 witness at the threshold `C - γ(c)/128`
  have hbuf : ∃ q aBuf ABuf ρBuf ρEnd R : ℝ,
      0 < q ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R ∧
      ENNReal.ofReal q ≤ S18BufferedProbability (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
        (fun R g => i15UnitAt p R 0 g) (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R := by
    have hAH : 0 < AH := by linarith
    have hk0 : 0 < aH / AH := div_pos haH hAH
    have hk1 : aH / AH ≤ 1 / 2 := by
      rw [div_le_iff₀ hAH]
      linarith
    have hterm : (C - c) * aH / AH / 128 = (C - c) * (aH / AH) / 128 := by ring
    have hCc : 0 < C - c := by linarith
    have hprod : (C - c) * (aH / AH) ≤ (C / 2) * (1 / 2) :=
      mul_le_mul (by linarith) hk1 hk0.le (by linarith)
    have hpos1 : 0 < (C - c) * (aH / AH) := mul_pos hCc hk0
    have ht0 : 0 < C - (C - c) * aH / AH / 128 := by
      rw [hterm]
      linarith
    have htC : C - (C - c) * aH / AH / 128 < C := by
      rw [hterm]
      linarith
    exact i15_buffered_at_zero p Ecan Dcomp hE hD ht0 (hfail _ ht0 htC)
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal pStar ≤ i15Law p
      {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 ρ c (i15Unit p ρ g) AH} := by
    obtain ⟨q, aBuf, ABuf, ρBuf, ρEnd, R, hq, haBuf, hABuf, hρBuf, hρEnd, hR, hbufR⟩ := hbuf
    obtain ⟨ε₀, hε₀, hd⟩ := hdens c hc1 hc2 q aBuf ABuf ρBuf ρEnd hq haBuf hABuf hρBuf hρEnd
    set ε := min (ε₀ / 2) ((64 : ℝ) ^ (-(0 + 1 : ℝ)) / 2) with hεdef
    have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
    have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
    have hε64 : ε < (64 : ℝ) ^ (-(0 + 1 : ℝ)) :=
      (min_le_right _ _).trans_lt (by
        have : (0 : ℝ) < (64 : ℝ) ^ (-(0 + 1 : ℝ)) := by positivity
        linarith)
    have hε1 : ε < 1 / 64 := by
      have : (64 : ℝ) ^ (-(0 + 1 : ℝ)) = 1 / 64 := by
        rw [show (-(0 + 1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
      rw [this] at hε64; exact hε64
    have hDens := hd R hR hbufR ε ⟨hεpos, hεε₀⟩
    have hWlong := scaleWin_long (R := R) (N := 0) hεpos hε1 hR hε64
    have hpos : 0 < ({j ∈ HigherDimLQGMetric.scaleWin ε R |
        j ∈ S18CappedGoodLevels (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
          (fun R g => i15UnitAt p R 0 g) AH pStar c} : Set ℤ).ncard := by
      unfold S18ScaleDensity at hDens
      have h : (0 : ℝ) < (({j ∈ HigherDimLQGMetric.scaleWin ε R |
          j ∈ S18CappedGoodLevels (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
            (fun R g => i15UnitAt p R 0 g) AH pStar c} : Set ℤ).ncard : ℝ) := by
        linarith
      exact_mod_cast h
    obtain ⟨j, -, hjG⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    have hjr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
    refine ⟨(64 : ℝ) ^ j, hjr, ?_⟩
    rw [← i15_cappedSet_unitAt p Ecan Dcomp hjr]
    exact hjG
  exact hρp.trans (i15_capped_prob_le_one p Ecan Dcomp hE hD hρ c AH)

/-- **Lemma 13.44 at the macro radius `1` from the dense labels and SV-21.3's envelope.** -/
theorem i15UniformWitness_of_dense_envelope (p : Parameters) (Ecan Dcomp : Rule p)
    (hE : Strong p Ecan) (hD : Strong p Dcomp)
    {C aH AH pStar : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C)
    (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH) (hp : 0 < pStar)
    (hlabel : I15DenseLabelConcentrationInput p Ecan Dcomp C aH AH pStar)
    (hspan : I15GoodTimeEnvelopeInput p Ecan Dcomp C AH) :
    I15UniformWitnessInput p Ecan Dcomp C :=
  i15UniformWitness_of_cappedDensity p Ecan Dcomp hE hD hopt haH hAH2 hp
    (s21_uniform_capped_density_dense (i15Law p) (i15Metric Dcomp) (i15Metric Ecan)
      (i15UnitAt p) hopt.1 haH hAH2 (i15UnitAt_nonneg p) hopt.2.1 hlabel hspan)

/-- `I15PairInputs` with the dense label input. -/
def I15DensePairInputs (p : Parameters) (Ecan Dcomp : Rule p) : Prop :=
  (∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
    ∃ aH AH pStar : ℝ, 0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧
      I15DenseLabelConcentrationInput p Ecan Dcomp C aH AH pStar ∧
      I15GoodTimeEnvelopeInput p Ecan Dcomp C AH) ∧
  ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
    ∀ τ, 0 < i15Law p (s21RationalPairTemplate (i15Metric Dcomp) (i15Metric Ecan) C τ) →
      ∀ AH pStar : ℝ, 0 < AH → 0 < pStar → I15CountingInput p Ecan Dcomp C AH pStar 1

/-- The old pair inputs give the dense ones. -/
theorem i15DensePairInputs_of_pairInputs {p : Parameters} {Ecan Dcomp : Rule p}
    (h : I15PairInputs p Ecan Dcomp) : I15DensePairInputs p Ecan Dcomp := by
  refine ⟨fun C hC => ?_, h.2⟩
  obtain ⟨aH, AH, pStar, haH, hAH2, hp, hlabel, hspan⟩ := h.1 C hC
  exact ⟨aH, AH, pStar, haH, hAH2, hp, i15DenseLabel_of_all hlabel, hspan⟩

/-- `I15SectionInputs` with the dense label input. -/
def I15DenseSectionInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15CanonicalInputs p Ecan ∧ ∀ Dcomp : Rule p, Strong p Dcomp → I15DensePairInputs p Ecan Dcomp

/-- `I15CloseInputs` with the dense label input. -/
def I15DenseCloseInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → I15DensePairInputs p Ecan Dcomp

/-- **Theorem 13.46 for one pair, dense label input.** -/
theorem i15_pair_dense (p : Parameters) (Ecan Dcomp : Rule p) (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) (hcan : I15CanonicalInputs p Ecan)
    (hpair : I15DensePairInputs p Ecan Dcomp) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ g ∂i15Law p, ∀ x y, Dcomp g (x, y) = ENNReal.ofReal c * Ecan g (x, y)) ∧
      WeylEquivalent Dcomp Ecan c := by
  obtain ⟨⟨cE, U, K₁, K₂, hcE, hU, hK₁, hK₂, hQuant, hDense⟩, hrat⟩ := hcan
  obtain ⟨hwit, hcount⟩ := hpair
  have hupper := s21_upperComparison_of_S14 p Ecan Dcomp hCan hE hD cE hcE U K₁ K₂
    hU hK₁ hK₂ hQuant hDense
  exact s21_competitor_eq_const_mul p Ecan Dcomp hE.2.1 hD.2.1 hupper
    (fun C τ => s21RationalPairTemplate (i15Metric Dcomp) (i15Metric Ecan) C τ)
    (fun C hC _ _ => s21_rational_pair_localization (i15Law p) (fun g => Dcomp g)
      (i15Metric Ecan) hC hrat)
    (fun C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, haH, hAH2, hp, hlabel, hspan⟩ := hwit C ⟨hC, hcomp, hopt⟩
      obtain ⟨aH', AH', pStar', haH', hAH2', hp', huni⟩ :=
        i15UniformWitness_of_dense_envelope p Ecan Dcomp hE hD ⟨hC, hcomp, hopt⟩ haH hAH2 hp
          hlabel hspan
      exact i15_suppressionData p Ecan Dcomp hp' huni
        (hcount C ⟨hC, hcomp, hopt⟩ τ hτ AH' pStar' (by linarith) hp'))

/-- **Interface I15 (Theorem 13.46), dense label input.** As `i15_holds`, with
`I15DenseSectionInputs` (no contradictory input). -/
theorem i15_holds_dense (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hin : I15DenseSectionInputs p) : StrongRigidityStatement p := by
  intro Ecan hCan hE hNE Dcomp hD
  obtain ⟨hcan, hpairs⟩ := hin Ecan hCan hE hNE
  obtain ⟨c, hc, hbase, hweyl⟩ :=
    i15_pair_dense p Ecan Dcomp hCan hE hD hcan (hpairs Dcomp hD)
  refine ⟨⟨c, hc, hweyl⟩, fun hND => ?_⟩
  have hlaw := hI13 Ecan hCan hE.2.1 hE.2.2
  have h1 := s21_scalar_eq_one_of_normalized p Ecan Dcomp hlaw hNE hND hc hbase
  subst h1
  intro Ω _ P _ h hh
  exact hweyl P h hh

/-- `I15DenseSectionInputs` from IF-09's enhanced limit and the remaining dense inputs (SV-14.20
proved for strong rules, SV-11.16 from the enhanced limit, as in `i15_sectionInputs_of_close`). -/
theorem i15_sectionInputs_dense_of_close (p : Parameters) (hEnh : I09EnhancedLimitInput p)
    (hrest : I15DenseCloseInputs p) : I15DenseSectionInputs p := by
  intro Ecan hCan hE hNE
  obtain ⟨hdense, hpairs⟩ := hrest Ecan hCan hE hNE
  obtain ⟨U, K₁, K₂, hU, hK₁, hK₂, hquant⟩ := i15_crossingQuantiles_power p Ecan hE
  exact ⟨⟨⟨i15PowerProfile p, U, K₁, K₂, fun r hr => i15PowerProfile_pos p hr, hU, hK₁, hK₂,
    hquant, hdense⟩, i15_rationalDensity_of_enhanced p hEnh hCan⟩, hpairs⟩

/-- **Assembly row I15 with fewer inputs, dense label input.** As `i15_holds_close`. -/
theorem i15_holds_close_dense (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hEnh : I09EnhancedLimitInput p) (hrest : I15DenseCloseInputs p) :
    StrongRigidityStatement p :=
  i15_holds_dense p hI13 (i15_sectionInputs_dense_of_close p hEnh hrest)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15DenseLabel_of_all
#print axioms PositiveQMetric.Interfaces.i15UniformWitness_of_cappedDensity
#print axioms PositiveQMetric.Interfaces.i15UniformWitness_of_dense_envelope
#print axioms PositiveQMetric.Interfaces.i15DensePairInputs_of_pairInputs
#print axioms PositiveQMetric.Interfaces.i15_pair_dense
#print axioms PositiveQMetric.Interfaces.i15_holds_dense
#print axioms PositiveQMetric.Interfaces.i15_sectionInputs_dense_of_close
#print axioms PositiveQMetric.Interfaces.i15_holds_close_dense
