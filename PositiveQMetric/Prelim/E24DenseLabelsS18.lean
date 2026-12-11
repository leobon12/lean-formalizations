import PositiveQMetric.S18.CappedDensity

/-!
# E-24: the dense form of SV-18.5's label input, and its consumer

`S18LocalLabelConcentrationInput` (S18/Inputs.lean) asks for a failure bound
`C e^{-a|J|}` for **every** level set `J` of the window `Win(ε,R)`. That is stronger than
Lemma 2.9 / §13 consequence 4 ("in every sufficiently large logarithmic block … failure
`O(e^{-An})` on blocks of `n` scales"): for a fixed short `J` at the top of a long window
the number of cells grows like `ε^{-d}` while the bound stays fixed (finding F1 of this
round, report E-24). The only consumer, `capped_density_of_buffered`, applies it to sets
`J` with `|Win|/4 < |J|`.

* `E24DenseLabelConcentrationInput`: the same predicate restricted to such `J`.
* `e24_denseLabel_of_all`: the original input implies the dense one.
* `e24_capped_density_of_dense`: `capped_density_of_buffered` with the dense input
  (same conclusion `S18UniformCappedDensityInput`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- **The dense form of Lemma 2.9's label input for Lemma 13.29's capped-witness labels.**
Identical to `S18LocalLabelConcentrationInput` except that the level set `J` has more than
a quarter of the levels of the window. -/
def E24DenseLabelConcentrationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (C₀ aH AH pStar : ℝ) : Prop :=
  ∀ c : ℝ, C₀ / 2 ≤ c → c < C₀ → ∃ Cc ac : ℝ, 0 < ac ∧
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ HigherDimLQGMetric.scaleWin ε R →
      (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) →
      (∀ j ∈ J, P {ω | CappedWitness (A ω) (B ω) 0 ((64 : ℝ) ^ j) c
        (s ((64 : ℝ) ^ j) 0 ω) AH} < ENNReal.ofReal pStar) →
      P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard}
        ≤ ENNReal.ofReal (Cc * Real.exp (-ac * J.ncard))

/-- The bundle's form implies the dense form. -/
theorem e24_denseLabel_of_all {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ}
    {C₀ aH AH pStar : ℝ} (h : S18LocalLabelConcentrationInput P A B s C₀ aH AH pStar) :
    E24DenseLabelConcentrationInput P A B s C₀ aH AH pStar := by
  intro c hc1 hc2
  obtain ⟨Cc, ac, hac, hL⟩ := h c hc1 hc2
  exact ⟨Cc, ac, hac, fun R hR ε hε hε64 J hJW _ hJbad => hL R hR ε hε hε64 J hJW hJbad⟩

/-- SV-18.5 (Lemma 13.29, main assertion) from the **dense** label concentration
(`E24DenseLabelConcentrationInput`) and Lemma 13.14's span envelope: the backward prover's
`S18UniformCappedDensityInput`, with the cutoff uniform in the radius. The proof is
`capped_density_of_buffered`'s, which applies the label input only to the level set `J`
of levels with small capped-witness probability, after showing `|Win|/4 < |J|`. -/
theorem e24_capped_density_of_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ aH AH pStar : ℝ} (hC₀ : 0 < C₀) (haH : 0 < aH) (hAH : 0 < AH) (haA : aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y))
    (hlabel : E24DenseLabelConcentrationInput P A B s C₀ aH AH pStar)
    (hspanI : S18SpanEnvelopeInput P A s AH) :
    S18UniformCappedDensityInput P A B (fun R ω => s R 0 ω) C₀ aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := hspanI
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
      {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact buffered_excluded_of_labels (A ω) (B ω) (fun r z => s r z ω) J hC₀ hc0 hc2 haH hAH
      haA (fun r z => hs r z ω) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 hnot.1.2 hnot.2 hω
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

end PositiveQMetric
