import PositiveQMetric.S21.ChainTerminal
import PositiveQMetric.S21.CompletionCanonical

/-!
# SV-21.3: the window component of the core chain for the actual unit

The window component `hwin` of `s21_coreEnvComponents_of_drift` (failures of the
finiteness, terminal and unit-ratio conditions at the window depths) for the
canonical law and the actual unit `s21Unit`, with `cap₂ = 1`:

* the terminal failures are excluded by the Gaussian bound
  `s21_terminal_window` (rate condition `2a/ξ − 2(Q+1)log 64 ≥ rate + 1`,
  `a = log((C−α+ε)/ε)`);
* the cores are a.s. finite (input `hfin`, a consequence of the core moments of
  Lemma 13.14's inputs);
* the unit-ratio failures have window density `< 1/64` (input `hunit`: Gaussian
  unit ratios between the chain unit and the units of the sites of the cell);
* short windows (`η` not small) go into the constant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **The window component for the actual unit**, at a fixed drift cap `cap`. -/
theorem s21_window_component (p : Parameters) (E : Rule p) {C α ε AH cap : ℝ}
    (hα : α < C) (hε : 0 < ε)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - α + ε) / ε) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hfin : ∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d, ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
      s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
        (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤)
    (hunit : ∀ ρ : ℝ, 0 < ρ → ∃ C₄ : ℝ, 0 ≤ C₄ ∧
      ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space p.d,
      cubicalRadius (c - 0) ≤ 6 * R →
      normLGFLaw p.d {g | ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) < 64 *
        ({j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∀ z : Space p.d,
          cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g *
              (1 + cap / (C - α + ε)) ≤ AH * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)} ≤
        ENNReal.ofReal (C₄ * Real.exp (-(1 + 2 * p.d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard))) :
    ∀ A ρ : ℝ, 0 < A → 0 < ρ → ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space p.d,
      cubicalRadius (c - 0) ≤ 6 * R →
      normLGFLaw p.d {g | ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) < 64 *
        ({j ∈ HigherDimLQGMetric.scaleWin η R | ¬ s21ChainLevelOK (fun g => (E g).toExtMetric)
          (s21Unit p) (fun R g => s21Unit p R 0 g) C α ε AH A ρ R cap 1 c g j
          (s21Depth (ρ * R / 128) j)}.ncard : ℝ)} ≤
        ENNReal.ofReal (C₂ * Real.exp (-(1 + 2 * p.d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  intro A ρ hA hρ
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set a := Real.log ((C - α + ε) / ε) with ha
  have hcg : 0 < C - α := sub_pos.mpr hα
  have hqa : Real.exp (-a) = ε / (C - α + ε) := by
    rw [ha, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  obtain ⟨C₃, hC₃, hterm⟩ := s21_terminal_window p (a := a) hρ hA (cap₂ := 1) one_pos hβ
  obtain ⟨C₄, hC₄, hU⟩ := hunit ρ hρ
  set rate := 1 + 2 * (p.d : ℝ) * Real.log 64 with hrate
  have hl64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hrate0 : 0 < rate := by have : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _; positivity
  set η₀ := min (1 / 256) (ρ / 512) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  set W₀ := Real.logb 64 η₀⁻¹ + 1 with hW₀
  refine ⟨C₃ + C₄ + Real.exp (rate * W₀), by positivity, fun R hR η hη0 hη1 c hc => ?_⟩
  set W := HigherDimLQGMetric.scaleWin η R
  by_cases hsmall : η₀ ≤ η
  · -- short windows
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hWle : (W.ncard : ℝ) ≤ W₀ := by
      have h1 := s21_scaleWin_ncard_le hη0 (by linarith) hR
      have h2 : Real.logb 64 η⁻¹ ≤ Real.logb 64 η₀⁻¹ :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          ((inv_le_inv₀ hη0 hη₀pos).mpr hsmall)
      rw [hW₀]; linarith
    have h1 : 1 ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc (1 : ℝ) ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := h1
      _ ≤ (C₃ + C₄ + Real.exp (rate * W₀)) * Real.exp (-rate * W.ncard) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
  push_neg at hsmall
  have hη256 : η < 1 / 256 := hsmall.trans_le (min_le_left _ _)
  have hηρ : η < ρ / 512 := hsmall.trans_le (min_le_right _ _)
  set T := {g : Distribution p.d | ∃ j ∈ W, 1 * s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g <
      Real.exp (-a) ^ s21Depth (ρ * R / 128) j * A * s21Unit p R 0 g}
  set F := {g : Distribution p.d | ¬ ∀ k : ℕ,
      s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
        (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤}
  set U := {g : Distribution p.d | ((W.ncard : ℕ) : ℝ) < 64 *
        ({j ∈ W | ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g *
              (1 + cap / (C - α + ε)) ≤ AH * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)}
  have hF : normLGFLaw p.d F = 0 := by
    have := hfin ρ hρ R hR c
    rw [ae_iff] at this; exact this
  have hsub : {g | ((W.ncard : ℕ) : ℝ) < 64 *
        ({j ∈ W | ¬ s21ChainLevelOK (fun g => (E g).toExtMetric)
          (s21Unit p) (fun R g => s21Unit p R 0 g) C α ε AH A ρ R cap 1 c g j
          (s21Depth (ρ * R / 128) j)}.ncard : ℝ)} ⊆ T ∪ F ∪ U := by
    intro g hg
    by_contra hno
    simp only [mem_union, not_or] at hno
    obtain ⟨⟨hT, hFg⟩, hUg⟩ := hno
    apply hUg
    have hfinite : ∀ k : ℕ, s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c
        (ρ * R / 128) ε C (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤ := by
      by_contra h; exact hFg h
    have hsubj : {j ∈ W | ¬ s21ChainLevelOK (fun g => (E g).toExtMetric)
          (s21Unit p) (fun R g => s21Unit p R 0 g) C α ε AH A ρ R cap 1 c g j
          (s21Depth (ρ * R / 128) j)} ⊆
        {j ∈ W | ¬ ∀ z : Space p.d, cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g *
              (1 + cap / (C - α + ε)) ≤ AH * s21Unit p ((64 : ℝ) ^ j) z g} := by
      rintro j ⟨hjW, hj⟩
      refine ⟨hjW, fun hu => hj ⟨fun k _ => hfinite k, ?_, hu⟩⟩
      by_contra hlt
      push_neg at hlt
      apply hT
      refine ⟨j, hjW, ?_⟩
      rw [one_mul, hqa]
      calc s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g
          = 1 * s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g := (one_mul _).symm
        _ < (ε / (C - α + ε)) ^ s21Depth (ρ * R / 128) j * (A * s21Unit p R 0 g) := hlt
        _ = (ε / (C - α + ε)) ^ s21Depth (ρ * R / 128) j * A * s21Unit p R 0 g := by ring
    have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
    have hcard := Set.ncard_le_ncard hsubj (hWfin.subset fun j hj => hj.1)
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    show ((W.ncard : ℕ) : ℝ) < 64 * _
    exact lt_of_lt_of_le (show _ < _ from hg) (by linarith)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le T F).trans (add_le_add le_rfl (le_of_eq hF))) le_rfl).trans ?_
  rw [add_zero]
  have hT := hterm R hR η hη0 hη256 hηρ c hc
  have hUb := hU R hR η hη0 hη1 c hc
  refine (add_le_add hT hUb).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ Real.exp (rate * W₀) * Real.exp (-rate * W.ncard) := by positivity
  nlinarith [Real.exp_pos (-rate * W.ncard)]

/-- **The Gaussian unit-ratio window input** at ratio `Λ`: along the window of
levels `j`, the chain unit at the depth `s21Depth` (radius in `[4·64^j, 256·64^j)`)
is at most `Λ` times the unit of every site of the cell `‖z − c‖_∞ < 9/16·64^j` about the
centre, except on a fraction `< 1/64` of the levels, with exponentially small
probability in the window length. It involves the field only through its sphere
averages; `Λ` does not depend on `ρ`. -/
def S21UnitRatioWindow (p : Parameters) (Λ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C₄ : ℝ, 0 ≤ C₄ ∧
    ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space p.d,
    cubicalRadius (c - 0) ≤ 6 * R →
    normLGFLaw p.d {g | ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) < 64 *
      ({j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∀ z : Space p.d,
        cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
          s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g ≤
            Λ * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)} ≤
      ENNReal.ofReal (C₄ * Real.exp (-(1 + 2 * p.d * Real.log 64) *
        (HigherDimLQGMetric.scaleWin η R).ncard))

/-- The unit-ratio window at the cap from the ratio-`Λ` window, when
`Λ (1 + cap/(C-α+ε)) ≤ AH`. -/
theorem s21_unit_window_of_ratio (p : Parameters) {C α ε AH cap Λ : ℝ}
    (hpos : 0 ≤ 1 + cap / (C - α + ε)) (hAH : Λ * (1 + cap / (C - α + ε)) ≤ AH)
    (h : S21UnitRatioWindow p Λ) :
    ∀ ρ : ℝ, 0 < ρ → ∃ C₄ : ℝ, 0 ≤ C₄ ∧
      ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 → ∀ c : Space p.d,
      cubicalRadius (c - 0) ≤ 6 * R →
      normLGFLaw p.d {g | ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) < 64 *
        ({j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∀ z : Space p.d,
          cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g *
              (1 + cap / (C - α + ε)) ≤ AH * s21Unit p ((64 : ℝ) ^ j) z g}.ncard : ℝ)} ≤
        ENNReal.ofReal (C₄ * Real.exp (-(1 + 2 * p.d * Real.log 64) *
          (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  intro ρ hρ
  obtain ⟨C₄, hC₄, hb⟩ := h ρ hρ
  refine ⟨C₄, hC₄, fun R hR η hη0 hη1 c hc => (measure_mono ?_).trans (hb R hR η hη0 hη1 c hc)⟩
  intro g hg
  have hsub : {j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∀ z : Space p.d,
          cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
            s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g *
              (1 + cap / (C - α + ε)) ≤ AH * s21Unit p ((64 : ℝ) ^ j) z g} ⊆
      {j ∈ HigherDimLQGMetric.scaleWin η R | ¬ ∀ z : Space p.d,
        cubicalRadius (z - c) < 9 / 16 * (64 : ℝ) ^ j →
          s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g ≤
            Λ * s21Unit p ((64 : ℝ) ^ j) z g} := by
    rintro j ⟨hjW, hj⟩
    refine ⟨hjW, fun hall => hj fun z hz => ?_⟩
    have h1 := hall z hz
    have hs0 : 0 ≤ s21Unit p ((64 : ℝ) ^ j) z g := s21Unit_nonneg p _ z g
    calc s21Unit p (ρ * R / 128 * 64⁻¹ ^ s21Depth (ρ * R / 128) j) c g * (1 + cap / (C - α + ε))
        ≤ Λ * s21Unit p ((64 : ℝ) ^ j) z g * (1 + cap / (C - α + ε)) :=
          mul_le_mul_of_nonneg_right h1 hpos
      _ = Λ * (1 + cap / (C - α + ε)) * s21Unit p ((64 : ℝ) ^ j) z g := by ring
      _ ≤ AH * s21Unit p ((64 : ℝ) ^ j) z g := mul_le_mul_of_nonneg_right hAH hs0
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  have hcard := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard hsub (hWfin.subset fun j hj => hj.1))
  rw [Set.mem_setOf_eq] at hg ⊢
  exact lt_of_lt_of_le hg (by linarith)

/-- **SV-21.3's chain components for the actual metric and unit**, from Lemma 13.14's
canonical-field drift inputs with constants uniform in `ρ`, the a.s. finiteness of the
chain cores, the Gaussian unit-ratio window at ratio `Λ`, and the two rate
conditions; `AH` must dominate `Λ` times the drift cap. -/
theorem s21_coreEnvComponents_actual (p : Parameters) (E : Rule p)
    {C α ε AH δ₀ pH κV b Λ : ℝ} {ℓ : ℕ} {M : ℝ≥0∞} (hC : 0 < C) (hα : α < C) (hε : 0 < ε)
    (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 0 < pH) (hM : M < ⊤) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + M)).toReal ≤ Real.exp (pH * (ℓ : ℝ)))
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - α + ε) / ε) * (1 / 160) - (κV + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - α + ε) / ε) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - α + ε) / ε)) - 1) / (C - α + ε)) ≤ AH)
    (hin : ∀ ρ : ℝ, 0 < ρ → S21ChainDriftInputs (normLGFLaw p.d) (fun g => (E g).toExtMetric)
      (s21Unit p) C α ε δ₀ ρ ℓ pH κV M)
    (hfin : ∀ ρ : ℝ, 0 < ρ → ∀ R : ℝ, 0 < R → ∀ c : Space p.d, ∀ᵐ g ∂normLGFLaw p.d, ∀ k : ℕ,
      s21ChainCore (E g).toExtMetric (cappedConstraint (0 : Space p.d) R) c (ρ * R / 128) ε C
        (fun k => s21Unit p (ρ * R / 128 * 64⁻¹ ^ k) c g) k ≠ ⊤)
    (hunit : S21UnitRatioWindow p Λ) :
    S21CoreEnvComponents (normLGFLaw p.d) (fun g => (E g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C α ε AH := by
  intro A ρ hA hρ
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  set a := Real.log ((C - α + ε) / ε) with ha
  have hcg : 0 < C - α := sub_pos.mpr hα
  have ha0 : 0 < a := Real.log_pos (by rw [one_lt_div hε]; linarith)
  set cap := Real.exp (b + a) - 1 with hcapdef
  have hcap0 : 0 ≤ cap := by have := Real.add_one_le_exp (b + a); linarith
  have hdr := s21_chain_drift_of_b (normLGFLaw p.d) (fun g => (E g).toExtMetric) (s21Unit p)
    hC hα hε hδ₀.le hℓ hpH hM (fun r hr z g => s21Unit_pos p hr z g) hρ hb hcapb (hin ρ hρ)
  obtain ⟨C₂, hC₂, hw⟩ := s21_window_component p E hα hε hβ hfin
    (s21_unit_window_of_ratio p (by positivity) hAH hunit) A ρ hA hρ
  refine ⟨δ₀, cap, 1, Real.exp a, C₂, hδ₀, hcap0, (Real.exp_pos _).le, hC₂,
    fun R hR c n => (hdr R hR c n).trans ?_, hw⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_window_component
#print axioms PositiveQMetric.s21_unit_window_of_ratio
#print axioms PositiveQMetric.s21_coreEnvComponents_actual
