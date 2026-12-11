import PositiveQMetric.S05.Inputs
import PositiveQMetric.Prelim.E21PolynomialOscillation

/-!
# Coarse shell comparison and polynomial-tube oscillation, sharp model (second prover)

Discharges `CoarseShellOscillationInput` (declared in `S05/Inputs.lean`; producing
step SV-02.6, equations (2.13)–(2.14), as used in Lemma 5.2 / SV-05.7, paper text
lines 1250–1266) for the ACTUAL sharp model: the field is a family of continuous
sharp versions `H_k` of (2.1) (F-0's `IsSharpVersion`), and the coarse field of the
split (4.1) is `G_(k,n) = H_k` (independent of the cutoff `n`).

For every `γ > 0` there are `C, c > 0` such that for all `k ≤ n` a measurable event
of probability at least `1 - C exp(-c k²/log(k+2))` carries, for every center
`x ∈ Kc`, `H_k(y) ≥ H_k(x) - γk` on the cube `cbox x (a 2^-k)` and
`|H_k(y) - H_k(x)| ≤ γk` on the polynomial neighbourhood `Tpoly k x`, provided
`Tpoly k x ⊆ cbox x (Rt (1+k)^At 2^-k)` (the blueprint's polynomial enlargement).

Source of the estimate: E-21's proved `sharp_field_polynomial_oscillation_tail`
((2.14), uniform over every center of a working box). For the finitely many small
depths where that bound is not yet in force, the empty event is used and the
constant `C` is enlarged.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- **`CoarseShellOscillationInput` for the sharp model** (`G_(k,n) = H_k`). -/
theorem coarseShellOscillation_sharp {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Wn : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P Wn) (K : NoiseKernel d)
    (Hc : ℕ → Ω → C(Space d, ℝ))
    (hH : ∀ k : ℕ, IsSharpVersion P Wn K (k : ℝ≥0) (fun x ω => Hc k ω x))
    (Kc : Set (Space d)) {RK : ℝ} (hRK : 0 ≤ RK) (hKc : Kc ⊆ HigherDimLFPP.DGZ.cbox 0 RK)
    {a Rt At : ℝ} (ha : 0 ≤ a) (hRt : 0 ≤ Rt) (hAt : 0 ≤ At)
    (Tpoly : ℕ → Space d → Set (Space d))
    (hT : ∀ k x, Tpoly k x ⊆ HigherDimLFPP.DGZ.cbox x (Rt * (1 + (k : ℝ)) ^ At * rscale k)) :
    CoarseShellOscillationInput P (fun k x ω => Hc k ω x) (fun k _ => Hc k) Kc a Tpoly := by
  intro γ hγ
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set R := a + Rt with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨C, c, hC, hc, hev⟩ := sharp_field_polynomial_oscillation_tail K.2
    (R := R) (S := RK) (A := At) (δ := γ) hR0 hRK hAt hγ 0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  set k₀ : ℕ := ⌈M₀⌉₊ with hk₀
  set C' := C + Real.exp (c * (k₀ : ℝ) ^ 2 / Real.log 2) with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨C', c, hC'0, hc, fun k n _ => ?_⟩
  -- the oscillation event at depth `k`
  set r := R * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) with hr
  set Bad := {ω | ∃ x ∈ HigherDimLFPP.Osc.box 0 RK,
      ∃ z ∈ HigherDimLFPP.Osc.box x r, ∃ w ∈ HigherDimLFPP.Osc.box x r,
      γ * (k : ℝ) < |Hc k ω z - Hc k ω w|} with hBad
  have hrscale : rscale k = (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [rscale, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hpow1 : 1 ≤ (1 + (k : ℝ)) ^ At :=
    Real.one_le_rpow (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) hAt
  have h2pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  by_cases hk : M₀ ≤ (k : ℝ)
  · refine ⟨(toMeasurable P Bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
    · rw [compl_compl, measureReal_def, measure_toMeasurable]
      have hBn : HigherDimLFPP.IsBandVersion P Wn K.1 ((2 : ℝ) ^ (-(k : ℝ))) 1
          (fun x ω => Hc k ω x) := by
        have h := hH k
        simp only [IsSharpVersion, dyadicScale, NNReal.coe_natCast] at h
        exact h
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hM₀ k hk hW hBn).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [hC']
      linarith [Real.exp_pos (c * (k₀ : ℝ) ^ 2 / Real.log 2)]
    · intro ω hω x hx
      have hnot : ω ∉ Bad := fun h => hω (subset_toMeasurable P Bad h)
      simp only [hBad, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
      have hxbox : x ∈ HigherDimLFPP.Osc.box 0 RK := hKc hx
      have hself : x ∈ HigherDimLFPP.Osc.box x r := by
        intro i
        simp only [sub_self, abs_zero]
        positivity
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have hyb : y ∈ HigherDimLFPP.Osc.box x r := by
          intro i
          refine (hy i).trans ?_
          rw [hrscale, hr]
          have : a ≤ R := by rw [hR]; linarith
          calc a * (2 : ℝ) ^ (-(k : ℝ)) ≤ R * (2 : ℝ) ^ (-(k : ℝ)) :=
                mul_le_mul_of_nonneg_right this h2pos.le
            _ ≤ R * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ hR0
                exact le_mul_of_one_le_left h2pos.le hpow1
        have h := hnot x hxbox y hyb x hself
        have := neg_abs_le (Hc k ω y - Hc k ω x)
        show Hc k ω x - γ * k ≤ Hc k ω y
        linarith
      · have hyb : y ∈ HigherDimLFPP.Osc.box x r := by
          intro i
          refine (hT k x hy i).trans ?_
          rw [hrscale, hr]
          have : Rt ≤ R := by rw [hR]; linarith
          have h1 : 0 ≤ (1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ)) := by positivity
          calc Rt * (1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))
              = Rt * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) := by ring
            _ ≤ R * ((1 + (k : ℝ)) ^ At * (2 : ℝ) ^ (-(k : ℝ))) :=
                mul_le_mul_of_nonneg_right this h1
        exact hnot x hxbox y hyb x hself
  · -- small depths: the empty event, absorbed by the enlarged constant
    refine ⟨∅, MeasurableSet.empty, ?_, fun ω hω => by simp at hω⟩
    rw [compl_empty, probReal_univ]
    have hkk : (k : ℝ) ≤ k₀ := by
      have := Nat.le_ceil M₀
      push Not at hk
      exact_mod_cast (show (k : ℝ) ≤ (k₀ : ℝ) by rw [hk₀]; linarith)
    have hlog : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
    have hq : c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) ≤ c * (k₀ : ℝ) ^ 2 / Real.log 2 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) ≤ c * (k : ℝ) ^ 2 / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hL0 hlog
        _ ≤ c * (k₀ : ℝ) ^ 2 / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ hL0.le
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hkk 2) hc.le
    have hexp : 1 ≤ Real.exp (c * (k₀ : ℝ) ^ 2 / Real.log 2) *
        Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      rw [neg_mul, neg_div]
      linarith
    calc (1 : ℝ) ≤ Real.exp (c * (k₀ : ℝ) ^ 2 / Real.log 2) *
          Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := hexp
      _ ≤ C' * Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [hC']
          linarith

end PositiveQMetric

#print axioms PositiveQMetric.coarseShellOscillation_sharp
