import PositiveQMetric.S04.RandomCore
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Random-depth correction (SV-09.4)

Lemma 9.1, display (9.2), paper text lines 1787–1801. The correction is literally
`Cstar * (1 + M_N) + T_(N,M_N)`. All selected-depth events, including the terminal
failure event `M_N = N + 1`, are included; no independence of the depth and the
field maxima is used.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Numerical summability behind SV-09.4: the Gaussian-in-depth decay
`exp (-c m² / log (m+2))` absorbs every fixed exponential growth rate. -/
theorem summable_exp_linear_sub_sq_div_log (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ =>
      Real.exp (a * ((m : ℝ) + 2) - c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) := by
  apply ((summable_goodDepth_weight (C := a) hc).mul_left (Real.exp (2 * a))).congr
  intro m
  rw [← Real.exp_add]
  congr 1
  ring

/-- Literal correction `Z*_N` in SV-09.4 and (9.2). -/
def coareaCorrection {Ω : Type*} (Cstar : ℝ) (M : ℕ → Ω → ℕ)
    (T : ℕ → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  Cstar * (1 + (M N ω : ℝ)) + T N (M N ω) ω

/-- The literal correction is measurable, with no independence premise. -/
theorem measurable_coareaCorrection {Ω : Type*} [MeasurableSpace Ω]
    (Cstar : ℝ) {M : ℕ → Ω → ℕ} {T : ℕ → ℕ → Ω → ℝ}
    (hM : ∀ N, Measurable (M N)) (hT : ∀ N m, Measurable (T N m)) (N : ℕ) :
    Measurable (coareaCorrection Cstar M T N) := by
  have hselect : Measurable (fun ω => T N (M N ω) ω) :=
    (measurable_from_prod_countable_right
      (f := fun p : ℕ × Ω => T N p.1 p.2) (fun m => hT N m)).comp
      ((hM N).prodMk measurable_id)
  have hcast : Measurable (fun ω => (M N ω : ℝ)) :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp (hM N)
  exact (measurable_const.mul (measurable_const.add hcast)).add hselect

/-- Nonnegativity of the correction in SV-09.4. -/
theorem coareaCorrection_nonneg {Ω : Type*} {Cstar : ℝ}
    (hCstar : 0 ≤ Cstar) (M : ℕ → Ω → ℕ) {T : ℕ → ℕ → Ω → ℝ}
    (hT : ∀ N m ω, 0 ≤ T N m ω) (N : ℕ) (ω : Ω) :
    0 ≤ coareaCorrection Cstar M T N ω := by
  exact add_nonneg (mul_nonneg hCstar (by positivity)) (hT N (M N ω) ω)

private theorem randomDepth_exp_square_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T : ℕ → ℕ → Ω → ℝ} (hT : ∀ N m, Measurable (T N m))
    {q Cstar Cq : ℝ}
    (hmoment : ∀ N m, (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * q) * T N m ω)) ∂P) ≤
      ENNReal.ofReal (Real.exp (Cq * ((m : ℝ) + 1)))) (N m : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (q * (Cstar * ((m : ℝ) + 1) + T N m ω))) ^ (2 : ℝ) ∂P) ≤
      ENNReal.ofReal (Real.exp ((2 * q * Cstar + Cq) * ((m : ℝ) + 1))) := by
  have heq : (fun ω =>
      ENNReal.ofReal (Real.exp (q * (Cstar * ((m : ℝ) + 1) + T N m ω))) ^ (2 : ℝ)) =
      fun ω => ENNReal.ofReal (Real.exp (2 * q * Cstar * ((m : ℝ) + 1))) *
        ENNReal.ofReal (Real.exp ((2 * q) * T N m ω)) := by
    funext ω
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    have he : q * (Cstar * ((m : ℝ) + 1) + T N m ω) * 2 =
        2 * q * Cstar * ((m : ℝ) + 1) + (2 * q) * T N m ω := by ring
    rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [heq, lintegral_const_mul _ (((hT N m).const_mul (2 * q)).exp.ennreal_ofReal)]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (2 * q * Cstar * ((m : ℝ) + 1))) *
        ENNReal.ofReal (Real.exp (Cq * ((m : ℝ) + 1))) := by gcongr; exact hmoment N m
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

private theorem randomDepth_exp_half (x : ℝ) :
    ENNReal.ofReal (Real.exp x) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.exp (x / 2)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2
  ring

private theorem randomDepth_tail_half
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Ω → ℕ} {Cd cd : ℝ} (hCd : 0 < Cd)
    (htail : ∀ m : ℕ, P.real {ω | m < M ω} ≤
      Cd * Real.exp (-cd * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) (m : ℕ) :
    (P {ω | M ω = m + 1}) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt Cd *
        Real.exp (-(cd / 2) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) := by
  have hprob : P {ω | M ω = m + 1} ≤ ENNReal.ofReal
      (Cd * Real.exp (-cd * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    apply ENNReal.ofReal_le_ofReal
    exact (measureReal_mono (by intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; omega)).trans
      (htail m)
  calc
    _ ≤ (ENNReal.ofReal
        (Cd * Real.exp (-cd * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hprob (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_mul hCd.le,
        ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num),
        ENNReal.ofReal_rpow_of_pos hCd, randomDepth_exp_half,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hCd.le _), Real.sqrt_eq_rpow]
      congr 2
      congr 1
      ring

private def randomDepthMomentMajorant (a Cd cd : ℝ) : ℕ → ℝ
  | 0 => Real.exp a
  | m + 1 => Real.sqrt Cd * Real.exp
      (a * ((m : ℝ) + 2) - (cd / 2) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))

private theorem randomDepthMomentMajorant_nonneg (a Cd cd : ℝ) (m : ℕ) :
    0 ≤ randomDepthMomentMajorant a Cd cd m := by
  cases m <;> simp only [randomDepthMomentMajorant] <;> positivity

private theorem summable_randomDepthMomentMajorant (a Cd : ℝ) {cd : ℝ} (hcd : 0 < cd) :
    Summable (randomDepthMomentMajorant a Cd cd) := by
  apply (summable_nat_add_iff 1).1
  simpa only [randomDepthMomentMajorant] using
    (summable_exp_linear_sub_sq_div_log a (half_pos hcd)).mul_left (Real.sqrt Cd)

/-- SV-09.4 and (9.2): the literal random-depth correction has every fixed
positive exponential moment uniformly in the cutoff. The hypotheses are the
actual depth tail of SV-09.3 and deterministic-depth moments of Lemma 2.5.
Lower integrals express the latter moments without a hidden integrability
premise. The conclusion additionally establishes ordinary integrability.

The countable selected-depth Cauchy–Schwarz estimate retains the event
`M N = N + 1` and requires no independence between `M` and `T`. -/
theorem correction_exp_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℕ} {T : ℕ → ℕ → Ω → ℝ}
    (hM : ∀ N, Measurable (M N)) (hT : ∀ N m, Measurable (T N m))
    (_hMrange : ∀ N ω, M N ω ≤ N + 1)
    {Cd cd : ℝ} (hCd : 0 < Cd) (hcd : 0 < cd)
    (htail : ∀ N m : ℕ, P.real {ω | m < M N ω} ≤
      Cd * Real.exp (-cd * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))
    (hmoment : ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, ∀ N m : ℕ,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (q * T N m ω)) ∂P) ≤
        ENNReal.ofReal (Real.exp (Cq * ((m : ℝ) + 1))))
    (Cstar : ℝ) :
    ∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
      Integrable (fun ω => Real.exp (q * coareaCorrection Cstar M T N ω)) P ∧
      (∫ ω, Real.exp (q * coareaCorrection Cstar M T N ω) ∂P) ≤ Dq := by
  intro q hq
  obtain ⟨Cq, hmom⟩ := hmoment (2 * q) (mul_pos (by norm_num) hq)
  let a : ℝ := (2 * q * Cstar + Cq) / 2
  let b := randomDepthMomentMajorant a Cd cd
  have hbsum : Summable b := summable_randomDepthMomentMajorant a Cd hcd
  have hbnonneg : ∀ m, 0 ≤ b m := randomDepthMomentMajorant_nonneg a Cd cd
  let Dq := ∑' m : ℕ, b m
  have hDq : 0 ≤ Dq := tsum_nonneg hbnonneg
  refine ⟨Dq, hDq, ?_⟩
  intro N
  let Z : ℕ → Ω → ℝ≥0∞ := fun m ω => ENNReal.ofReal
    (Real.exp (q * (Cstar * ((m : ℝ) + 1) + T N m ω)))
  have hZ : ∀ m, AEMeasurable (Z m) P := fun m =>
    (measurable_const.mul (measurable_const.add (hT N m))).exp.ennreal_ofReal.aemeasurable
  have hroot : ∀ m : ℕ,
      (∫⁻ ω, Z m ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.exp (a * ((m : ℝ) + 1))) := by
    intro m
    calc
      _ ≤ ENNReal.ofReal (Real.exp ((2 * q * Cstar + Cq) * ((m : ℝ) + 1))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (randomDepth_exp_square_moment P hT hmom N m) (by norm_num)
      _ = _ := by
        rw [randomDepth_exp_half]
        congr 2
        dsimp [a]
        ring
  have hterm : ∀ m : ℕ,
      (P {ω | M N ω = m}) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, Z m ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (b m) := by
    intro m
    cases m with
    | zero =>
      have hp : (P {ω | M N ω = 0}) ^ (1 / 2 : ℝ) ≤ 1 := by
        simpa using ENNReal.rpow_le_rpow (show P {ω | M N ω = 0} ≤ 1 from prob_le_one)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      calc
        _ ≤ 1 * ENNReal.ofReal (Real.exp (a * ((0 : ℝ) + 1))) := by
          simpa only [Nat.cast_zero] using mul_le_mul hp (hroot 0) bot_le bot_le
        _ = _ := by simp [b, randomDepthMomentMajorant]
    | succ m =>
      have hp := randomDepth_tail_half P hCd (htail N) m
      calc
        _ ≤ ENNReal.ofReal (Real.sqrt Cd *
              Real.exp (-(cd / 2) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2))) *
            ENNReal.ofReal (Real.exp (a * (((m + 1 : ℕ) : ℝ) + 1))) := by
          exact mul_le_mul hp (hroot (m + 1)) bot_le bot_le
        _ = ENNReal.ofReal (b (m + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [b, randomDepthMomentMajorant, Nat.cast_add, Nat.cast_one]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hlin : (∫⁻ ω, ENNReal.ofReal
      (Real.exp (q * coareaCorrection Cstar M T N ω)) ∂P) ≤ ENNReal.ofReal Dq := by
    calc
      _ = ∫⁻ ω, Z (M N ω) ω ∂P := by
        apply lintegral_congr
        intro ω
        simp only [Z, coareaCorrection]
        congr 3
        ring
      _ ≤ ∑' m : ℕ, (P {ω | M N ω = m}) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, Z m ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
        simpa only [ENNReal.rpow_one, mul_one] using
          lintegral_selected_rpow_le_cauchySchwarz_sum P (hM N) hZ 1
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (b m) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal Dq := (ENNReal.ofReal_tsum_of_nonneg hbnonneg hbsum).symm
  have hf : Measurable (fun ω => Real.exp (q * coareaCorrection Cstar M T N ω)) :=
    ((measurable_coareaCorrection Cstar hM hT N).const_mul q).exp
  have hnn : 0 ≤ᵐ[P] (fun ω => Real.exp (q * coareaCorrection Cstar M T N ω)) :=
    Eventually.of_forall (fun ω => (Real.exp_pos _).le)
  have hint : Integrable (fun ω => Real.exp (q * coareaCorrection Cstar M T N ω)) P :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hDq).1
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact hlin

#print axioms summable_exp_linear_sub_sq_div_log
#print axioms measurable_coareaCorrection
#print axioms coareaCorrection_nonneg
#print axioms correction_exp_moment_uniform

end PositiveQMetric
