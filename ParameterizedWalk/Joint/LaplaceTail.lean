import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import ParameterizedWalk.Walk.HitFunctional

/-!
# Tail bounds from Laplace transforms (the elementary steps of Paper Cor 6.7, Prop 6.9, Lemma 6.10, Cor 6.11)

Blueprint W4 §6. Times are valued in `[0,∞]` (`WithTop ℝ≥0`), with `laplaceTop λ T = e^{-λT}` (value `0` at `∞`).

* `measure_le_le_of_laplaceTop`: `P[T ≥ t] ≤ (1 - E[e^{-T/t}])/(1 - e^{-1})`, for every random time (no measurability
  hypothesis: the left side is an outer measure, and the bound is trivial when the integrand is not a.e.-measurable);
  the step `1_{T ≥ t} ≤ (1 - e^{-T/t})/(1 - e^{-1})` of the proof of (6.12′);
* `one_sub_integral_exp_neg_le`: `1 - E[e^{-λA}] ≤ λ E[A]` (proof of (6.12′));
* `measure_le_le_exp_mul_integral_laplaceTop`: the Chernoff bound `P[T ≤ ε] ≤ e^{λε} E[e^{-λT}]` (proof of Prop 6.9);
* `exp_mul_two_d_exp_eq`: the choice `√λ = r/(8√d ε)` of the proof of Prop 6.9;
* `exists_forall_windowBound_le`: the bound `(J+1) 2d e^{-1/(64d√δ)} + K/(δJ)`, `J = ⌈δ^{-2}⌉`, of the proof of Lemma 6.10
  is small for small `δ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

/-! ## Pointwise inequalities -/

lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
  linarith

/-- On `{T ≥ t}`, `e^{-T/t} ≤ e^{-1}`. -/
lemma laplaceTop_inv_le_exp_neg_one {t : ℝ≥0} (ht : 0 < t) {T : WithTop ℝ≥0} (hT : (t : WithTop ℝ≥0) ≤ T) :
    laplaceTop (1 / (t : ℝ)) T ≤ Real.exp (-1) := by
  induction T using WithTop.recTopCoe with
  | top => simp [(Real.exp_pos _).le]
  | coe s =>
    rw [laplaceTop_coe, Real.exp_le_exp]
    have hts : (t : ℝ) ≤ s := by exact_mod_cast WithTop.coe_le_coe.1 hT
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    rw [neg_mul, neg_le_neg_iff, one_div, ← div_eq_inv_mul, le_div_iff₀ htpos, one_mul]
    exact hts

/-- **Proof of Paper (6.12′), first step**: `1_{T ≥ t} ≤ (1 - e^{-T/t})/(1 - e^{-1})`. -/
lemma indicator_le_one_sub_laplaceTop_div {t : ℝ≥0} (ht : 0 < t) (T : WithTop ℝ≥0) :
    ({T' : WithTop ℝ≥0 | (t : WithTop ℝ≥0) ≤ T'}.indicator (fun _ => (1 : ℝ)) T) ≤
      (1 - laplaceTop (1 / (t : ℝ)) T) / (1 - Real.exp (-1)) := by
  have hc := one_sub_exp_neg_one_pos
  by_cases hT : (t : WithTop ℝ≥0) ≤ T
  · rw [indicator_of_mem (show T ∈ {T' : WithTop ℝ≥0 | (t : WithTop ℝ≥0) ≤ T'} from hT), le_div_iff₀ hc, one_mul]
    linarith [laplaceTop_inv_le_exp_neg_one ht hT]
  · rw [indicator_of_notMem (show T ∉ {T' : WithTop ℝ≥0 | (t : WithTop ℝ≥0) ≤ T'} from hT)]
    have h1 : laplaceTop (1 / (t : ℝ)) T ≤ 1 := laplaceTop_le_one (by positivity) T
    exact div_nonneg (by linarith) hc.le

/-! ## Measure bounds -/

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma integrable_laplaceTop [IsFiniteMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) {T : Ω → WithTop ℝ≥0}
    (hT : AEStronglyMeasurable (fun ω => laplaceTop lam (T ω)) P) :
    Integrable (fun ω => laplaceTop lam (T ω)) P := by
  refine Integrable.of_bound hT 1 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (laplaceTop_nonneg _ _)]
  exact laplaceTop_le_one hlam _

/-- **Tail bound from the Laplace transform** (proof of Paper (6.12′)): `P[T ≥ t] ≤ (1 - E[e^{-T/t}])/(1 - e^{-1})`, for a
probability measure and any random time `T` (the left side is an outer measure; if `e^{-T/t}` is not a.e.-measurable the
integral is `0` and the bound is trivial). -/
theorem measure_le_le_of_laplaceTop [IsProbabilityMeasure P] {T : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : 0 < t) :
    P {ω | (t : WithTop ℝ≥0) ≤ T ω} ≤
      ENNReal.ofReal ((1 - ∫ ω, laplaceTop (1 / (t : ℝ)) (T ω) ∂P) / (1 - Real.exp (-1))) := by
  have hc := one_sub_exp_neg_one_pos
  have hlam : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  by_cases hm : AEStronglyMeasurable (fun ω => laplaceTop (1 / (t : ℝ)) (T ω)) P
  · have hint := integrable_laplaceTop hlam hm
    set f : Ω → ℝ := fun ω => 1 - laplaceTop (1 / (t : ℝ)) (T ω) with hf
    have hf0 : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω => by
      have := laplaceTop_le_one hlam (T ω)
      simp only [hf, Pi.zero_apply]
      linarith
    have hfint : Integrable f P := (integrable_const 1).sub hint
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hf0 hfint (1 - Real.exp (-1))
    have hsub : {ω | (t : WithTop ℝ≥0) ≤ T ω} ⊆ {ω | 1 - Real.exp (-1) ≤ f ω} := by
      intro ω hω
      have := laplaceTop_inv_le_exp_neg_one ht hω
      simp only [hf, mem_ofPred_eq]
      linarith
    have hintf : ∫ ω, f ω ∂P = 1 - ∫ ω, laplaceTop (1 / (t : ℝ)) (T ω) ∂P := by
      rw [hf, integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul]
    rw [hintf] at hmarkov
    calc P {ω | (t : WithTop ℝ≥0) ≤ T ω} ≤ P {ω | 1 - Real.exp (-1) ≤ f ω} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | 1 - Real.exp (-1) ≤ f ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hc, mul_comm]
          exact hmarkov
  · have hni : ¬ Integrable (fun ω => laplaceTop (1 / (t : ℝ)) (T ω)) P := fun h => hm h.aestronglyMeasurable
    rw [integral_undef hni, sub_zero]
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hc, one_mul]
    linarith [Real.exp_pos (-1)]

/-- The tail bound in the form used for (6.12′): if `E[e^{-T/t}]` is within `ε` of `b` and `1 - b ≤ c`, then
`P[T ≥ t] ≤ (c + ε)/(1 - e^{-1})`. -/
theorem measure_le_le_of_laplaceTop_close [IsProbabilityMeasure P] {T : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : 0 < t)
    {b c ε : ℝ} (hb : 1 - b ≤ c) (hclose : |∫ ω, laplaceTop (1 / (t : ℝ)) (T ω) ∂P - b| ≤ ε) :
    P {ω | (t : WithTop ℝ≥0) ≤ T ω} ≤ ENNReal.ofReal ((c + ε) / (1 - Real.exp (-1))) := by
  refine (measure_le_le_of_laplaceTop ht).trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ one_sub_exp_neg_one_pos.le
  have := (abs_le.1 hclose).1
  linarith

/-- `1 - E[e^{-λX}] ≤ λ E[X]` for `X ≥ 0` integrable and `λ ≥ 0` (proof of Paper (6.12′)), for a probability measure. -/
theorem one_sub_integral_exp_neg_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[P] X) (hXi : Integrable X P)
    {lam : ℝ} (hlam : 0 ≤ lam) : 1 - ∫ ω, Real.exp (-lam * X ω) ∂P ≤ lam * ∫ ω, X ω ∂P := by
  have hexp : Integrable (fun ω => Real.exp (-lam * X ω)) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable (hXi.aestronglyMeasurable.const_mul (-lam)))
    · filter_upwards [hX0] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ lam * X ω := mul_nonneg hlam hω
      linarith
  have key : ∀ ω, 1 - Real.exp (-lam * X ω) ≤ lam * X ω := fun ω => by
    have := Real.add_one_le_exp (-lam * X ω)
    linarith
  have h1 : ∫ ω, (1 - Real.exp (-lam * X ω)) ∂P ≤ ∫ ω, lam * X ω ∂P :=
    integral_mono ((integrable_const 1).sub hexp) (hXi.const_mul lam) key
  rw [integral_sub (integrable_const 1) hexp, integral_const, probReal_univ, one_smul, integral_const_mul] at h1
  exact h1

/-- **The Chernoff bound** (proof of Paper Prop 6.9): `P[T ≤ ε] ≤ e^{λε} E[e^{-λT}]`. -/
theorem measure_le_le_exp_mul_integral_laplaceTop [IsFiniteMeasure P] {T : Ω → WithTop ℝ≥0} {lam : ℝ} (hlam : 0 ≤ lam)
    (hT : AEStronglyMeasurable (fun ω => laplaceTop lam (T ω)) P) (ε : ℝ≥0) :
    P {ω | T ω ≤ (ε : WithTop ℝ≥0)} ≤
      ENNReal.ofReal (Real.exp (lam * ε) * ∫ ω, laplaceTop lam (T ω) ∂P) := by
  have hint := integrable_laplaceTop hlam hT
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => laplaceTop_nonneg lam (T ω))
    hint (Real.exp (-lam * ε))
  have hsub : {ω | T ω ≤ (ε : WithTop ℝ≥0)} ⊆ {ω | Real.exp (-lam * ε) ≤ laplaceTop lam (T ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    obtain ⟨s, hs, hsε⟩ : ∃ s : ℝ≥0, T ω = s ∧ s ≤ ε := by
      induction h : T ω using WithTop.recTopCoe with
      | top => rw [h] at hω; exact absurd hω (by rw [top_le_iff]; exact WithTop.coe_ne_top)
      | coe s => exact ⟨s, rfl, WithTop.coe_le_coe.1 (h ▸ hω)⟩
    rw [hs, laplaceTop_coe, Real.exp_le_exp]
    have : (s : ℝ) ≤ ε := by exact_mod_cast hsε
    nlinarith
  calc P {ω | T ω ≤ (ε : WithTop ℝ≥0)} ≤ P {ω | Real.exp (-lam * ε) ≤ laplaceTop lam (T ω)} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | Real.exp (-lam * ε) ≤ laplaceTop lam (T ω)}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos := Real.exp_pos (-lam * ε)
        have heq : Real.exp (lam * ε) * Real.exp (-lam * ε) = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        calc P.real {ω | Real.exp (-lam * ε) ≤ laplaceTop lam (T ω)}
            = Real.exp (lam * ε) * (Real.exp (-lam * ε) * P.real {ω | Real.exp (-lam * ε) ≤ laplaceTop lam (T ω)}) := by
              rw [← mul_assoc, heq, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le

end Measure

/-! ## Arithmetic of Prop 6.9 and Lemma 6.10 -/

/-- **The choice of `λ` in the proof of Paper Prop 6.9**: for `√λ = r/(8√d ε)`,
`e^{λε} · 2d e^{-(r/4)√(λ/d)} = 2d e^{-r²/(64 d ε)}`. -/
theorem exp_mul_two_d_exp_eq {d r ε : ℝ} (hd : 0 < d) (hr : 0 < r) (hε : 0 < ε) :
    Real.exp ((r / (8 * Real.sqrt d * ε)) ^ 2 * ε) *
        (2 * d * Real.exp (-(r / 4 * Real.sqrt ((r / (8 * Real.sqrt d * ε)) ^ 2 / d)))) =
      2 * d * Real.exp (-(r ^ 2 / (64 * d * ε))) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hroot : Real.sqrt ((r / (8 * Real.sqrt d * ε)) ^ 2 / d) = r / (8 * d * ε) := by
    rw [Real.sqrt_div' _ hd.le, Real.sqrt_sq (by positivity)]
    field_simp
    rw [hsq]
  rw [hroot, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  rw [hsq]
  ring

/-- `e^{-y} ≤ 120/y⁵` for `y > 0`. -/
lemma exp_neg_le_div_pow_five {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 120 / y ^ 5 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 5
  have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h5] at h
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 120)] at h
  calc (Real.exp y)⁻¹ * y ^ 5 ≤ (Real.exp y)⁻¹ * (Real.exp y * 120) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Real.exp_pos _).le)
    _ = 120 := by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- The number of time steps `J = ⌈δ^{-2}⌉` of the proof of Paper Lemma 6.10. -/
noncomputable def windowSteps (δ : ℝ) : ℕ := ⌈(δ ^ 2)⁻¹⌉₊

/-- The bound of the proof of Paper Lemma 6.10: `(J+1) · 2d e^{-1/(64 d √δ)} + K/(δ J)`, `J = ⌈δ^{-2}⌉`. -/
noncomputable def windowBound (d K δ : ℝ) : ℝ :=
  ((windowSteps δ : ℝ) + 1) * (2 * d * Real.exp (-(1 / (64 * d * Real.sqrt δ)))) + K / (δ * windowSteps δ)

lemma windowBound_le {d K δ : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    windowBound d K δ ≤ 2 * d * (3 * 120 * (64 * d) ^ 5) * Real.sqrt δ + K * δ := by
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hs1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  have hss : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hJ : (δ ^ 2)⁻¹ ≤ (windowSteps δ : ℝ) := Nat.le_ceil _
  have hJ' : (windowSteps δ : ℝ) ≤ (δ ^ 2)⁻¹ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJpos : 0 < (windowSteps δ : ℝ) := lt_of_lt_of_le (by positivity) hJ
  set c : ℝ := 64 * d with hc
  have hcpos : 0 < c := by positivity
  set y : ℝ := 1 / (c * Real.sqrt δ) with hy
  have hypos : 0 < y := by positivity
  have hexp : Real.exp (-y) ≤ 120 * c ^ 5 * Real.sqrt δ ^ 5 := by
    refine (exp_neg_le_div_pow_five hypos).trans (le_of_eq ?_)
    rw [hy, div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow]
    ring
  -- first term
  have h1 : ((windowSteps δ : ℝ) + 1) * (2 * d * Real.exp (-y)) ≤ 2 * d * (3 * 120 * c ^ 5) * Real.sqrt δ := by
    have hJ2 : (windowSteps δ : ℝ) + 1 ≤ 3 * (Real.sqrt δ ^ 4)⁻¹ := by
      have h4 : Real.sqrt δ ^ 4 = δ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hss]
      rw [h4]
      have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
      have : 1 ≤ (δ ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.2 hδ2
      linarith
    calc ((windowSteps δ : ℝ) + 1) * (2 * d * Real.exp (-y))
        ≤ 3 * (Real.sqrt δ ^ 4)⁻¹ * (2 * d * (120 * c ^ 5 * Real.sqrt δ ^ 5)) := by
          gcongr
      _ = 2 * d * (3 * 120 * c ^ 5) * Real.sqrt δ := by
          field_simp
  -- second term
  have h2 : K / (δ * windowSteps δ) ≤ K * δ := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ δ * (δ * (windowSteps δ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hJ (le_of_lt (mul_pos hδ hδ))
      rw [← mul_assoc]
      calc (1 : ℝ) = δ * δ * (δ ^ 2)⁻¹ := by field_simp
        _ ≤ δ * δ * (windowSteps δ : ℝ) := this
    nlinarith
  unfold windowBound
  rw [← hy] at *
  calc _ ≤ 2 * d * (3 * 120 * c ^ 5) * Real.sqrt δ + K * δ := add_le_add h1 h2
    _ = _ := by rw [hc]

/-- **The end of the proof of Paper Lemma 6.10**: the bound `(J+1) 2d e^{-1/(64d√δ)} + K/(δJ)` with `J = ⌈δ^{-2}⌉` is
eventually small as `δ → 0`. -/
theorem exists_forall_windowBound_le {d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → windowBound d K δ ≤ θ := by
  set a : ℝ := 2 * d * (3 * 120 * (64 * d) ^ 5) with ha
  have hapos : 0 < a := by positivity
  have hcont : Tendsto (fun δ : ℝ => a * Real.sqrt δ + K * δ) (𝓝 0) (𝓝 (a * Real.sqrt 0 + K * 0)) := by
    have : Continuous fun δ : ℝ => a * Real.sqrt δ + K * δ := by fun_prop
    exact this.tendsto 0
  rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero] at hcont
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds hθ))
  refine ⟨min (ρ / 2) 1, by positivity, fun δ hδ hδle => ?_⟩
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_right _ _)
  have hδρ : dist δ 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith [min_le_left (ρ / 2) 1]
  exact (windowBound_le hd hK hδ hδ1).trans (hball hδρ).le

end ParameterizedWalk
