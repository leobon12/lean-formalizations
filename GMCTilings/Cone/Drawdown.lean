import GMCTilings.Cone.Palm

/-!
# Lemma 2.K: the drawdown is integrable

`RadialInput P` is what block C uses of the law `P` of the sphere-average process: a probability law on paths with `S_0 = 0`, stationary increments, sublinear
paths, Gaussian marginals of variance at most `|t| + C`, and a second moment of the supremum over a unit interval. The hypotheses are all consequences of T2 Lemmas
2.B, 2.C (block A). They give `RecordLaw P κ` for every `κ > 0`, and `E|S_T| ≤ √T + √C`.

**Route.** T2's proof splits `S = B + Z - Z_0` and uses the exponential law of `sup (B_t - κ t/2)`. Here `D_0 = sup_{v ≥ 0} (-S_{-v} - κ v)` is bounded on `[n, n+1]` by
`(-S_{-n} - κ n/2) + (U∘θ_{-n} - κ n/2)`, with `U = sup_{[-1,0]} |S|`. The first term has an exponential moment that decays in `n`, and the second sums as in T2's proof to
at most `E U + (2/κ) E U²`. So no maximal inequality for Brownian motion is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace GMCTilings
namespace Cone

/-- What block C uses of the law of the radial process `S`. -/
structure RadialInput (P : Measure C(ℝ, ℝ)) : Prop where
  prob : IsProbabilityMeasure P
  zero : ∀ᵐ S ∂P, S 0 = 0
  shift : ∀ t, P.map (pathShift t) = P
  sublinear : ∀ᵐ S ∂P, IsSublinear S
  gaussian : ∃ C : ℝ, ∀ t : ℝ, ∃ v : ℝ≥0, P.map (fun S => S t) = gaussianReal 0 v ∧ (v : ℝ) ≤ |t| + C
  sup_moment : ∃ U : C(ℝ, ℝ) → ℝ, Measurable U ∧ (∀ S, ∀ u ∈ Icc (-1 : ℝ) 0, |S u| ≤ U S) ∧ MemLp U 2 P

/-- The pointwise bound on `D_0`. -/
theorem ofReal_drawdown_le {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (h0 : S 0 = 0) {U : C(ℝ, ℝ) → ℝ}
    (hU : ∀ S, ∀ u ∈ Icc (-1 : ℝ) 0, |S u| ≤ U S) :
    ENNReal.ofReal (drawdown κ S 0) ≤ ∑' n : ℕ, ENNReal.ofReal (-S (-(n : ℝ)) - κ * n / 2) +
      ∑' n : ℕ, ENNReal.ofReal (U (pathShift (-(n : ℝ)) S) - κ * n / 2) := by
  obtain ⟨s, hs, hJ⟩ := exists_recordLevel_eq hκ hS 0
  set v := -s with hv
  have hv0 : 0 ≤ v := by linarith
  set n := ⌊v⌋₊ with hn
  have hn1 : (n : ℝ) ≤ v := Nat.floor_le hv0
  have hn2 : v < (n : ℝ) + 1 := Nat.lt_floor_add_one v
  have hmem : (n : ℝ) - v ∈ Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hbound := hU (pathShift (-(n : ℝ)) S) _ hmem
  rw [pathShift_apply] at hbound
  have harg : -(n : ℝ) + ((n : ℝ) - v) = s := by rw [hv]; ring
  rw [harg] at hbound
  have hD : drawdown κ S 0 = -S s + κ * s := by
    simp only [drawdown, hJ, drift, h0]
    ring
  have hle : drawdown κ S 0 ≤ (-S (-(n : ℝ)) - κ * n / 2) + (U (pathShift (-(n : ℝ)) S) - κ * n / 2) := by
    rw [hD]
    have h1 := (abs_le.1 hbound).1
    have h2 : κ * s ≤ -(κ * n) := by
      have : s ≤ -(n : ℝ) := by linarith
      nlinarith
    linarith
  calc ENNReal.ofReal (drawdown κ S 0)
      ≤ ENNReal.ofReal ((-S (-(n : ℝ)) - κ * n / 2) + (U (pathShift (-(n : ℝ)) S) - κ * n / 2)) :=
        ENNReal.ofReal_le_ofReal hle
    _ ≤ ENNReal.ofReal (-S (-(n : ℝ)) - κ * n / 2) + ENNReal.ofReal (U (pathShift (-(n : ℝ)) S) - κ * n / 2) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (ENNReal.le_tsum (f := fun k : ℕ => ENNReal.ofReal (-S (-(k : ℝ)) - κ * k / 2)) n)
        (ENNReal.le_tsum (f := fun k : ℕ => ENNReal.ofReal (U (pathShift (-(k : ℝ)) S) - κ * k / 2)) n)

/-- The exponential bound for one Gaussian term. -/
theorem lintegral_ofReal_neg_gaussian_le {P : Measure C(ℝ, ℝ)} [IsProbabilityMeasure P] {t c : ℝ} {v : ℝ≥0}
    (hv : P.map (fun S => S t) = gaussianReal 0 v) {l : ℝ} (hl : 0 < l) :
    ∫⁻ S, ENNReal.ofReal (-S t - c) ∂P ≤ ENNReal.ofReal (l⁻¹ * Real.exp ((v : ℝ) * l ^ 2 / 2 - l * c)) := by
  have hmX : Measurable fun S : C(ℝ, ℝ) => S t := measurable_eval_real t
  have hkey : ∀ x : ℝ, -x - c ≤ l⁻¹ * (Real.exp (-l * x) * Real.exp (-(l * c))) := fun x => by
    have h1 := Real.add_one_le_exp (l * (-x - c))
    have heq : Real.exp (-l * x) * Real.exp (-(l * c)) = Real.exp (l * (-x - c)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq, le_inv_mul_iff₀ hl]
    linarith
  have hint : Integrable (fun x : ℝ => Real.exp (-l * x)) (gaussianReal 0 v) := integrable_exp_mul_gaussianReal _
  have hintS : Integrable (fun S : C(ℝ, ℝ) => Real.exp (-l * S t)) P := by
    rw [← hv] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable hmX.aemeasurable).1 hint
  have hmgf : ∫ S : C(ℝ, ℝ), Real.exp (-l * S t) ∂P = Real.exp ((v : ℝ) * l ^ 2 / 2) := by
    have hlaw : HasLaw (fun S : C(ℝ, ℝ) => S t) (gaussianReal 0 v) P := ⟨hmX.aemeasurable, hv⟩
    have := mgf_gaussianReal hlaw (-l)
    simpa [mgf] using this
  have hintG : Integrable (fun S : C(ℝ, ℝ) => l⁻¹ * (Real.exp (-l * S t) * Real.exp (-(l * c)))) P :=
    (hintS.mul_const _).const_mul _
  calc ∫⁻ S, ENNReal.ofReal (-S t - c) ∂P
      ≤ ∫⁻ S, ENNReal.ofReal (l⁻¹ * (Real.exp (-l * S t) * Real.exp (-(l * c)))) ∂P :=
        lintegral_mono fun S => ENNReal.ofReal_le_ofReal (hkey _)
    _ = ENNReal.ofReal (∫ S : C(ℝ, ℝ), l⁻¹ * (Real.exp (-l * S t) * Real.exp (-(l * c))) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hintG (Eventually.of_forall fun S => by positivity)).symm
    _ = _ := by
        rw [integral_const_mul, integral_mul_const, hmgf, sub_eq_add_neg, Real.exp_add]

/-- `∑_n (x - c n)^+ ≤ x (1 + x/c)`. -/
theorem tsum_ofReal_sub_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    ∑' n : ℕ, ENNReal.ofReal (x - c * n) ≤ ENNReal.ofReal (x * (1 + x / c)) := by
  set m := ⌈x / c⌉₊ with hm
  have hzero : ∀ n ∉ Finset.range m, ENNReal.ofReal (x - c * n) = 0 := fun n hn => by
    have hnm : m ≤ n := by simpa using hn
    have h1 : x / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnm)
    have h2 : x ≤ n * c := (div_le_iff₀ hc).1 h1
    exact ENNReal.ofReal_of_nonpos (by nlinarith)
  rw [tsum_eq_sum hzero]
  calc ∑ n ∈ Finset.range m, ENNReal.ofReal (x - c * n)
      ≤ ∑ _n ∈ Finset.range m, ENNReal.ofReal x := Finset.sum_le_sum fun n _ =>
        ENNReal.ofReal_le_ofReal (by have : 0 ≤ c * (n : ℝ) := by positivity
                                     linarith)
    _ = (m : ℝ≥0∞) * ENNReal.ofReal x := by simp
    _ = ENNReal.ofReal ((m : ℝ) * x) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm' : (m : ℝ) ≤ x / c + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        nlinarith

namespace RadialInput

variable {P : Measure C(ℝ, ℝ)}

theorem integrable_eval (hP : RadialInput P) (t : ℝ) : Integrable (fun S : C(ℝ, ℝ) => S t) P := by
  obtain ⟨C, hC⟩ := hP.gaussian
  obtain ⟨v, hv, -⟩ := hC t
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  rw [← hv] at hi
  exact (integrable_map_measure hi.aestronglyMeasurable (measurable_eval_real t).aemeasurable).1 hi

theorem mean_zero (hP : RadialInput P) (t : ℝ) : ∫ S, S t ∂P = 0 := by
  obtain ⟨C, hC⟩ := hP.gaussian
  obtain ⟨v, hv, -⟩ := hC t
  have h1 : ∫ x, x ∂(P.map fun S : C(ℝ, ℝ) => S t) = ∫ S, S t ∂P :=
    integral_map (measurable_eval_real t).aemeasurable aestronglyMeasurable_id
  rw [← h1, hv, integral_id_gaussianReal]

/-- `E|S_t| ≤ √|t| + √C`. -/
theorem integral_abs_le (hP : RadialInput P) : ∃ cS : ℝ, 0 ≤ cS ∧ ∀ t : ℝ, ∫ S, |S t| ∂P ≤ √|t| + cS := by
  have := hP.prob
  obtain ⟨C, hC⟩ := hP.gaussian
  have hC0 : 0 ≤ C := by
    obtain ⟨v, -, hv⟩ := hC 0
    have : (0 : ℝ) ≤ v := v.2
    simp only [abs_zero, zero_add] at hv
    linarith
  refine ⟨√C, Real.sqrt_nonneg _, fun t => ?_⟩
  obtain ⟨v, hv, hvle⟩ := hC t
  have h1 : ∫ x, |x| ∂(P.map fun S : C(ℝ, ℝ) => S t) = ∫ S, |S t| ∂P :=
    integral_map (measurable_eval_real t).aemeasurable (by fun_prop)
  rw [← h1, hv]
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have hmemabs : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 v) := hmem.abs
  have hvar1 := variance_eq_sub hmem
  have hvar2 := variance_eq_sub hmemabs
  have hv1 : Var[fun x : ℝ => x; gaussianReal 0 v] = v := variance_id_gaussianReal
  have hmean : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  rw [hv1, hmean] at hvar1
  have hnn := variance_nonneg (fun x : ℝ => |x|) (gaussianReal 0 v)
  rw [hvar2] at hnn
  have e : ∫ x, ((fun x : ℝ => |x|) ^ 2) x ∂(gaussianReal 0 v) = ∫ x, x ^ 2 ∂(gaussianReal 0 v) :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.pow_apply, sq_abs])
  rw [e] at hnn
  have hsqle : (∫ x, |x| ∂(gaussianReal 0 v)) ^ 2 ≤ v := by
    have : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
      have h2 : (v : ℝ) = ∫ x, x ^ 2 ∂(gaussianReal 0 v) - 0 ^ 2 := hvar1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h2
      exact h2.symm
    linarith
  have hnn2 : 0 ≤ ∫ x, |x| ∂(gaussianReal 0 v) := integral_nonneg fun x => abs_nonneg x
  have h3 : ∫ x, |x| ∂(gaussianReal 0 v) ≤ √(v : ℝ) := Real.le_sqrt_of_sq_le hsqle
  have h4 : √(v : ℝ) ≤ √(|t| + C) := Real.sqrt_le_sqrt hvle
  have h5 : √(|t| + C) ≤ √|t| + √C := by
    rw [Real.sqrt_le_left (by positivity)]
    have ha : √|t| ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
    have hb : √C ^ 2 = C := Real.sq_sqrt hC0
    have : 0 ≤ √|t| * √C := by positivity
    nlinarith
  linarith

/-- **Lemma 2.K: `E D_0 < ∞`.** -/
theorem lintegral_drawdown_lt_top (hP : RadialInput P) {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ S, ENNReal.ofReal (drawdown κ S 0) ∂P < ⊤ := by
  have := hP.prob
  obtain ⟨C, hC⟩ := hP.gaussian
  obtain ⟨U, hUm, hU, hU2⟩ := hP.sup_moment
  have hC0 : 0 ≤ C := by
    obtain ⟨v, -, hv⟩ := hC 0
    have : (0 : ℝ) ≤ v := v.2
    simp only [abs_zero, zero_add] at hv
    linarith
  set l := κ / 2 with hl
  have hl0 : 0 < l := by positivity
  set A : ℕ → C(ℝ, ℝ) → ℝ≥0∞ := fun n S => ENNReal.ofReal (-S (-(n : ℝ)) - κ * n / 2) with hA
  set B : ℕ → C(ℝ, ℝ) → ℝ≥0∞ := fun n S => ENNReal.ofReal (U (pathShift (-(n : ℝ)) S) - κ * n / 2) with hB
  have hmA : ∀ n, Measurable (A n) := fun n =>
    (((measurable_eval_real _).neg).sub_const _).ennreal_ofReal
  have hmB : ∀ n, Measurable (B n) := fun n =>
    ((hUm.comp (measurable_pathShift _)).sub_const _).ennreal_ofReal
  have hle : ∫⁻ S, ENNReal.ofReal (drawdown κ S 0) ∂P ≤ ∫⁻ S, (∑' n, A n S + ∑' n, B n S) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hP.sublinear, hP.zero] with S hS h0
    exact ofReal_drawdown_le hκ hS h0 hU
  refine hle.trans_lt ?_
  rw [lintegral_add_left (Measurable.tsum hmA), lintegral_tsum fun n => (hmA n).aemeasurable,
    lintegral_tsum fun n => (hmB n).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · -- the Gaussian terms
    set q := Real.exp (-(κ ^ 2 / 8)) with hq
    have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have : 0 < κ ^ 2 := by positivity
                           linarith
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hterm : ∀ n : ℕ, ∫⁻ S, A n S ∂P ≤ ENNReal.ofReal (l⁻¹ * Real.exp (C * l ^ 2 / 2) * q ^ n) := fun n => by
      obtain ⟨v, hv, hvle⟩ := hC (-(n : ℝ))
      have hbound := lintegral_ofReal_neg_gaussian_le (P := P) (c := κ * n / 2) hv hl0
      refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
      have habs : |(-(n : ℝ))| = n := by rw [abs_neg, Nat.abs_cast]
      rw [habs] at hvle
      have hqn : q ^ n = Real.exp (-(κ ^ 2 / 8) * n) := by
        rw [hq, ← Real.exp_nat_mul]; congr 1; ring
      rw [hqn, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_pos.2 hl0).le
      have hl2 : l ^ 2 = κ ^ 2 / 4 := by rw [hl]; ring
      have hl3 : l * (κ * n / 2) = κ ^ 2 / 4 * n := by rw [hl]; ring
      have hsqpos : 0 ≤ l ^ 2 := by positivity
      have : (v : ℝ) * l ^ 2 / 2 ≤ (n + C) * l ^ 2 / 2 := by nlinarith
      rw [hl3]
      rw [hl2] at this ⊢
      nlinarith
    have hsum : Summable fun n : ℕ => l⁻¹ * Real.exp (C * l ^ 2 / 2) * q ^ n :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine (ENNReal.tsum_le_tsum hterm).trans_lt hsum.tsum_ofReal_lt_top
  · -- the supremum terms
    have hshift : ∀ n : ℕ, ∫⁻ S, B n S ∂P = ∫⁻ S, ENNReal.ofReal (U S - κ / 2 * n) ∂P := fun n => by
      have hm : Measurable fun S : C(ℝ, ℝ) => ENNReal.ofReal (U S - κ * n / 2) := (hUm.sub_const _).ennreal_ofReal
      have h1 := lintegral_map (μ := P) hm (measurable_pathShift (-(n : ℝ)))
      rw [hP.shift] at h1
      rw [hB]
      simp only
      rw [← h1]
      refine lintegral_congr fun S => ?_
      congr 2
      ring
    simp_rw [hshift]
    have hmeasS : ∀ n : ℕ, AEMeasurable (fun S : C(ℝ, ℝ) => ENNReal.ofReal (U S - κ / 2 * n)) P := fun n =>
      (hUm.sub_const _).ennreal_ofReal.aemeasurable
    rw [← lintegral_tsum hmeasS]
    have hUnn : ∀ S, 0 ≤ U S := fun S => (abs_nonneg _).trans (hU S 0 ⟨by norm_num, le_rfl⟩)
    have hint : Integrable (fun S => U S + U S ^ 2 / (κ / 2)) P :=
      (hU2.integrable one_le_two).add (hU2.integrable_sq.div_const _)
    refine lt_of_le_of_lt (lintegral_mono fun S => ?_) hint.lintegral_lt_top
    refine (tsum_ofReal_sub_le (hUnn S) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp

/-- **Lemma 2.K**, in the form the record calculus uses. -/
theorem recordLaw (hP : RadialInput P) {κ : ℝ} (hκ : 0 < κ) : RecordLaw P κ where
  pos := hκ
  prob := hP.prob
  zero := hP.zero
  shift := hP.shift
  sublinear := hP.sublinear
  integrable_eval := hP.integrable_eval
  mean_zero := hP.mean_zero
  integrable_drawdown := by
    have := hP.prob
    refine ⟨(measurable_drawdown κ 0).aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal ?_).2 (hP.lintegral_drawdown_lt_top hκ)
    filter_upwards [hP.sublinear] with S hS using drawdown_nonneg hκ hS 0

end RadialInput

end Cone
end GMCTilings
