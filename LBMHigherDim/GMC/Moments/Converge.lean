import LBMHigherDim.GMC.Moments.WickMass

/-!
# From `L²` convergence to convergence of moments and Laplace transforms (blueprint L1, proof of Cor L1.6)

* `abs_rpow_sub_rpow_le`: `|a^q − b^q| ≤ q|a − b|(a^{q−1} + b^{q−1})` for `a, b ≥ 0`, `q ≥ 1` (Bernoulli);
* `abs_exp_neg_sub_exp_neg_le`: `|e^{−x} − e^{−y}| ≤ |x − y|` for `x, y ≥ 0`;
* `tendsto_integral_rpow_of_sq`: `E (a_N − b)² → 0` and bounded moments of order `2q − 2` give `E a_N^q → E b^q`;
* `tendsto_integral_exp_neg_of_sq`: `E (a_N − b)² → 0` gives `E e^{−s a_N} → E e^{−s b}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

theorem sub_rpow_le_of_le {a b q : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hq : 1 ≤ q) :
    a ^ q - b ^ q ≤ q * (a - b) * a ^ (q - 1) := by
  rcases (hb.trans hab).eq_or_lt with ha0 | ha0
  · have : b = 0 := le_antisymm (ha0 ▸ hab) hb
    subst this; rw [← ha0]; simp
  have hs : -1 ≤ b / a - 1 := by have := div_nonneg hb ha0.le; linarith
  have h := one_add_mul_self_le_rpow_one_add hs hq
  rw [add_sub_cancel, Real.div_rpow hb ha0.le] at h
  have hap : 0 < a ^ q := Real.rpow_pos_of_pos ha0 q
  have h2 : a ^ q * (1 + q * (b / a - 1)) ≤ b ^ q := by
    rw [le_div_iff₀ hap] at h; linarith
  have h3 : a ^ q * (b / a - 1) = -(a ^ (q - 1) * (a - b)) := by
    rw [Real.rpow_sub_one ha0.ne']; field_simp; ring
  nlinarith [h3]

/-- `|a^q − b^q| ≤ q|a − b|(a^{q−1} + b^{q−1})` for `a, b ≥ 0`, `q ≥ 1`. -/
theorem abs_rpow_sub_rpow_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    |a ^ q - b ^ q| ≤ q * |a - b| * (a ^ (q - 1) + b ^ (q - 1)) := by
  have hq0 : 0 ≤ q := by linarith
  have ha' := Real.rpow_nonneg ha (q - 1)
  have hb' := Real.rpow_nonneg hb (q - 1)
  rcases le_total b a with hab | hab
  · have h1 := sub_rpow_le_of_le hb hab hq
    have h2 : b ^ q ≤ a ^ q := Real.rpow_le_rpow hb hab hq0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hq0 (sub_nonneg.2 hab)) hb']
  · have h1 := sub_rpow_le_of_le ha hab hq
    have h2 : a ^ q ≤ b ^ q := Real.rpow_le_rpow ha hab hq0
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hq0 (sub_nonneg.2 hab)) ha']

/-- `|e^{−x} − e^{−y}| ≤ |x − y|` for `x, y ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have h1 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by rw [← Real.exp_add]; ring_nf
    have h2 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
    have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 ≤ 1 - Real.exp (-(v - u)) := by
      have := Real.exp_le_one_iff.2 (show -(v - u) ≤ 0 by linarith); linarith
    rw [h1]
    nlinarith [Real.exp_pos (-u)]
  rcases le_total x y with h | h
  · have := key x y hx h
    have h' : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := key y x hy h
    have h' : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `∫⁻ f ≤ (∫⁻ f²)^{1/2}` for a probability measure. -/
theorem lintegral_le_sqrt_lintegral_sq [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    ∫⁻ ω, f ω ∂P ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  have h := lintegral_rpow_le P hf (p := 2) (by norm_num)
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h
  calc ∫⁻ ω, f ω ∂P = ((∫⁻ ω, f ω ∂P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)

theorem tendsto_rpow_half_zero {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N => u N ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this.comp hu

/-- `E e^{−s a_N} → E e^{−s b}` when `E (a_N − b)² → 0` (`a_N, b ≥ 0`, `s ≥ 0`). -/
theorem tendsto_integral_exp_neg_of_sq [IsProbabilityMeasure P] {a : ℕ → Ω → ℝ} {b : Ω → ℝ}
    (ha0 : ∀ N ω, 0 ≤ a N ω) (hb0 : ∀ ω, 0 ≤ b ω) (ham : ∀ N, Measurable (a N)) (hbm : Measurable b)
    (hL2 : Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal ((a N ω - b ω) ^ 2) ∂P) atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N => ∫ ω, Real.exp (-(s * a N ω)) ∂P) atTop (𝓝 (∫ ω, Real.exp (-(s * b ω)) ∂P)) := by
  have hint : ∀ c : Ω → ℝ, Measurable c → (∀ ω, 0 ≤ c ω) → Integrable (fun ω => Real.exp (-(s * c ω))) P :=
    fun c hc hc0 => Integrable.of_bound (C := 1)
      (Real.measurable_exp.comp (hc.const_mul s).neg).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hs (hc0 ω))
  -- the bound `|E e^{-s a_N} − E e^{-s b}| ≤ s (E (a_N − b)²)^{1/2}`
  set U : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal s * (∫⁻ ω, ENNReal.ofReal ((a N ω - b ω) ^ 2) ∂P) ^ (1 / 2 : ℝ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal s) (tendsto_rpow_half_zero hL2)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa [U] using this
  have hle : ∀ N, ENNReal.ofReal |∫ ω, Real.exp (-(s * a N ω)) ∂P - ∫ ω, Real.exp (-(s * b ω)) ∂P| ≤ U N := by
    intro N
    have hab := ((ham N).sub hbm)
    rw [← integral_sub (hint _ (ham N) (ha0 N)) (hint _ hbm hb0)]
    calc ENNReal.ofReal |∫ ω, (Real.exp (-(s * a N ω)) - Real.exp (-(s * b ω))) ∂P|
        ≤ ENNReal.ofReal (∫ ω, |Real.exp (-(s * a N ω)) - Real.exp (-(s * b ω))| ∂P) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ∫⁻ ω, ENNReal.ofReal |Real.exp (-(s * a N ω)) - Real.exp (-(s * b ω))| ∂P :=
          ofReal_integral_eq_lintegral_ofReal ((hint _ (ham N) (ha0 N)).sub (hint _ hbm hb0)).abs
            (Eventually.of_forall fun ω => abs_nonneg _)
      _ ≤ ∫⁻ ω, ENNReal.ofReal s * ENNReal.ofReal |a N ω - b ω| ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul hs, ← abs_of_nonneg hs, ← abs_mul, mul_sub, abs_of_nonneg hs]
          exact ENNReal.ofReal_le_ofReal (abs_exp_neg_sub_exp_neg_le (mul_nonneg hs (ha0 N ω))
            (mul_nonneg hs (hb0 ω)))
      _ = ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal |a N ω - b ω| ∂P :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hab.abs)
      _ ≤ U N := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          refine (lintegral_le_sqrt_lintegral_sq (ENNReal.measurable_ofReal.comp hab.abs).aemeasurable).trans ?_
          refine le_of_eq (congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun ω => ?_))
          rw [ENNReal.rpow_two]
          simp only [Function.comp_apply, Pi.sub_apply]
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hT : Tendsto (fun N => ENNReal.ofReal
      |∫ ω, Real.exp (-(s * a N ω)) ∂P - ∫ ω, Real.exp (-(s * b ω)) ∂P|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le) hle
  have hT' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at hT'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hT'

/-- `E a_N^q → E b^q` when `E (a_N − b)² → 0` and the moments of order `2q − 2` are bounded (`a_N, b ≥ 0`, `q ≥ 1`). -/
theorem tendsto_integral_rpow_of_sq [IsProbabilityMeasure P] {a : ℕ → Ω → ℝ} {b : Ω → ℝ}
    (ha0 : ∀ N ω, 0 ≤ a N ω) (hb0 : ∀ ω, 0 ≤ b ω) (ham : ∀ N, Measurable (a N)) (hbm : Measurable b)
    (hL2 : Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal ((a N ω - b ω) ^ 2) ∂P) atTop (𝓝 0))
    {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbdA : ∀ N, ∫⁻ ω, ENNReal.ofReal (a N ω ^ (2 * q - 2)) ∂P ≤ B)
    (hbdB : ∫⁻ ω, ENNReal.ofReal (b ω ^ (2 * q - 2)) ∂P ≤ B)
    (hintA : ∀ N, Integrable (fun ω => a N ω ^ q) P) (hintB : Integrable (fun ω => b ω ^ q) P) :
    Tendsto (fun N => ∫ ω, a N ω ^ q ∂P) atTop (𝓝 (∫ ω, b ω ^ q ∂P)) := by
  have hq0 : 0 ≤ q := by linarith
  set U : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal q *
    ((∫⁻ ω, ENNReal.ofReal ((a N ω - b ω) ^ 2) ∂P) ^ (1 / 2 : ℝ) * (4 * B) ^ (1 / 2 : ℝ))
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (b := (4 * B) ^ (1 / 2 : ℝ)) (tendsto_rpow_half_zero hL2)
      (Or.inr (by simp [ENNReal.rpow_eq_top_iff, hB, ENNReal.mul_eq_top]))
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal q) h1 (Or.inr ENNReal.ofReal_ne_top)
    simpa [U] using h2
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ (q - 1)) ^ 2 = x ^ (2 * q - 2) := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; ring_nf
  have hle : ∀ N, ENNReal.ofReal |∫ ω, a N ω ^ q ∂P - ∫ ω, b ω ^ q ∂P| ≤ U N := by
    intro N
    have hab := ((ham N).sub hbm)
    set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal |a N ω - b ω|
    set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (a N ω ^ (q - 1) + b ω ^ (q - 1))
    have hf : AEMeasurable f P := (ENNReal.measurable_ofReal.comp hab.abs).aemeasurable
    have hg : AEMeasurable g P :=
      (ENNReal.measurable_ofReal.comp (((ham N).pow_const _).add (hbm.pow_const _))).aemeasurable
    rw [← integral_sub (hintA N) hintB]
    calc ENNReal.ofReal |∫ ω, (a N ω ^ q - b ω ^ q) ∂P|
        ≤ ENNReal.ofReal (∫ ω, |a N ω ^ q - b ω ^ q| ∂P) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ∫⁻ ω, ENNReal.ofReal |a N ω ^ q - b ω ^ q| ∂P :=
          ofReal_integral_eq_lintegral_ofReal ((hintA N).sub hintB).abs
            (Eventually.of_forall fun ω => abs_nonneg _)
      _ ≤ ∫⁻ ω, ENNReal.ofReal q * (f * g) ω ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [Pi.mul_apply, f, g]
          rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hq0, ← mul_assoc]
          exact ENNReal.ofReal_le_ofReal (abs_rpow_sub_rpow_le (ha0 N ω) (hb0 ω) hq)
      _ = ENNReal.ofReal q * ∫⁻ ω, (f * g) ω ∂P := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal q * ((∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf hg)
            zero_le
      _ ≤ U N := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul' (le_of_eq ?_) ?_) zero_le
          · congr 1
            refine lintegral_congr fun ω => ?_
            simp only [f]
            rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            calc ∫⁻ ω, g ω ^ (2 : ℝ) ∂P
                ≤ ∫⁻ ω, (2 * ENNReal.ofReal (a N ω ^ (2 * q - 2)) + 2 * ENNReal.ofReal (b ω ^ (2 * q - 2))) ∂P := by
                  refine lintegral_mono fun ω => ?_
                  simp only [g]
                  have hx := Real.rpow_nonneg (ha0 N ω) (q - 1)
                  have hy := Real.rpow_nonneg (hb0 ω) (q - 1)
                  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (add_nonneg hx hy), ← hsq _ (ha0 N ω),
                    ← hsq _ (hb0 ω), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
                    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  nlinarith [sq_nonneg (a N ω ^ (q - 1) - b ω ^ (q - 1))]
              _ = 2 * ∫⁻ ω, ENNReal.ofReal (a N ω ^ (2 * q - 2)) ∂P +
                    2 * ∫⁻ ω, ENNReal.ofReal (b ω ^ (2 * q - 2)) ∂P := by
                  rw [lintegral_add_left, lintegral_const_mul, lintegral_const_mul]
                  · exact ENNReal.measurable_ofReal.comp (hbm.pow_const _)
                  · exact ENNReal.measurable_ofReal.comp ((ham N).pow_const _)
                  · exact (ENNReal.measurable_ofReal.comp ((ham N).pow_const _)).const_mul _
              _ ≤ 2 * B + 2 * B := add_le_add (mul_le_mul_of_nonneg_left (hbdA N) zero_le)
                    (mul_le_mul_of_nonneg_left hbdB zero_le)
              _ = 4 * B := by ring
  have hT : Tendsto (fun N => ENNReal.ofReal |∫ ω, a N ω ^ q ∂P - ∫ ω, b ω ^ q ∂P|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le) hle
  have hT' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at hT'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hT'

end LBMHigherDim
