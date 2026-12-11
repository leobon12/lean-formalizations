import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Avg

/-!
# T21-R7W (1/2): cross-scale decay of covariances of sphere-average differences

For the window of SV-21.3 we need that the level variables
`Y_j(z) = h_{r_j}(c) − h_{64^j}(z)` (chain radius `r_j ∈ [4·64^j, 256·64^j]`, site `z` within
Euclidean distance `√d·64^j` of the chain centre `c`) are almost uncorrelated across levels,
**in every dimension** (no locality of events is used):

* `t21r7w_sphPot_holder`: the log potential `F₁` of the unit-sphere law is `1/2`-Hölder,
  `|F₁(x) − F₁(x')| ≤ (1 + 2·2^d) √‖x − x'‖` (truncation of the kernel at `e^{−M}`, the
  library's shifted layer cake `lintegral_log_inv_sub_le`, and `M = −log √‖x − x'‖`);
* `t21r7w_logEnergy_approx`: the mutual energy of a fine sphere `σ_{a,w}` (with
  `‖w − c‖ + a ≤ S`) and a coarse sphere `σ_{R,y}` is `−log R + F₁((c − y)/R)` up to
  `(1 + 2·2^d) √(S/R)`;
* `t21r7w_logCov_le`, `t21r7w_cov_le`: hence
  `|Cov(h_{R₁}(y₁) − h_{R₂}(y₂), h_{a₁}(w₁) − h_{a₂}(w₂))| ≤ 4 (1 + 2·2^d) √(S/T)` when
  `R₁, R₂ ≥ T` and both fine spheres satisfy `‖w − c‖ + a ≤ S` — the leading terms cancel exactly
  because the coarse pair is a difference and the fine pair is a difference.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Pointwise splitting of the logarithmic kernel at the truncation radius `e^{−M}`. -/
theorem t21r7w_log_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℝ) :
    |-Real.log a - -Real.log b| ≤
      Real.exp M * |a - b| + max 0 (-Real.log a - M) + max 0 (-Real.log b - M) := by
  have hsplit : ∀ u : ℝ, 0 < u →
      -Real.log u = -Real.log (max u (Real.exp (-M))) + max 0 (-Real.log u - M) := by
    intro u hu
    rcases le_total u (Real.exp (-M)) with h | h
    · rw [max_eq_right h, Real.log_exp]
      have : Real.log u ≤ -M := by rw [← Real.log_exp (-M)]; exact Real.log_le_log hu h
      rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left h]
      have : -M ≤ Real.log u := by
        rw [← Real.log_exp (-M)]; exact Real.log_le_log (Real.exp_pos _) h
      rw [max_eq_left (by linarith)]; ring
  have key : ∀ u v : ℝ, Real.exp (-M) ≤ u → Real.exp (-M) ≤ v →
      Real.log u - Real.log v ≤ Real.exp M * |u - v| := by
    intro u v hu hv
    have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
    have hv0 : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hv
    rw [← Real.log_div hu0.ne' hv0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    have h2 : u / v - 1 = (u - v) / v := by field_simp
    have h3 : (u - v) / v ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
    have hev : 1 ≤ Real.exp M * v := by
      calc (1 : ℝ) = Real.exp M * Real.exp (-M) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp M * v := mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    have h4 : |u - v| / v ≤ Real.exp M * |u - v| := by
      rw [div_le_iff₀ hv0]
      nlinarith [abs_nonneg (u - v)]
    linarith
  have ea := hsplit a ha
  have eb := hsplit b hb
  set a' := max a (Real.exp (-M))
  set b' := max b (Real.exp (-M))
  have hab : |a' - b'| ≤ |a - b| := abs_max_sub_max_le_abs a b (Real.exp (-M))
  have hlog : |Real.log a' - Real.log b'| ≤ Real.exp M * |a - b| := by
    have hM := Real.exp_pos M
    rw [abs_le]
    constructor
    · have := key b' a' (le_max_right _ _) (le_max_right _ _)
      rw [abs_sub_comm] at this
      nlinarith
    · have := key a' b' (le_max_right _ _) (le_max_right _ _)
      nlinarith
  have hpa : 0 ≤ max 0 (-Real.log a - M) := le_max_left _ _
  have hpb : 0 ≤ max 0 (-Real.log b - M) := le_max_left _ _
  rw [abs_le] at hlog ⊢
  constructor <;> linarith [hlog.1, hlog.2]

/-- **The unit-sphere log potential is `1/2`-Hölder** (`d ≥ 2`). -/
theorem t21r7w_sphPot_holder (hd : 2 ≤ d) (x x' : Rd d) :
    |sphPot d x - sphPot d x'| ≤ (1 + 2 * 2 ^ d) * Real.sqrt ‖x - x'‖ := by
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  rcases (norm_nonneg (x - x')).eq_or_lt with h0 | hpos
  · have hxx : x = x' := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    subst hxx
    simp
  set δ := ‖x - x'‖ with hδ
  set M := -Real.log (Real.sqrt δ) with hM
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hpos
  have heM : Real.exp M = (Real.sqrt δ)⁻¹ := by rw [hM, Real.exp_neg, Real.exp_log hsq]
  have hemM : Real.exp (-M) = Real.sqrt δ := by rw [hM, neg_neg, Real.exp_log hsq]
  have hix : Integrable (fun v => -Real.log ‖x - v‖) (unitSphereProb d) :=
    (integrable_log_norm_sub_unitSphereProb hd x).neg
  have hix' : Integrable (fun v => -Real.log ‖x' - v‖) (unitSphereProb d) :=
    (integrable_log_norm_sub_unitSphereProb hd x').neg
  have hposInt : ∀ y : Rd d,
      Integrable (fun v => max 0 (-Real.log ‖y - v‖ - M)) (unitSphereProb d) := by
    intro y
    have hi := integrable_log_norm_sub_unitSphereProb hd y
    refine Integrable.mono' (g := fun v => |Real.log ‖y - v‖| + |M|)
      (hi.abs.add (integrable_const _))
      (measurable_const.max (((measurable_const.sub measurable_id).norm.log.neg).sub
        measurable_const)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) ?_
    linarith [neg_abs_le (Real.log ‖y - v‖), neg_abs_le M]
  have hposLe : ∀ y : Rd d, ∫ v, max 0 (-Real.log ‖y - v‖ - M) ∂(unitSphereProb d) ≤
      2 ^ d * Real.exp (-M) := by
    intro y
    have h2 := lintegral_log_inv_sub_le (by positivity : (0 : ℝ) ≤ 2 ^ d)
      (unitSphereProb_smallBall hd) y M
    rw [← ofReal_integral_eq_lintegral_ofReal (hposInt y)
      (ae_of_all _ fun v => le_max_left _ _)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have hdiff : sphPot d x - sphPot d x' =
      ∫ v, (-Real.log ‖x - v‖ - -Real.log ‖x' - v‖) ∂(unitSphereProb d) := by
    have e : ∫ v, (-Real.log ‖x - v‖ - -Real.log ‖x' - v‖) ∂(unitSphereProb d) =
        ∫ v, -Real.log ‖x - v‖ ∂(unitSphereProb d) - ∫ v, -Real.log ‖x' - v‖ ∂(unitSphereProb d) :=
      integral_sub hix hix'
    rw [e]
    rfl
  have hpt : ∀ᵐ v ∂(unitSphereProb d), |-Real.log ‖x - v‖ - -Real.log ‖x' - v‖| ≤
      Real.exp M * δ + max 0 (-Real.log ‖x - v‖ - M) + max 0 (-Real.log ‖x' - v‖ - M) := by
    filter_upwards [ae_ne_of_smallBall (unitSphereProb_smallBall hd) x,
      ae_ne_of_smallBall (unitSphereProb_smallBall hd) x'] with v hv hv'
    have ha : 0 < ‖x - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hv))
    have hb : 0 < ‖x' - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hv'))
    refine (t21r7w_log_split ha hb M).trans ?_
    have hn : |‖x - v‖ - ‖x' - v‖| ≤ δ := by
      have := abs_norm_sub_norm_le (x - v) (x' - v)
      rwa [sub_sub_sub_cancel_right] at this
    have := mul_le_mul_of_nonneg_left hn (Real.exp_pos M).le
    linarith
  have hbig : Integrable (fun v => Real.exp M * δ + max 0 (-Real.log ‖x - v‖ - M) +
      max 0 (-Real.log ‖x' - v‖ - M)) (unitSphereProb d) :=
    ((integrable_const _).add (hposInt x)).add (hposInt x')
  rw [hdiff]
  calc |∫ v, (-Real.log ‖x - v‖ - -Real.log ‖x' - v‖) ∂(unitSphereProb d)|
      ≤ ∫ v, |-Real.log ‖x - v‖ - -Real.log ‖x' - v‖| ∂(unitSphereProb d) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v, (Real.exp M * δ + max 0 (-Real.log ‖x - v‖ - M) +
          max 0 (-Real.log ‖x' - v‖ - M)) ∂(unitSphereProb d) :=
        integral_mono_ae (hix.sub hix').abs hbig hpt
    _ = Real.exp M * δ + ∫ v, max 0 (-Real.log ‖x - v‖ - M) ∂(unitSphereProb d) +
          ∫ v, max 0 (-Real.log ‖x' - v‖ - M) ∂(unitSphereProb d) := by
        have e1 : ∫ v, (Real.exp M * δ + max 0 (-Real.log ‖x - v‖ - M) +
            max 0 (-Real.log ‖x' - v‖ - M)) ∂(unitSphereProb d) =
            ∫ v, (Real.exp M * δ + max 0 (-Real.log ‖x - v‖ - M)) ∂(unitSphereProb d) +
              ∫ v, max 0 (-Real.log ‖x' - v‖ - M) ∂(unitSphereProb d) :=
          integral_add ((integrable_const _).add (hposInt x)) (hposInt x')
        have e2 : ∫ v, (Real.exp M * δ + max 0 (-Real.log ‖x - v‖ - M)) ∂(unitSphereProb d) =
            ∫ _v, Real.exp M * δ ∂(unitSphereProb d) +
              ∫ v, max 0 (-Real.log ‖x - v‖ - M) ∂(unitSphereProb d) :=
          integral_add (integrable_const _) (hposInt x)
        rw [e1, e2, integral_const, probReal_univ, one_smul]
    _ ≤ Real.exp M * δ + 2 ^ d * Real.exp (-M) + 2 ^ d * Real.exp (-M) := by
        linarith [hposLe x, hposLe x']
    _ = (1 + 2 * 2 ^ d) * Real.sqrt δ := by
        rw [heM, hemM]
        have hk : (Real.sqrt δ)⁻¹ * δ = Real.sqrt δ := by
          rw [inv_mul_eq_div, div_eq_iff hsq.ne', Real.mul_self_sqrt hpos.le]
        rw [hk]
        ring

/-- **Mutual energy of a fine and a coarse sphere**: `I(σ_{a,w}, σ_{R,y})` is
`−log R + F₁((c − y)/R)` up to `(1 + 2·2^d) √((‖w − c‖ + a)/R)`. -/
theorem t21r7w_logEnergy_approx (hd : 2 ≤ d) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (w y c : Rd d) :
    |logEnergy (sphMeas a w) (sphMeas R y) - (-Real.log R + sphPot d (R⁻¹ • (c - y)))| ≤
      (1 + 2 * 2 ^ d) * Real.sqrt ((‖w - c‖ + a) / R) := by
  rw [logEnergy_sphMeas hd ha hR w y]
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  have hc : Continuous fun u : Rd d => sphPot d (R⁻¹ • (w + a • u - y)) :=
    (continuous_sphPot hd).comp (by fun_prop)
  have hi := integrable_unitSphereProb_of_continuous hc
  have e : (-Real.log R + ∫ u, sphPot d (R⁻¹ • (w + a • u - y)) ∂(unitSphereProb d)) -
      (-Real.log R + sphPot d (R⁻¹ • (c - y))) =
      ∫ u, (sphPot d (R⁻¹ • (w + a • u - y)) - sphPot d (R⁻¹ • (c - y))) ∂(unitSphereProb d) := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  rw [e]
  have hbd : ∀ᵐ u ∂(unitSphereProb d),
      ‖sphPot d (R⁻¹ • (w + a • u - y)) - sphPot d (R⁻¹ • (c - y))‖ ≤
        (1 + 2 * 2 ^ d) * Real.sqrt ((‖w - c‖ + a) / R) := by
    filter_upwards [ae_unitSphereProb_norm_le d] with u hu
    rw [Real.norm_eq_abs]
    refine (t21r7w_sphPot_holder hd _ _).trans ?_
    gcongr
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div]
    gcongr
    have e2 : w + a • u - y - (c - y) = (w - c) + a • u := by abel
    rw [e2]
    calc ‖(w - c) + a • u‖ ≤ ‖w - c‖ + ‖a • u‖ := norm_add_le _ _
      _ = ‖w - c‖ + a * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      _ ≤ ‖w - c‖ + a := by nlinarith
  have := norm_integral_le_of_norm_le_const hbd
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

/-- **Cross-scale decay of `logCov`**: for coarse spheres `σ_{R₁,y₁}`, `σ_{R₂,y₂}` with
`R₁, R₂ ≥ T` and fine spheres `σ_{a_k,w_k}` with `‖w_k − c‖ + a_k ≤ S`,
`|logCov| ≤ 4 (1 + 2·2^d) √(S/T)`. -/
theorem t21r7w_logCov_le (hd : 2 ≤ d) {R₁ R₂ a₁ a₂ T S : ℝ} (hT : 0 < T) (hR₁ : T ≤ R₁)
    (hR₂ : T ≤ R₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (y₁ y₂ w₁ w₂ c : Rd d)
    (hS₁ : ‖w₁ - c‖ + a₁ ≤ S) (hS₂ : ‖w₂ - c‖ + a₂ ≤ S) :
    |HigherDimLFPP.logCov (sphMeas R₁ y₁) (sphMeas R₂ y₂) (sphMeas a₁ w₁) (sphMeas a₂ w₂)| ≤
      4 * (1 + 2 * 2 ^ d) * Real.sqrt (S / T) := by
  have hR₁0 : 0 < R₁ := hT.trans_le hR₁
  have hR₂0 : 0 < R₂ := hT.trans_le hR₂
  rw [logCov_eq_logEnergy, logEnergy_comm (sphMeas R₁ y₁), logEnergy_comm (sphMeas R₁ y₁),
    logEnergy_comm (sphMeas R₂ y₂), logEnergy_comm (sphMeas R₂ y₂)]
  have hS0 : 0 ≤ S := by linarith [norm_nonneg (w₁ - c)]
  set H := (1 + 2 * 2 ^ d : ℝ)
  have hH : 0 ≤ H := by positivity
  have hmono : ∀ {a R : ℝ} (w : Rd d), 0 < a → T ≤ R → ‖w - c‖ + a ≤ S →
      H * Real.sqrt ((‖w - c‖ + a) / R) ≤ H * Real.sqrt (S / T) := by
    intro a R w ha hR hS
    have hR0 : 0 < R := hT.trans_le hR
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hH
    calc (‖w - c‖ + a) / R ≤ S / R := div_le_div_of_nonneg_right hS hR0.le
      _ ≤ S / T := div_le_div_of_nonneg_left hS0 hT hR
  have e11 := (t21r7w_logEnergy_approx hd ha₁ hR₁0 w₁ y₁ c).trans (hmono w₁ ha₁ hR₁ hS₁)
  have e21 := (t21r7w_logEnergy_approx hd ha₂ hR₁0 w₂ y₁ c).trans (hmono w₂ ha₂ hR₁ hS₂)
  have e12 := (t21r7w_logEnergy_approx hd ha₁ hR₂0 w₁ y₂ c).trans (hmono w₁ ha₁ hR₂ hS₁)
  have e22 := (t21r7w_logEnergy_approx hd ha₂ hR₂0 w₂ y₂ c).trans (hmono w₂ ha₂ hR₂ hS₂)
  rw [abs_le] at e11 e21 e12 e22 ⊢
  constructor <;> linarith [e11.1, e11.2, e21.1, e21.2, e12.1, e12.2, e22.1, e22.2]

/-- **Cross-scale decay of covariances of sphere-average differences** for any LGF. -/
theorem t21r7w_cov_le (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) {R₁ R₂ a₁ a₂ T S : ℝ} (hT : 0 < T)
    (hR₁ : T ≤ R₁) (hR₂ : T ≤ R₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (y₁ y₂ w₁ w₂ c : Rd d)
    (hS₁ : ‖w₁ - c‖ + a₁ ≤ S) (hS₂ : ‖w₂ - c‖ + a₂ ≤ S) :
    |cov[fun ω => sphereAvg (h ω) R₁ y₁ - sphereAvg (h ω) R₂ y₂,
      fun ω => sphereAvg (h ω) a₁ w₁ - sphereAvg (h ω) a₂ w₂; P]| ≤
      4 * (1 + 2 * 2 ^ d) * Real.sqrt (S / T) := by
  rw [hh.covariance_sphereAvg_sub hd (hT.trans_le hR₁) (hT.trans_le hR₂) ha₁ ha₂]
  exact t21r7w_logCov_le hd hT hR₁ hR₂ ha₁ ha₂ y₁ y₂ w₁ w₂ c hS₁ hS₂

end PositiveQMetric

#print axioms PositiveQMetric.t21r7w_sphPot_holder
#print axioms PositiveQMetric.t21r7w_logEnergy_approx
#print axioms PositiveQMetric.t21r7w_logCov_le
#print axioms PositiveQMetric.t21r7w_cov_le
