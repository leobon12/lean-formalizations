import LBMHigherDim.GMC.Moments.NegBounds
import LBMHigherDim.GMC.Moments.ScaleBound
import LBMHigherDim.GMC.Moments.Remaining2

/-!
# Lemma A.3: the uniform ball bound for `µ_{h − β log|·|, α}` (blueprint L1, Lemma A.3; GMC-7)

`gmcLogBallBound : GMCLogBallBound d α` (MOM2's statement in `Remaining2.lean`) for `0 < α < √(2d)`.

Route (shorter than the blueprint's shell Borel–Cantelli, same statement): with `a = d + α²/2 − (β ∨ √(2d))α`, for
`x ∈ B(0,R)`, `r ∈ (0,1]`:
* `β ≤ 0`: the density `|y|^{−αβ} ≤ (R+1)^{−αβ}` on `B(0,R+1)` and Lemma A.2 (`IsLocalPowerBound`);
* `β > 0`, `r > 1/4`: `µ̄(B(x,r)) ≤ µ̄(B̄(0,R+1)) < ∞` (local finiteness, `isLocallyFiniteMeasure_withDensity_logDens`);
* `β > 0`, `r ≤ 1/4`, `|x| ≥ 1/2`: density `≤ 4^{αβ}` and Lemma A.2;
* `β > 0`, `r ≤ 1/4`, `2r ≤ |x| < 1/2`: `s = 2|x|`, density `≤ (s/4)^{−αβ}` on `B(x,r)` and Lemma A.4
  (`ae_canonGMC_ball_le_scale`: `µ(B(x,r)) ≤ C s^{√(2d)α − ε} r^{a_α − ε}`), then `s^e ≤ r^{min(e,0)}`;
* `β > 0`, `r ≤ 1/4`, `|x| < 2r`: `B(x,r) ⊂ B(0,3r)` and Lemma A.1 (a) at `0` (`ae_gmcLog_ball_le_rpow`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `(µ φ)(B) ≤ D µ(B)` when `φ ≤ D` on `B`. -/
theorem withDensity_le_of_le {μ : Measure (Euc d)} {φ : Euc d → ℝ≥0∞} {B : Set (Euc d)} (hB : MeasurableSet B)
    {D : ℝ} (hb : ∀ y ∈ B, φ y ≤ ENNReal.ofReal D) : μ.withDensity φ B ≤ ENNReal.ofReal D * μ B := by
  rw [withDensity_apply _ hB]
  calc ∫⁻ y in B, φ y ∂μ ≤ ∫⁻ _y in B, ENNReal.ofReal D ∂μ := setLIntegral_mono measurable_const hb
    _ = ENNReal.ofReal D * μ B := setLIntegral_const _ _

theorem logDens_le_of_le_norm {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m) {y : Euc d} (hy : m ≤ ‖y‖) :
    logDens d a y ≤ ENNReal.ofReal (m ^ (-a)) := by
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  unfold logDens
  rw [indicator_of_mem (by simpa using hy0), sub_zero]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hm hy (by linarith))

theorem logDens_le_of_norm_le {a M : ℝ} (ha : a ≤ 0) {y : Euc d} (hy : ‖y‖ ≤ M) :
    logDens d a y ≤ ENNReal.ofReal (M ^ (-a)) := by
  unfold logDens
  by_cases hy0 : y = 0
  · rw [indicator_of_notMem (by simpa using hy0)]; exact zero_le
  · rw [indicator_of_mem (by simpa using hy0), sub_zero]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hy (by linarith))

/-- `r^e ≤ r^{e'}` for `r ∈ (0,1]`, `e' ≤ e`. -/
theorem rpow_le_rpow_of_le_one {r e e' : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (he : e' ≤ e) : r ^ e ≤ r ^ e' :=
  Real.rpow_le_rpow_of_exponent_ge hr hr1 he

/-- `s^e ≤ r^{min(e,0)}` for `0 < r ≤ s ≤ 1`. -/
theorem rpow_le_rpow_min {r s e : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs1 : s ≤ 1) : s ^ e ≤ r ^ (min e 0) := by
  have hs : 0 < s := hr.trans_le hrs
  rcases le_or_gt 0 e with he | he
  · rw [min_eq_right he, Real.rpow_zero]; exact Real.rpow_le_one hs.le hs1 he
  · rw [min_eq_left he.le]; exact Real.rpow_le_rpow_of_nonpos hr hrs he.le

theorem ofReal_mul_rpow_le {K C r f g : ℝ} (hK : 0 ≤ K) (hKC : K ≤ C) (hr : 0 < r) (hr1 : r ≤ 1) (hfg : g ≤ f) :
    ENNReal.ofReal (K * r ^ f) ≤ ENNReal.ofReal (C * r ^ g) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul hKC (rpow_le_rpow_of_le_one hr hr1 hfg) (Real.rpow_nonneg hr.le _)
    (hK.trans hKC))

theorem ofReal_mul_le_max {C x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal (C * x) ≤ ENNReal.ofReal (max C 0 * x) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

/-- **Lemma A.3** (blueprint L1, Lemma A.3; GMC-7): MOM2's `GMCLogBallBound d α` for `0 < α < √(2d)`. No input. -/
theorem gmcLogBallBound (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) : GMCLogBallBound d α := by
  intro Ω _ P _ h hh β hβ R hR
  have hα2 : α ^ 2 < 2 * d := by
    have h3 : α ^ 2 < Real.sqrt (2 * (d : ℝ)) ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by positivity)] at h3
  have hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α := fun _ => canonL1PhaseInput hd hα hα2
  filter_upwards [ae_canonGMC_ball_le_scale hd hL1 hα hα' hh, ae_isLocalPowerBound_canonGMC_of_subcritical hd hL1 hα hα' hh,
    ae_gmcLog_ball_le_rpow hd hL1 hα hα' hh hβ 0] with ω hA4 hA2 hA1
  intro ε' hε'
  set μ := canonGMC α (h ω) with hμ
  have hlfμ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  set e : ℝ := ε' / 3 with he_def
  have he : 0 < e := by positivity
  set aα : ℝ := (d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α with haα_def
  set a₁ : ℝ := (d : ℝ) + α ^ 2 / 2 - α * β with ha₁_def
  set a : ℝ := (d : ℝ) + α ^ 2 / 2 - max β (Real.sqrt (2 * d)) * α with ha_def
  have hmax1 : β ≤ max β (Real.sqrt (2 * d)) := le_max_left _ _
  have hmax2 : Real.sqrt (2 * d) ≤ max β (Real.sqrt (2 * d)) := le_max_right _ _
  have haα : a ≤ aα := by simp only [ha_def, haα_def]; nlinarith
  have ha₁ : a ≤ a₁ := by simp only [ha_def, ha₁_def]; nlinarith
  obtain ⟨C₄, hC₄⟩ := hA4 e he
  obtain ⟨C₂, hC₂⟩ := hA2 (aα - e) (by simp only [haα_def]; linarith) (R + 1) (by linarith)
  obtain ⟨C₁, hC₁⟩ := hA1 e he
  have hν1 : μ.withDensity (logDens d (α * β)) (ball 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC₁ 1 ⟨one_pos, le_rfl⟩)
  have hlfν : IsLocallyFiniteMeasure (μ.withDensity (logDens d (α * β))) :=
    isLocallyFiniteMeasure_withDensity_logDens _ hν1
  have hMfin : μ.withDensity (logDens d (α * β)) (closedBall 0 (R + 1)) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  set M : ℝ := (μ.withDensity (logDens d (α * β)) (closedBall 0 (R + 1))).toReal with hM_def
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set K₀ : ℝ := (R + 1) ^ (-(α * β)) * max C₂ 0
  set K₁ : ℝ := M * 4 ^ |a - ε'|
  set K₂ : ℝ := (1 / 4 : ℝ) ^ (-(α * β)) * max C₂ 0
  set K₃ : ℝ := 4 ^ (α * β) * max C₄ 0
  set K₄ : ℝ := 3 ^ |a₁ - e| * max C₁ 0
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  have hK₄ : 0 ≤ K₄ := by positivity
  refine ⟨K₀ + K₁ + K₂ + K₃ + K₄, fun x hx r hr => ?_⟩
  have hx' : ‖x‖ < R := mem_ball_zero_iff.1 hx
  have hr0 := hr.1
  have hr1 := hr.2
  show μ.withDensity (logDens d (α * β)) (ball x r) ≤ _
  -- the norm of points of `B(x,r)`
  have hyle : ∀ y ∈ ball x r, ‖y‖ ≤ ‖x‖ + r := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_sub_add y x; linarith
  have hyge : ∀ y ∈ ball x r, ‖x‖ - r ≤ ‖y‖ := fun y hy => by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have := norm_sub_norm_le x y; linarith
  rcases le_or_gt β 0 with hβ0 | hβ0
  · -- `β ≤ 0`
    have hab : α * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le hβ0
    have hmax : max β (Real.sqrt (2 * d)) = Real.sqrt (2 * d) := max_eq_right (hβ0.trans (Real.sqrt_nonneg _))
    have haeq : a = aα := by simp only [ha_def, haα_def, hmax]
    calc μ.withDensity (logDens d (α * β)) (ball x r)
        ≤ ENNReal.ofReal ((R + 1) ^ (-(α * β))) * μ (ball x r) :=
          withDensity_le_of_le measurableSet_ball fun y hy => logDens_le_of_norm_le hab (by linarith [hyle y hy])
      _ ≤ ENNReal.ofReal ((R + 1) ^ (-(α * β))) * ENNReal.ofReal (max C₂ 0 * r ^ (aα - e)) := by
          gcongr
          exact (hC₂ x (mem_closedBall_zero_iff.2 (by linarith)) r hr).trans (ofReal_mul_le_max (by positivity))
      _ = ENNReal.ofReal (K₀ * r ^ (aα - e)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; exact (mul_assoc _ _ _).symm
      _ ≤ _ := ofReal_mul_rpow_le hK₀ (by linarith) hr0 hr1 (by rw [haeq]; linarith)
  rcases lt_or_ge (1 / 4 : ℝ) r with hr4 | hr4
  · -- `r > 1/4`
    have hsub : ball x r ⊆ closedBall (0 : Euc d) (R + 1) := fun y hy =>
      mem_closedBall_zero_iff.2 (by linarith [hyle y hy])
    have h1 : (1 / 4 : ℝ) ^ |a - ε'| ≤ r ^ (a - ε') := by
      rcases le_or_gt 0 (a - ε') with hpos | hneg
      · rw [abs_of_nonneg hpos]; exact Real.rpow_le_rpow (by norm_num) hr4.le hpos
      · calc (1 / 4 : ℝ) ^ |a - ε'| ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (abs_nonneg _)
          _ ≤ r ^ (a - ε') := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 hneg.le
    have h2 : 1 ≤ (4 : ℝ) ^ |a - ε'| * r ^ (a - ε') := by
      have h4 : (4 : ℝ) ^ |a - ε'| * (1 / 4 : ℝ) ^ |a - ε'| = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc (1 : ℝ) = (4 : ℝ) ^ |a - ε'| * (1 / 4 : ℝ) ^ |a - ε'| := h4.symm
        _ ≤ (4 : ℝ) ^ |a - ε'| * r ^ (a - ε') := by gcongr
    calc μ.withDensity (logDens d (α * β)) (ball x r)
        ≤ μ.withDensity (logDens d (α * β)) (closedBall 0 (R + 1)) := measure_mono hsub
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hMfin).symm
      _ ≤ ENNReal.ofReal (K₁ * r ^ (a - ε')) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc M = M * 1 := (mul_one M).symm
            _ ≤ M * ((4 : ℝ) ^ |a - ε'| * r ^ (a - ε')) := mul_le_mul_of_nonneg_left h2 hM0
            _ = K₁ * r ^ (a - ε') := by ring
      _ ≤ _ := ofReal_mul_rpow_le hK₁ (by linarith) hr0 hr1 le_rfl
  have hab : 0 ≤ α * β := (mul_pos hα hβ0).le
  rcases le_or_gt (1 / 2 : ℝ) ‖x‖ with hx2 | hx2
  · -- `|x| ≥ 1/2`, `r ≤ 1/4`
    calc μ.withDensity (logDens d (α * β)) (ball x r)
        ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (-(α * β))) * μ (ball x r) :=
          withDensity_le_of_le measurableSet_ball fun y hy =>
            logDens_le_of_le_norm hab (by norm_num) (by linarith [hyge y hy])
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (-(α * β))) * ENNReal.ofReal (max C₂ 0 * r ^ (aα - e)) := by
          gcongr
          exact (hC₂ x (mem_closedBall_zero_iff.2 (by linarith)) r hr).trans (ofReal_mul_le_max (by positivity))
      _ = ENNReal.ofReal (K₂ * r ^ (aα - e)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; exact (mul_assoc _ _ _).symm
      _ ≤ _ := ofReal_mul_rpow_le hK₂ (by linarith) hr0 hr1 (by linarith)
  rcases le_or_gt (2 * r) ‖x‖ with hx3 | hx3
  · -- `2r ≤ |x| < 1/2`: Lemma A.4 at the scale `s = 2|x|`
    set s : ℝ := 2 * ‖x‖ with hs_def
    have hs0 : 0 < s := by linarith
    have hs1 : s ≤ 1 := by linarith
    have hrs : r ≤ s := by linarith
    have hxs : x ∈ ball (0 : Rd d) s := mem_ball_zero_iff.2 (by linarith)
    have hdens : ∀ y ∈ ball x r, logDens d (α * β) y ≤ ENNReal.ofReal ((s / 4) ^ (-(α * β))) := fun y hy =>
      logDens_le_of_le_norm hab (div_pos hs0 (by norm_num)) (by linarith [hyge y hy])
    set p : ℝ := Real.sqrt (2 * d) * α - α * β - e with hp_def
    have hkey : (s / 4) ^ (-(α * β)) * s ^ (Real.sqrt (2 * d) * α - e) = 4 ^ (α * β) * s ^ p := by
      have h4 : (s / 4) ^ (-(α * β)) = 4 ^ (α * β) * s ^ (-(α * β)) := by
        rw [Real.div_rpow hs0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
      rw [h4, mul_assoc, ← Real.rpow_add hs0, hp_def]
      congr 2; ring
    have hexp : a - ε' ≤ min p 0 + (aα - e) := by
      rcases le_or_gt 0 p with hp | hp
      · rw [min_eq_right hp]; linarith
      · rw [min_eq_left hp.le]; simp only [hp_def, haα_def, ha_def]; simp only [ha₁_def] at ha₁; linarith
    calc μ.withDensity (logDens d (α * β)) (ball x r)
        ≤ ENNReal.ofReal ((s / 4) ^ (-(α * β))) * μ (ball x r) := withDensity_le_of_le measurableSet_ball hdens
      _ ≤ ENNReal.ofReal ((s / 4) ^ (-(α * β))) *
          ENNReal.ofReal (max C₄ 0 * s ^ (Real.sqrt (2 * d) * α - e) * r ^ ((d : ℝ) + α ^ 2 / 2 -
            Real.sqrt (2 * d) * α - e)) := by
          gcongr
          refine (hC₄ s ⟨hs0, hs1⟩ r ⟨hr0, hrs⟩ x hxs).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          exact le_max_left _ _
      _ = ENNReal.ofReal (K₃ * s ^ p * r ^ (aα - e)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc (s / 4) ^ (-(α * β)) * (max C₄ 0 * s ^ (Real.sqrt (2 * d) * α - e) *
                r ^ ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α - e))
              = max C₄ 0 * ((s / 4) ^ (-(α * β)) * s ^ (Real.sqrt (2 * d) * α - e)) * r ^ (aα - e) := by ring
            _ = K₃ * s ^ p * r ^ (aα - e) := by rw [hkey]; ring
      _ ≤ ENNReal.ofReal (K₃ * r ^ (min p 0 + (aα - e))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add hr0, ← mul_assoc]
          gcongr
          exact rpow_le_rpow_min hr0 hrs hs1
      _ ≤ _ := ofReal_mul_rpow_le hK₃ (by linarith) hr0 hr1 hexp
  · -- `|x| < 2r`: Lemma A.1 (a) at `0`
    have hsub : ball x r ⊆ ball (0 : Rd d) (3 * r) := fun y hy =>
      mem_ball_zero_iff.2 (by linarith [hyle y hy])
    have h3r : 3 * r ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hb3 : (3 * r) ^ (a₁ - e) ≤ 3 ^ |a₁ - e| * r ^ (a₁ - e) := by
      rw [Real.mul_rpow (by norm_num) hr0.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (le_abs_self _)) (Real.rpow_nonneg hr0.le _)
    calc μ.withDensity (logDens d (α * β)) (ball x r)
        ≤ μ.withDensity (logDens d (α * β)) (ball 0 (3 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C₁ * (3 * r) ^ (a₁ - e)) := hC₁ (3 * r) h3r
      _ ≤ ENNReal.ofReal (max C₁ 0 * (3 * r) ^ (a₁ - e)) := ofReal_mul_le_max (by positivity)
      _ ≤ ENNReal.ofReal (K₄ * r ^ (a₁ - e)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc max C₁ 0 * (3 * r) ^ (a₁ - e) ≤ max C₁ 0 * (3 ^ |a₁ - e| * r ^ (a₁ - e)) := by gcongr
            _ = K₄ * r ^ (a₁ - e) := by ring
      _ ≤ _ := ofReal_mul_rpow_le hK₄ (by linarith) hr0 hr1 (by linarith)

end LBMHigherDim
