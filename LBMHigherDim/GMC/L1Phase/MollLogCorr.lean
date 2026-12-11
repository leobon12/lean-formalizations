import LBMHigherDim.GMC.Ident.Inputs
import LBMHigherDim.GMC.Moments.Multifractal

/-!
# The mollified field of the LGF is a log-correlated family (packet LBM-GMC1)

For GMCTilings' mollifier `ρ_{δ,x} = mollTest δ x` (unit mass, support in `B(x,δ)`):
* `neg_log_le_logCovRd_mollTest`: `I(ρ_{s,x}, ρ_{t,y}) ≥ −log(|x−y| + s + t)` (two scales);
* `abs_covBil_mollTest_add_log_le` (blueprint L1, Lemma L1.3(a) for the mollifier, two scales): on `B̄(0,R)`, for
  `s, t ∈ (0,1]`, `|B(ρ_{s,x}, ρ_{t,y}) + log max(|x−y|, s, t)| ≤ c_R`;
* `GMCTilings.IsCovField.isLogCorrFamily_moll`: for every field with GMCTilings' covariance (every normalized LGF, `d ≥ 2`)
  and every real `α`, `X_δ(x) = α (h, ρ_{δ,x})` is an `IsLogCorrFamily` with `β = α²` (LBM-MOM's hypothesis for Kahane's
  inequality and the uniform positive moments, Thm L1.17, Prop L1.18).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Two-scale lower bound** of the log-energy of two mollifiers: `I(ρ_{s,x}, ρ_{t,y}) ≥ −log(|x−y| + s + t)`. -/
theorem neg_log_le_logCovRd_mollTest (hd : 1 ≤ d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Rd d) :
    -Real.log (‖x - y‖ + s + t) ≤ logCovRd (mollTest s x) (mollTest t y) := by
  rw [logCovRd_eq_integral_mul_pot]
  have hc := continuous_markovLogPot hd (mollTest t y)
  have hi : Integrable fun u => mollTest s x u * markovLogPot (mollTest t y) u :=
    ((mollTest s x).continuous.mul hc).integrable_of_hasCompactSupport (mollTest s x).hasCompactSupport.mul_right
  have hbd : ∀ u, mollTest s x u * (-Real.log (‖x - y‖ + s + t)) ≤
      mollTest s x u * markovLogPot (mollTest t y) u := by
    intro u
    by_cases hu : s ≤ ‖u - x‖
    · rw [mollTest_eq_zero hs hu]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hs x u)
      have hu' : ‖u - x‖ < s := not_le.1 hu
      unfold markovLogPot
      have hb2 : ∀ᵐ v ∂(volume : Measure (Rd d)), mollTest t y v * (-Real.log (‖x - y‖ + s + t)) ≤
          -Real.log ‖u - v‖ * mollTest t y v := by
        filter_upwards [ae_ne_point hd u] with v hvu
        by_cases hv : t ≤ ‖v - y‖
        · rw [mollTest_eq_zero ht hv]
          simp
        · have hv' : ‖v - y‖ < t := not_le.1 hv
          have hn : ‖u - v‖ ≤ ‖x - y‖ + s + t := by
            have e : u - v = (u - x) + (x - y) + (y - v) := by abel
            rw [e]
            have h1 := norm_add₃_le (a := u - x) (b := x - y) (c := y - v)
            rw [norm_sub_rev y v] at h1
            linarith
          have hpos' : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hvu.symm)
          have h3 : Real.log ‖u - v‖ ≤ Real.log (‖x - y‖ + s + t) := Real.log_le_log hpos' hn
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (mollTest_nonneg ht y v)
      have h4 := integral_mono_ae ((integrable_mollTest t y).mul_const _) (integrable_mul_log hd _ u) hb2
      rwa [integral_mul_const, integral_mollTest ht, one_mul] at h4
  have h7 := integral_mono ((integrable_mollTest s x).mul_const _) hi hbd
  rwa [integral_mul_const, integral_mollTest hs, one_mul] at h7

/-- The constant of the two-scale log bound on `B̄(0,R)`. -/
noncomputable def cMollLog (d : ℕ) (R : ℝ) : ℝ :=
  |cPotUp d| + Real.log 2 + Real.log 3 + 2 * (2 ^ d + Real.log (|R| + 2)) + |kappaSphere d|

theorem cMollLog_nonneg (d : ℕ) (R : ℝ) : 0 ≤ cMollLog d R := by
  unfold cMollLog
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log (|R| + 2) := Real.log_nonneg (by linarith [abs_nonneg R])
  have h5 : (0 : ℝ) ≤ 2 ^ d := by positivity
  positivity

/-- **Lemma L1.3(a) for the mollifier, two scales**: on `B̄(0,R)`, for `s, t ∈ (0,1]`,
`|B(ρ_{s,x}, ρ_{t,y}) + log max(|x−y|, s, t)| ≤ c_R`. -/
theorem abs_covBil_mollTest_add_log_le (hd : 2 ≤ d) {R : ℝ} {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    (ht1 : t ≤ 1) {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |covBil (mollTest s x) (mollTest t y) + Real.log (max (max ‖x - y‖ s) t)| ≤ cMollLog d R := by
  have hd1 : 1 ≤ d := by omega
  set M := max (max ‖x - y‖ s) t with hM
  have hMpos : 0 < M := lt_max_of_lt_right ht
  rw [covBil_mollTest hs ht]
  -- upper bound of the log-energy
  have hup : logCovRd (mollTest s x) (mollTest t y) ≤ -Real.log M + (cPotUp d + Real.log 2) := by
    rcases le_total s t with hst | hts
    · have h1 := logCovRd_mollTest_le_of_le hd1 hs hst x y
      have e : M = max ‖x - y‖ t := by
        rw [hM, max_assoc, max_eq_right hst]
      rw [e]
      exact h1
    · rw [markov_logCovRd_comm hd1]
      have h1 := logCovRd_mollTest_le_of_le hd1 ht hts y x
      rw [norm_sub_rev y x] at h1
      have e : M = max ‖x - y‖ s := by
        rw [hM, max_assoc, max_eq_left hts]
      rw [e]
      exact h1
  -- lower bound of the log-energy
  have hlow : -Real.log M - Real.log 3 ≤ logCovRd (mollTest s x) (mollTest t y) := by
    have h1 := neg_log_le_logCovRd_mollTest hd1 hs ht x y
    have hle : ‖x - y‖ + s + t ≤ 3 * M := by
      have a1 : ‖x - y‖ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have a2 : s ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have a3 : t ≤ M := le_max_right _ _
      linarith
    have hpos : 0 < ‖x - y‖ + s + t := by positivity
    have h2 : Real.log (‖x - y‖ + s + t) ≤ Real.log (3 * M) := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) hMpos.ne'] at h2
    linarith
  have ha := abs_le.1 (abs_sphA_mollTest_le hd hs hs1 x)
  have hb := abs_le.1 (abs_sphA_mollTest_le hd ht ht1 y)
  have hRx : Real.log (‖x‖ + 2) ≤ Real.log (|R| + 2) :=
    Real.log_le_log (by positivity) (by linarith [le_abs_self R])
  have hRy : Real.log (‖y‖ + 2) ≤ Real.log (|R| + 2) :=
    Real.log_le_log (by positivity) (by linarith [le_abs_self R])
  have hk := abs_le.1 (le_refl |kappaSphere d|)
  have hk1 := neg_abs_le (kappaSphere d)
  have hk2 := le_abs_self (kappaSphere d)
  have hc1 := neg_abs_le (cPotUp d)
  have hc2 := le_abs_self (cPotUp d)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  unfold cMollLog
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The mollified field `X_δ(x) = α (h, ρ_{δ,x})`. -/
noncomputable def mollFieldFam {Ω : Type*} (α : ℝ) (h : Ω → DistRd d) (δ : ℝ) (ω : Ω) (x : Rd d) : ℝ :=
  α * h ω (mollTest δ x)

/-- Its covariance `α² B(ρ_{δ,x}, ρ_{δ,y})`. -/
noncomputable def mollCovFam (d : ℕ) (α : ℝ) (δ : ℝ) (x y : Rd d) : ℝ :=
  α ^ 2 * covBil (mollTest δ x) (mollTest δ y)

/-- **The mollified field is a log-correlated family** with `β = α²` (LBM-MOM's `IsLogCorrFamily`). -/
theorem _root_.GMCTilings.IsCovField.isLogCorrFamily_moll (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistRd d} (hh : IsCovField h P) (α : ℝ) :
    IsLogCorrFamily P (mollFieldFam α h) (mollCovFam d α) (α ^ 2) := by
  refine ⟨sq_nonneg α, fun ε hε _ => ?_, fun ε hε _ => ?_, fun R => ?_⟩
  · refine ⟨?_, ?_, fun x => ?_, fun x y => ?_⟩
    · have h1 := hh.gaussian.comp_right (fun x : Rd d => α • mollTest ε x)
      refine h1.congr fun x => ae_of_all _ fun ω => ?_
      simp only [Function.comp_apply, mollFieldFam, map_smul, smul_eq_mul]
    · exact (hh.measurable_eval_mollTest hε).const_mul α
    · simp only [mollFieldFam]
      rw [integral_const_mul, hh.centered, mul_zero]
    · simp only [mollFieldFam, mollCovFam]
      rw [covariance_const_mul_left, covariance_const_mul_right, hh.cov]
      ring
  · exact (continuous_covBil_mollTest hd hε).const_smul (α ^ 2)
  · refine ⟨α ^ 2 * cMollLog d R, mul_nonneg (sq_nonneg α) (cMollLog_nonneg d R),
      fun ε hε hε1 x y hx hy => ?_⟩
    have h1 := abs_covBil_mollTest_add_log_le hd hε hε1 hε hε1 hx hy
    have e : max (max ‖x - y‖ ε) ε = max ε ‖x - y‖ := by
      rw [max_assoc, max_self, max_comm]
    rw [e] at h1
    have hm : 0 < max ε ‖x - y‖ := lt_max_of_lt_left hε
    have e2 : Real.log (1 / max ε ‖x - y‖) = -Real.log (max ε ‖x - y‖) := by
      rw [one_div, Real.log_inv]
    simp only [mollCovFam]
    rw [e2, show α ^ 2 * covBil (mollTest ε x) (mollTest ε y) - α ^ 2 * -Real.log (max ε ‖x - y‖) =
      α ^ 2 * (covBil (mollTest ε x) (mollTest ε y) + Real.log (max ε ‖x - y‖)) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg α)]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg α)

end LBMHigherDim
