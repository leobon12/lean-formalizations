import SmallParameterAllDim.G.Height.TheoremB
import SmallParameterAllDim.G.Remainder.PairExpansion
import SmallParameterAllDim.G.Remainder.Energy

/-!
# G2-P8a: the expansion (8.1) of G

G p. 23 (§8, first display): with `δ = ξ^{2/3}` and the fixed exponent `α = 3/4`, for every fixed `q ≥ 2`,
`‖ρ(x, y) − |x − y| − ξ I_xy‖_{L^q} ≤ C_q δ² |x − y|^{3/4}` for `x, y ∈ B̄₃` (and small `ξ`).

Route (G's "Indeed" sentence): Lemma 4.4 (4.9) (`G.pair_expansion`, PG-L44, its input `PairExp.RemainderLqStmt`
discharged by the landed `G.remainder_Lq hd (G.euclid_good_event hd) (G.maxDev_moment_uniform hd)`) at `α = 3/4`, and
Theorem B (G2-P7f, `G.theoremB_moment_normal`, `G.theoremB_exponent_aux`):
* `ξ √m_{q/2} = O(δ²)` since `m_{q/2} = O(δ)` ((1.6) at `p = q/2`);
* `ℓ = |1 − ξQ_ξ| = O(δ²)` ((1.11), `G.abs_lam_le_of_bounds`);
* `ξ √ω = O(δ²)`: `ξ log²(e/ξ) ≤ 49 ξ^{2/3}` and `ℓ log(e/ℓ) ≤ 2 √ℓ`, so `ω = O(δ)`;
* `ξ² ≤ δ²` for `ξ ≤ 1`.

Named hypotheses (inputs still being proved, carried from G2-P7f): `G.Prop72Stmt d` (G2-P7c, Prop 7.2) and
`G.Lemma74Stmt d` (G2-P7e, Lemma 7.4), both defined in `G/Height/TheoremB.lean`.

The statement has no geodesic family: the right side does not depend on it, and the family needed by Lemma 4.4 is
the Borel selector of `G.exists_measurable_geodFamily`. The diagonal `x = y` is included (both sides vanish).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

namespace Exp81

/-! ## Deterministic estimates -/

/-- `0 ≤ log(e/ξ) ≤ 7 ξ^{−1/6}` for `0 < ξ ≤ 1`. -/
theorem log_exp_div_le {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1) :
    0 ≤ Real.log (Real.exp 1 / ξ) ∧ Real.log (Real.exp 1 / ξ) ≤ 7 * ξ ^ (-(1 : ℝ) / 6) := by
  have hlog : Real.log (Real.exp 1 / ξ) = 1 - Real.log ξ := by
    rw [Real.log_div (Real.exp_pos 1).ne' h0.ne', Real.log_exp]
  have hlξ : Real.log ξ ≤ 0 := Real.log_nonpos h0.le h1
  have hy : 0 < ξ ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos h0 _
  have h1y : 1 ≤ ξ ^ (-(1 : ℝ) / 6) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by norm_num)
  have hl : Real.log (ξ ^ (-(1 : ℝ) / 6)) = (-(1 : ℝ) / 6) * Real.log ξ := Real.log_rpow h0 _
  have hle : Real.log (ξ ^ (-(1 : ℝ) / 6)) ≤ ξ ^ (-(1 : ℝ) / 6) - 1 := Real.log_le_sub_one_of_pos hy
  rw [hlog]
  constructor <;> linarith

/-- `ξ log²(e/ξ) ≤ 49 ξ^{2/3}` for `0 < ξ ≤ 1`. -/
theorem xi_log_sq_le {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ^ 2 ≤ 49 * ξ ^ ((2 : ℝ) / 3) := by
  obtain ⟨hn, hu⟩ := log_exp_div_le h0 h1
  have hsq : Real.log (Real.exp 1 / ξ) ^ 2 ≤ (7 * ξ ^ (-(1 : ℝ) / 6)) ^ 2 := pow_le_pow_left₀ hn hu 2
  have e : ξ * (7 * ξ ^ (-(1 : ℝ) / 6)) ^ 2 = 49 * ξ ^ ((2 : ℝ) / 3) := by
    have e1 : (ξ ^ (-(1 : ℝ) / 6)) ^ 2 = ξ ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    have e2 : ξ * ξ ^ (-(1 : ℝ) / 3) = ξ ^ ((2 : ℝ) / 3) := by
      rw [show ((2 : ℝ) / 3) = 1 + (-(1 : ℝ) / 3) by norm_num, Real.rpow_add h0, Real.rpow_one]
    rw [mul_pow, e1]
    calc ξ * ((7 : ℝ) ^ 2 * ξ ^ (-(1 : ℝ) / 3)) = 49 * (ξ * ξ ^ (-(1 : ℝ) / 3)) := by ring
      _ = 49 * ξ ^ ((2 : ℝ) / 3) := by rw [e2]
  rw [← e]
  exact mul_le_mul_of_nonneg_left hsq h0.le

/-- `t log(e/t) ≤ 2 √t` for every `t ≥ 0` (with `Real.log 0 = 0` at `t = 0`). -/
theorem mul_log_exp_div_le {t : ℝ} (ht : 0 ≤ t) : t * Real.log (Real.exp 1 / t) ≤ 2 * Real.sqrt t := by
  rcases ht.eq_or_lt with h | ht
  · subst h; simp
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hts : t = s ^ 2 := (Real.sq_sqrt ht.le).symm
  have hlog : Real.log (Real.exp 1 / t) = 1 - 2 * Real.log s := by
    rw [Real.log_div (Real.exp_pos 1).ne' ht.ne', Real.log_exp, hts, Real.log_pow]; push_cast; ring
  have hle : Real.log s⁻¹ ≤ s⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv] at hle
  have hss : s ^ 2 * s⁻¹ = s := by field_simp
  have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg s)
  rw [hlog, hts]
  have e : s ^ 2 * (s⁻¹ - 1) = s - s ^ 2 := by rw [mul_sub, hss, mul_one]
  rw [e] at hm
  nlinarith [sq_nonneg s]

/-- `√(A ξ^{4/3}) = √A ξ^{2/3}`. -/
theorem sqrt_mul_rpow43 {ξ A : ℝ} (h0 : 0 ≤ ξ) (hA : 0 ≤ A) :
    Real.sqrt (A * ξ ^ ((4 : ℝ) / 3)) = Real.sqrt A * ξ ^ ((2 : ℝ) / 3) := by
  rw [Real.sqrt_mul hA, Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul h0]; norm_num

/-- If `m ≤ A ξ^{2/3}` then `ξ √m ≤ √A ξ^{4/3}`. -/
theorem xi_mul_sqrt_le {ξ A m : ℝ} (h0 : 0 < ξ) (hA : 0 ≤ A) (hm : m ≤ A * ξ ^ ((2 : ℝ) / 3)) :
    ξ * Real.sqrt m ≤ Real.sqrt A * ξ ^ ((4 : ℝ) / 3) := by
  have h1 : Real.sqrt m ≤ Real.sqrt A * ξ ^ ((1 : ℝ) / 3) := by
    have e : Real.sqrt (A * ξ ^ ((2 : ℝ) / 3)) = Real.sqrt A * ξ ^ ((1 : ℝ) / 3) := by
      rw [Real.sqrt_mul hA, Real.sqrt_eq_rpow (ξ ^ _), ← Real.rpow_mul h0.le]; norm_num
    rw [← e]; exact Real.sqrt_le_sqrt hm
  have e2 : ξ * ξ ^ ((1 : ℝ) / 3) = ξ ^ ((4 : ℝ) / 3) := by
    rw [show ((4 : ℝ) / 3) = 1 + 1 / 3 by norm_num, Real.rpow_add h0, Real.rpow_one]
  calc ξ * Real.sqrt m ≤ ξ * (Real.sqrt A * ξ ^ ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left h1 h0.le
    _ = Real.sqrt A * (ξ * ξ ^ ((1 : ℝ) / 3)) := by ring
    _ = Real.sqrt A * ξ ^ ((4 : ℝ) / 3) := by rw [e2]

/-- `ω ≤ (49 + 2√C) ξ^{2/3}` when `0 < ξ ≤ 1` and `ℓ ≤ C ξ^{4/3}` (G's `ξ√ω = o(δ²)`, made quantitative). -/
theorem omegaG_le {ξ CB : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ 1) (hCB : 0 ≤ CB)
    (hℓ : |1 - ξ * distExp d ξ| ≤ CB * ξ ^ ((4 : ℝ) / 3)) :
    PairExp.omegaG d ξ ≤ (49 + 2 * Real.sqrt CB) * ξ ^ ((2 : ℝ) / 3) := by
  have ha := xi_log_sq_le h0 h1
  have hb := mul_log_exp_div_le (abs_nonneg (1 - ξ * distExp d ξ))
  have hc : Real.sqrt |1 - ξ * distExp d ξ| ≤ Real.sqrt CB * ξ ^ ((2 : ℝ) / 3) := by
    rw [← sqrt_mul_rpow43 h0.le hCB]; exact Real.sqrt_le_sqrt hℓ
  unfold PairExp.omegaG
  nlinarith

/-- `m_p ≤ (C⁺)^{1/p} ξ^{2/3}` from a moment bound `E M^p ≤ C ξ^{2p/3}` ((1.6)). -/
theorem mpNorm_le_of_lintegral {p Cm ξ : ℝ} (hp : 0 < p) (hξ : 0 ≤ ξ) {η : DistRd d → C(unitInterval, Rd d)}
    (h : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal (Cm * ξ ^ (2 * p / 3))) :
    PairExp.mpNorm p η ≤ (max Cm 0) ^ (1 / p) * ξ ^ ((2 : ℝ) / 3) := by
  have hC : 0 ≤ max Cm 0 := le_max_right _ _
  have hx : 0 ≤ ξ ^ (2 * p / 3) := Real.rpow_nonneg hξ _
  have ht : (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂(normLGFLaw d)).toReal ≤ max Cm 0 * ξ ^ (2 * p / 3) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC hx)
      (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)))
  unfold PairExp.mpNorm
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg ht (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hC hx, ← Real.rpow_mul hξ]
  congr 2
  field_simp

end Exp81

open Exp81

/-! ## (8.1) -/

/-- **(8.1) for a general radius and exponent**: for `0 < α < 1`, `R > 0` and every fixed `q ≥ 2` there are `ξ₃ > 0`
and `C ≥ 0` with `‖ρ(x, y) − |x − y| − ξ I_xy‖_{L^q} ≤ C δ² |x − y|^α` (`δ = ξ^{2/3}`) for `ξ ∈ (0, ξ₃]`, every
strong `D` at `ξ` and all `x, y ∈ B̄_R`. From Lemma 4.4 (4.9) and Theorem B. -/
theorem expansion81_gen (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (R : ℝ) (hR : 0 < R) :
    ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ x y : Rd d, x ∈ Metric.closedBall 0 R → y ∈ Metric.closedBall 0 R →
        eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
            (normLGFLaw d) ≤
          ENNReal.ofReal (C * (ξ ^ ((2 : ℝ) / 3)) ^ 2 * ‖x - y‖ ^ α) := by
  have hL : PairExp.RemainderLqStmt d :=
    remainder_Lq hd (euclid_good_event hd) (maxDev_moment_uniform hd)
  obtain ⟨C₀, hPE⟩ := pair_expansion hL hd hα hα1 R hR
  intro q hq
  obtain ⟨ξa, Cq, hξa, Hq⟩ := hPE q hq
  have hp : (0 : ℝ) < q / 2 := by linarith
  obtain ⟨Cm, ξm, hξm, -, Hm⟩ := theoremB_moment_normal hd h72 h74 (q / 2) hp
  obtain ⟨CB, ξB, hCB, hξB, hξB1, hξBc, HB⟩ := theoremB_exponent_aux hd h72 h74
  obtain ⟨sel, -, hsel⟩ := exists_measurable_geodFamily hd
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  set C₀' : ℝ := max C₀ 0 with hC₀'def
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  set Cq' : ℝ := max Cq 0 with hCq'def
  have hCq' : 0 ≤ Cq' := le_max_right _ _
  set Am : ℝ := (max Cm 0) ^ (1 / (q / 2)) with hAmdef
  have hAm : 0 ≤ Am := Real.rpow_nonneg (le_max_right _ _) _
  set Aω : ℝ := 49 + 2 * Real.sqrt CB with hAωdef
  have hAω : 0 ≤ Aω := by positivity
  set C : ℝ := C₀' * Real.sqrt q * Real.sqrt Am + Cq' * (Real.sqrt Aω + CB + 1) with hCdef
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg (mul_nonneg hC₀' (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg hCq' (add_nonneg (add_nonneg (Real.sqrt_nonneg _) hCB) zero_le_one))
  refine ⟨min (min ξa ξm) ξB, C, lt_min (lt_min hξa hξm) hξB, hC, ?_⟩
  intro ξ hξ D hD x y hx hy
  obtain ⟨hξ0, hξle⟩ := hξ
  have hξa' : ξ ≤ ξa := hξle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξm' : ξ ≤ ξm := hξle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξB' : ξ ≤ ξB := hξle.trans (min_le_right _ _)
  have hξ1 : ξ ≤ 1 := hξB'.trans hξB1
  have hsub : ξ ∈ subcritSet d := mem_subcritSet_of_le hd hξ0 hξB' hξBc
  -- the diagonal
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    have h0 : (fun g => (rho D g).1 (x, x) - ‖x - x‖ - ξ * segLenPairing g x x) = fun _ => (0 : ℝ) := by
      funext g; simp [ContMetric.apply_self, segLenPairing]
    rw [h0, eLpNorm_zero']
    exact bot_le
  -- the geodesic family
  set η : DistRd d → C(unitInterval, Rd d) := fun g => sel (D g).1 with hηdef
  have hη : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g) := by
    filter_upwards [hsel ξ hsub D hD (normLGFLaw d) id hid] with g hg
    exact hg.1
  -- Lemma 4.4 (4.9)
  refine (Hq ξ ⟨hξ0, hξa'⟩ D hD η hη x y hx hy hxy).1.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the scalar bounds from Theorem B
  have hm : PairExp.mpNorm (q / 2) η ≤ Am * ξ ^ ((2 : ℝ) / 3) :=
    mpNorm_le_of_lintegral hp hξ0.le (Hm ξ ⟨hξ0, hξm'⟩ D hD η hη)
  have hm' := xi_mul_sqrt_le hξ0 hAm hm
  obtain ⟨hlo, hhi⟩ := HB ξ ⟨hξ0, hξB'⟩ D hD
  have hℓ := abs_lam_le_of_bounds hCB hξ0 hξ1 hlo hhi
  have hω' := xi_mul_sqrt_le hξ0 hAω (omegaG_le hξ0 hξ1 hCB hℓ)
  have hξ2 : ξ ^ 2 ≤ ξ ^ ((4 : ℝ) / 3) := by
    rw [show ξ ^ 2 = ξ ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
  have hδ : (ξ ^ ((2 : ℝ) / 3)) ^ 2 = ξ ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  rw [hδ]
  have hr : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hX : 0 ≤ ξ ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hξ0.le _
  have hA : C₀ * Real.sqrt q * ξ * Real.sqrt (PairExp.mpNorm (q / 2) η) ≤
      C₀' * Real.sqrt q * Real.sqrt Am * ξ ^ ((4 : ℝ) / 3) := by
    have hpos : 0 ≤ ξ * Real.sqrt (PairExp.mpNorm (q / 2) η) := mul_nonneg hξ0.le (Real.sqrt_nonneg _)
    calc C₀ * Real.sqrt q * ξ * Real.sqrt (PairExp.mpNorm (q / 2) η)
        = C₀ * Real.sqrt q * (ξ * Real.sqrt (PairExp.mpNorm (q / 2) η)) := by ring
      _ ≤ C₀' * Real.sqrt q * (ξ * Real.sqrt (PairExp.mpNorm (q / 2) η)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) hpos
      _ ≤ C₀' * Real.sqrt q * (Real.sqrt Am * ξ ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hm' (mul_nonneg hC₀' (Real.sqrt_nonneg _))
      _ = C₀' * Real.sqrt q * Real.sqrt Am * ξ ^ ((4 : ℝ) / 3) := by ring
  have hB : Cq * (ξ * Real.sqrt (PairExp.omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2) ≤
      Cq' * (Real.sqrt Aω + CB + 1) * ξ ^ ((4 : ℝ) / 3) := by
    have hY : 0 ≤ ξ * Real.sqrt (PairExp.omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2 := by positivity
    calc Cq * (ξ * Real.sqrt (PairExp.omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2)
        ≤ Cq' * (ξ * Real.sqrt (PairExp.omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hY
      _ ≤ Cq' * (Real.sqrt Aω * ξ ^ ((4 : ℝ) / 3) + CB * ξ ^ ((4 : ℝ) / 3) + ξ ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCq'
      _ = Cq' * (Real.sqrt Aω + CB + 1) * ξ ^ ((4 : ℝ) / 3) := by ring
  have hCX : C * ξ ^ ((4 : ℝ) / 3) = C₀' * Real.sqrt q * Real.sqrt Am * ξ ^ ((4 : ℝ) / 3) +
      Cq' * (Real.sqrt Aω + CB + 1) * ξ ^ ((4 : ℝ) / 3) := by
    rw [hCdef]; ring
  calc ‖x - y‖ ^ α * (C₀ * Real.sqrt q * ξ * Real.sqrt (PairExp.mpNorm (q / 2) η) +
        Cq * (ξ * Real.sqrt (PairExp.omegaG d ξ) + |1 - ξ * distExp d ξ| + ξ ^ 2))
      ≤ ‖x - y‖ ^ α * (C * ξ ^ ((4 : ℝ) / 3)) := mul_le_mul_of_nonneg_left (by linarith) hr
    _ = C * ξ ^ ((4 : ℝ) / 3) * ‖x - y‖ ^ α := by ring

/-- **G2-P8a. G (8.1)** (G p. 23), for every `d ≥ 2`, from Proposition 7.2 (`Prop72Stmt d`) and Lemma 7.4
(`Lemma74Stmt d`) through Theorem B: with `δ = ξ^{2/3}`, for every fixed `q ≥ 2` there are `ξ₃ > 0` and `C_q ≥ 0`
such that for `ξ ∈ (0, ξ₃]`, every strong assignment `D` at `ξ` and all `x, y ∈ B̄₃`,
`‖ρ(x, y) − |x − y| − ξ I_xy‖_{L^q} ≤ C_q δ² |x − y|^{3/4}` (`I_xy = segLenPairing`, the length-weighted pairing). -/
theorem expansion81 (hd : 2 ≤ d) (h72 : Prop72Stmt d) (h74 : Lemma74Stmt d) :
    ∀ q : ℝ, 2 ≤ q → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ x y : Rd d, x ∈ Metric.closedBall 0 3 → y ∈ Metric.closedBall 0 3 →
        eLpNorm (fun g => (rho D g).1 (x, y) - ‖x - y‖ - ξ * segLenPairing g x y) (ENNReal.ofReal q)
            (normLGFLaw d) ≤
          ENNReal.ofReal (C * (ξ ^ ((2 : ℝ) / 3)) ^ 2 * ‖x - y‖ ^ ((3 : ℝ) / 4)) :=
  expansion81_gen hd h72 h74 (by norm_num) (by norm_num) 3 (by norm_num)

end SmallParameterAllDim.G
