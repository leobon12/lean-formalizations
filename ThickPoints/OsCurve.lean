import ThickPoints.SkelRT5
import ThickPoints.PfFinal
import ThickPoints.PgMain
import ThickPoints.PhTopology
import ThickPoints.LhMain
import ThickPoints.StatementCheckBall
import ThickPoints.StatementBCheckNoise

/-!
# D18b for one outcome

`exists_curve`: if the bands are good with slope `a` (`RT4.GoodBands`), then any two points of a connected open set `U` are joined in `U` by one curve with the lower bound of (9.1), for all `β ≥ 0` at once.

`bandCov_ge_poly` is the lower bound (7.9) for the potential at polynomial distance `K (k+2)^q 2^{-k}`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open PositiveQMetric
open scoped unitInterval
open ThickPoints.RT4 (disp GoodBands lowSlope lowCurveSlope)

namespace ThickPoints.Os

variable {d : ℕ}

theorem small_log_add_two : RT4.Small fun n : ℕ => Real.log ((n : ℝ) + 2) := by
  have h : Tendsto (fun x : ℝ => Real.log (x + 2) / x) atTop (𝓝 0) := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id))
    have h2 : (fun x : ℝ => x + 2) =O[atTop] fun x : ℝ => x := by
      refine Asymptotics.IsBigO.of_bound 3 ?_
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
    exact (h1.trans_isBigO h2).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

/-- **(7.9)**: the lower bound for the potential at distance `K (k+2)^q 2^{-k}`, for every band kernel. -/
theorem bandCov_ge_poly {k₀ : Space d → ℝ} (hK : IsBandKernel k₀) (K : ℝ) (q : ℕ) :
    ∃ e, RT4.Small e ∧ ∀ j : ℕ, ∀ k ≤ j, ∀ z v : Space d, ‖z - v‖ ≤ disp K q k → k * Real.log 2 - e j ≤ bandCov k₀ 0 j z v := by
  obtain ⟨M, hM0, hM⟩ := Lh.bandCov_ge hK zero_le_one
  have hl2 := Real.log_pos one_lt_two
  set A : ℝ := max K 1
  have hA : 1 ≤ A := le_max_right _ _
  refine ⟨fun j => q * Real.log ((j : ℝ) + 2) + (Real.log 2 + Real.log A + M), Pa.small_add (Pa.small_const_mul q small_log_add_two) (Pa.small_const _), fun j k hk z v hz => ?_⟩
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hx : 1 ≤ A * ((k : ℝ) + 2) ^ q := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hk2)
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hx one_lt_two
  have hlogm : ((m : ℝ) + 1) * Real.log 2 ≤ Real.log 2 + Real.log A + q * Real.log ((j : ℝ) + 2) := by
    have h1 := Real.log_le_log (by positivity) hm1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 : Real.log ((k : ℝ) + 2) ≤ Real.log ((j : ℝ) + 2) := Real.log_le_log (by positivity) (by have : (k : ℝ) ≤ j := by exact_mod_cast hk
                                                                                                     linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  rcases Nat.lt_or_ge k (m + 1) with h | h
  · have h1 : (k : ℝ) ≤ m + 1 := by exact_mod_cast h.le
    have h2 := mul_le_mul_of_nonneg_right h1 hl2.le
    have h3 := Lh.bandCov_nonneg hK j z v
    linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : ‖z - v‖ ≤ 1 * (2 : ℝ)⁻¹ ^ i := by
      refine hz.trans ?_
      rw [disp, pow_add (2 : ℝ)⁻¹, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)).trans hm2.le
    have h2 := hM j v z i (by omega) h1
    rw [bandTime] at h2
    push_cast
    linarith

/-- The two words for the lower slope along a curve agree, for continuous functions. -/
theorem bandCurveSlope_eq {F : ℕ → Space d → ℝ} (hF : ∀ n, Continuous (F n)) (P : Curve d) : bandCurveSlope F P = lowCurveSlope F P := by
  unfold bandCurveSlope lowCurveSlope
  congr 1
  funext n
  have h0 : 0 ≤ bandTime n := Lh.bandTime_nonneg n
  obtain ⟨t, ht⟩ := ST.exists_height_eq (hF n) P
  refine le_antisymm (le_iInf fun s => EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right (ST.height_le (hF n) P s) h0)) ((iInf_le _ t).trans ?_)
  rw [ht]; rfl

/-- **D18b for one outcome.** -/
theorem exists_curve (hd : 1 ≤ d) {H : ℕ → Space d → ℝ} {a : ℝ} (h : GoodBands H a) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ γ ∈ pathsBetween {x} {y} U, (∀ t ∈ Ioo (0 : I) 1, (a : EReal) ≤ bandSlope H (γ t)) ∧ ∀ β : ℝ, 0 ≤ β →
      min (a : EReal) (min (bandSlope H x + β) (bandSlope H y + β)) ≤ bandCurveSlope (fun j z => H j z + β * insertion j x y z) γ := by
  obtain ⟨γ, h0, h1, hγU, hγ⟩ := (Ph.main_P7a hd).1 _ (Pf.main_P5 H a h) U hU hUc x hx y hy
  have hB := ST.isBandKernel_ballKernel (d := d)
  obtain ⟨hin, -, hV⟩ := Pg.main_P6 H a γ hγ
  refine ⟨γ, ⟨h0, h1, hγU⟩, hin, fun β hβ => ?_⟩
  have hc : ∀ j, Continuous fun z => H j z + β * insertion j x y z := fun j => (h.cont j).add (continuous_const.mul (ST2.continuous_insertion j x y))
  rw [bandCurveSlope_eq hc]
  have h2 := hV (fun j z => insertion j x y z) (fun j z => add_nonneg (Lh.bandCov_nonneg hB j z x) (Lh.bandCov_nonneg hB j z y)) (fun K q => ?_) β hβ
  · rw [h0, h1] at h2
    exact h2
  · obtain ⟨e, he, h3⟩ := bandCov_ge_poly hB K q
    refine ⟨e, he, fun j k hk z v hv hz => ?_⟩
    have h4 := h3 j k hk z v hz
    rw [h0, h1] at hv
    rcases hv with rfl | rfl
    · exact h4.trans (le_add_of_nonneg_right (Lh.bandCov_nonneg hB j z y))
    · exact h4.trans (le_add_of_nonneg_left (Lh.bandCov_nonneg hB j z x))

end ThickPoints.Os
