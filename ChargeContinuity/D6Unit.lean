import ChargeContinuity.SkelD2
import ChargeContinuity.P5
import ChargeContinuity.P3
import ChargeContinuity.P2Loc

/-!
# `StD6`: the local units at all points at once, (4.6)

* `restrictionSigma_nf`: a change of the pin does not change the events modulo constants.
* `pin_zero_tail`: the averages of the working field at the radius `1`, at all points of a bounded set.
* `pin_sums`: the sums of the steps of `m_{z_j(x),r_j}`, `1 ≤ j ≤ 2n`, at all points of a ball, with a constant `C₆` which does not depend on the pin of the field or on the ball.
* `units_det`: the same for the units `s_j`, deterministic.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open AllChargeCovariance (IsWholeSpaceField)
open HigherDimLQGMetric (affineComp ann TestRd0)
open ChargeContinuity.Skel
open Lvl (rad)
open scoped ENNReal

namespace ChargeContinuity.D6
variable {d : ℕ}

theorem pinF_zero_one (η : PinDensity (Space d)) (g : Distr d) : pinF η g 0 1 = addF g fun _ => -(g η.toFun) := by
  rw [pinF, P5.affineComp_one_zero]; rfl

/-- a density pin moves the averages by a constant -/
theorem pinM_pinF (η η' : PinDensity (Space d)) (g : Distr d) (z : Space d) {r : ℝ} (hr : 0 < r) : pinM η (pinF η' g 0 1) z r = pinM η g z r - g η'.toFun := by
  rw [pinF_zero_one, pinM, Nrm.affineComp_addC hr, Pin.addF_const_apply]; rfl

section
variable [NeZero d] {K : NoiseKernel d}

theorem isField_nf (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) : IsWholeSpaceField (nf S ν) P := by
  have h : IsWholeSpaceField S.h P := (A2.isSpherePinnedField_h hd S).field
  cases ν with
  | sph => exact h
  | pin η => exact (P3.isPinnedField_pinF η h 0 one_pos).field

/-- the events modulo constants are the same for every pin -/
theorem restrictionSigma_nf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) (U : Set (Space d)) : restrictionSigma (nf S ν) U = restrictionSigma S.h U := by
  cases ν with
  | sph => rfl
  | pin η =>
    have h : ∀ (ω : Ω) (φ : TestRd0 d), nf S (.pin η) ω φ.1 = S.h ω φ.1 := fun ω φ => by
      change pinF η (S.h ω) 0 1 φ.1 = _
      rw [pinF_zero_one]
      change HigherDimLQGMetric.addConst (S.h ω) (-(S.h ω η.toFun)) φ.1 = _
      have h0 : ∫ z, φ.1 z = 0 := φ.2
      rw [HigherDimLQGMetric.addConst_apply, h0, mul_zero, add_zero]
    have h2 : (fun ω (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => nf S (.pin η) ω φ.1.1) = fun ω (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => S.h ω φ.1.1 := funext fun ω => funext fun φ => h ω φ.1
    change MeasurableSpace.comap (fun ω (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => nf S (.pin η) ω φ.1.1) _ = MeasurableSpace.comap (fun ω (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => S.h ω φ.1.1) _
    rw [h2]

/-- the averages of `h` at the radius `1`, uniformly on a bounded set -/
theorem avg_zero_tail (hd : 2 ≤ d) (K : NoiseKernel d) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (u : ℝ), 0 ≤ u → Off P (C * Real.exp (-(2 * u))) fun ω => ∀ z ∈ F, |pinM φ (S.h ω) z 1| ≤ u := by
  obtain ⟨c, C, hc, hC, h⟩ := A2.H_osc_tail K hd φ hF 0
  refine ⟨C * Real.exp (1 / c), by positivity, fun {Ω _ P} S u hu => ?_⟩
  refine (measure_mono fun ω hω => ?_).trans ((h S 0 u hu).trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨z, hz, h1⟩ := hω
    refine ⟨z, hz, z, by simp, ?_⟩
    have h2 := P2.pinM_msh (by omega : 0 < d) φ (S.h ω) z 0
    rw [msh_zero] at h2
    have h3 : S.H 0 0 z ω = 0 := S.band_self _ _ ω
    rw [Nat.cast_zero, h3, sub_self, abs_zero, zero_add, sub_zero, ← h2]; exact h1
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have hl : 0 < Real.log (((0 : ℕ) : ℝ) + 2) := by rw [Nat.cast_zero, zero_add]; exact Real.log_pos one_lt_two
    have hl1 : Real.log (((0 : ℕ) : ℝ) + 2) ≤ 1 := by rw [Nat.cast_zero, zero_add]; linarith [Real.log_two_lt_d9]
    have h1 : c * u ^ 2 ≤ c * u ^ 2 / Real.log (((0 : ℕ) : ℝ) + 2) := by rw [le_div_iff₀ hl]; exact mul_le_of_le_one_right (by positivity) hl1
    have h2 : 2 * u ≤ c * u ^ 2 + 1 / c := by
      have e : c * u ^ 2 + 1 / c - 2 * u = (c * u - 1) ^ 2 / c := by field_simp; ring
      have : 0 ≤ (c * u - 1) ^ 2 / c := by positivity
      linarith
    rw [Nat.cast_zero, mul_zero, zero_sub] at *
    linarith

/-- the averages of the working field at the radius `1` -/
theorem pin_zero_tail (hd : 2 ≤ d) (K : NoiseKernel d) (ν : Nm d) {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (u : ℝ), 0 ≤ u → Off P (C * Real.exp (-u)) fun ω => ∀ z ∈ F, |pinM (pinA d) (nf S ν ω) z 1| ≤ u := by
  obtain ⟨C, hC, h⟩ := avg_zero_tail hd K (pinA d) hF
  cases ν with
  | sph => exact ⟨C, hC, fun S u hu => (h S u hu).le (by gcongr; linarith)⟩
  | pin η =>
    obtain ⟨C', hC', h'⟩ := avg_zero_tail hd K η (F := {0}) Bornology.isBounded_singleton
    refine ⟨C + C', by positivity, fun S u hu => ?_⟩
    have h1 := (h S (u / 2) (by positivity)).and (h' S (u / 2) (by positivity)) (by positivity) (by positivity)
    refine (h1.mono fun ω hω z hz => ?_).le (le_of_eq ?_)
    · have h2 := hω.1 z hz
      have h3 := hω.2 0 rfl
      rw [pinM, P5.affineComp_one_zero] at h3
      change |pinM (pinA d) (pinF η (S.h ω) 0 1) z 1| ≤ u
      rw [pinM_pinF _ _ _ _ one_pos]
      exact (abs_sub _ _).trans (by linarith)
    · rw [show 2 * (u / 2) = u by ring]; ring

/-- **(4.6)**: `C₆` does not depend on the pin of the field or on the region -/
theorem pin_sums (hd : 2 ≤ d) (K : NoiseKernel d) {w A : ℝ} (hw : 0 < w) (hA : 1 < A) : ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ (ν : Nm d) (ρ : ℝ), 0 ≤ ρ → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ), Off P (C * Real.exp (-n)) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) ρ,
      |pinM (pinA d) (nf S ν ω) (ctr w A n 0 x) (rad A 0)| ≤ n ∧
      ∑ j ∈ Finset.Icc 1 (2 * n), |pinM (pinA d) (nf S ν ω) (ctr w A n j x) (rad A j) - pinM (pinA d) (nf S ν ω) (ctr w A n (j - 1) x) (rad A (j - 1))| ≤ C₆ * n := by
  have hA0 : 0 < A := by linarith
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA.le
  obtain ⟨C₆, hC₆, h⟩ := Sep.pin_sum_all_points (d := d) (by omega) (pinA d).toFun hA hw (d * Real.log A + 1)
  refine ⟨2 * C₆ + 1, by positivity, fun ν ρ hρ => ?_⟩
  obtain ⟨C, hC, h⟩ := h ρ hρ
  obtain ⟨C', hC', h'⟩ := pin_zero_tail hd K ν (F := Metric.closedBall 0 (ρ + d * w)) Metric.isBounded_closedBall
  refine ⟨C' + 2 ^ d * C, by positivity, fun {Ω _ P} S n => ?_⟩
  have := S.isProbabilityMeasure
  have hf := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).1 (isField_nf hd S ν)
  have h1 := h hf 1 (2 * n)
  have hcard : ((Finset.Icc (1 : ℤ) (2 * n)).card : ℝ) = 2 * n := by rw [Int.card_Icc, show ((2 * n : ℤ) + 1 - 1).toNat = 2 * n by omega]; push_cast; ring
  have h2 : Off P (2 ^ d * C * Real.exp (-n)) fun ω => ∀ x : Space d, ‖x‖ ≤ ρ → ∑ j ∈ Finset.Icc (1 : ℤ) (2 * n), |Sep.pinStep (pinA d).toFun A (fun j => Sep.site w A (2 * n) j x) (nf S ν ω) j| ≤ (2 * C₆ + 1) * n := by
    refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, h3⟩ := hω
      refine ⟨x, hx, ?_⟩
      rw [hcard]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · rw [hcard]
      have e : A ^ (2 * (n : ℤ)) = Real.exp (2 * n * Real.log A) := by rw [← Real.rpow_intCast, Real.rpow_def_of_pos hA0]; congr 1; push_cast; ring
      have h3 : (1 + A ^ (2 * (n : ℤ))) ^ d ≤ 2 ^ d * Real.exp (2 * d * Real.log A * n) := by
        have h4 : 1 ≤ A ^ (2 * (n : ℤ)) := one_le_zpow₀ hA.le (by omega)
        calc (1 + A ^ (2 * (n : ℤ))) ^ d ≤ (2 * A ^ (2 * (n : ℤ))) ^ d := by gcongr; linarith
          _ = _ := by rw [mul_pow, e, ← Real.exp_nat_mul]; congr 2; ring
      calc _ ≤ C * (2 ^ d * Real.exp (2 * d * Real.log A * n)) * Real.exp (-((d * Real.log A + 1) * (2 * n))) := by gcongr
        _ = 2 ^ d * C * Real.exp (-(2 * n)) := by rw [mul_comm (2 ^ d : ℝ) (Real.exp _), ← mul_assoc, mul_assoc _ (2 ^ d : ℝ), mul_comm (2 ^ d : ℝ) (Real.exp _), ← mul_assoc, mul_assoc C, ← Real.exp_add]; ring_nf
        _ ≤ _ := by gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (((h' S n (Nat.cast_nonneg n)).and h2 (by positivity) (by positivity)).mono fun ω hω x hx => ⟨?_, ?_⟩).le (le_of_eq (by ring))
  · have h3 : ‖ctr w A n 0 x - x‖ ≤ d * w * rad A 0 := Sep.norm_site_sub_le hw hA.le (by push_cast; omega) x
    have e : rad A 0 = 1 := by simp [Lvl.rad]
    rw [e] at h3 ⊢
    refine hω.1 _ (mem_closedBall_zero_iff.2 ?_)
    have h4 := norm_le_norm_add_norm_sub' (ctr w A n 0 x) x
    have h5 := mem_closedBall_zero_iff.1 hx
    linarith
  · refine le_trans (le_of_eq ?_) (hω.2 x (mem_closedBall_zero_iff.1 hx))
    refine Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ)) (fun j hj => ?_) (fun i _ j _ hij => Int.ofNat_inj.1 hij) (fun j hj => ?_) fun j hj => ?_
    · have := Finset.mem_Icc.1 hj; exact Finset.mem_Icc.2 (by omega)
    · have := Finset.mem_Icc.1 hj; exact ⟨j.toNat, Finset.mem_Icc.2 (by omega), by omega⟩
    · have h3 := (Finset.mem_Icc.1 hj).1
      have e : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      simp only [Sep.pinStep, pinM, ctr, Lvl.rad, e]
      push_cast; rfl

end

/-- **The units from the averages**, one point: `C₇ = 2Λ log A + b(C₆ + 1)` -/
theorem units_det {χ : ℝ → ℝ} {t b Λ C₆ A : ℝ} {g : Distr d} {n : ℕ} {z : ℕ → Space d} (hA : 1 < A) (ht : 0 < t) (htb : t ≤ b) (hΛ : |χ t| ≤ Λ) (h0 : |pinM (pinA d) g (z 0) (rad A 0)| ≤ n)
    (h : ∑ j ∈ Finset.Icc 1 (2 * n), |pinM (pinA d) g (z j) (rad A j) - pinM (pinA d) g (z (j - 1)) (rad A (j - 1))| ≤ C₆ * n) :
    ∑ j ∈ Finset.Icc 2 (2 * n), |Real.log (unitS (pinA d) χ t g (z j) (rad A j) / unitS (pinA d) χ t g (z (j - 1)) (rad A (j - 1)))| ≤ (2 * Λ * Real.log A + b * (C₆ + 1)) * n ∧
      ∀ i ∈ Finset.Icc n (2 * n), Real.exp (-((2 * Λ * Real.log A + b * (C₆ + 1)) * n)) ≤ unitS (pinA d) χ t g (z i) (rad A i) ∧ unitS (pinA d) χ t g (z i) (rad A i) ≤ Real.exp ((2 * Λ * Real.log A + b * (C₆ + 1)) * n) := by
  have hA0 : 0 < A := by linarith
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA.le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  have hb : 0 ≤ b := ht.le.trans htb
  set M : ℕ → ℝ := fun j => pinM (pinA d) g (z j) (rad A j) with hM
  have hC : 0 ≤ C₆ * n := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h
  constructor
  · have h1 : ∀ j ∈ Finset.Icc 2 (2 * n), |Real.log (unitS (pinA d) χ t g (z j) (rad A j) / unitS (pinA d) χ t g (z (j - 1)) (rad A (j - 1)))| ≤ Λ * Real.log A + b * |M j - M (j - 1)| := fun j hj => by
      have hj1 := (Finset.mem_Icc.1 hj).1
      have e : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [P5.unitS_eq χ t g (z j) hA0, P5.unitS_eq χ t g (z (j - 1)) hA0, ← Real.exp_sub, Real.log_exp, e]
      have e2 : t * pinM (pinA d) g (z j) (rad A j) - χ t * (j * Real.log A) - (t * pinM (pinA d) g (z (j - 1)) (rad A (j - 1)) - χ t * ((j - 1) * Real.log A)) = t * (M j - M (j - 1)) - χ t * Real.log A := by simp only [hM]; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hl, add_comm]
      gcongr
    have h2 : ∑ j ∈ Finset.Icc 2 (2 * n), |M j - M (j - 1)| ≤ C₆ * n := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by norm_num) le_rfl) fun _ _ _ => abs_nonneg _).trans h
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h3 : ((Finset.Icc 2 (2 * n)).card : ℝ) ≤ 2 * n := by exact_mod_cast (show (Finset.Icc 2 (2 * n)).card ≤ 2 * n by rw [Nat.card_Icc]; omega)
    have h4 : ((Finset.Icc 2 (2 * n)).card : ℝ) * (Λ * Real.log A) ≤ 2 * n * (Λ * Real.log A) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h2 hb
    nlinarith [mul_nonneg hb hn]
  · intro i hi
    have hi2 := (Finset.mem_Icc.1 hi).2
    have h1 : |M i - M 0| ≤ C₆ * n := by
      have h2 : ∀ k : ℕ, |M k - M 0| ≤ ∑ j ∈ Finset.Icc 1 k, |M j - M (j - 1)| := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
          have := abs_sub_le (M (k + 1)) (M k) (M 0)
          linarith
      exact ((h2 i).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hi2) fun _ _ _ => abs_nonneg _)).trans h
    have h3 : |M i| ≤ (C₆ + 1) * n := by
      have h4 := abs_sub_abs_le_abs_sub (M i) (M 0)
      have h5 : |M 0| ≤ n := h0
      linarith
    have hin : (i : ℝ) ≤ 2 * n := by exact_mod_cast hi2
    have h6 : |t * M i - χ t * (i * Real.log A)| ≤ (2 * Λ * Real.log A + b * (C₆ + 1)) * n := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) * Real.log A)]
      calc t * |M i| + |χ t| * (i * Real.log A) ≤ b * ((C₆ + 1) * n) + Λ * (2 * n * Real.log A) := by gcongr
        _ = _ := by ring
    rw [P5.unitS_eq χ t g (z i) hA0]
    exact ⟨Real.exp_le_exp.2 (abs_le.1 h6).1, Real.exp_le_exp.2 (abs_le.1 h6).2⟩

end ChargeContinuity.D6
