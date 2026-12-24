import ChargeContinuity.SkelB

/-!
# `StB5`, part 4: the coarse fields

* `Pr c C ε k = C exp(Ck - cε²k²/log(k+2))`, the form of all failure probabilities.
* `good_tail`: off such a probability the oscillations of `H_k`, `H_{k+1}`, the field `G` and the band `H_{k,k+1}` are at most `κεk` on the region.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B5
open Skel

/-- the failure probabilities -/
def Pr (c C ε : ℝ) (k : ℕ) : ℝ := C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))

theorem half_le_log (k : ℕ) : 1 / 2 ≤ Real.log ((k : ℝ) + 2) :=
  (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))

theorem pr_nonneg {c C ε : ℝ} (hC : 0 ≤ C) (k : ℕ) : 0 ≤ Pr c C ε k := mul_nonneg hC (Real.exp_pos _).le

theorem pr_eq (c C ε : ℝ) (k : ℕ) : Pr c C ε k = C * Real.exp (C * k - c * (ε ^ 2 * k ^ 2 / Real.log (k + 2))) := by unfold Pr; congr 3; ring

theorem pr_mono {c c' C C' ε : ℝ} (hc : c' ≤ c) (hC : C ≤ C') (hC' : 0 ≤ C') (k : ℕ) : Pr c C ε k ≤ Pr c' C' ε k := by
  rw [pr_eq, pr_eq]
  have h0 : 0 ≤ ε ^ 2 * (k : ℝ) ^ 2 / Real.log (k + 2) := div_nonneg (by positivity) (by linarith [half_le_log k])
  refine mul_le_mul hC (Real.exp_le_exp.2 (sub_le_sub (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right hc h0))) (Real.exp_pos _).le hC'

theorem pr_add {c c' C C' ε : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (k : ℕ) : Pr c C ε k + Pr c' C' ε k ≤ Pr (min c c') (C + C') ε k := by
  have h0 : 0 ≤ ε ^ 2 * (k : ℝ) ^ 2 / Real.log (k + 2) := div_nonneg (by positivity) (by linarith [half_le_log k])
  rw [pr_eq, pr_eq, pr_eq, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right (min_le_left _ _) h0))) hC)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right (min_le_right _ _) h0))) hC')

/-- a bound of another form is of this form -/
theorem le_pr {c C C₁ a X ε : ℝ} {k : ℕ} (hC₁ : 0 ≤ C₁) (hC : C₁ * Real.exp a ≤ C) (hC' : C₁ ≤ C) (hX : c * (ε ^ 2 * k ^ 2 / Real.log (k + 2)) ≤ X) : C₁ * Real.exp (C₁ * k + a - X) ≤ Pr c C ε k := by
  rw [pr_eq, show C₁ * k + a - X = a + (C₁ * k - X) by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul hC (Real.exp_le_exp.2 (sub_le_sub (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)) hX)) (Real.exp_pos _).le (hC₁.trans hC')

theorem div_log_le (Y : ℝ) (hY : 0 ≤ Y) (k : ℕ) : Y / Real.log (k + 2) ≤ 2 * Y := by
  rw [div_le_iff₀ (by linarith [half_le_log k])]
  nlinarith [half_le_log k]

theorem log_succ_le (k : ℕ) : Real.log (((k + 1 : ℕ) : ℝ) + 2) ≤ 2 * Real.log (k + 2) := by
  have hk := Nat.cast_nonneg (α := ℝ) k
  rw [← Real.log_rpow (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact Real.log_le_log (by positivity) (by push_cast; nlinarith)

theorem sq_msh_le (k : ℕ) : ((k : ℝ) + 1) ^ 2 * msh k ≤ 4 := by
  have h : ((k : ℝ) + 1) ^ 2 ≤ 4 * 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · rcases Nat.lt_or_ge n 2 with h2 | h2
        · obtain rfl : n = 1 := by omega
          norm_num
        · have : (2 : ℝ) ≤ n := by exact_mod_cast h2
          rw [pow_succ (2 : ℝ) n]; push_cast; nlinarith
  rw [msh, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the oscillation of `H_m` is at most `u` -/
def Osc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (F : Set (Space d)) (L u : ℝ) (m : ℕ) (ω : Ω) : Prop :=
  ∀ x ∈ F, ∀ y : Space d, ‖x - y‖ ≤ 2 * L * ((m : ℝ) + 1) ^ 2 * 2⁻¹ ^ m → |S.H 0 m x ω - S.H 0 m y ω| ≤ u

theorem osc_tail (K : NoiseKernel d) (hd : 2 ≤ d) {F : Set (Space d)} (hF : Bornology.IsBounded F) (L : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ) (u : ℝ), 0 ≤ u →
    Off P (C * Real.exp (C * m - c * u ^ 2 / Real.log (m + 2))) (Osc S F L u m) := by
  obtain ⟨c, C, hc, hC, h⟩ := A2.H_osc_tail K hd (pinA d) hF (Polynomial.C (2 * L) * (Polynomial.X + 1) ^ 2)
  refine ⟨c, C, hc, hC, fun S m u hu => (measure_mono fun ω hω => ?_).trans (h S m u hu)⟩
  simp only [mem_ofPred_eq, Osc, not_forall, not_le] at hω
  obtain ⟨x, hx, y, hxy, hlt⟩ := hω
  exact ⟨x, hx, y, by simpa using hxy, hlt.trans_le (le_add_of_nonneg_right (abs_nonneg _))⟩

/-- the four bounds for the coarse fields -/
structure Good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R₀ L u : ℝ) (k : ℕ) (ω : Ω) : Prop where
  osc : Osc S (Metric.closedBall 0 R₀) L u k ω
  osc' : Osc S (Metric.closedBall 0 R₀) L u (k + 1) ω
  coarse : ∀ x ∈ Metric.closedBall (0 : Space d) (R₀ + L * 4), |S.G ω x| ≤ u
  band : ∀ x ∈ Metric.closedBall (0 : Space d) R₀, |S.H k (k + (1 : ℕ)) x ω| ≤ u

theorem good_tail (K : NoiseKernel d) (hd : 2 ≤ d) (R₀ L κ : ℝ) (hκ0 : 0 < κ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ε : ℝ) (k : ℕ), 0 < ε →
    Off P (Pr c C ε k) (Good S R₀ L (κ * (ε * k)) k) := by
  have bB : ∀ r : ℝ, Bornology.IsBounded (Metric.closedBall (0 : Space d) r) := fun r => Metric.isBounded_closedBall
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := osc_tail K hd (bB R₀) L
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := A2.G_tail K hd (bB (R₀ + L * 4))
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := A2.band_cells_tail K (bB R₀)
  have n1 : 0 ≤ C₁ * Real.exp C₁ + C₁ := by positivity
  have n2 : 0 ≤ C₃ + C₃ * Real.exp C₃ := by positivity
  refine ⟨min (min (c₁ * κ ^ 2) (c₁ * κ ^ 2 / 2)) (min (c₂ * κ ^ 2 / 2) (c₃ * κ ^ 2 / 4)), (C₁ + (C₁ * Real.exp C₁ + C₁)) + (C₂ + (C₃ + C₃ * Real.exp C₃)), by positivity, by positivity, ?_⟩
  intro Ω _ P S ε k hε
  set u := κ * (ε * k) with hu
  have hu0 : 0 ≤ u := by positivity
  set Y := ε ^ 2 * (k : ℝ) ^ 2 / Real.log (k + 2) with hY
  have hlog : 0 < Real.log ((k : ℝ) + 2) := by linarith [half_le_log k]
  have hY2 : Y ≤ 2 * (ε ^ 2 * (k : ℝ) ^ 2) := div_log_le _ (by positivity) k
  have hu2 : u ^ 2 = κ ^ 2 * (ε ^ 2 * (k : ℝ) ^ 2) := by rw [hu]; ring
  have e1 : Off P (Pr (c₁ * κ ^ 2) C₁ ε k) (Osc S (Metric.closedBall 0 R₀) L u k) := by
    refine (h₁ S k u hu0).le (le_of_eq ?_)
    rw [pr_eq, hu2]; congr 3; ring
  have e2 : Off P (Pr (c₁ * κ ^ 2 / 2) (C₁ * Real.exp C₁ + C₁) ε k) (Osc S (Metric.closedBall 0 R₀) L u (k + 1)) := by
    refine (h₁ S (k + 1) u hu0).le ?_
    have h := le_pr (c := c₁ * κ ^ 2 / 2) (C := C₁ * Real.exp C₁ + C₁) (a := C₁) (ε := ε) (k := k) (X := c₁ * u ^ 2 / Real.log (((k + 1 : ℕ) : ℝ) + 2)) hC₁.le (by linarith) (by linarith [(by positivity : 0 < C₁ * Real.exp C₁)]) ?_
    · refine le_trans (le_of_eq ?_) h; congr 3; push_cast; ring
    · rw [hu2]
      calc c₁ * κ ^ 2 / 2 * (ε ^ 2 * (k : ℝ) ^ 2 / Real.log (k + 2)) = c₁ * (κ ^ 2 * (ε ^ 2 * (k : ℝ) ^ 2)) / (2 * Real.log (k + 2)) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith [half_le_log (k + 1)]) (log_succ_le k)
  have e3 : Off P (Pr (c₂ * κ ^ 2 / 2) C₂ ε k) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) (R₀ + L * 4), |S.G ω x| ≤ u := by
    refine (measure_mono fun ω (hω : ¬ _) => ?_).trans ((h₂ S u hu0).trans (ENNReal.ofReal_le_ofReal ?_))
    · push Not at hω; exact hω
    · rw [pr_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le
      rw [hu2]
      have := mul_le_mul_of_nonneg_left hY2 (by positivity : 0 ≤ c₂ * κ ^ 2 / 2)
      linarith [(by positivity : 0 ≤ C₂ * (k : ℝ))]
  have e4 : Off P (Pr (c₃ * κ ^ 2 / 4) (C₃ + C₃ * Real.exp C₃) ε k) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R₀, |S.H k (k + (1 : ℕ)) x ω| ≤ u := by
    refine (measure_mono fun ω (hω : ¬ _) => ?_).trans ((h₃ S k 1 u hu0).trans (ENNReal.ofReal_le_ofReal ?_))
    · push Not at hω; exact hω
    · have h := le_pr (c := c₃ * κ ^ 2 / 4) (C := C₃ + C₃ * Real.exp C₃) (a := C₃) (ε := ε) (k := k) (X := c₃ * u ^ 2 / 2) hC₃.le (by linarith) (by linarith [(by positivity : 0 < C₃ * Real.exp C₃)]) ?_
      · refine le_trans (le_of_eq ?_) h; congr 3
        · push_cast; ring
        · norm_num
      · rw [hu2]
        have := mul_le_mul_of_nonneg_left hY2 (by positivity : 0 ≤ c₃ * κ ^ 2 / 4)
        linarith
  have h12 := (e1.and e2 (pr_nonneg hC₁.le k) (pr_nonneg n1 k)).le (pr_add hC₁.le n1 k)
  have h34 := (e3.and e4 (pr_nonneg hC₂.le k) (pr_nonneg n2 k)).le (pr_add hC₂.le n2 k)
  exact ((h12.and h34 (pr_nonneg (by positivity) k) (pr_nonneg (by positivity) k)).le (pr_add (by positivity) (by positivity) k)).mono fun ω h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

end ChargeContinuity.B5
