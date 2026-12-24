import ChargeContinuity.B2Core

/-!
# `StB2`, part (b): the Hölder lower bound, from part (a)

Part (a) with `ε = 1` at all depths `k ≥ n + K₁`, and `|H_k| ≤ (√(2d)+1) k log 2` on the region (`StA2`(d), a constant which does not depend on the region): every path from `x` to distance `2^{-k}` has length `≥ θe^{-βk}`,
`β = 1 + max(Λ,0) log 2 + max(b,1)(√(2d)+1) log 2`. For `x ≠ y` take the first such depth with `2^{-k} ≤ |x-y| ∧ 1`; `b₁ = β/log 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open AllChargeCovariance (IsAdmissible)
open ChargeContinuity.Skel
open scoped ENNReal NNReal

namespace ChargeContinuity.B2
variable {d : ℕ} [NeZero d]

/-- part (a) of `Skel.StB2`, for fixed `pm`, `b`, `Λ` -/
def ExitSt (K : NoiseKernel d) (pm b Λ : ℝ) : Prop :=
  ∀ F : Set (Space d), Bornology.IsBounded F → ∃ (c C : ℝ) (Φ : ℝ → ℝ), 0 < c ∧ 0 < C ∧ A1.InT Φ ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k →
        Off P (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (g ω)).toExtMetric Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ →
          ENNReal.ofReal (θ * Real.exp (-ε * k) * uk S χ k t x ω) ≤ (D t (g ω)).toExtMetric.len Q v v'

theorem msh_eq_exp (k : ℕ) : msh k = Real.exp (-(k * Real.log 2)) := by
  rw [msh, ← mul_neg, ← Real.log_inv, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- the unit `u_k` is at least exponentially small in `k` -/
theorem unit_ge {χ t H Λ' b' A : ℝ} (k : ℕ) (hχ : |χ| ≤ Λ') (ht : 0 ≤ t) (htb : t ≤ b') (hH : |H| ≤ A * (k * Real.log 2)) :
    Real.exp (-(1 + Λ' * Real.log 2 + b' * A * Real.log 2) * k) ≤ Real.exp (-1 * k) * (msh k ^ χ * Real.exp (t * H)) := by
  rw [msh_eq_exp, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hk : 0 ≤ k * Real.log 2 := mul_nonneg k.cast_nonneg (Real.log_nonneg one_le_two)
  have h1 : k * Real.log 2 * χ ≤ k * Real.log 2 * Λ' := mul_le_mul_of_nonneg_left ((le_abs_self χ).trans hχ) hk
  have h2 : t * |H| ≤ b' * (A * (k * Real.log 2)) := mul_le_mul htb hH (abs_nonneg _) (ht.trans htb)
  have h3 : -(t * |H|) ≤ t * H := by have := mul_le_mul_of_nonneg_left (neg_abs_le H) ht; linarith
  linarith

/-- the failure probability of (a) is exponentially small for large `k` -/
theorem exists_level {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k → C * Real.exp (C * k - c * 1 ^ 2 * k ^ 2 / Real.log (k + 2)) ≤ C * Real.exp (-k) := by
  have h1 := (Real.isLittleO_log_id_atTop.bound (c := c / (2 * (C + 1))) (by positivity))
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨K₁, h⟩ := eventually_atTop.1 (h2.eventually h1)
  refine ⟨max K₁ 2, fun k hk => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
  have h3 := h k ((le_max_left _ _).trans hk)
  have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  rw [id, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  have h4 : (C + 1) * k ≤ c * 1 ^ 2 * k ^ 2 / Real.log (k + 2) := by
    rw [le_div_iff₀ hl]
    have h5 : (C + 1) * Real.log (k + 2) ≤ c * k := by nlinarith
    nlinarith
  linarith

/-- the comparison of the depth with the distance -/
theorem depth_num {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (hm1 : m ≤ 1) {n K₁ : ℕ} (hn : 1 ≤ n) {j : ℕ} (h : ∀ i < j, m < msh (n + K₁ + i)) :
    Real.exp (-(β * (K₁ + 1)) * n) * m ^ (β / Real.log 2) ≤ Real.exp (-β * ((n + K₁ + j : ℕ) : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : (0 : ℝ) ≤ K₁ := K₁.cast_nonneg
  rcases j with _ | j
  · refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.rpow_le_one hm.le hm1 (by positivity))).trans (Real.exp_le_exp.2 ?_)
    push_cast
    have : β * (K₁ * 1) ≤ β * (K₁ * n) := by gcongr
    linarith
  · have h1 : m ^ (β / Real.log 2) ≤ Real.exp (-β * ((n + K₁ + j : ℕ) : ℝ)) := by
      refine (Real.rpow_le_rpow hm.le (h j (Nat.lt_succ_self j)).le (by positivity)).trans (le_of_eq ?_)
      rw [msh_eq_exp, ← Real.exp_mul]; congr 1; field_simp
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have : β * 1 ≤ β * n := by gcongr
    have h3 : 0 ≤ β * (K₁ * n) := by positivity
    linarith

/-- **`StB2`(b)** from (a) -/
theorem hoelder (hd : 2 ≤ d) {K : NoiseKernel d} {pm b Λ : ℝ} (ha : ExitSt K pm b Λ) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ F : Set (Space d), Bornology.IsBounded F → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (T : Set ℝ) (θ : ℝ), IsPar K χ D b Λ T → 0 < θ → θ ≤ 1 → Low K D T θ pm →
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsXh S g → ∀ n : ℕ,
          Off P (C * Real.exp (-c * n)) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ y ∈ F, ENNReal.ofReal (θ * Real.exp (-C * n) * min ‖x - y‖ 1 ^ b₁) ≤ D t (g ω) (x, y) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set b' : ℝ := max b 1
  set Λ' : ℝ := max Λ 0
  set A : ℝ := √(2 * d) + 1 with hA
  have hb' : 0 < b' := one_pos.trans_le (le_max_right _ _)
  have hΛ' : 0 ≤ Λ' := le_max_right _ _
  have hA0 : 0 < A := by positivity
  set β : ℝ := 1 + Λ' * Real.log 2 + b' * A * Real.log 2 with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨β / Real.log 2, by positivity, fun F hF => ?_⟩
  obtain ⟨c, C, Φ, hc, hC, hΦ, h⟩ := ha F hF
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := A2.H_slope_tail K hF one_pos
  obtain ⟨K₀, hK₀⟩ := exists_level hc hC
  set K₁ : ℕ := max K₀ ⌈Φ (1 / 1)⌉₊
  set a : ℝ := min 1 c₂
  have ha0 : 0 < a := lt_min one_pos hc₂
  set q : ℝ := Real.exp (-a)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq' : 0 < 1 - q := by linarith
  refine ⟨a, max 1 (max (β * (K₁ + 1)) ((C + C₂) * (1 - q)⁻¹)), ha0, by positivity, fun χ D T θ hT hθ hθ1 hlow {Ω _ P} S g hg n => ?_⟩
  set C' : ℝ := max 1 (max (β * (K₁ + 1)) ((C + C₂) * (1 - q)⁻¹))
  have hC1 : 1 ≤ C' := le_max_left _ _
  have hC2 : β * (K₁ + 1) ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : (C + C₂) * (1 - q)⁻¹ ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have := S.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact off_of_one_le (by simpa using hC1) _
  have hadm : IsAdmissible (E := Space d) g P := by
    rcases hg with rfl | rfl
    · exact ST.isAdmissible_X S
    · exact ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  -- one depth
  have step : ∀ k : ℕ, K₁ ≤ k → Off P ((C + C₂) * Real.exp (-a * k)) fun ω => ∀ t ∈ T, ∀ x ∈ F, ∀ (Q : ℝ → Space d) (v v' : ℝ), IsPath (D t (g ω)).toExtMetric Q v v' → Q v = x → msh k ≤ ‖Q v' - x‖ →
      ENNReal.ofReal (θ * Real.exp (-β * k)) ≤ (D t (g ω)).toExtMetric.len Q v v' := fun k hk => by
    have s1 := (h χ D T θ hT hθ hθ1 hlow S g hg 1 k one_pos le_rfl ((Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hk)))).le (hK₀ k ((le_max_left _ _).trans hk))
    have s2 : Off P (C₂ * Real.exp (-c₂ * k)) fun ω => ∀ x ∈ F, |S.H 0 k x ω| ≤ A * (k * Real.log 2) := by
      refine le_trans (measure_mono fun ω hω => ?_) (h₂ S k)
      simp only [mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨x, hx, hω⟩ := hω
      exact ⟨x, hx, hω⟩
    refine ((s1.and s2 (by positivity) (by positivity)).le ?_).mono fun ω hω t ht x hx Q v v' hQ h0 h1 => (ENNReal.ofReal_le_ofReal ?_).trans (hω.1 t ht x hx Q v v' hQ h0 h1)
    · rw [add_mul]
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le)
      · have := mul_le_mul_of_nonneg_right (min_le_left 1 c₂) hk0
        linarith
      · have := mul_le_mul_of_nonneg_right (min_le_right 1 c₂) hk0
        linarith
    · rw [mul_assoc θ]
      exact mul_le_mul_of_nonneg_left (unit_ge k ((hT.chi t ht).trans (le_max_left _ _)) (hT.pos t ht).le ((hT.le t ht).trans (le_max_left _ _)) (hω.2 x hx)) hθ.le
  -- all depths
  have e : ∀ j : ℕ, (C + C₂) * Real.exp (-a * ((n + K₁ + j : ℕ) : ℝ)) = (C + C₂) * Real.exp (-a * ((n + K₁ : ℕ) : ℝ)) * q ^ j := fun j => by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hsum : HasSum (fun j : ℕ => (C + C₂) * Real.exp (-a * ((n + K₁ + j : ℕ) : ℝ))) ((C + C₂) * Real.exp (-a * ((n + K₁ : ℕ) : ℝ)) * (1 - q)⁻¹) := by
    simp only [e]; exact (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
  have all := Off.all (fun j : ℕ => step (n + K₁ + j) (by omega)) (fun j => by positivity) hsum.summable
  rw [hsum.tsum_eq] at all
  refine (all.le ?_).of_ae ?_
  · calc _ = (C + C₂) * (1 - q)⁻¹ * Real.exp (-a * ((n + K₁ : ℕ) : ℝ)) := by ring
      _ ≤ C' * Real.exp (-a * n) := by
        refine mul_le_mul hC3 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        push_cast
        have : 0 ≤ a * K₁ := by positivity
        linarith
  · filter_upwards [(ae_ball_iff hT.countable).2 fun t ht => (hT.fam t (hT.pos t ht)).length P g hadm] with ω hlen hω t ht x hx y hy
    rcases (le_min (norm_nonneg (x - y)) zero_le_one).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero]; exact bot_le
    refine le_of_not_gt fun hlt => ?_
    have hlt' : NonposCharge.intDist (D t (g ω)).toExtMetric univ x y < _ := (Tkt.intDist_univ (hlen t ht) x y).trans_lt hlt
    obtain ⟨Q, L, hQ, q0, q1, hL⟩ := Tkt.exists_arc_lt hlt'
    have hex : ∃ j : ℕ, msh (n + K₁ + j) ≤ min ‖x - y‖ 1 := by
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨j, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left j _)).trans hj.le⟩
    classical
    have hj := Nat.find_spec hex
    have hmin : ∀ i < Nat.find hex, min ‖x - y‖ 1 < msh (n + K₁ + i) := fun i hi => not_le.1 (Nat.find_min hex hi)
    have f1 := hω (Nat.find hex) t ht x hx Q 0 L (A7.isPath_of_arc hQ) q0 (by rw [q1]; exact (hj.trans (min_le_left _ _)).trans_eq (norm_sub_rev x y))
    rw [hQ.len] at f1
    refine (f1.trans_lt hL).not_ge (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc θ]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (depth_num hβ0 h0 (min_le_right _ _) hn hmin)) hθ.le
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg h0.le _)
    have := mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg (α := ℝ) n)
    linarith

end ChargeContinuity.B2
