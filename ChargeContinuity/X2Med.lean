import ChargeContinuity.B7
import ChargeContinuity.CanNoAssign

/-!
# `StX2`, step (2): the crossing `T(D_t^h)` of (N) in the units of Section 2, with bounds which are uniform in the parameter

* `shellCrossing_le`: `T(D) ≤ D(x,y)` for `x` in `C_ρ` and `y` outside `C_{2ρ}`.
* `low`: off probability `1/4`, `T(D_t^h) ≥ L`; `L` depends on the bounds for `t`, `χ(t)` only (`StB2`(b)).
* `upp`: off probability `1/4`, `T(D_t^h) ≤ M`; `M` depends on the bounds for `t`, `χ(t)`, `R_t` only (a chain of links of `StB5` at one fixed depth).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.X2

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

theorem shellCrossing_le (D : LSCMetric (Space d)) (hL : D.toExtMetric.IsLength)
    (hc : ∀ (γ : ℝ → Space d) (a b : ℝ), D.toExtMetric.IsCurve γ a b → D.toExtMetric.len γ a b ≠ ∞ → ContinuousOn γ (Icc a b))
    {x y : Space d} (hx : x ∈ cube d (rho d)) (hy : y ∉ cube d (2 * rho d)) : shellCrossing D ≤ D (x, y) := by
  refine le_of_forall_gt fun c h => ?_
  have hr := ST.rho_pos (d := d)
  have h1 : D.toExtMetric.internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) < c := by rw [D.toExtMetric.internal_univ hL]; exact h
  rw [D.toExtMetric.internal_eq_iInf_len] at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, a, b, hγ, -, ha, hb, hlen⟩ := h1
  have hcont := hc γ a b hγ (hlen.trans_le le_top).ne
  obtain ⟨z, ⟨s, hs, rfl⟩, hz⟩ : (γ '' Icc a b ∩ frontier (cube d (2 * rho d))).Nonempty := by
    refine CanNo.meets_frontier (ST.isClosed_cube _) (isPreconnected_Icc.image γ hcont) ⟨x, ⟨a, left_mem_Icc.2 hγ.1, ha⟩, fun i => ?_⟩ ⟨y, ⟨b, right_mem_Icc.2 hγ.1, hb⟩, hy⟩
    linarith [hx i]
  calc shellCrossing D ≤ D (x, γ s) := (iInf₂_le x hx).trans (iInf₂_le _ hz)
    _ = D.toExtMetric (γ a, γ s) := by rw [ha]; rfl
    _ ≤ D.toExtMetric.len γ a s := D.toExtMetric.le_len γ hs.1
    _ ≤ D.toExtMetric.len γ a b := by rw [← D.toExtMetric.len_add γ hs.1 hs.2]; exact le_self_add
    _ < c := hlen

/-- **The crossing of (N) is not small**, uniformly in the parameter. -/
theorem low (hB2 : StB2 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ : ℝ, ∃ L : ℝ, 0 < L ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (t : ℝ), IsPar K χ D b Λ {t} → Low K D {t} 1 pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P (1 / 4) fun ω => ENNReal.ofReal L ≤ shellCrossing (D t (S.h ω)) := by
  obtain ⟨pm, hpm, h⟩ := hB2 hd
  refine ⟨pm, hpm, fun b Λ => ?_⟩
  have hr := ST.rho_pos (d := d)
  obtain ⟨b₁, hb₁, h⟩ := (h b Λ).2
  obtain ⟨c, C, hc, hC, h⟩ := h (cube d (2 * rho d)) (CanNo.isCompact_cube (by positivity)).isBounded
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C * Real.exp (-c * n) ≤ 1 / 4 := by
    have h1 : Tendsto (fun n : ℕ => C * Real.exp (-(c * n))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)).exists
    exact ⟨n, by rw [neg_mul]; exact hn.le⟩
  refine ⟨Real.exp (-C * n) * min (rho d) 1 ^ b₁, by positivity, fun χ D t hpar hlow {Ω _ P} S => ?_⟩
  refine ((h χ D {t} 1 hpar one_pos le_rfl hlow S S.h (Or.inr rfl) n).le hn).mono fun ω hω => le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  obtain ⟨hy1, i, hi⟩ := (ST.mem_frontier_cube (by positivity) y).1 hy
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hω t (mem_singleton t) x (fun j => by linarith [hx j]) y hy1)
  have h2 : rho d ≤ ‖x - y‖ := by
    have h3 := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm] at h3
    linarith [abs_sub_abs_le_abs_sub (y i) (x i), hx i]
  rw [one_mul]
  gcongr

/-- **The crossing of (N) is not large**, uniformly in the parameter. -/
theorem upp (hB5 : StB5 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ b Λ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 < M ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β t : ℝ), IsPar K χ D b Λ {t} → 0 ≤ β → β < √(2 * d) → Up K χ D β {t} R pm →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), Off P (1 / 4) fun ω => shellCrossing (D t (S.h ω)) ≤ ENNReal.ofReal M := by
  obtain ⟨pm, hpm, h⟩ := hB5 hd
  refine ⟨pm, hpm, fun b Λ R hR => ?_⟩
  have hr := ST.rho_pos (d := d)
  set A : ℝ := 8 * (d + 1)
  have hA : 1 ≤ A := by simp only [A]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨Λ', c, C, Φ, -, hc, hC, -, h⟩ := h b Λ (4 * rho d) A (by positivity) le_rfl
  obtain ⟨c', C', hc', hC', hsup⟩ := (nA2 K hd).1 (Metric.closedBall (0 : Space d) (4 * rho d)) Metric.isBounded_closedBall
  -- the depth
  have e1 : ∀ᶠ k : ℕ in atTop, Φ (1 / 1) ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 := (B7.exp_quad_tendsto hc hC one_pos).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)
  have e3 := (B7.sq_msh_tendsto A).eventually_le_const hr
  obtain ⟨k, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  -- the size of `H_k`
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ C' * Real.exp (-c' * u ^ 2 / (k + 1)) ≤ 1 / 8 := by
    have h4 : Tendsto (fun u : ℝ => C' * Real.exp (-(c' / (k + 1) * u ^ 2))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (show 0 < c' / ((k : ℝ) + 1) by positivity))).const_mul C'
    obtain ⟨u, hu, hu0⟩ := ((h4.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num)).and (eventually_ge_atTop 0)).exists
    exact ⟨u, hu0, by rw [show -c' * u ^ 2 / ((k : ℝ) + 1) = -(c' / (k + 1) * u ^ 2) by ring]; exact hu.le⟩
  -- the number of steps
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (4 * rho d / msh k))
  have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : 4 * rho d / N ≤ msh k := by
    have h5 := (le_max_right _ _).trans hN
    rw [div_le_iff₀ (msh_pos k)] at h5
    rw [div_le_iff₀ hN0]; linarith
  set U : ℝ := Real.exp (k * Real.log 2 * Λ + b * (C' * (k + 1) + u))
  refine ⟨N * (R * Real.exp (1 * k) * U), by positivity, fun χ D β t hpar hβ0 hβ1 hup {Ω _ P} S => ?_⟩
  have := S.isProbabilityMeasure
  have ht := hpar.pos t (mem_singleton t)
  have hadm := B2.isAdmissible_g hd S (Or.inr rfl)
  obtain ⟨Rep, -, h⟩ := h χ D β {t} R hpar hβ0 hβ1 hR hup S
  have h4 := (h S.h (Or.inr rfl) 1 k one_pos le_rfl h1).le h2
  have h5 : Off P (1 / 8) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) (4 * rho d), |S.H 0 k x ω| ≤ C' * (k + 1) + u := by
    refine le_trans (measure_mono fun ω hω => ?_) ((hsup S k u hu0).trans (ENNReal.ofReal_le_ofReal hu))
    by_contra h7
    exact hω fun x hx => not_lt.1 fun h8 => h7 ⟨x, hx, h8⟩
  refine ((h4.and h5 (by norm_num) (by norm_num)).le (by norm_num)).of_ae ?_
  filter_upwards [(hpar.fam t ht).length P S.h hadm, (hpar.fam t ht).curves P S.h hadm] with ω hlen hcur hω
  obtain ⟨hlink, hH⟩ := hω
  have hfar : ‖CanNo.far d‖ = 4 * rho d := by simp [CanNo.far, abs_of_pos hr]
  let z : ℕ → Space d := fun i => ((i : ℝ) / N) • CanNo.far d
  have hzb : ∀ i ≤ N, z i ∈ Metric.closedBall (0 : Space d) (4 * rho d) := fun i hi => by
    have h6 : (i : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hi)
    rw [mem_closedBall_zero_iff, norm_smul, hfar, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) h6
  have hk2 : msh k ≤ A * ((k : ℝ) + 1) ^ 2 * msh k := le_mul_of_one_le_left (msh_pos k).le (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])))
  have hst : ∀ i < N, z (i + 1) ∈ nr A k (z i) := fun i _ => by
    have h6 : z (i + 1) - z i = (1 / (N : ℝ)) • CanNo.far d := by simp only [z]; rw [← sub_smul]; congr 1; push_cast; ring
    rw [nr, mem_closedBall_iff_norm, h6, norm_smul, hfar, Real.norm_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) (hN2.trans hk2); ring
  obtain ⟨v, hv, w, hw, -, hvw⟩ := B7.chain_le (c := fun x t => R * Real.exp (1 * k) * uk S χ k t x ω) (mem_singleton t) (fun i hi => hlink (z i) (hzb i hi)) hst
  have hz0 : z 0 = 0 := by simp [z]
  have hzN : z N = CanNo.far d := by simp only [z]; rw [div_self hN0.ne', one_smul]
  rw [hz0] at hv
  rw [hzN] at hw
  have hv' : v ∈ cube d (rho d) := CanNo.ball_subset_cube (Metric.closedBall_subset_closedBall h3 hv)
  have hw' : w ∉ cube d (2 * rho d) := fun h6 => by linarith [h6 0, CanNo.ball_far (Metric.closedBall_subset_closedBall h3 hw)]
  refine (shellCrossing_le _ hlen hcur hv' hw').trans (hvw.trans ?_)
  have hterm : ∀ i ∈ Finset.range N, ENNReal.ofReal (R * Real.exp (1 * k) * uk S χ k t (z i) ω) ≤ ENNReal.ofReal (R * Real.exp (1 * k) * U) := fun i hi => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [B7.uk_eq, Real.exp_le_exp]
    have h7 := hH (z i) (hzb i (Finset.mem_range.1 hi).le)
    have h8 := hpar.chi t (mem_singleton t)
    have h9 : -(k * Real.log 2) * χ t ≤ k * Real.log 2 * Λ := by
      have h10 : (0 : ℝ) ≤ k * Real.log 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ((neg_le_abs (χ t)).trans h8) h10]
    have h11 : 0 ≤ C' * ((k : ℝ) + 1) + u := by positivity
    exact add_le_add h9 ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans h7) ht.le).trans (mul_le_mul_of_nonneg_right (hpar.le t (mem_singleton t)) h11))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hN0.le, ENNReal.ofReal_natCast]

end ChargeContinuity.X2
