import ChargeContinuity.SkelB2

/-!
# `StB7`, deterministic part and numbers

* `exists_stops`: a path is stopped at displacements `δ`; the sum of the costs `f` of the exits is at most the length.
* `chain_le`: representatives along a chain of points with small steps are joined at the sum of the costs of the links.
* `exp_quad_tendsto`, `sq_msh_tendsto`: the failure probabilities of `StB2` and `StB5`, and the radius of the links, tend to `0`.
* `uk_le_uk`: the units of level `k` at two parameters.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B7

variable {d : ℕ}

/-! ### Stopping a path -/

/-- a sequence with one more term in front -/
def cns (x : Space d) (z : ℕ → Space d) : ℕ → Space d
  | 0 => x
  | n + 1 => z n

/-- **Stops.** `Q` is continuous on `[u,v]`, and every piece of displacement `≥ δ` which starts at `x` costs at least `f x`. Then there are points `z 0 = Q u, …, z N` of `Q` with steps `δ`, the last one within `δ` of `Q v`, and `Σ_{i<N} f(z i) ≤ len Q`. -/
theorem exists_stops (D : ExtMetric (Space d)) (Q : ℝ → Space d) (f : Space d → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) {u v : ℝ} (huv : u ≤ v) (hQ : ContinuousOn Q (Icc u v))
    (hf : ∀ s ∈ Icc u v, ∀ s' ∈ Icc s v, δ ≤ ‖Q s' - Q s‖ → f (Q s) ≤ D.len Q s s') :
    ∃ (N : ℕ) (z : ℕ → Space d), z 0 = Q u ∧ (∀ i, z i ∈ Q '' Icc u v) ∧ (∀ i < N, ‖z (i + 1) - z i‖ = δ) ∧ ‖Q v - z N‖ ≤ δ ∧ ∑ i ∈ Finset.range N, f (z i) ≤ D.len Q u v := by
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hQ) δ hδ
  have key : ∀ (n : ℕ) (w : ℝ), w ∈ Icc u v → v - w ≤ n * η →
      ∃ (N : ℕ) (z : ℕ → Space d), z 0 = Q w ∧ (∀ i, z i ∈ Q '' Icc u v) ∧ (∀ i < N, ‖z (i + 1) - z i‖ = δ) ∧ ‖Q v - z N‖ ≤ δ ∧ ∑ i ∈ Finset.range N, f (z i) ≤ D.len Q w v := by
    intro n
    induction n with
    | zero =>
      intro w hw h
      have : w = v := le_antisymm hw.2 (by simpa using h)
      exact ⟨0, fun _ => Q w, rfl, fun _ => mem_image_of_mem _ hw, by simp, by simp [this, hδ.le], by simp⟩
    | succ n ih =>
      intro w hw h
      by_cases hs : ∀ s ∈ Icc w v, ‖Q s - Q w‖ < δ
      · exact ⟨0, fun _ => Q w, rfl, fun _ => mem_image_of_mem _ hw, by simp, (hs v ⟨hw.2, le_rfl⟩).le, by simp⟩
      push Not at hs
      obtain ⟨s, hs, hs'⟩ := hs
      have hc : ContinuousOn (fun r => ‖Q r - Q w‖) (Icc w s) := ((hQ.mono (Icc_subset_Icc hw.1 hs.2)).sub continuousOn_const).norm
      obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hs.1 hc (show δ ∈ Icc _ _ from ⟨by simp [hδ.le], hs'⟩)
      have hr2 : r ∈ Icc w v := ⟨hr.1, hr.2.trans hs.2⟩
      have hr3 : r ∈ Icc u v := ⟨hw.1.trans hr.1, hr2.2⟩
      have hr4 : η ≤ r - w := by
        by_contra hlt
        have := hη' r hr3 w hw (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith)
        rw [dist_eq_norm] at this
        exact absurd hr' this.ne
      obtain ⟨N, z, h0, h1, h2, h3, h4⟩ := ih r hr3 (by push_cast at h; linarith)
      refine ⟨N + 1, cns (Q w) z, rfl, fun i => ?_, fun i hi => ?_, h3, ?_⟩
      · cases i
        · exact mem_image_of_mem _ hw
        · exact h1 _
      · cases i
        · change ‖z 0 - Q w‖ = δ; rw [h0]; exact hr'
        · exact h2 _ (by omega)
      · rw [Finset.sum_range_succ', ← D.len_add Q hr2.1 hr2.2, add_comm]
        exact add_le_add (hf w hw r hr2 (ge_of_eq hr')) h4
  obtain ⟨n, hn⟩ := exists_nat_ge ((v - u) / η)
  exact key n u ⟨le_rfl, huv⟩ ((div_le_iff₀ hη).1 hn)

/-- the number of steps of a chain -/
theorem dist_le_steps {z : ℕ → Space d} {δ : ℝ} : ∀ {N : ℕ}, (∀ i < N, ‖z (i + 1) - z i‖ ≤ δ) → ‖z 0 - z N‖ ≤ N * δ
  | 0, _ => by simp
  | N + 1, h => by
    have h1 := dist_le_steps (N := N) fun i hi => h i (by omega)
    have h2 : z 0 - z (N + 1) = (z 0 - z N) - (z (N + 1) - z N) := by abel
    rw [h2]; push_cast
    linarith [norm_sub_le (z 0 - z N) (z (N + 1) - z N), h N (by omega)]

/-! ### Links along a chain -/

/-- **A chain of links**: with representatives `v` near `z 0` and `w` near `z N` -/
theorem chain_le {E : ℝ → ExtMetric (Space d)} {T : Set ℝ} {Rep : ℕ → Set (Space d)} {A Λ : ℝ} {c : Space d → ℝ → ℝ} {k : ℕ} {t : ℝ} (ht : t ∈ T) {z : ℕ → Space d} :
    ∀ {N : ℕ}, (∀ i ≤ N, Linked E T Rep A Λ (c (z i)) k (z i)) → (∀ i < N, z (i + 1) ∈ nr A k (z i)) →
      ∃ v ∈ nr A k (z 0), ∃ w ∈ nr A k (z N), w ∈ Rep k ∧ E t (v, w) ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (c (z i) t)
  | 0, h, _ => by
    obtain ⟨v, hv, hv'⟩ := (h 0 le_rfl).rep
    exact ⟨v, hv', v, hv', hv, by simp [ExtMetric.self]⟩
  | N + 1, h, hs => by
    obtain ⟨v, hv, w, hw, hwR, h1⟩ := chain_le ht (N := N) (fun i hi => h i (by omega)) fun i hi => hs i (by omega)
    obtain ⟨w', hw'R, hw'⟩ := (h (N + 1) le_rfl).rep
    refine ⟨v, hv, w', hw', hw'R, ((E t).triangle v w w').trans ?_⟩
    rw [Finset.sum_range_succ]
    exact add_le_add h1 (Tkt.le_intDist.trans ((h N (by omega)).join _ (hs N (by omega)) w hwR w' hw'R hw hw' t ht))

/-! ### Numbers -/

theorem log_div_tendsto : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 2) / k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / k) atTop (𝓝 1) := by
    have h4 : Tendsto (fun k : ℕ => 1 + (2 : ℝ) / k) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have h5 := (h1.comp h2).mul h3
  rw [zero_mul] at h5
  refine h5.congr fun k => ?_
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

/-- the failure probability of `StB2`(a) and `StB5` tends to `0` -/
theorem exp_quad_tendsto {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) : Tendsto (fun k : ℕ => C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) atTop (𝓝 0) := by
  have h0 : 0 < c * ε ^ 2 / (C + 1) := by positivity
  have h1 : ∀ᶠ k : ℕ in atTop, C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2) ≤ -(k : ℝ) := by
    filter_upwards [log_div_tendsto.eventually_lt_const h0, eventually_gt_atTop 0] with k hk hk0
    have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
    have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    rw [div_lt_div_iff₀ hk1 (by linarith)] at hk
    have h2 : (C + 1) * k ≤ c * ε ^ 2 * k ^ 2 / Real.log (k + 2) := by
      rw [le_div_iff₀ hl]; nlinarith [mul_le_mul_of_nonneg_left hk.le hk1.le]
    linarith
  have h3 : Tendsto (fun k : ℕ => C * Real.exp (-(k : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h3
  filter_upwards [h1] with k hk
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hk) hC.le

/-- the radius of the links tends to `0` -/
theorem sq_msh_tendsto (A : ℝ) : Tendsto (fun k : ℕ => A * ((k : ℝ) + 1) ^ 2 * msh k) atTop (𝓝 0) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num))
  have h2 := h1.const_mul (A * 2)
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  simp only [msh]; push_cast; ring

theorem msh_tendsto : Tendsto msh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem msh_rpow (k : ℕ) (x : ℝ) : msh k ^ x = Real.exp (-(k * Real.log 2) * x) := by
  rw [msh, Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_inv]; ring_nf

/-! ### Units -/

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem uk_eq (S : Setup K P) (χ : ℝ → ℝ) (k : ℕ) (t : ℝ) (x : Space d) (ω : Ω) : uk S χ k t x ω = Real.exp (-(k * Real.log 2) * χ t + t * S.H 0 k x ω) := by
  rw [uk, msh_rpow, Real.exp_add]

/-- **the units at two parameters**: `u_k(s,x) ≤ 2^{k(χ(t) - χ(s) + B|s-t|)} u_k(t,x)` if `|H_k(x)| ≤ B k log 2` -/
theorem uk_le_uk (S : Setup K P) (χ : ℝ → ℝ) (k : ℕ) (s t : ℝ) (x : Space d) (ω : Ω) {B : ℝ} (hB : |S.H 0 k x ω| ≤ B * (k * Real.log 2)) :
    uk S χ k s x ω ≤ Real.exp ((χ t - χ s + B * |s - t|) * (k * Real.log 2)) * uk S χ k t x ω := by
  rw [uk_eq, uk_eq, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (s - t) * S.H 0 k x ω ≤ |s - t| * (B * (k * Real.log 2)) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg _))
  linarith

/-- a lower bound for the unit -/
theorem le_uk (S : Setup K P) (χ : ℝ → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) (x : Space d) (ω : Ω) {B : ℝ} (hB : |S.H 0 k x ω| ≤ B * (k * Real.log 2)) :
    Real.exp (-((χ t + t * B) * (k * Real.log 2))) ≤ uk S χ k t x ω := by
  rw [uk_eq, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hB) ht.le
  linarith
end

end ChargeContinuity.B7
