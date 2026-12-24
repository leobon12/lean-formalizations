import ThickPoints.SkelRT4

/-!
# Step P6: slopes along a critical curve, (7.10)

`uniform_lower` is the estimate for all depths and all times, before the lower limit is taken; `lowCurveSlope_ge` is its limit, for any nonnegative potential `G` with `G_j(z) ≥ β t_k - o(j)` near the endpoints; `main_P6` is the step.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Pg
open ThickPoints.RT4

variable {d : ℕ}

/-- An `o(n)` error plus a constant is eventually at most `c t_n`, for each `c > 0`. -/
theorem Small.eventually_le {e : ℕ → ℝ} (he : Small e) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, e n + C ≤ c * (n * Real.log 2) := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun n : ℕ => e n / n + C / n) atTop (𝓝 (0 + 0)) := he.add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [add_zero] at h1
  filter_upwards [h1.eventually_lt_const (mul_pos hc hl), eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  rw [← add_div, div_lt_iff₀ h0'] at hn
  linarith

theorem Small.add {e e' : ℕ → ℝ} (he : Small e) (he' : Small e') : Small (fun n => e n + e' n) := by
  have h := Tendsto.add he he'
  rw [add_zero] at h
  exact h.congr fun n => (add_div _ _ _).symm

theorem Small.const_mul {e : ℕ → ℝ} (he : Small e) (c : ℝ) : Small (fun n => c * e n) := by
  have h := Tendsto.const_mul c he
  rw [mul_zero] at h
  exact h.congr fun n => (mul_div_assoc _ _ _).symm

/-- A real number below the lower slope at `v` gives a linear lower bound at all depths. -/
theorem exists_lower {H : ℕ → Space d → ℝ} {v : Space d} {r : ℝ} (h : (r : EReal) < lowSlope H v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, r * (k * Real.log 2) - C ≤ H k v := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf h)
  refine ⟨∑ k ∈ Finset.range (N + 1), |r * (k * Real.log 2) - H k v|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k => ?_⟩
  by_cases hk : k < N + 1
  · have h1 := Finset.single_le_sum (f := fun k : ℕ => |r * (k * Real.log 2) - H k v|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hk)
    have h2 := le_abs_self (r * (k * Real.log 2) - H k v)
    linarith
  · have h0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 := EReal.coe_lt_coe_iff.1 (hN k (by omega))
    rw [lt_div_iff₀ (mul_pos h0 hl)] at h1
    have h2 : 0 ≤ ∑ k ∈ Finset.range (N + 1), |r * (k * Real.log 2) - H k v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- Conversely, a linear lower bound with an `o(n)` error, uniform over a family of points, bounds the lower limit of the infima. -/
theorem le_liminf_iInf {ι : Type*} {F : ℕ → ι → ℝ} {m C : ℝ} {e : ℕ → ℝ} (he : Small e)
    (h : ∀ j i, m * (j * Real.log 2) - e j - C ≤ F j i) :
    (m : EReal) ≤ liminf (fun j : ℕ => ⨅ i, ((F j i / (j * Real.log 2) : ℝ) : EReal)) atTop := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' : z < m := EReal.coe_lt_coe_iff.1 hz
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Small.eventually_le he C (sub_pos.2 hz'), eventually_gt_atTop 0] with j hj h0
  have h0' : (0 : ℝ) < j := by exact_mod_cast h0
  refine le_iInf fun i => EReal.coe_le_coe_iff.2 ?_
  rw [le_div_iff₀ (mul_pos h0' hl)]
  have := h j i
  linarith

/-- The first claim: at the inner times the lower slope is at least `a`. -/
theorem inner {H : ℕ → Space d → ℝ} {a : ℝ} {Q : Curve d} (hQ : IsCritical H a Q) :
    ∀ t ∈ Ioo (0 : I) 1, (a : EReal) ≤ lowSlope H (Q t) := by
  obtain ⟨e, K, q, C, he, h1, -⟩ := hQ
  intro t ht
  obtain ⟨C', hC'⟩ := h1 t ht
  have h := le_liminf_iInf (ι := Unit) (F := fun j _ => H j (Q t)) he fun j _ => hC' j
  simpa only [ciInf_const, lowSlope] using h

/-- **The estimate before the limit**: `G ≥ 0` is a potential with `G_j(z) ≥ β t_k - o(j)` at distance `≤ disp K q k` from an endpoint; if `m ≤ a` and `H_k ≥ (m - β) t_k - O(1)` at both endpoints, then `H_j + G_j ≥ m t_j - o(j) - O(1)` on the whole curve, for all `j`. -/
theorem uniform_lower {H : ℕ → Space d → ℝ} {a : ℝ} {Q : Curve d} (hQ : IsCritical H a Q) {G : ℕ → Space d → ℝ} {β : ℝ} (hG : ∀ j z, 0 ≤ G j z)
    (hV : ∀ (K : ℝ) (q : ℕ), ∃ e : ℕ → ℝ, RT4.Small e ∧ ∀ j : ℕ, ∀ k ≤ j, ∀ z v, (v = Q 0 ∨ v = Q 1) → ‖z - v‖ ≤ disp K q k → β * (k * Real.log 2) - e j ≤ G j z)
    {m C₀ : ℝ} (hm : m ≤ a) (hC₀ : ∀ v, (v = Q 0 ∨ v = Q 1) → ∀ k : ℕ, (m - β) * (k * Real.log 2) - C₀ ≤ H k v) :
    ∃ (e : ℕ → ℝ) (C : ℝ), Small e ∧ ∀ (j : ℕ) (t : I), m * (j * Real.log 2) - e j - C ≤ H j (Q t) + G j (Q t) := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨e, K, q, C, he, -, h2⟩ := hQ
  obtain ⟨e', he', hV'⟩ := hV K q
  -- the errors may be negative: their absolute values are taken in the first alternative
  have habs : RT4.Small fun n => |e' n| := by
    have h := Tendsto.abs he'
    rw [abs_zero] at h
    exact h.congr fun n => by rw [abs_div, Nat.abs_cast]
  refine ⟨fun j => e j + |e' j|, max C C₀, Small.add he habs, fun j t => ?_⟩
  have hj : (0 : ℝ) ≤ j * Real.log 2 := by positivity
  have hC := le_max_left C C₀
  have hC' := le_max_right C C₀
  have hp := abs_nonneg (e' j)
  have hp' := le_abs_self (e' j)
  rcases h2 t j with h | ⟨v, hv, k, hk, hd, h⟩
  · have h3 := mul_le_mul_of_nonneg_right hm hj
    have h4 := hG j (Q t)
    simp only
    linarith
  · have h3 := hV' j k hk (Q t) v hv hd
    have h4 := hC₀ v hv k
    have hkj : (0 : ℝ) ≤ (j - k : ℝ) * Real.log 2 := mul_nonneg (sub_nonneg.2 (by exact_mod_cast hk)) hl.le
    have h5 := mul_le_mul_of_nonneg_right hm hkj
    simp only
    nlinarith

/-- The limit form, for a general nonnegative potential `G`. -/
theorem lowCurveSlope_ge {H : ℕ → Space d → ℝ} {a : ℝ} {Q : Curve d} (hQ : IsCritical H a Q) {G : ℕ → Space d → ℝ} {β : ℝ} (hG : ∀ j z, 0 ≤ G j z)
    (hV : ∀ (K : ℝ) (q : ℕ), ∃ e : ℕ → ℝ, RT4.Small e ∧ ∀ j : ℕ, ∀ k ≤ j, ∀ z v, (v = Q 0 ∨ v = Q 1) → ‖z - v‖ ≤ disp K q k → β * (k * Real.log 2) - e j ≤ G j z) :
    min (a : EReal) (min (lowSlope H (Q 0) + β) (lowSlope H (Q 1) + β)) ≤ lowCurveSlope (fun j z => H j z + G j z) Q := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun m hm => ?_
  obtain ⟨ha, h01⟩ := lt_min_iff.1 hm
  obtain ⟨h0, h1⟩ := lt_min_iff.1 h01
  have key : ∀ v, (m : EReal) < lowSlope H v + β → ((m - β : ℝ) : EReal) < lowSlope H v := fun v hv => by
    rw [EReal.coe_sub]
    exact EReal.sub_lt_of_lt_add hv
  obtain ⟨C, hC, hC'⟩ := exists_lower (key _ h0)
  obtain ⟨D, hD, hD'⟩ := exists_lower (key _ h1)
  obtain ⟨e, C₁, he, h⟩ := uniform_lower hQ hG hV (m := m) (C₀ := C + D) (EReal.coe_lt_coe_iff.1 ha).le (by
    rintro v (rfl | rfl) k
    · linarith [hC' k]
    · linarith [hD' k])
  exact le_liminf_iInf he h

/-- The slope along a curve is at most the slope at each of its points. -/
theorem lowCurveSlope_le (H : ℕ → Space d → ℝ) (P : Curve d) (t : I) : lowCurveSlope H P ≤ lowSlope H (P t) :=
  liminf_le_liminf (Eventually.of_forall fun _ => iInf_le _ t)

/-- **(7.10) without a potential.** -/
theorem lowCurveSlope_ge_zero {H : ℕ → Space d → ℝ} {a : ℝ} {Q : Curve d} (hQ : IsCritical H a Q) :
    min (a : EReal) (min (lowSlope H (Q 0)) (lowSlope H (Q 1))) ≤ lowCurveSlope H Q := by
  have h := lowCurveSlope_ge hQ (G := fun _ _ => 0) (β := 0) (fun _ _ => le_rfl)
    fun _ _ => ⟨fun _ => 0, by simp [RT4.Small], fun j k _ z v _ _ => by simp⟩
  simpa only [EReal.coe_zero, add_zero] using h

/-- With `lowCurveSlope_le`: cut off at the level `a`, the slope along `Q` is exactly the smaller of the slopes at its endpoints. -/
theorem min_lowCurveSlope_eq {H : ℕ → Space d → ℝ} {a : ℝ} {Q : Curve d} (hQ : IsCritical H a Q) :
    min (a : EReal) (lowCurveSlope H Q) = min (a : EReal) (min (lowSlope H (Q 0)) (lowSlope H (Q 1))) :=
  le_antisymm (min_le_min le_rfl (le_min (lowCurveSlope_le H Q 0) (lowCurveSlope_le H Q 1))) (le_min (min_le_left _ _) (lowCurveSlope_ge_zero hQ))

/-- **Step P6.** -/
theorem main_P6 : StP6 := by
  intro d H a Q hQ
  refine ⟨inner hQ, lowCurveSlope_ge_zero hQ, fun V hV0 hV β hβ => ?_⟩
  refine lowCurveSlope_ge hQ (G := fun j z => β * V j z) (fun j z => mul_nonneg hβ (hV0 j z)) fun K q => ?_
  obtain ⟨e, he, h⟩ := hV K q
  refine ⟨fun j => β * e j, Small.const_mul he β, fun j k hk z v hv hz => ?_⟩
  have := mul_le_mul_of_nonneg_left (h j k hk z v hv hz) hβ
  linarith

end ThickPoints.Pg
