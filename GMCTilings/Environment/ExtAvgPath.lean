import GMCTilings.Environment.ExtAvgClock

/-!
# T5 Theorem 6.5, Step 5 along one path: the change of clock

* `root_of_continuous_monotone`: for a continuous nondecreasing `φ` on `[0, ∞)` with `φ 0 < T ≤ sup φ`, the first time
  `s₀ = inf{s : φ s ≥ T}` satisfies `φ s₀ = T`, and it is the infimum over the rationals (so it is measurable when `φ` is);
* `pathwise_bound` (**Step 5**): with `χ ∈ [0, 1]`, `G = Ψ` where `χ > 0`, `|G|, |Ψ| ≤ C` and `∫_0^{t*} χ = T`,
  `|T⁻¹ ∫_0^T G - T⁻¹ ∫_0^{t*} χ Ψ| ≤ 2 C T⁻¹ ∫_0^T (1 - χ)` and `|T⁻¹ ∫_0^{t*} χ Ψ| ≤ C`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

/-- The rational infimum defining the exterior time. -/
noncomputable def ratInf (φ : ℝ≥0 → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, open Classical in if (0 : ℝ) ≤ q ∧ ENNReal.ofReal T ≤ φ (Real.toNNReal q) then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤

/-- **The first passage time** of a continuous nondecreasing function, and its rational form. -/
theorem root_of_continuous_monotone {φ : ℝ≥0 → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hφ0 : ∀ s, 0 ≤ φ s) {T : ℝ}
    (h0 : φ 0 < T) (hT : ∃ s, T ≤ φ s) :
    ∃ s₀ : ℝ≥0, φ s₀ = T ∧ ratInf (fun s => ENNReal.ofReal (φ s)) T = s₀ := by
  set S := {s : ℝ≥0 | T ≤ φ s} with hS
  have hclosed : IsClosed S := isClosed_le continuous_const hc
  have hne : S.Nonempty := hT
  set s₀ := sInf S with hs₀
  have hmem : s₀ ∈ S := hclosed.csInf_mem hne (OrderBot.bddBelow S)
  have hiff : ∀ s, T ≤ φ s ↔ s₀ ≤ s := fun s =>
    ⟨fun h => csInf_le (OrderBot.bddBelow S) h, fun h => le_trans hmem (hm h)⟩
  have hs0 : 0 < s₀ := by
    rcases (show (0 : ℝ≥0) ≤ s₀ from s₀.2).eq_or_lt with h | h
    · exfalso
      have : T ≤ φ 0 := by rw [h]; exact hmem
      linarith
    · exact h
  refine ⟨s₀, le_antisymm ?_ hmem, ?_⟩
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have hev : ∀ᶠ s in 𝓝[<] s₀, T < φ s :=
      tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto s₀) |>.eventually (lt_mem_nhds hlt)
    have : (𝓝[<] s₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    obtain ⟨s, hs1, hs2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd ((hiff s).1 hs1.le) (not_le.2 hs2)
  · have hcond : ∀ q : ℚ, ((0 : ℝ) ≤ q ∧ ENNReal.ofReal T ≤ ENNReal.ofReal (φ (Real.toNNReal q))) ↔
        (0 : ℝ) ≤ q ∧ s₀ ≤ Real.toNNReal q := fun q => by
      rw [ENNReal.ofReal_le_ofReal_iff (hφ0 _), hiff]
    unfold ratInf
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt fun c hc => ?_
      obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc
      refine lt_of_le_of_lt (iInf_le _ q) ?_
      have hc' : (0 : ℝ) ≤ q ∧ ENNReal.ofReal T ≤ ENNReal.ofReal (φ (Real.toNNReal q)) :=
        (hcond q).2 ⟨by exact_mod_cast hq0, (ENNReal.coe_lt_coe.1 hq1).le⟩
      rw [if_pos hc']
      exact hq2
    · split_ifs with hq
      · exact ENNReal.coe_le_coe.2 ((hcond q).1 hq).2
      · exact le_top

/-! ### The pathwise bound -/

lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun hf.aestronglyMeasurable
    (Eventually.of_forall fun u => by
      show ‖f u‖ ≤ ‖C‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hC u).trans (le_abs_self C))

/-- **T5 Theorem 6.5, Step 5, along one path.** -/
theorem pathwise_bound {χ G Ψ : ℝ → ℝ} (hχm : Measurable χ) (hGm : Measurable G) (hΨm : Measurable Ψ)
    (hχ0 : ∀ u, 0 ≤ χ u) (hχ1 : ∀ u, χ u ≤ 1) {C : ℝ} (hG : ∀ u, |G u| ≤ C) (hΨ : ∀ u, |Ψ u| ≤ C)
    (hagree : ∀ u, 0 < χ u → G u = Ψ u) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (hχt : (∫ u in (0 : ℝ)..t, χ u) = T) :
    |T⁻¹ * (∫ u in (0 : ℝ)..T, G u) - T⁻¹ * (∫ u in Ioc (0 : ℝ) t, χ u * Ψ u)| ≤
        2 * C * T⁻¹ * (∫ u in (0 : ℝ)..T, (1 - χ u)) ∧
      |T⁻¹ * (∫ u in Ioc (0 : ℝ) t, χ u * Ψ u)| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG 0)
  have hχb : ∀ u, |χ u| ≤ 1 := fun u => by rw [abs_of_nonneg (hχ0 u)]; exact hχ1 u
  have hχΨm : Measurable fun u => χ u * Ψ u := hχm.mul hΨm
  have hχΨb : ∀ u, |χ u * Ψ u| ≤ C := fun u => by
    rw [abs_mul]
    calc |χ u| * |Ψ u| ≤ 1 * C := mul_le_mul (hχb u) (hΨ u) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have iχ := intervalIntegrable_of_bound hχm hχb
  have iG := intervalIntegrable_of_bound hGm hG
  have iχΨ := intervalIntegrable_of_bound hχΨm hχΨb
  have i1χ : ∀ a b, IntervalIntegrable (fun u => 1 - χ u) volume a b := fun a b =>
    intervalIntegrable_const.sub (iχ a b)
  -- `t ≥ T`
  have hTt : T ≤ t := by
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have : (∫ u in (0 : ℝ)..t, χ u) ≤ ∫ u in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht (iχ 0 t) intervalIntegrable_const fun u _ => hχ1 u
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hχt] at this
    linarith
  have hD : (∫ u in (0 : ℝ)..T, (1 - χ u)) = T - ∫ u in (0 : ℝ)..T, χ u := by
    have e := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) (iχ 0 T)
    beta_reduce at e
    rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [← intervalIntegral.integral_of_le ht]
  have hsplit : (∫ u in (0 : ℝ)..t, χ u * Ψ u) = (∫ u in (0 : ℝ)..T, χ u * Ψ u) + ∫ u in T..t, χ u * Ψ u :=
    (intervalIntegral.integral_add_adjacent_intervals (iχΨ 0 T) (iχΨ T t)).symm
  -- the first piece
  have h1 : |(∫ u in (0 : ℝ)..T, G u) - ∫ u in (0 : ℝ)..T, χ u * Ψ u| ≤ C * ∫ u in (0 : ℝ)..T, (1 - χ u) := by
    have e := intervalIntegral.integral_sub (iG 0 T) (iχΨ 0 T)
    beta_reduce at e
    rw [← e, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      (intervalIntegral.integral_mono_on hT.le ((iG 0 T).sub (iχΨ 0 T)).abs ((i1χ 0 T).const_mul C) fun u _ => ?_)
    by_cases hu : 0 < χ u
    · rw [hagree u hu, show Ψ u - χ u * Ψ u = (1 - χ u) * Ψ u by ring, abs_mul, abs_of_nonneg (by linarith [hχ1 u]),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hΨ u) (by linarith [hχ1 u])
    · have h0 : χ u = 0 := le_antisymm (not_lt.1 hu) (hχ0 u)
      rw [h0, zero_mul, sub_zero, sub_zero, mul_one]
      exact hG u
  -- the second piece
  have h2 : |∫ u in T..t, χ u * Ψ u| ≤ C * ∫ u in (0 : ℝ)..T, (1 - χ u) := by
    have h3 : |∫ u in T..t, χ u * Ψ u| ≤ ∫ u in T..t, C * χ u := by
      refine (intervalIntegral.abs_integral_le_integral_abs hTt).trans
        (intervalIntegral.integral_mono_on hTt (iχΨ T t).abs ((iχ T t).const_mul C) fun u _ => ?_)
      rw [abs_mul, abs_of_nonneg (hχ0 u), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hΨ u) (hχ0 u)
    have h4 : (∫ u in T..t, χ u) = T - ∫ u in (0 : ℝ)..T, χ u := by
      rw [← intervalIntegral.integral_interval_sub_left (iχ 0 t) (iχ 0 T), hχt]
    rw [intervalIntegral.integral_const_mul, h4, ← hD] at h3
    exact h3
  have hTi : 0 < T⁻¹ := inv_pos.2 hT
  constructor
  · rw [← mul_sub, abs_mul, abs_of_pos hTi, hsplit]
    have : |(∫ u in (0 : ℝ)..T, G u) - ((∫ u in (0 : ℝ)..T, χ u * Ψ u) + ∫ u in T..t, χ u * Ψ u)| ≤
        2 * C * ∫ u in (0 : ℝ)..T, (1 - χ u) := by
      rw [show (∫ u in (0 : ℝ)..T, G u) - ((∫ u in (0 : ℝ)..T, χ u * Ψ u) + ∫ u in T..t, χ u * Ψ u) =
          ((∫ u in (0 : ℝ)..T, G u) - ∫ u in (0 : ℝ)..T, χ u * Ψ u) - ∫ u in T..t, χ u * Ψ u by ring]
      refine (abs_sub _ _).trans ?_
      linarith
    calc T⁻¹ * |(∫ u in (0 : ℝ)..T, G u) - ((∫ u in (0 : ℝ)..T, χ u * Ψ u) + ∫ u in T..t, χ u * Ψ u)|
        ≤ T⁻¹ * (2 * C * ∫ u in (0 : ℝ)..T, (1 - χ u)) := mul_le_mul_of_nonneg_left this hTi.le
      _ = 2 * C * T⁻¹ * ∫ u in (0 : ℝ)..T, (1 - χ u) := by ring
  · rw [abs_mul, abs_of_pos hTi]
    have h5 : |∫ u in (0 : ℝ)..t, χ u * Ψ u| ≤ C * T := by
      have h6 : |∫ u in (0 : ℝ)..t, χ u * Ψ u| ≤ ∫ u in (0 : ℝ)..t, C * χ u := by
        refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
          (intervalIntegral.integral_mono_on ht (iχΨ 0 t).abs ((iχ 0 t).const_mul C) fun u _ => ?_)
        rw [abs_mul, abs_of_nonneg (hχ0 u), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hΨ u) (hχ0 u)
      rwa [intervalIntegral.integral_const_mul, hχt] at h6
    calc T⁻¹ * |∫ u in (0 : ℝ)..t, χ u * Ψ u| ≤ T⁻¹ * (C * T) := mul_le_mul_of_nonneg_left h5 hTi.le
      _ = C := by field_simp

end GMCTilings.Environment
