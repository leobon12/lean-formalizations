import GMCTilings.GMC.Kernel

/-!
# Riesz kernels on balls

`‖x - a‖^{-κ}` is integrable on bounded sets when `κ < d`, with a bound uniform in `a`; and products of two or three such factors on a product of balls. This is the only integrability
that the `L²` estimates use.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `‖x‖^{-κ}`. -/
noncomputable def rz (κ : ℝ) (x : Rd d) : ℝ := ‖x‖ ^ (-κ)

theorem rz_nonneg (κ : ℝ) (x : Rd d) : 0 ≤ rz κ x := Real.rpow_nonneg (norm_nonneg _) _

theorem measurable_rz (κ : ℝ) : Measurable (rz κ : Rd d → ℝ) :=
  (Measurable.pow_const measurable_id (-κ)).comp measurable_norm

theorem locallyIntegrable_rz (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) : LocallyIntegrable (rz κ : Rd d → ℝ) := by
  refine locallyIntegrable_of_norm_le_rpow (by simpa using hd) (C := 1) (α := κ) (by simpa using hκ) ?_
    (measurable_rz κ).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    simp only [one_mul, Real.norm_of_nonneg (rz_nonneg κ x)]
    exact le_rfl

theorem integrableOn_rz (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) (R : ℝ) : IntegrableOn (rz κ : Rd d → ℝ) (closedBall 0 R) :=
  (locallyIntegrable_rz hd hκ).integrableOn_isCompact (isCompact_closedBall _ _)

/-- `∫_{B̄(0,2R)} ‖w‖^{-κ} dw`. -/
noncomputable def cRz (d : ℕ) (κ R : ℝ) : ℝ := ∫ w in closedBall (0 : Rd d) (2 * R), rz κ w

theorem cRz_nonneg (d : ℕ) (κ R : ℝ) : 0 ≤ cRz d κ R := integral_nonneg fun _ => rz_nonneg κ _

/-- The cut-off kernel. -/
noncomputable def rzCut (κ R : ℝ) : Rd d → ℝ := (closedBall (0 : Rd d) R).indicator (rz κ)

theorem integrable_rzCut (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) (R : ℝ) : Integrable (rzCut κ R : Rd d → ℝ) :=
  (integrableOn_rz hd hκ R).integrable_indicator measurableSet_closedBall

theorem integral_rzCut (κ R : ℝ) : ∫ x : Rd d, rzCut κ (2 * R) x = cRz d κ R :=
  integral_indicator measurableSet_closedBall

theorem rzCut_nonneg (κ R : ℝ) (x : Rd d) : 0 ≤ rzCut κ R x := indicator_nonneg (fun _ _ => rz_nonneg κ _) x

/-- On `B̄(0,R)`, the translate by `‖a‖ ≤ R` is the cut-off kernel at radius `2R`. -/
theorem rz_sub_eq_rzCut {κ R : ℝ} {x a : Rd d} (hx : ‖x‖ ≤ R) (ha : ‖a‖ ≤ R) : rz κ (x - a) = rzCut κ (2 * R) (x - a) := by
  have : x - a ∈ closedBall (0 : Rd d) (2 * R) := by
    rw [mem_closedBall_zero_iff]
    have := norm_sub_le x a
    linarith
  rw [rzCut, indicator_of_mem this]

theorem integrable_rzCut_sub (hd : 1 ≤ d) {κ : ℝ} (hκ : κ < d) (R : ℝ) (a : Rd d) :
    Integrable fun x => rzCut κ (2 * R) (x - a) := (integrable_rzCut hd hκ _).comp_sub_right a

theorem integral_rzCut_sub (κ R : ℝ) (a : Rd d) : ∫ x, rzCut κ (2 * R) (x - a) = cRz d κ R := by
  rw [integral_sub_right_eq_self (fun w => rzCut κ (2 * R) w) a, integral_rzCut]

/-- The product of two singular factors. -/
theorem rz_mul_rz_le {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) {u v : Rd d} (hu : u ≠ 0) (hv : v ≠ 0) :
    rz α₁ u * rz α₂ v ≤ rz (α₁ + α₂) u + rz (α₁ + α₂) v := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  unfold rz
  have hne : -(α₁ + α₂) = -α₁ + -α₂ := by ring
  rcases le_total ‖u‖ ‖v‖ with h | h
  · have h3 : ‖v‖ ^ (-α₂) ≤ ‖u‖ ^ (-α₂) := Real.rpow_le_rpow_of_nonpos hu0 h (by linarith)
    have h4 : ‖u‖ ^ (-α₁) * ‖v‖ ^ (-α₂) ≤ ‖u‖ ^ (-(α₁ + α₂)) := by
      rw [hne, Real.rpow_add hu0]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 0 ≤ ‖v‖ ^ (-(α₁ + α₂)) := by positivity
    linarith
  · have h3 : ‖u‖ ^ (-α₁) ≤ ‖v‖ ^ (-α₁) := Real.rpow_le_rpow_of_nonpos hv0 h (by linarith)
    have h4 : ‖u‖ ^ (-α₁) * ‖v‖ ^ (-α₂) ≤ ‖v‖ ^ (-(α₁ + α₂)) := by
      rw [hne, Real.rpow_add hv0]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : 0 ≤ ‖u‖ ^ (-(α₁ + α₂)) := by positivity
    linarith

/-- The tri-kernel on a product of balls. -/
noncomputable def triKer (α₁ α₂ α₃ R : ℝ) (z : Rd d) (p : Rd d × Rd d) : ℝ :=
  (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R).indicator
    (fun p => rz α₁ (p.1 - z) * rz α₂ (p.2 - z) * rz α₃ (p.1 - p.2)) p

theorem triKer_nonneg (α₁ α₂ α₃ R : ℝ) (z : Rd d) (p : Rd d × Rd d) : 0 ≤ triKer α₁ α₂ α₃ R z p :=
  indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg (rz_nonneg _ _) (rz_nonneg _ _)) (rz_nonneg _ _)) p

theorem measurable_triKer (α₁ α₂ α₃ R : ℝ) (z : Rd d) : Measurable (triKer α₁ α₂ α₃ R z) := by
  unfold triKer
  refine Measurable.indicator ?_ (measurableSet_closedBall.prod measurableSet_closedBall)
  exact (((measurable_rz _).comp (measurable_fst.sub measurable_const)).mul
    ((measurable_rz _).comp (measurable_snd.sub measurable_const))).mul
    ((measurable_rz _).comp (measurable_fst.sub measurable_snd))

/-- **Integrability of the tri-kernel:** `∫∫ ‖x-z‖^{-α₁} ‖y-z‖^{-α₂} ‖x-y‖^{-α₃}`, integrating `x` first. -/
theorem integrable_triKer (hd : 1 ≤ d) {α₁ α₂ α₃ R : ℝ} (h₁ : 0 ≤ α₁) (h₃ : 0 ≤ α₃) (h₁₃ : α₁ + α₃ < d)
    (h₂ : α₂ < d) {z : Rd d} (hz : ‖z‖ ≤ R) : Integrable (triKer α₁ α₂ α₃ R z) := by
  have hF := measurable_triKer α₁ α₂ α₃ R z
  have h13 : α₁ + α₃ < d := h₁₃
  -- the slice bound
  have hslice : ∀ y : Rd d, ∀ᵐ x : Rd d, ‖triKer α₁ α₂ α₃ R z (x, y)‖ ≤
      (closedBall (0 : Rd d) R).indicator (fun y => rz α₂ (y - z)) y *
        (rzCut (α₁ + α₃) (2 * R) (x - z) + rzCut (α₁ + α₃) (2 * R) (x - y)) := by
    intro y
    filter_upwards [ae_ne_point hd z, ae_ne_point hd y] with x hxz hxy
    rw [Real.norm_of_nonneg (triKer_nonneg _ _ _ _ _ _)]
    by_cases hy : y ∈ closedBall (0 : Rd d) R
    · rw [indicator_of_mem hy]
      by_cases hx : x ∈ closedBall (0 : Rd d) R
      · have hmem : (x, y) ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := ⟨hx, hy⟩
        unfold triKer
        rw [indicator_of_mem hmem]
        have hxR : ‖x‖ ≤ R := by rwa [mem_closedBall_zero_iff] at hx
        have hyR : ‖y‖ ≤ R := by rwa [mem_closedBall_zero_iff] at hy
        rw [← rz_sub_eq_rzCut hxR hz, ← rz_sub_eq_rzCut hxR hyR]
        have h := rz_mul_rz_le h₁ h₃ (sub_ne_zero.2 hxz) (sub_ne_zero.2 hxy)
        simp only
        calc rz α₁ (x - z) * rz α₂ (y - z) * rz α₃ (x - y) = rz α₂ (y - z) * (rz α₁ (x - z) * rz α₃ (x - y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h (rz_nonneg _ _)
      · have hmem : (x, y) ∉ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := fun h => hx h.1
        unfold triKer
        rw [indicator_of_notMem hmem]
        exact mul_nonneg (rz_nonneg _ _) (add_nonneg (rzCut_nonneg _ _ _) (rzCut_nonneg _ _ _))
    · have hmem : (x, y) ∉ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := fun h => hy h.2
      unfold triKer
      rw [indicator_of_notMem hmem, indicator_of_notMem hy, zero_mul]
  have hDi : ∀ y : Rd d, Integrable fun x : Rd d => rzCut (α₁ + α₃) (2 * R) (x - z) + rzCut (α₁ + α₃) (2 * R) (x - y) :=
    fun y => (integrable_rzCut_sub hd h13 R z).add (integrable_rzCut_sub hd h13 R y)
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff' hF.aestronglyMeasurable).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
  · exact Integrable.mono' ((hDi y).const_mul _) (hF.comp (by fun_prop)).aestronglyMeasurable (hslice y)
  · have hout : Integrable fun y : Rd d => (2 * cRz d (α₁ + α₃) R) * rzCut α₂ (2 * R) (y - z) :=
      (integrable_rzCut_sub hd h₂ R z).const_mul _
    refine Integrable.mono' hout (hF.norm.stronglyMeasurable).integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hA0 : 0 ≤ (closedBall (0 : Rd d) R).indicator (fun y => rz α₂ (y - z)) y :=
      indicator_nonneg (fun _ _ => rz_nonneg _ _) y
    have h1 : ∫ x : Rd d, ‖triKer α₁ α₂ α₃ R z (x, y)‖ ≤
        ∫ x : Rd d, (closedBall (0 : Rd d) R).indicator (fun y => rz α₂ (y - z)) y *
          (rzCut (α₁ + α₃) (2 * R) (x - z) + rzCut (α₁ + α₃) (2 * R) (x - y)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((hDi y).const_mul _) (hslice y)
    refine h1.trans ?_
    rw [integral_const_mul, integral_add (integrable_rzCut_sub hd h13 R z) (integrable_rzCut_sub hd h13 R y),
      integral_rzCut_sub, integral_rzCut_sub]
    by_cases hy : y ∈ closedBall (0 : Rd d) R
    · rw [indicator_of_mem hy]
      have hyR : ‖y‖ ≤ R := by rwa [mem_closedBall_zero_iff] at hy
      rw [rz_sub_eq_rzCut hyR hz]
      exact le_of_eq (by ring)
    · rw [indicator_of_notMem hy, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (cRz_nonneg _ _ _)) (rzCut_nonneg _ _ _)

/-- The tri-kernel, integrating `y` first. -/
theorem integrable_triKer' (hd : 1 ≤ d) {α₁ α₂ α₃ R : ℝ} (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃) (h₂₃ : α₂ + α₃ < d)
    (h₁ : α₁ < d) {z : Rd d} (hz : ‖z‖ ≤ R) : Integrable (triKer α₁ α₂ α₃ R z) := by
  have h := integrable_triKer hd h₂ h₃ h₂₃ h₁ hz
  rw [Measure.volume_eq_prod] at h ⊢
  refine h.swap.congr (ae_of_all _ fun p => ?_)
  unfold triKer
  simp only [Function.comp_apply]
  by_cases hp : p ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
  · have hp' : p.swap ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := ⟨hp.2, hp.1⟩
    rw [indicator_of_mem hp, indicator_of_mem hp']
    simp only [Prod.fst_swap, Prod.snd_swap, rz, norm_sub_rev p.2 p.1]
    ring
  · have hp' : p.swap ∉ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := fun h => hp ⟨h.2, h.1⟩
    rw [indicator_of_notMem hp, indicator_of_notMem hp']

end GMCTilings
