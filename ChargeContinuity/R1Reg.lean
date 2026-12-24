import ChargeContinuity.R1Sel
import ChargeContinuity.B9Field
import ChargeContinuity.D1
import ChargeContinuity.A3Defs
import ChargeContinuity.SkelRDef

/-!
# `StR1`, part 2: the point of a cell

`exists_pick`: for a cell `{| |x| - j | ≤ 1/50, |x - c| ≤ r}`, `j = 1, 2`, a Borel function `X` of the field with values in the collar, which is a regular point of the cell as soon as there is one, and which does not change under shifts of the field with support in `1.2 < |x| < 1.8`, for EVERY field.
The depth `k₁` must be so large that the averages `h_k`, `k ≥ k₁`, at points of the collars do not see the shift.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.R1

variable {d : ℕ} [NeZero d]

theorem avg_addF (φ : PinDensity (Space d)) (g : Distr d) (f : C(Space d, ℝ)) (k : ℕ) (x : Space d) :
    smoothAvg φ (addF g f) k x = smoothAvg φ g k x + ∫ y, f y * A2.tst φ ((2 : ℝ)⁻¹ ^ k) x y := by
  have hd : 0 < d := NeZero.pos d
  rw [A2.smoothAvg_eq_mean, A2.smoothAvg_eq_mean, A2.mean_eq hd, A2.mean_eq hd]
  exact Rec.addF_apply g f _

theorem avg_pin (φ η : PinDensity (Space d)) (g : Distr d) (k : ℕ) (x : Space d) : smoothAvg φ (pinF η g 0 1) k x = smoothAvg φ g k x + -(g η.toFun) := by
  rw [D1.pinF_eq]; exact ST.smoothAvg_addConst (NeZero.pos d) φ _ _ k x

theorem measurable_avg_pin (φ η : PinDensity (Space d)) (k : ℕ) (x : Space d) : Measurable fun g : Distr d => smoothAvg φ (pinF η g 0 1) k x := by
  simp only [avg_pin]
  exact (A2.measurable_mean φ (NeZero.pos d) (r := (2 : ℝ)⁻¹ ^ k) (by positivity) x).add (HigherDimLQGMetric.measurable_distOn_apply η.toFun).neg

/-- the averages of small radius at points of the collars do not see the shift -/
theorem exists_blind (φ : PinDensity (Space d)) : ∃ kφ : ℕ, ∀ k : ℕ, kφ ≤ k → ∀ x : Space d, (|‖x‖ - 1| ≤ 1 / 50 ∨ |‖x‖ - 2| ≤ 1 / 50) → ∀ (g : Distr d) (f : C(Space d, ℝ)), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) →
    smoothAvg φ (pinF (pinA d) (addF g f) 0 1) k x = smoothAvg φ (pinF (pinA d) g 0 1) k x := by
  obtain ⟨R, hR⟩ := φ.toFun.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  have hR' : ∀ y, R < ‖y‖ → φ.toFun y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => absurd (mem_closedBall_zero_iff.1 (hR h)) (not_le.2 hy)
  have hlim : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k * R) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const R
  obtain ⟨kφ, hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  refine ⟨kφ, fun k hkk x hx g f hf => ?_⟩
  have hη : ∀ y, f y * (pinA d).toFun y = 0 := fun y => by
    by_cases h : f y = 0
    · rw [h, zero_mul]
    · have h0 : (pinA d).toFun y = 0 := image_eq_zero_of_notMem_tsupport fun h1 => by
        have h2 := (tsupport_pinA (NeZero.pos d) h1).1
        rw [sub_zero] at h2
        linarith [(hf y h).2]
      rw [h0, mul_zero]
  have e1 : (addF g f) (pinA d).toFun = g (pinA d).toFun := by
    rw [A3.addF_apply_pin]; simp only [hη, integral_zero, add_zero]
  have hr : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  have e2 : ∀ y, f y * A2.tst φ ((2 : ℝ)⁻¹ ^ k) x y = 0 := fun y => by
    by_cases h : f y = 0
    · rw [h, zero_mul]
    · rw [A2.tst_apply φ hr, hR', mul_zero, mul_zero]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, lt_div_iff₀ hr, mul_comm]
      refine (hk k hkk).trans ?_
      have h1 := hf y h
      have h2 := norm_sub_norm_le y x
      have h3 := norm_sub_norm_le x y
      rw [norm_sub_rev] at h3
      rcases hx with hx | hx <;> · have := abs_le.1 hx; linarith [this.1, this.2]
  rw [avg_pin, avg_pin, e1, avg_addF]
  simp only [e2, integral_zero, add_zero]

/-- the collar `| |x| - j | ≤ 1/50` -/
def col (d : ℕ) (j : ℝ) : Set (Space d) := {x | |‖x‖ - j| ≤ 1 / 50}

omit [NeZero d] in
theorem isCompact_cell (j : ℝ) (c : Space d) (r : ℝ) : IsCompact (col d j ∩ Metric.closedBall c r) :=
  (isCompact_closedBall c r).inter_left (isClosed_le (by fun_prop) continuous_const)

/-- **the point of a cell** -/
theorem exists_pick (φ : PinDensity (Space d)) : ∃ kφ : ℕ, ∀ k₁ : ℕ, kφ ≤ k₁ → ∀ (q δ H : ℝ) (j : ℝ), (j = 1 ∨ j = 2) → ∀ (c : Space d) (r : ℝ), ∃ X : Distr d → Space d, Measurable X ∧ (∀ g, |‖X g‖ - j| ≤ 1 / 50) ∧
    (∀ (g : Distr d) (f : C(Space d, ℝ)), (∀ x, f x ≠ 0 → 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5) → X (addF g f) = X g) ∧
    ∀ (g : Distr d) (x : Space d), |‖x‖ - j| ≤ 1 / 50 → ‖x - c‖ ≤ r → RegPt φ (pinF (pinA d) g 0 1) q δ H k₁ x → ‖X g - c‖ ≤ r ∧ RegPt φ (pinF (pinA d) g 0 1) q δ H k₁ (X g) := by
  obtain ⟨kφ, hk⟩ := exists_blind φ
  refine ⟨kφ, fun k₁ hk₁ q δ H j hj c r => ?_⟩
  have hj0 : 0 ≤ j := by rcases hj with rfl | rfl <;> norm_num
  let F : ℕ → Distr d → Space d → ℝ := fun k g x => smoothAvg φ (pinF (pinA d) g 0 1) (k₁ + k) x - ((q - δ) * (((k₁ + k : ℕ) : ℝ) * Real.log 2) + H)
  have hF : ∀ k g, Continuous (F k g) := fun k g => (A2.continuous_smoothAvg φ _ _).sub continuous_const
  have hm : ∀ k x, Measurable fun g => F k g x := fun k x => (measurable_avg_pin φ _ _ x).sub measurable_const
  have hK := isCompact_cell j c r
  have hZ : ∀ (g : Distr d) (x : Space d), x ∈ zer (col d j ∩ Metric.closedBall c r) (fun k => F k g) ↔ |‖x‖ - j| ≤ 1 / 50 ∧ ‖x - c‖ ≤ r ∧ RegPt φ (pinF (pinA d) g 0 1) q δ H k₁ x := fun g x => by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, mem_closedBall_iff_norm.1 h2, fun k hk' => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 hk')
      exact sub_nonpos.1 (h3 i)
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, mem_closedBall_iff_norm.2 h2⟩, fun k => sub_nonpos.2 (h3 (k₁ + k) (Nat.cast_le.2 (Nat.le_add_right _ _)))⟩
  let x₀ : Space d := EuclideanSpace.single 0 j
  have hx₀ : x₀ ∈ col d j := by
    change |‖x₀‖ - j| ≤ 1 / 50
    have : ‖x₀‖ = j := by simp [x₀, abs_of_nonneg hj0]
    rw [this, sub_self, abs_zero]; norm_num
  refine ⟨fun g => sel x₀ (zer (col d j ∩ Metric.closedBall c r) fun k => F k g), measurable_sel hK hF hm x₀, fun g => ?_, fun g f hf => ?_, fun g x h1 h2 h3 => ?_⟩
  · exact sel_mem_of (isCompact_zer hK fun k => hF k g) (fun x hx => hx.1.1) hx₀
  · change sel x₀ _ = sel x₀ _
    congr 1
    ext x
    refine and_congr_right fun hx => forall_congr' fun k => ?_
    have h4 : |‖x‖ - 1| ≤ 1 / 50 ∨ |‖x‖ - 2| ≤ 1 / 50 := by rcases hj with rfl | rfl; exacts [Or.inl hx.1, Or.inr hx.1]
    change smoothAvg φ _ (k₁ + k) x - _ ≤ 0 ↔ smoothAvg φ _ (k₁ + k) x - _ ≤ 0
    rw [hk (k₁ + k) (hk₁.trans (Nat.le_add_right _ _)) x h4 g f hf]
  · exact ((hZ g _).1 (sel_mem (isCompact_zer hK fun k => hF k g) ⟨x, (hZ g x).2 ⟨h1, h2, h3⟩⟩)).2

end ChargeContinuity.R1
