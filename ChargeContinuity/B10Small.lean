import ChargeContinuity.Sep

/-!
# `StB10`, part 1: abundance of scales with a mesh as small as one likes

`Sep.abundance` and `Sep.abundance_stationary` give one mesh `s`. Here every `s ≤ s₀` is allowed. The one-scale probability is `Sep.qOf α C₁`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set HigherDimLQGMetric ChargeContinuity.Sep
open HigherDimLFPP (Rd)
open PositiveQMetric (NoiseKernel restrictionSigma)
open NonposCharge (Setup)
open scoped ENNReal

namespace ChargeContinuity.B10

variable {d : ℕ}

/-- the mesh may be taken as small as one likes -/
theorem windowsSep_sites_small (hd : 1 ≤ d) {a b K : ℝ} (ha : 0 < a) (hab : a < b) (hK : 1 < K) :
    ∃ s₀ A₀ : ℝ, 0 < s₀ ∧ 1 < A₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ A : ℝ, A₀ ≤ A → ∀ (n₁ n₂ : ℤ) (x : Rd d),
      WindowsSep (fun j : Finset.Icc n₁ n₂ => win a b A (fun j => site s A n₂ j x) j) K := by
  obtain ⟨κ, A₀, hκ, hA₀, h⟩ := windowsSep_annuli hd ha hab hK
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨κ / d, A₀, by positivity, hA₀, fun s hs hss A hA n₁ n₂ x => ?_⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  refine h A x (fun j : Finset.Icc n₁ n₂ => site s A n₂ j x) (fun j => A ^ (-(j : ℤ))) (fun j => j) hA (fun j => by positivity) Subtype.val_injective (fun i j _ => ?_) fun j => ?_
  · rw [← zpow_add₀ hA0.ne']; refine (congrArg (A ^ ·) ?_).le; ring
  · have h1 := norm_site_sub_le (d := d) hs hA1 (Finset.mem_Icc.1 j.2).2 x
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc (d : ℝ) * s ≤ d * (κ / d) := by gcongr
      _ = κ := by field_simp

open Classical in
/-- "for all failure events with one-scale probability `≤ q` on the levels `[n₁,n₂]`, off probability `C (1+A^{n₂})^d e^{-C₁#}` fewer than `α #` failures at every `x`" -/
def Abd {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → DistRd d) (a b s A α C₁ q R C : ℝ) (n₁ n₂ : ℤ) : Prop :=
  ∀ E : Rd d → ℤ → Set Ω, (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, Loc P (restrictionSigma Y (ann z (a * A ^ (-j)) (b * A ^ (-j)))) (E z j)) → (∀ j ∈ Finset.Icc n₁ n₂, ∀ z, P.real (E z j) ≤ q) →
    P {ω | ∃ x : Rd d, ‖x‖ ≤ R ∧ α * (Finset.Icc n₁ n₂).card ≤ (((Finset.Icc n₁ n₂).filter fun j => ω ∈ E (site s A n₂ j x) j).card : ℝ)} ≤
      ENNReal.ofReal (C * (1 + A ^ n₂) ^ d * Real.exp (-(C₁ * (Finset.Icc n₁ n₂).card)))

/-- whole-space fields, all levels -/
theorem abundance_small (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ s₀ A₀ : ℝ, 0 < s₀ ∧ 1 < A₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ A : ℝ, A₀ ≤ A →
    ∀ α C₁ R : ℝ, 0 < α → 0 ≤ C₁ → 0 ≤ R → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ n₁ n₂ : ℤ, Abd P h a b s A α C₁ (qOf α C₁) R ((2 * (R / s) + 5) ^ d) n₁ n₂ := by
  obtain ⟨s₀, A₀, hs₀, hA₀, h⟩ := windowsSep_sites_small hd ha hab one_lt_two
  refine ⟨s₀, A₀, hs₀, hA₀, fun s hs hss A hA α C₁ R hα hC₁ hR Ω _ P _ f hf n₁ n₂ E hE hq => ?_⟩
  exact abundance_of_blocks hs (by linarith) hR hα hC₁ hf.measurable (fun x _ => (h s hs hss A hA n₁ n₂ x).blockBound one_le_two hf) hE hq

/-- the stationary field `X`, levels `≥ j₀`; `j₀` depends on `s, A, R` only -/
theorem abundance_stationary_small [NeZero d] (K : NoiseKernel d) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ s₀ A₀ : ℝ, 0 < s₀ ∧ 1 < A₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ A : ℝ, A₀ ≤ A →
    ∀ R : ℝ, 0 ≤ R → ∃ j₀ : ℕ, ∀ α C₁ : ℝ, 0 < α → 0 ≤ C₁ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∀ n₁ n₂ : ℤ, (j₀ : ℤ) ≤ n₁ → Abd P S.Hfine a b s A α C₁ (qOf α C₁) R ((2 * (R / s) + 5) ^ d) n₁ n₂ := by
  have hd : 1 ≤ d := NeZero.one_le
  have hb : 0 < b := ha.trans hab
  obtain ⟨s₀, A₀, hs₀, hA₀, h⟩ := windowsSep_sites_small hd ha hab (K := 3 / 2) (by norm_num)
  refine ⟨s₀, A₀, hs₀, hA₀, fun s hs hss A hA R hR => ?_⟩
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨ρ, hρ, hst⟩ := stationary_blockBound K (p := 3 / 2) (p' := 2) (by norm_num) (by norm_num) (R + d * s + b)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / b by positivity) (inv_lt_one_of_one_lt₀ hA1)
  refine ⟨k, fun α C₁ hα hC₁ Ω _ P S n₁ n₂ hn E hE hq => ?_⟩
  have hP := S.isProbabilityMeasure
  refine abundance_of_blocks hs hA1.le hR hα hC₁ S.fine.measurable (fun x hx => ?_) hE hq
  have hr : ∀ j : Finset.Icc n₁ n₂, A ^ (-(j : ℤ)) ≤ A⁻¹ ^ k := by
    intro j
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hA1.le (by have := (Finset.mem_Icc.1 j.2).1; omega)
  have hr1 : ∀ j : Finset.Icc n₁ n₂, A ^ (-(j : ℤ)) ≤ 1 := fun j => (hr j).trans (pow_le_one₀ (inv_nonneg.2 hA0.le) (inv_le_one_of_one_le₀ hA1.le))
  refine hst S _ (fun j => site s A n₂ j x) (fun j y hy => ?_) (fun j y hy => ?_) (h s hs hss A hA n₁ n₂ x)
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := ((hr j).trans hk.le)
    rw [le_div_iff₀ hb, mul_comm] at h1
    exact hy.2.le.trans h1
  · rw [mem_closedBall_zero_iff]
    have h1 := norm_site_sub_le (d := d) hs hA1.le (Finset.mem_Icc.1 j.2).2 x
    have h2 : (d : ℝ) * s * A ^ (-(j : ℤ)) ≤ d * s * 1 := mul_le_mul_of_nonneg_left (hr1 j) (by positivity)
    have h3 : b * A ^ (-(j : ℤ)) ≤ b * 1 := mul_le_mul_of_nonneg_left (hr1 j) hb.le
    have h4 : ‖y - site s A n₂ j x‖ < b * A ^ (-(j : ℤ)) := hy.2
    have e : y = (y - site s A n₂ j x) + (site s A n₂ j x - x) + x := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_add_le (y - site s A n₂ j x) (site s A n₂ j x - x)]

end ChargeContinuity.B10
