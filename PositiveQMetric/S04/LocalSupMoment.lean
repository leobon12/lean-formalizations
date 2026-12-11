import PositiveQMetric.S04.Inputs
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.Prelim.E21LocalMomentAll

/-!
# SV-04.13: local coarse supremum moments, (4.13)

Paper §4.2, text lines 1155–1163. This is precisely the predecessor
Lemma 2.5(2), (2.13), so this module specializes that named input without
losing the sharp `u² k / 2` exponent. The terminal convolution field is
retained directly, as required for SV-04.15.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace PositiveQMetric

/-- SV-04.13, sharp model, conditional only on §2 Lemma 2.5(2). -/
theorem s04_sharp_exp_localSup_integral_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H X : ℕ → Space d → Ω → ℝ} (hInput : E21LocalSupMomentInput P H X)
    {u A a : ℝ} (hu : 0 < u) (hA : 0 < A) (ha : 0 ≤ a)
    {V : Set (Space d)} (hV : Bornology.IsBounded V) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ k : ℕ, ∀ x ∈ V,
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω)) ∂P) ≤
        C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2) := by
  obtain ⟨C, b, hC, hb, h⟩ := hInput u hu A hA a ha V hV
  exact ⟨C, b, hC, hb, fun k x hx => (h k x hx).1⟩

/-- SV-04.13, terminal stationary convolution model. -/
theorem s04_convolution_exp_localSup_integral_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H X : ℕ → Space d → Ω → ℝ} (hInput : E21LocalSupMomentInput P H X)
    {u A a : ℝ} (hu : 0 < u) (hA : 0 < A) (ha : 0 ≤ a)
    {V : Set (Space d)} (hV : Bornology.IsBounded V) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ k : ℕ, ∀ x ∈ V,
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), X k z ω))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), X k z ω)) ∂P) ≤
        C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2) := by
  obtain ⟨C, b, hC, hb, h⟩ := hInput u hu A hA a ha V hV
  exact ⟨C, b, hC, hb, fun k x hx => (h k x hx).2⟩

/-- SV-04.13 for the actual sharp field, now directly reusing the proved
§2 sharp local moment theorem. The maximum-norm cube is contained in the
Euclidean ball with the required `sqrt d` factor. The conclusion is uniform
in all deterministic centers, hence in every bounded center region. -/
theorem s04_sharp_exp_localSup_integral_le_of_whiteNoise
    {d : ℕ} [NeZero d] (K : NoiseKernel d) {u A a : ℝ}
    (hu : 0 < u) (hA : 0 < A) (ha : 0 ≤ a) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ {H : ℕ → Space d → Ω → ℝ},
      (∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) → ∀ k : ℕ, ∀ x : Space d,
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω))) P ∧
      (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x
        (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ))), H k z ω)) ∂P) ≤
        C * (1 + (k : ℝ)) ^ b * (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hlocal⟩ := sharp_field_enlarged_exp_sup K.2
    (R := Real.sqrt (d : ℝ) * A) (by positivity) hu
  refine ⟨Real.exp C₀, a * C₀ + 1, Real.exp_pos _, by positivity,
    fun {Ω} _ {P W} hW {H} hH k x => ?_⟩
  let r := (dyadicScale (k : ℝ≥0)).1
  let b := (1 + (k : ℝ)) ^ a * r
  have hr : 0 < r := (dyadicScale (k : ℝ≥0)).2
  have hpoly : 1 ≤ (1 + (k : ℝ)) ^ a := Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg k)) ha
  have hrb : r ≤ b := by dsimp [b]; nlinarith
  obtain ⟨hiBall, heBall⟩ := hlocal hW hr (dyadicScale_le_one k) hrb (hH k) x
  have hrval : r = (2 : ℝ) ^ (-(k : ℝ)) := by rfl
  let Q := HigherDimLFPP.Osc.box x (A * (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(k : ℝ)))
  let B := Metric.closedBall x ((Real.sqrt (d : ℝ) * A) * b)
  have : CompactSpace Q := isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  have : Nonempty Q := ⟨⟨x, fun i => by simp; positivity⟩⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x _)
  have hsub : Q ⊆ B := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hn := HigherDimLFPP.Osc.norm_sub_le_of_mem_box (by positivity) hz
    dsimp [b, r] at hn ⊢
    simpa only [dyadicScale, NNReal.coe_natCast, mul_assoc] using hn
  have hc : ∀ ω, Continuous fun z : Q => H k z ω :=
    fun ω => ((hH k).continuous ω).comp continuous_subtype_val
  have hm : AEMeasurable (fun ω => ⨆ z : Q, H k z ω) P := by
    obtain ⟨v, hv⟩ := exists_dense_seq Q
    simp_rw [LQGMetric.SupTail.iSup_eq_iSup_seq hc hv]
    exact AEMeasurable.iSup fun n => ((hH k).measurable (v n)).aemeasurable
  have hdom : ∀ ω, Real.exp (u * (⨆ z : Q, H k z ω)) ≤
      Real.exp (u * (⨆ z : B, H k z ω)) := by
    intro ω
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hu.le
    have hbdd : BddAbove (range fun z : B => H k z ω) :=
      (isCompact_range (((hH k).continuous ω).comp continuous_subtype_val)).bddAbove
    exact ciSup_le fun z => le_ciSup hbdd ⟨z, hsub z.property⟩
  have hi : Integrable (fun ω => Real.exp (u * (⨆ z : Q, H k z ω))) P := by
    apply hiBall.mono' (hm.const_mul u |>.exp.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hdom ω
  refine ⟨hi, ((integral_mono hi hiBall hdom).trans heBall).trans ?_⟩
  have hratio : b / r = (1 + (k : ℝ)) ^ a := by
    dsimp [b]
    exact mul_div_cancel_right₀ _ hr.ne'
  have hlog : Real.log (1 / r) = (k : ℝ) * Real.log 2 := by
    simpa only [NNReal.coe_natCast] using log_inv_dyadicScale (k : ℝ≥0)
  rw [hratio, Real.log_rpow (by positivity), hlog]
  have heq : Real.exp (C₀ * (a * Real.log (1 + (k : ℝ)) + 1) +
      u ^ 2 * ((k : ℝ) * Real.log 2) / 2) =
      Real.exp C₀ * (1 + (k : ℝ)) ^ (a * C₀) *
        (2 : ℝ) ^ (u ^ 2 * (k : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + (k : ℝ)),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_right (Nat.cast_nonneg k)) (by linarith)) (Real.exp_nonneg _))
    (Real.rpow_nonneg (by norm_num) _)

/-- Signed compact-supremum form of the already proved §2 global moment
estimate. This is the coarse-field bound needed by the actual starting core. -/
theorem sharp_exp_compactSup_integral_le {d : ℕ} [NeZero d]
    (K : NoiseKernel d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ {H : Space d → Ω → ℝ},
      HigherDimLFPP.IsBandVersion P W K.1 a 1 H → ∀ x : Space d,
      Integrable (fun ω => Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x R, H z ω))) P ∧
        (∫ ω, Real.exp (u * (⨆ z : HigherDimLFPP.Osc.box x R, H z ω)) ∂P) ≤
          Real.exp (C * (Real.log (1 / a) + 1)) := by
  obtain ⟨C, hC, h⟩ := sharp_field_exp_sup_abs K.2 hR hu
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a} ha ha1 {H} hH x => ?_⟩
  obtain ⟨hiAbs, heAbs⟩ := h hW ha ha1 hH x
  let B := HigherDimLFPP.Osc.box x R
  have : CompactSpace B := isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x R)
  have : Nonempty B := ⟨⟨x, fun i => by simpa using hR⟩⟩
  have hc : ∀ ω, Continuous fun z : B => H z ω :=
    fun ω => (hH.continuous ω).comp continuous_subtype_val
  have hm : AEMeasurable (fun ω => ⨆ z : B, H z ω) P := by
    obtain ⟨v, hv⟩ := exists_dense_seq B
    simp_rw [LQGMetric.SupTail.iSup_eq_iSup_seq hc hv]
    exact AEMeasurable.iSup fun k => (hH.measurable (v k)).aemeasurable
  have hsup : ∀ ω, (⨆ z : B, H z ω) ≤ ⨆ z : B, |H z ω| := by
    intro ω
    have hb := (isCompact_range ((hc ω).abs)).bddAbove
    exact ciSup_le fun z => (le_abs_self _).trans (le_ciSup hb z)
  have hdom : ∀ ω, Real.exp (u * (⨆ z : B, H z ω)) ≤
      Real.exp (u * (⨆ z : B, |H z ω|)) :=
    fun ω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsup ω) hu.le)
  have hi : Integrable (fun ω => Real.exp (u * (⨆ z : B, H z ω))) P := by
    apply hiAbs.mono' (hm.const_mul u |>.exp.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hdom ω
  exact ⟨hi, (integral_mono hi hiAbs hdom).trans heAbs⟩

/-- Every fixed order of the explicit sharp core mass has exponential
in-depth growth. The moment is of a compact coarse supremum, so this
statement has no upper restriction on `u`. -/
theorem sharp_core_mass_moment_le {d : ℕ} [NeZero d] (K : NoiseKernel d)
    {R c ξ u : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (hξ : 0 < ξ) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ {H : ℕ → Space d → Ω → ℝ},
      (∀ j : ℕ, IsSharpVersion P W K (j : ℝ≥0) (H j)) →
      ∀ j : ℕ, ∀ x : Space d,
      Integrable (fun ω => Real.exp (u *
        (c * ((j : ℝ) + 1) + ξ * (⨆ z : HigherDimLFPP.Osc.box x R, H j z ω)))) P ∧
      (∫ ω, Real.exp (u *
        (c * ((j : ℝ) + 1) + ξ * (⨆ z : HigherDimLFPP.Osc.box x R, H j z ω))) ∂P) ≤
          Real.exp (C * ((j : ℝ) + 1)) := by
  obtain ⟨C₀, hC₀, h⟩ := sharp_exp_compactSup_integral_le K hR (mul_pos hu hξ)
  let C := u * c + C₀ * (Real.log 2 + 1) + 1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {Ω} _ {P W} hW {H} hH j x => ?_⟩
  obtain ⟨hi, he⟩ := h hW (dyadicScale j).2 (dyadicScale_le_one j) (hH j) x
  rw [log_inv_dyadicScale, NNReal.coe_natCast] at he
  have heq : (fun ω => Real.exp (u *
      (c * ((j : ℝ) + 1) + ξ * (⨆ z : HigherDimLFPP.Osc.box x R, H j z ω)))) =
      fun ω => Real.exp (u * c * ((j : ℝ) + 1)) *
        Real.exp ((u * ξ) * (⨆ z : HigherDimLFPP.Osc.box x R, H j z ω)) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  dsimp [C]
  nlinarith [mul_nonneg (mul_nonneg hC₀.le hlog.le) hj]

end PositiveQMetric

#print axioms PositiveQMetric.s04_sharp_exp_localSup_integral_le
#print axioms PositiveQMetric.s04_convolution_exp_localSup_integral_le

#print axioms PositiveQMetric.sharp_exp_compactSup_integral_le
#print axioms PositiveQMetric.sharp_core_mass_moment_le

#print axioms PositiveQMetric.s04_sharp_exp_localSup_integral_le_of_whiteNoise
