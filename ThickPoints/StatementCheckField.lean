import ThickPoints.StatementDefs
import AlmostSureLFPP.StatementCheckField
import HigherDimLQGMetric.WNSplit.LawUnique
import HigherDimLQGMetric.Sphere.Conv

/-!
# Checks of `StatementDefs.lean`: the field, its smoothing, the slope

* `nonempty_smoothDensity`, `exists_isLogField`: densities `ρ` and the field exist (`d ≥ 2`).
* `smoothed_ofMollifier`: for radial `ρ`, `smoothed` is the `h ∗ ρ_ε` of the libraries.
* `slope_addConst`, `thick_addConst`, `curveSlope_addConst`: "The additive constant is immaterial."
* `ae_field`: a property of distributions which does not see additive constants and holds almost surely under `normLGFLaw d`, holds almost surely for every field on every probability space; `isLogField_id`: the law itself is such a field, so nothing is lost.
* `mem_thick_iff`: the lower limit written out with `β < α` and `ε < δ`.
* `thick_zero`: for the distribution `0`, `T_α` is `ℝ^d` for `α ≤ 0` and empty for `α > 0`.
* `liminf_le_of_error`: comparison of lower limits up to errors which tend to `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst sphereAvg)
open scoped unitInterval

namespace ThickPoints.ST

variable {d : ℕ}

/-! ### Existence -/

/-- A radial mollifier of the libraries is a `SmoothDensity`. -/
def ofMollifier (ρ : Mollifier d) : SmoothDensity d := ⟨ρ.1, ρ.2.1, ρ.2.2.2⟩

theorem smoothed_ofMollifier (ρ : Mollifier d) (ε : Scale) (h : Distribution d) : smoothed (ofMollifier ρ) ε h = mollify ρ ε h := rfl

theorem nonempty_smoothDensity (hd : 1 ≤ d) : Nonempty (SmoothDensity d) := (AlmostSureLFPP.ST.nonempty_mollifier hd).map ofMollifier

theorem exists_isLogField (hd : 2 ≤ d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → Distribution d), IsLogField h P := by
  obtain ⟨Ω, m, P, hP, h, hh⟩ := AlmostSureLFPP.ST.exists_isNormalizedLGF hd
  exact ⟨Ω, m, P, hP, h, hh.1⟩

/-! ### Additive constants -/

theorem scaled_apply (ρ : SmoothDensity d) (ε : Scale) (x y : Space d) : ρ.scaled ε x y = (ε.1 ^ d)⁻¹ * ρ.toTest (ε.1⁻¹ • (x - y)) := rfl

/-- `ρ_ε(x - ·)` is a probability density. -/
theorem integral_scaled (ρ : SmoothDensity d) (ε : Scale) (x : Space d) : ∫ y, ρ.scaled ε x y = 1 := by
  have h1 : ∀ y, ρ.scaled ε x y = (ε.1 ^ d)⁻¹ * ρ.toTest (ε.1⁻¹ • (x - y)) := scaled_apply ρ ε x
  simp only [h1]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => ρ.toTest (ε.1⁻¹ • z)) volume x, Measure.integral_comp_inv_smul, ρ.mass, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (pow_pos ε.2 d), smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (pow_pos ε.2 d).ne'

/-- `(h + c) ∗ ρ_ε = h ∗ ρ_ε + c`. -/
theorem smoothed_addConst (ρ : SmoothDensity d) (ε : Scale) (h : Distribution d) (c : ℝ) (x : Space d) : smoothed ρ ε (addConst h c) x = smoothed ρ ε h x + c := by
  unfold smoothed
  rw [HigherDimLQGMetric.addConst_apply, integral_scaled, mul_one]

/-- `ε ↓ 0` through the positive reals, in words. -/
theorem eventually_smallScales {p : Scale → Prop} : (∀ᶠ ε in smallScales, p ε) ↔ ∃ δ > 0, ∀ ε : Scale, ε.1 < δ → p ε := by
  refine (eventually_comap (p := p)).trans (Metric.eventually_nhds_iff.trans ⟨fun ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun ε hε => h ?_ ε rfl⟩, fun ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun y hy ε hε => h ε ?_⟩⟩)
  · rwa [dist_zero_right, Real.norm_of_nonneg ε.2.le]
  · subst hε; rwa [dist_zero_right, Real.norm_of_nonneg ε.2.le] at hy

/-- `log(1/ε) → ∞`. -/
theorem tendsto_log_scale : Tendsto (fun ε : Scale => Real.log (1 / ε.1)) smallScales atTop := by
  have h1 : Tendsto (fun ε : Scale => ε.1) smallScales (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun ε => ε.2⟩
  have h2 := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
  simp only [one_div]
  exact h2

instance neBot_smallScales : (smallScales : Filter Scale).NeBot := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨⟨δ / 2, half_pos hδ⟩, h (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]; exact half_lt_self hδ)⟩

/-- **Comparison of lower limits**: an error which is eventually below every `η > 0` does not matter. -/
theorem liminf_le_of_error {f g : Scale → EReal} (H : ∀ η : ℝ, 0 < η → ∀ᶠ ε in smallScales, f ε ≤ g ε + η) : liminf f smallScales ≤ liminf g smallScales := by
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  obtain ⟨b', hb3, hb4⟩ := EReal.lt_iff_exists_real_btwn.1 hb2
  have hbb : b < b' := EReal.coe_lt_coe_iff.1 hb3
  refine hb1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [H (b' - b) (sub_pos.2 hbb), eventually_lt_of_lt_liminf hb4] with ε h1 h2
  have h3 : ((b' : ℝ) : EReal) ≤ g ε + ((b' - b : ℝ) : EReal) := h2.le.trans h1
  have h4 := EReal.sub_le_of_le_add h3
  rwa [← EReal.coe_sub, sub_sub_cancel] at h4

theorem eventually_const_div_log (c : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ ε : Scale in smallScales, c / Real.log (1 / ε.1) ≤ η :=
  ((tendsto_log_scale.const_div_atTop c).eventually (Iio_mem_nhds hη)).mono fun _ h => le_of_lt h

theorem curveSlope_addConst_le (ρ : SmoothDensity d) (h : Distribution d) (c : ℝ) (P : Curve d) : curveSlope ρ (addConst h c) P ≤ curveSlope ρ h P := by
  refine liminf_le_of_error fun η hη => ?_
  filter_upwards [eventually_const_div_log c hη] with ε hε
  refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))).1 (le_iInf fun t => ?_)
  refine (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot η)) (Or.inl (EReal.coe_ne_top η))).2 ((iInf_le _ t).trans ?_)
  rw [smoothed_addConst, add_div, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **"The additive constant is immaterial"**, for curves. -/
theorem curveSlope_addConst (ρ : SmoothDensity d) (h : Distribution d) (c : ℝ) (P : Curve d) : curveSlope ρ (addConst h c) P = curveSlope ρ h P := by
  refine le_antisymm (curveSlope_addConst_le ρ h c P) ?_
  have h1 := curveSlope_addConst_le ρ (addConst h c) (-c) P
  rwa [HigherDimLQGMetric.addConst_neg] at h1

/-- The slope of a constant curve is the slope of the point: (1.2) and `ℓ` use the same quotient. -/
theorem curveSlope_const (ρ : SmoothDensity d) (h : Distribution d) (x : Space d) : curveSlope ρ h (ContinuousMap.const _ x) = slope ρ h x := by
  unfold curveSlope slope
  simp only [ContinuousMap.const_apply, iInf_const]

/-- **"The additive constant is immaterial"**, page 1. -/
theorem slope_addConst (ρ : SmoothDensity d) (h : Distribution d) (c : ℝ) (x : Space d) : slope ρ (addConst h c) x = slope ρ h x := by
  rw [← curveSlope_const, ← curveSlope_const, curveSlope_addConst]

theorem thick_addConst (ρ : SmoothDensity d) (h : Distribution d) (c α : ℝ) : thick ρ (addConst h c) α = thick ρ h α := by
  ext x; simp only [thick, mem_ofPred_eq, slope_addConst]

/-! ### From the law to every field -/

/-- **Transfer**: a property of distributions which does not see the additive constant and holds almost surely for the pinned law `normLGFLaw d` holds almost surely for every field `h` modulo constants on every probability space. No measurability is needed. -/
theorem ae_field (hd : 2 ≤ d) {Φ : Distribution d → Prop} (hinv : ∀ h c, Φ (addConst h c) → Φ h) (hΦ : ∀ᵐ g ∂normLGFLaw d, Φ g)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsLogField h P) : ∀ᵐ ω ∂P, Φ (h ω) := by
  have hn := (HigherDimLQGMetric.IsWholeSpaceLGF.wns_normalize hd hh).1
  have h1 := AlmostSureLFPP.ST.map_eq_normLGFLaw hd hn
  rw [← h1] at hΦ
  exact (ae_of_ae_map hn.1.measurable.aemeasurable hΦ).mono fun ω hω => hinv _ _ hω

/-- The pinned law itself is the law of a field. -/
theorem isLogField_id (hd : 2 ≤ d) : IsLogField (id : Distribution d → Distribution d) (normLGFLaw d) := (HigherDimLQGMetric.normLGFLaw_spec d hd).2.1.1

theorem isProbabilityMeasure_law (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) := (HigherDimLQGMetric.normLGFLaw_spec d hd).1

/-! ### The lower limit in words -/

theorem le_liminf_scale {f : Scale → EReal} {α : ℝ} : (α : EReal) ≤ liminf f smallScales ↔ ∀ β < α, ∀ᶠ ε in smallScales, (β : EReal) ≤ f ε := by
  constructor
  · intro h β hβ
    exact (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 hβ).trans_le h)).mono fun _ => le_of_lt
  · intro h
    refine le_of_forall_lt fun y hy => ?_
    obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    exact hb1.trans_le (le_liminf_of_le (by isBoundedDefault) (h b (EReal.coe_lt_coe_iff.1 hb2)))

/-- **`T_α` in words**: `x ∈ T_α` if and only if for every `β < α` there is `δ > 0` such that `(h ∗ ρ_ε)(x) ≥ β log(1/ε)` for all real `ε ∈ (0, δ)`. -/
theorem mem_thick_iff (ρ : SmoothDensity d) (h : Distribution d) (α : ℝ) (x : Space d) :
    x ∈ thick ρ h α ↔ ∀ β < α, ∃ δ > 0, ∀ ε : Scale, ε.1 < δ → β * Real.log (1 / ε.1) ≤ smoothed ρ ε h x := by
  refine le_liminf_scale.trans (forall₂_congr fun β _ => ?_)
  rw [← eventually_smallScales]
  refine eventually_congr ((tendsto_log_scale.eventually_gt_atTop 0).mono fun ε hε => ?_)
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hε]

theorem thick_antitone (ρ : SmoothDensity d) (h : Distribution d) : Antitone (thick ρ h) := fun _ _ hab _ hx => (EReal.coe_le_coe_iff.2 hab).trans hx

/-- An extreme case: the distribution `0` has `T_α = ℝ^d` for `α ≤ 0` and `T_α = ∅` for `α > 0`. -/
theorem thick_zero (ρ : SmoothDensity d) (α : ℝ) : thick ρ 0 α = if α ≤ 0 then univ else ∅ := by
  have h1 : ∀ x, slope ρ 0 x = 0 := fun x => by
    have h2 : ∀ ε : Scale, ((smoothed ρ ε 0 x / Real.log (1 / ε.1) : ℝ) : EReal) = 0 := fun ε => by
      change (((0 : ℝ) / Real.log (1 / ε.1) : ℝ) : EReal) = 0
      rw [zero_div]; rfl
    unfold slope
    simp only [h2, liminf_const]
  ext x
  simp only [thick, mem_ofPred_eq, h1, EReal.coe_nonpos]
  split_ifs with h <;> simp [h]

end ThickPoints.ST
