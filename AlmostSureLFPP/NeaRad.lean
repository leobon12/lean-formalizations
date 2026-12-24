import HigherDimLFPPAS.Gauss.Increment
import HigherDimLQGMetric.ConvField.RadialPair
import PositiveQMetric.Field.Mollifier

/-!
# J12(b), part 1: second moments of the pinned field against small radial test functions (`d = 2`)

`φ_x(w) = φ_0(‖w-x‖ e₁)` with `|φ_0(w)| ≤ s (1+‖w‖)^{-4}`. Then `E (h,φ_x)² ≤ A s²` for `‖x‖ ≤ R` and `E ((h,φ_x) - (h,φ_y))² ≤ A s² ‖x-y‖`.
Proof: `(h,φ_x) = ∫ w(u) h_u(x) du` over the radii, and Minkowski's inequality in `L²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric
open HigherDimLQGMetric (IsNormalizedLGF sphereAvg)
open HigherDimLFPP (e₁)
open HigherDimLFPPAS.Gauss

namespace AlmostSureLFPP.Nea

/-- the length of the unit circle -/
def area : ℝ := ((volume : Measure (Space 2)).toSphere univ).toReal

theorem area_nonneg : 0 ≤ area := ENNReal.toReal_nonneg

/-- the radial weight `ω u φ(u e₁)` -/
def wt (φ : Test 2) (u : ℝ) : ℝ := area * u ^ (2 - 1) * φ (u • e₁ 2)

theorem continuous_wt (φ : Test 2) : Continuous (wt φ) := by
  have h := HigherDimLQGMetric.l2b_continuous_radial_weight φ (0 : Space 2)
  simp only [zero_add] at h
  exact h

/-- the bound of the `L²` norms of the circle averages -/
def grw (u : ℝ) : ℝ := (1 + u) * u ^ (-(1 / 2 : ℝ))

theorem measurable_grw : Measurable grw := (measurable_const.add measurable_id).mul (measurable_id.pow_const _)

/-- `∫ (1+u)^{-5/2} du` -/
def J : ℝ := ∫ u in Ioi (0 : ℝ), (1 + ‖u‖) ^ (-(5 / 2 : ℝ))

theorem integrable_J : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(5 / 2 : ℝ))) := integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)

theorem J_nonneg : 0 ≤ J := integral_nonneg fun u => Real.rpow_nonneg (by positivity) _

/-- the test function is radial about its centre and decays -/
structure IsSmall (φ : Space 2 → Test 2) (s : ℝ) : Prop where
  radial : ∀ x w, φ x w = φ 0 (‖w - x‖ • e₁ 2)
  small : ∀ w, |φ 0 w| ≤ s * ((1 + ‖w‖) ^ 4)⁻¹

theorem norm_smul_e₁ {u : ℝ} (hu : 0 ≤ u) : ‖u • e₁ 2‖ = u := by rw [norm_smul, HigherDimLFPP.norm_e₁ (by norm_num : 0 < 2), mul_one, Real.norm_eq_abs, abs_of_nonneg hu]

theorem wt_mul_le {φ : Space 2 → Test 2} {s : ℝ} (hs : IsSmall φ s) (h0 : 0 ≤ s) {u : ℝ} (hu : 0 < u) : |wt (φ 0) u| * grw u ≤ area * s * (1 + ‖u‖) ^ (-(5 / 2 : ℝ)) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h := hs.small (u • e₁ 2)
  rw [norm_smul_e₁ hu.le] at h
  have hp : u * u ^ (-(1 / 2 : ℝ)) ≤ (1 + u) ^ (1 / 2 : ℝ) := by
    have : u * u ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu]; norm_num
    rw [this]
    exact Real.rpow_le_rpow hu.le (by linarith) (by norm_num)
  have e : ((1 + u) ^ 4)⁻¹ * ((1 + u) * (1 + u) ^ (1 / 2 : ℝ)) = (1 + u) ^ (-(5 / 2 : ℝ)) := by
    have e1 : ((1 + u) ^ 4)⁻¹ = (1 + u) ^ (-4 : ℝ) := by rw [Real.rpow_neg h1.le]; norm_cast
    have e2 : (1 + u) * (1 + u) ^ (1 / 2 : ℝ) = (1 + u) ^ (3 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (1 + u)]
      rw [← Real.rpow_add h1]; norm_num
    rw [e1, e2, ← Real.rpow_add h1]; norm_num
  have ha := area_nonneg
  have hu2 : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.le _
  rw [wt, grw, abs_mul, abs_mul, abs_of_nonneg ha, show 2 - 1 = 1 from rfl, pow_one, abs_of_pos hu, Real.norm_eq_abs, abs_of_pos hu]
  calc area * u * |φ 0 (u • e₁ 2)| * ((1 + u) * u ^ (-(1 / 2 : ℝ))) = area * |φ 0 (u • e₁ 2)| * ((1 + u) * (u * u ^ (-(1 / 2 : ℝ)))) := by ring
    _ ≤ area * (s * ((1 + u) ^ 4)⁻¹) * ((1 + u) * (1 + u) ^ (1 / 2 : ℝ)) := by gcongr
    _ = area * s * (((1 + u) ^ 4)⁻¹ * ((1 + u) * (1 + u) ^ (1 / 2 : ℝ))) := by ring
    _ = _ := by rw [e]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2}

/-- Minkowski: a process over the radii with `‖Y_u‖ ≤ B (1+u) u^{-1/2}` -/
theorem minkowski {φ : Space 2 → Test 2} {s : ℝ} (hs : IsSmall φ s) (h0 : 0 ≤ s) {Y : Ω → ℝ → ℝ} (hY : Measurable fun q : Ω × ℝ => Y q.1 q.2)
    (hY2 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), MemLp (fun ω => Y ω u) 2 P) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u : ℝ, 0 < u → l2SecF2b P Y u ≤ B * grw u) :
    Integrable (fun u => |wt (φ 0) u| * l2SecF2b P Y u) (volume.restrict (Ioi (0 : ℝ))) ∧
      ∫ ω, (∫ u in Ioi (0 : ℝ), wt (φ 0) u * Y ω u) ^ 2 ∂P ≤ (area * J) ^ 2 * s ^ 2 * B ^ 2 := by
  have hle : ∀ u : ℝ, 0 < u → |wt (φ 0) u| * l2SecF2b P Y u ≤ B * (area * s) * (1 + ‖u‖) ^ (-(5 / 2 : ℝ)) := fun u hu => by
    calc _ ≤ |wt (φ 0) u| * (B * grw u) := mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg _)
      _ = B * (|wt (φ 0) u| * grw u) := by ring
      _ ≤ B * (area * s * (1 + ‖u‖) ^ (-(5 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (wt_mul_le hs h0 hu) hB
      _ = _ := by ring
  have hd : Integrable (fun u : ℝ => B * (area * s) * (1 + ‖u‖) ^ (-(5 / 2 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := (integrable_J.integrableOn).const_mul _
  have hle' : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), |wt (φ 0) u| * l2SecF2b P Y u ≤ B * (area * s) * (1 + ‖u‖) ^ (-(5 / 2 : ℝ)) := (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hle)
  have hi : Integrable (fun u => |wt (φ 0) u| * l2SecF2b P Y u) (volume.restrict (Ioi (0 : ℝ))) := by
    refine hd.mono' ((continuous_wt _).abs.measurable.mul (measurable_l2SecF2b hY)).aestronglyMeasurable (hle'.mono fun u hu => ?_)
    rwa [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (l2SecF2b_nonneg P Y u)]
  refine ⟨hi, (integral_sq_integral_le_F2b (continuous_wt _).measurable hY hY2 hi).trans ?_⟩
  have h1 := integral_mono_ae hi hd hle'
  rw [integral_const_mul] at h1
  have h2 := pow_le_pow_left₀ (integral_nonneg fun u => mul_nonneg (abs_nonneg _) (l2SecF2b_nonneg P Y u)) h1 2
  refine h2.trans (le_of_eq ?_)
  change (B * (area * s) * J) ^ 2 = _
  ring

theorem ae_radial (hh : IsNormalizedLGF h P) {φ : Space 2 → Test 2} {s : ℝ} (hs : IsSmall φ s) (x : Space 2) :
    ∀ᵐ ω ∂P, h ω (φ x) = ∫ u in Ioi (0 : ℝ), wt (φ 0) u * sphScaleF2b h 1 x ω u := by
  have hax : ∀ r : ℝ, 0 ≤ r → φ x (x + r • e₁ 2) = φ 0 (r • e₁ 2) := fun r hr => by rw [hs.radial, add_sub_cancel_left, norm_smul_e₁ hr]
  have hφ : ∀ w, φ x w = φ x (x + ‖w - x‖ • e₁ 2) := fun w => by rw [hax _ (norm_nonneg _), hs.radial]
  filter_upwards [HigherDimLQGMetric.l2b_ae_radial_pairing le_rfl hh.1 (φ x) x hφ] with ω hω
  rw [hω, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [wt, area, sphScaleF2b, one_mul]
  rw [hax r (le_of_lt hr)]
  ring

/-- **The two moments.** -/
theorem exists_moments (R : ℝ) (hR : 0 ≤ R) : ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2}, IsNormalizedLGF h P →
    ∀ {φ : Space 2 → Test 2} {s : ℝ}, IsSmall φ s → 0 ≤ s →
      (∀ x : Space 2, ‖x‖ ≤ R → ∫ ω, (h ω (φ x)) ^ 2 ∂P ≤ A * s ^ 2) ∧ ∀ x y : Space 2, ∫ ω, (h ω (φ x) - h ω (φ y)) ^ 2 ∂P ≤ A * s ^ 2 * ‖x - y‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_sphereAvg_sub_le_F2b (d := 2) le_rfl
  refine ⟨(area * J) ^ 2 * (C * (R + 1)) + 1, by positivity, fun {Ω} _ {P} _ {h} hh {φ s} hs h0 => ?_⟩
  have hm := fun x => measurable_sphScaleF2b hh 1 x
  have hL := fun x => ae_memLp_sphScaleF2b le_rfl hh one_pos x
  have hgrw : ∀ {u : ℝ}, 0 < u → grw u ^ 2 = (1 + u) ^ 2 / u := fun {u} hu => by
    rw [grw, mul_pow, ← Real.rpow_natCast (u ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hu.le]
    norm_num
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hgrw0 : ∀ {u : ℝ}, 0 < u → 0 ≤ grw u := fun {u} hu => mul_nonneg (by linarith) (Real.rpow_nonneg hu.le _)
  have key : ∀ (R : ℝ), 0 ≤ R → ∀ x : Space 2, ‖x‖ ≤ R → ∀ u : ℝ, 0 < u → l2SecF2b P (sphScaleF2b h 1 x) u ≤ √(C * (R + 1)) * grw u := fun R hR x hx u hu => by
    have h1 : ∫ ω, sphScaleF2b h 1 x ω u ^ 2 ∂P ≤ C * (R + 1) * grw u ^ 2 := by
      have h2 := hC hh.1 hu one_pos x 0
      have h3 : ∫ ω, sphScaleF2b h 1 x ω u ^ 2 ∂P = ∫ ω, (sphereAvg (h ω) u x - sphereAvg (h ω) 1 0) ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hh.2] with ω hω
        simp only [sphScaleF2b, one_mul, hω, sub_zero]
      rw [h3, hgrw hu]
      refine h2.trans ?_
      rw [sub_zero, div_le_iff₀ (lt_min hu one_pos)]
      have h4 : ‖x‖ + |u - 1| ≤ (R + 1) * (1 + u) := by
        have : |u - 1| ≤ u + 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith [mul_nonneg hR hu.le]
      have h5 : 1 + u ≤ (1 + u) ^ 2 / u * min u 1 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hu]
        rcases le_total u 1 with h | h
        · rw [min_eq_left h]; nlinarith [mul_pos hu hu]
        · rw [min_eq_right h]; nlinarith
      calc C * (‖x‖ + |u - 1|) ≤ C * ((R + 1) * (1 + u)) := mul_le_mul_of_nonneg_left h4 hC0
        _ ≤ C * ((R + 1) * ((1 + u) ^ 2 / u * min u 1)) := by gcongr
        _ = _ := by ring
    unfold l2SecF2b
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hgrw0 hu)]
  constructor
  · intro x hx
    have h1 := (minkowski hs h0 (hm x) (hL x) (Real.sqrt_nonneg _) (key R hR x hx)).2
    rw [Real.sq_sqrt (by positivity)] at h1
    have h2 : ∫ ω, (h ω (φ x)) ^ 2 ∂P = ∫ ω, (∫ u in Ioi (0 : ℝ), wt (φ 0) u * sphScaleF2b h 1 x ω u) ^ 2 ∂P :=
      integral_congr_ae ((ae_radial hh hs x).mono fun ω hω => by simp only [hω])
    rw [h2]
    nlinarith [sq_nonneg s]
  · intro x y
    have hi := fun x : Space 2 => (minkowski hs h0 (hm x) (hL x) (Real.sqrt_nonneg _) (key ‖x‖ (norm_nonneg x) x le_rfl)).1
    let Y : Ω → ℝ → ℝ := fun ω u => sphScaleF2b h 1 x ω u - sphScaleF2b h 1 y ω u
    have hYm : Measurable fun q : Ω × ℝ => Y q.1 q.2 := (hm x).sub (hm y)
    have hY2 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), MemLp (fun ω => Y ω u) 2 P := by
      filter_upwards [hL x, hL y] with u h1 h2 using h1.sub h2
    have hYb : ∀ u : ℝ, 0 < u → l2SecF2b P Y u ≤ √(C * ‖x - y‖) * grw u := fun u hu => by
      have h1 : ∫ ω, Y ω u ^ 2 ∂P ≤ C * ‖x - y‖ * grw u ^ 2 := by
        have h2 := hC hh.1 hu hu x y
        rw [sub_self, abs_zero, add_zero, min_self] at h2
        simp only [Y, sphScaleF2b, one_mul]
        refine h2.trans ?_
        rw [hgrw hu, mul_div_assoc]
        rw [show C * ‖x - y‖ * ((1 + u) ^ 2 / u) = C * (‖x - y‖ * (1 + u) ^ 2 / u) by ring]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hu.le) hC0
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith))
      unfold l2SecF2b
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hgrw0 hu)]
    have h1 := (minkowski hs h0 hYm hY2 (Real.sqrt_nonneg _) hYb).2
    rw [Real.sq_sqrt (by positivity)] at h1
    have h2 : ∫ ω, (h ω (φ x) - h ω (φ y)) ^ 2 ∂P = ∫ ω, (∫ u in Ioi (0 : ℝ), wt (φ 0) u * Y ω u) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_radial hh hs x, ae_radial hh hs y, ae_integrable_mul_F2b (continuous_wt (φ 0)).measurable (hm x) (hL x) (hi x),
        ae_integrable_mul_F2b (continuous_wt (φ 0)).measurable (hm y) (hL y) (hi y)] with ω e1 e2 i1 i2
      simp only [e1, e2, Y, mul_sub]
      rw [integral_sub i1 i2]
    rw [h2]
    refine h1.trans ?_
    have h3 : 0 ≤ s ^ 2 * ‖x - y‖ := by positivity
    have h4 : 0 ≤ (area * J) ^ 2 * C * R := by positivity
    have h5 : (area * J) ^ 2 * s ^ 2 * (C * ‖x - y‖) = (area * J) ^ 2 * C * (s ^ 2 * ‖x - y‖) := by ring
    have h6 : ((area * J) ^ 2 * (C * (R + 1)) + 1) * s ^ 2 * ‖x - y‖ = (area * J) ^ 2 * C * (s ^ 2 * ‖x - y‖) + ((area * J) ^ 2 * C * R + 1) * (s ^ 2 * ‖x - y‖) := by ring
    rw [h5, h6]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) h3)

end AlmostSureLFPP.Nea
