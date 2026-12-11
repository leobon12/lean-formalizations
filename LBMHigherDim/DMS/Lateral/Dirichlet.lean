import LBMHigherDim.Prototype.DMS
import Mathlib

/-!
# [DMS21]'s Dirichlet space and `H₂(ℂ)` (blueprint L5B, Lemma L5B.16a)

[DMS21, §4.1.1, §4.1.4]'s Dirichlet space `H(ℂ)` is the completion, modulo constants, of the smooth `f` on `ℝ²` with
`‖f‖²_∇ = (2π)⁻¹ ∫ |∇f|² < ∞`. Through the isometry `f ↦ (2π)^{−1/2} ∇f` it is realized here as the closure, in
`L²(ℝ²; ℝ²)` (`L2Vec`), of the gradients of such `f` (`dirichletSpace`); the norm is `‖F‖_∇ = (2π)^{−1/2} ‖F‖_{L²}`.

* `circleMean f r = ∫ f(r u) dσ(u)` (`m_f(r)`, `σ` = host `unitSphereProb 2`);
* `annVec r` (`V_r(x) = ind_r(|x|) x/|x|²`, `ind_r = 1_{(1,r]} − 1_{(r,1]}`), `annVecL2 r ∈ L²` with
  `‖V_r‖² = 2π |log r|` (`norm_annVecL2_sq`, Mathlib's `integral_fun_norm_addHaar`);
* `circleFunctional r = (2π)⁻¹ ⟪V_r, ·⟫` (`ℓ_r`), a continuous linear functional on `L²(ℝ²; ℝ²)`;
* **`circleFunctional_gradient`**: `ℓ_r(∇f) = m_f(r) − m_f(1)` for `f ∈ C¹` with `∇f ∈ L²` (polar coordinates,
  `integral_eq_integral_toSphere` from Mathlib's `measurePreserving_homeomorphUnitSphereProd`, and the fundamental theorem of
  calculus along rays), so `ℓ_r` IS the continuous extension of `f ↦ m_f(r) − m_f(1)`;
* **`abs_circleFunctional_le`**, **`abs_circleMean_sub_le`**: `|ℓ_r(F)| ≤ |log r|^{1/2} ‖F‖_∇`;
* **`dirichletH2`** `= H(ℂ) ∩ ⋂_{r>0} ker ℓ_r`: **`isClosed_dirichletH2`**, **`separableSpace_dirichletSpace`**,
  **`separableSpace_dirichletH2`**, **`exists_countable_hilbertBasis_dirichletH2`** (a countable orthonormal basis), and
  **`gradient_mem_dirichletH2_iff`** (a smooth `f` lies in `H₂(ℂ)` iff `m_f` is constant).

This replaces the citation of [DMS21, Lemma 4.9] (audit R2-L5B #04). It is a faithfulness lemma (it justifies the meaning of
Definition L5B.4's lateral part); no proof of `theoremF` uses it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace LBMHigherDim.DMS.Lateral

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- `ind_r(s) = 1_{(1,r]}(s) − 1_{(r,1]}(s)`: the oriented indicator of the radii between `1` and `r`. -/
noncomputable def annInd (r s : ℝ) : ℝ := (Ioc 1 r).indicator 1 s - (Ioc r 1).indicator 1 s

/-- `V_r(x) = ind_r(|x|) x / |x|²`. -/
noncomputable def annVec (r : ℝ) (x : Rd 2) : Rd 2 := (annInd r ‖x‖ * (‖x‖ ^ 2)⁻¹) • x

theorem measurable_annInd (r : ℝ) : Measurable (annInd r) :=
  (measurable_one.indicator measurableSet_Ioc).sub (measurable_one.indicator measurableSet_Ioc)

theorem measurable_annVec (r : ℝ) : Measurable (annVec r) :=
  (((measurable_annInd r).comp measurable_norm).mul (measurable_norm.pow_const 2).inv).smul measurable_id

theorem annInd_of_one_le {r : ℝ} (hr : 1 ≤ r) (s : ℝ) : annInd r s = (Ioc 1 r).indicator 1 s := by
  have : Ioc r 1 = ∅ := Ioc_eq_empty (not_lt.2 hr)
  simp [annInd, this]

theorem annInd_of_le_one {r : ℝ} (hr : r ≤ 1) (s : ℝ) : annInd r s = -(Ioc r 1).indicator 1 s := by
  have : Ioc 1 r = ∅ := Ioc_eq_empty (not_lt.2 hr)
  simp [annInd, this]

theorem abs_annInd_le (r s : ℝ) : |annInd r s| ≤ 1 := by
  rcases le_total 1 r with hr | hr
  · rw [annInd_of_one_le hr]; by_cases h : s ∈ Ioc 1 r <;> simp [h]
  · rw [annInd_of_le_one hr]; by_cases h : s ∈ Ioc r 1 <;> simp [h]

theorem annInd_eq_zero_of_le {r s : ℝ} (hs : s ≤ min 1 r) : annInd r s = 0 := by
  have h1 : s ∉ Ioc 1 r := fun h => by linarith [h.1, min_le_left 1 r]
  have h2 : s ∉ Ioc r 1 := fun h => by linarith [h.1, min_le_right 1 r]
  simp [annInd, h1, h2]

theorem annInd_eq_zero_of_gt {r s : ℝ} (hs : max 1 r < s) : annInd r s = 0 := by
  have h1 : s ∉ Ioc 1 r := fun h => by linarith [h.2, le_max_right 1 r]
  have h2 : s ∉ Ioc r 1 := fun h => by linarith [h.2, le_max_left 1 r]
  simp [annInd, h1, h2]

theorem norm_annVec (r : ℝ) (x : Rd 2) : ‖annVec r x‖ = |annInd r ‖x‖| * ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [annVec]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [annVec, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ‖x‖ ^ 2)]
  field_simp

/-- `V_r ∈ L²` (bounded by `1/min(1,r)`, supported in the ball of radius `max(1,r)`). -/
theorem memLp_annVec {r : ℝ} (hr : 0 < r) : MemLp (annVec r) 2 (volume : Measure (Rd 2)) := by
  set R := max 1 r
  have hsupp : annVec r = (closedBall (0 : Rd 2) R).indicator (annVec r) := by
    funext x
    by_cases hx : x ∈ closedBall (0 : Rd 2) R
    · rw [indicator_of_mem hx]
    · have hRx : R < ‖x‖ := by simpa using hx
      rw [indicator_of_notMem hx, annVec, annInd_eq_zero_of_gt hRx, zero_mul, zero_smul]
  rw [hsupp, memLp_indicator_iff_restrict measurableSet_closedBall]
  have : IsFiniteMeasure ((volume : Measure (Rd 2)).restrict (closedBall 0 R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine MemLp.of_bound (measurable_annVec r).aestronglyMeasurable (min 1 r)⁻¹ (Eventually.of_forall fun x => ?_)
  rw [norm_annVec]
  have hm : 0 < min 1 r := lt_min one_pos hr
  by_cases hs : ‖x‖ ≤ min 1 r
  · rw [annInd_eq_zero_of_le hs, abs_zero, zero_mul]; positivity
  · rw [not_le] at hs
    calc |annInd r ‖x‖| * ‖x‖⁻¹ ≤ 1 * ‖x‖⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_annInd_le _ _) (by positivity)
      _ ≤ (min 1 r)⁻¹ := by rw [one_mul]; exact inv_anti₀ hm hs.le

/-- `L²(ℝ²; ℝ²)`, the space of square-integrable vector fields on the plane. -/
abbrev L2Vec : Type := Lp (Rd 2) 2 (volume : Measure (Rd 2))

/-- `V_r` as an element of `L²(ℝ²; ℝ²)` (`0` for `r ≤ 0`). -/
noncomputable def annVecL2 (r : ℝ) : L2Vec := if h : 0 < r then (memLp_annVec h).toLp (annVec r) else 0

theorem annVecL2_ae {r : ℝ} (hr : 0 < r) : (annVecL2 r : Rd 2 → Rd 2) =ᵐ[volume] annVec r := by
  rw [annVecL2, dite_eq_left_of_eq_true (eq_true hr)]; exact MemLp.coeFn_toLp _

/-- **The circle-mean functional** `ℓ_r(F) = (2π)⁻¹ ⟪V_r, F⟫_{L²}` (Lemma L5B.16a): on the gradient of a smooth `f` it is
`m_f(r) − m_f(1)` (`circleFunctional_gradient`). -/
noncomputable def circleFunctional (r : ℝ) : L2Vec →L[ℝ] ℝ := (2 * π)⁻¹ • innerSL ℝ (annVecL2 r)

theorem circleFunctional_apply (r : ℝ) (F : L2Vec) : circleFunctional r F = (2 * π)⁻¹ * ⟪annVecL2 r, F⟫ := by
  simp [circleFunctional]

theorem volume_real_ball_two : (volume : Measure (Rd 2)).real (ball 0 1) = π := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp [pi_pos.le]

theorem toSphere_real_univ_two : (volume : Measure (Rd 2)).toSphere.real univ = 2 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, volume_real_ball_two]
  norm_num

/-- `∫ |V_r|² = 2π |log r|`. -/
theorem integral_norm_annVec_sq {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖annVec r x‖ ^ 2 ∂(volume : Measure (Rd 2)) = 2 * π * |log r| := by
  have e : (fun x : Rd 2 => ‖annVec r x‖ ^ 2) = fun x => (fun y : ℝ => annInd r y ^ 2 * (y ^ 2)⁻¹) ‖x‖ := by
    funext x; rw [norm_annVec, mul_pow, sq_abs, inv_pow]
  rw [e, integral_fun_norm_addHaar volume (fun y : ℝ => annInd r y ^ 2 * (y ^ 2)⁻¹),
    finrank_euclideanSpace_fin, volume_real_ball_two]
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • (annInd r y ^ 2 * (y ^ 2)⁻¹) = |log r| := by
    rcases le_total 1 r with h | h
    · have hpt : ∀ y ∈ Ioi (0 : ℝ), y ^ (2 - 1) • (annInd r y ^ 2 * (y ^ 2)⁻¹) =
          (Ioc 1 r).indicator (fun y => y⁻¹) y := by
        intro y hy
        have hy0 : y ≠ 0 := (mem_Ioi.1 hy).ne'
        by_cases hy' : y ∈ Ioc 1 r
        · simp only [annInd_of_one_le h, indicator_of_mem hy', Pi.one_apply, one_pow, one_mul, smul_eq_mul]
          norm_num
          field_simp
        · simp [annInd_of_one_le h, indicator_of_notMem hy']
      have hsub : Ioi (0 : ℝ) ∩ Ioc 1 r = Ioc 1 r := inter_eq_right.2 fun y hy => mem_Ioi.2 (by linarith [hy.1])
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioc, hsub,
        ← intervalIntegral.integral_of_le h, integral_inv_of_pos one_pos (by linarith), div_one,
        abs_of_nonneg (log_nonneg h)]
    · have hpt : ∀ y ∈ Ioi (0 : ℝ), y ^ (2 - 1) • (annInd r y ^ 2 * (y ^ 2)⁻¹) =
          (Ioc r 1).indicator (fun y => y⁻¹) y := by
        intro y hy
        have hy0 : y ≠ 0 := (mem_Ioi.1 hy).ne'
        by_cases hy' : y ∈ Ioc r 1
        · simp only [annInd_of_le_one h, indicator_of_mem hy', Pi.one_apply, neg_sq, one_pow, one_mul, smul_eq_mul]
          norm_num
          field_simp
        · simp [annInd_of_le_one h, indicator_of_notMem hy']
      have hsub : Ioi (0 : ℝ) ∩ Ioc r 1 = Ioc r 1 := inter_eq_right.2 fun y hy => mem_Ioi.2 (by linarith [hy.1])
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioc, hsub,
        ← intervalIntegral.integral_of_le h, integral_inv_of_pos hr one_pos, log_div one_ne_zero hr.ne', log_one,
        zero_sub, abs_of_nonpos (log_nonpos hr.le h)]
  rw [h1, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- `‖V_r‖²_{L²} = 2π |log r|`. -/
theorem norm_annVecL2_sq {r : ℝ} (hr : 0 < r) : ‖annVecL2 r‖ ^ 2 = 2 * π * |log r| := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_norm_annVec_sq hr]
  refine integral_congr_ae ?_
  filter_upwards [annVecL2_ae hr] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- **Lemma L5B.16a, the bound**: `|ℓ_r(F)| ≤ |log r|^{1/2} ‖F‖_∇`, with `‖F‖_∇ = (2π)^{−1/2} ‖F‖_{L²}`. -/
theorem abs_circleFunctional_le {r : ℝ} (hr : 0 < r) (F : L2Vec) :
    |circleFunctional r F| ≤ √|log r| * (‖F‖ / √(2 * π)) := by
  have h2π : 0 < 2 * π := two_pi_pos
  rw [circleFunctional_apply, abs_mul, abs_inv, abs_of_pos h2π]
  have h1 := abs_real_inner_le_norm (annVecL2 r) F
  have hn : ‖annVecL2 r‖ = √(2 * π) * √|log r| := by
    rw [← sqrt_mul h2π.le, ← norm_annVecL2_sq hr, sqrt_sq (norm_nonneg _)]
  have hs : √(2 * π) ^ 2 = 2 * π := sq_sqrt h2π.le
  have hsp : 0 < √(2 * π) := sqrt_pos.2 h2π
  have key : (2 * π)⁻¹ * √(2 * π) = (√(2 * π))⁻¹ := by
    nth_rw 1 [← hs]
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hsp.ne', mul_one]
  calc (2 * π)⁻¹ * |⟪annVecL2 r, F⟫| ≤ (2 * π)⁻¹ * (‖annVecL2 r‖ * ‖F‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((2 * π)⁻¹ * √(2 * π)) * √|log r| * ‖F‖ := by rw [hn]; ring
    _ = √|log r| * (‖F‖ / √(2 * π)) := by rw [key]; ring


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Polar coordinates** (Mathlib's `measurePreserving_homeomorphUnitSphereProd`, unfolded): for integrable `G`,
`∫ G dμ = ∫_{u ∈ S} ∫_{s > 0} s^{n−1} G(s u) ds dμ.toSphere(u)`. -/
theorem integral_eq_integral_toSphere (μ : Measure E) [μ.IsAddHaarMeasure] (G : E → F) (hG : Integrable G μ) :
    ∫ x, G x ∂μ = ∫ u : sphere (0 : E) 1, ∫ s in Ioi (0 : ℝ),
      s ^ (Module.finrank ℝ E - 1) • G (s • (u : E)) ∂volume ∂μ.toSphere := by
  set n := Module.finrank ℝ E with hn
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → F := fun p => G ((p.2 : ℝ) • (p.1 : E)) with hg
  have hcomp : ∀ x : ({(0 : E)}ᶜ : Set E), g (homeomorphUnitSphereProd E x) = G x := by
    intro x
    have hx : (x : E) ≠ 0 := x.2
    simp only [hg, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe, smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have h1 : ∫ x, G x ∂μ = ∫ x : ({(0 : E)}ᶜ : Set E), G x ∂(μ.comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl G, restrict_compl_singleton]
  have h2 : ∫ x : ({(0 : E)}ᶜ : Set E), G x ∂(μ.comap (↑)) =
      ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integral_comp hemb g]
    exact integral_congr_ae (Eventually.of_forall fun x => (hcomp x).symm)
  have hint : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have : Integrable (fun x : ({(0 : E)}ᶜ : Set E) => G x) (μ.comap (↑)) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hG.integrableOn
    refine this.congr (Eventually.of_forall fun x => (hcomp x).symm)
  rw [h1, h2, integral_prod g hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  rw [Measure.volumeIoiPow]
  show ∫ s : Ioi (0 : ℝ), G ((s : ℝ) • (u : E)) ∂(Measure.comap Subtype.val volume).withDensity
      (fun r : Ioi (0 : ℝ) => ((Real.toNNReal ((r : ℝ) ^ (n - 1)) : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
    (fun a : ℝ => Real.toNNReal (a ^ (n - 1)) • G (a • (u : E)))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The circle mean `m_f(r) = ∫ f(r u) dσ(u)`, `σ` the uniform probability on the unit circle (host `unitSphereProb 2`). -/
noncomputable def circleMean (f : Rd 2 → ℝ) (r : ℝ) : ℝ := ∫ u, f (r • u) ∂(unitSphereProb 2)

theorem circleMean_eq (f : Rd 2 → ℝ) (r : ℝ) :
    circleMean f r = (2 * π)⁻¹ * ∫ u : sphere (0 : Rd 2) 1, f (r • (u : Rd 2)) ∂(volume : Measure (Rd 2)).toSphere := by
  rw [circleMean, unitSphereProb, integral_smul_measure,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, ENNReal.toReal_inv,
    ← measureReal_def, toSphere_real_univ_two, smul_eq_mul]

/-- On the ray through `u`, `s ↦ f(s u)` has derivative `Df(s u) u`, and `∫_1^r Df(s u) u ds = f(r u) − f(u)`. -/
theorem integral_fderiv_ray {f : Rd 2 → ℝ} (hf : ContDiff ℝ 1 f) (u : Rd 2) (r : ℝ) :
    ∫ s in (1 : ℝ)..r, fderiv ℝ f (s • u) u = f (r • u) - f u := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (s • u)) (fderiv ℝ f (s • u) u) s := by
    intro s
    have hl : HasDerivAt (fun t : ℝ => t • u) u s := by simpa using (hasDerivAt_id s).smul_const u
    exact ((hf.differentiable one_ne_zero) (s • u)).hasFDerivAt.comp_hasDerivAt s hl
  have hc : Continuous fun s : ℝ => fderiv ℝ f (s • u) u :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _), one_smul]

/-- **Lemma L5B.16a, the identity**: for `f ∈ C¹` with `∇f ∈ L²`, `ℓ_r(∇f) = m_f(r) − m_f(1)`. -/
theorem circleFunctional_gradient {f : Rd 2 → ℝ} (hf : ContDiff ℝ 1 f) (hg : MemLp (gradient f) 2 volume) {r : ℝ}
    (hr : 0 < r) : circleFunctional r (hg.toLp (gradient f)) = circleMean f r - circleMean f 1 := by
  rw [circleFunctional_apply, L2.inner_def]
  have hae : (fun x => ⟪(annVecL2 r : Rd 2 → Rd 2) x, (hg.toLp (gradient f) : Rd 2 → Rd 2) x⟫) =ᵐ[volume]
      fun x => ⟪annVec r x, gradient f x⟫ := by
    filter_upwards [annVecL2_ae hr, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun x => ⟪annVec r x, gradient f x⟫) volume :=
    (L2.integrable_inner (annVecL2 r) (hg.toLp _)).congr hae
  rw [integral_eq_integral_toSphere volume _ hint, finrank_euclideanSpace_fin]
  have hinner : ∀ u : sphere (0 : Rd 2) 1, ∫ s in Ioi (0 : ℝ), s ^ (2 - 1) • ⟪annVec r (s • (u : Rd 2)),
      gradient f (s • (u : Rd 2))⟫ = f (r • (u : Rd 2)) - f ((1 : ℝ) • (u : Rd 2)) := by
    intro u
    have hu : ‖(u : Rd 2)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    set D : ℝ → ℝ := fun s => fderiv ℝ f (s • (u : Rd 2)) u with hD
    have hDc : Continuous D :=
      ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
    have hpt : ∀ s ∈ Ioi (0 : ℝ), s ^ (2 - 1) • ⟪annVec r (s • (u : Rd 2)), gradient f (s • (u : Rd 2))⟫ =
        (Ioc 1 r).indicator D s - (Ioc r 1).indicator D s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hn : ‖s • (u : Rd 2)‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
      have hpow : s ^ (2 - 1) = s := by norm_num
      have hDs : fderiv ℝ f (s • (u : Rd 2)) u = D s := rfl
      rw [annVec, hn, smul_smul, real_inner_smul_left, inner_gradient_right, conj_trivial, smul_eq_mul, hpow, hDs,
        annInd]
      have hs0' : s ≠ 0 := hs0.ne'
      by_cases h1 : s ∈ Ioc 1 r
      · have h2 : s ∉ Ioc r 1 := fun h2 => by linarith [h1.1, h2.2]
        simp only [indicator_of_mem h1, indicator_of_notMem h2, Pi.one_apply, sub_zero]
        field_simp
      · by_cases h2 : s ∈ Ioc r 1
        · simp only [indicator_of_mem h2, indicator_of_notMem h1, Pi.one_apply, zero_sub]
          field_simp
        · simp only [indicator_of_notMem h1, indicator_of_notMem h2, sub_zero, zero_mul, mul_zero]
    have hsub1 : Ioi (0 : ℝ) ∩ Ioc 1 r = Ioc 1 r := inter_eq_right.2 fun y hy => mem_Ioi.2 (by linarith [hy.1])
    have hsub2 : Ioi (0 : ℝ) ∩ Ioc r 1 = Ioc r 1 := inter_eq_right.2 fun y hy => mem_Ioi.2 (by linarith [hy.1])
    have hi1 : IntegrableOn ((Ioc 1 r).indicator D) (Ioi 0) :=
      ((hDc.integrableOn_Icc (a := 1) (b := r)).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc |>.integrableOn
    have hi2 : IntegrableOn ((Ioc r 1).indicator D) (Ioi 0) :=
      ((hDc.integrableOn_Icc (a := r) (b := 1)).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc |>.integrableOn
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub hi1 hi2,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc, hsub1, hsub2, one_smul,
      ← integral_fderiv_ray (hf := hf) (u := (u : Rd 2)) (r := r)]
    rfl
  rw [integral_congr_ae (Eventually.of_forall hinner)]
  have hcont : ∀ c : ℝ, Integrable (fun u : sphere (0 : Rd 2) 1 => f (c • (u : Rd 2))) (volume : Measure (Rd 2)).toSphere :=
    fun c => Continuous.integrable_of_hasCompactSupport
      (hf.continuous.comp (by fun_prop : Continuous fun u : sphere (0 : Rd 2) 1 => c • (u : Rd 2))) (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hcont r) (hcont 1), circleMean_eq, circleMean_eq]
  ring

/-- **Lemma L5B.16a, the bound for smooth `f`**: `|m_f(r) − m_f(1)| ≤ |log r|^{1/2} ‖f‖_∇`, `‖f‖_∇ = (2π)^{−1/2} ‖∇f‖_{L²}`. -/
theorem abs_circleMean_sub_le {f : Rd 2 → ℝ} (hf : ContDiff ℝ 1 f) (hg : MemLp (gradient f) 2 volume) {r : ℝ}
    (hr : 0 < r) : |circleMean f r - circleMean f 1| ≤ √|log r| * (‖hg.toLp (gradient f)‖ / √(2 * π)) := by
  rw [← circleFunctional_gradient hf hg hr]
  exact abs_circleFunctional_le hr _

/-- The gradients of smooth functions of finite Dirichlet energy, as elements of `L²(ℝ²; ℝ²)`. -/
def gradSet : Set L2Vec :=
  {F | ∃ f : Rd 2 → ℝ, ContDiff ℝ ∞ f ∧ ∃ hg : MemLp (gradient f) 2 volume, F = hg.toLp (gradient f)}

/-- **[DMS21]'s Dirichlet space `H(ℂ)`** (§4.1.1, §4.1.4): the completion, modulo constants, of the smooth `f` with
`‖f‖²_∇ = (2π)⁻¹ ∫ |∇f|² < ∞`, realized through the isometry `f ↦ (2π)^{−1/2} ∇f` as the closure in `L²(ℝ²; ℝ²)` of the
gradients of such `f` (the gradient forgets exactly the additive constant). -/
noncomputable def dirichletSpace : Submodule ℝ L2Vec := (Submodule.span ℝ gradSet).topologicalClosure

/-- **`H₂(ℂ)`** (Lemma L5B.16a): the elements of `H(ℂ)` with a common mean on all circles centred at `0`, i.e. `⋂_{r>0} ker ℓ_r`. -/
noncomputable def dirichletH2 : Submodule ℝ L2Vec :=
  dirichletSpace ⊓ ⨅ (r : ℝ) (_ : 0 < r), LinearMap.ker (circleFunctional r : L2Vec →ₗ[ℝ] ℝ)

theorem isClosed_dirichletSpace : IsClosed (dirichletSpace : Set L2Vec) :=
  Submodule.isClosed_topologicalClosure _

/-- **Lemma L5B.16a**: `H₂(ℂ)` is a closed subspace of `H(ℂ)`. -/
theorem isClosed_dirichletH2 : IsClosed (dirichletH2 : Set L2Vec) := by
  rw [dirichletH2, Submodule.coe_inf]
  refine isClosed_dirichletSpace.inter ?_
  rw [Submodule.coe_iInf]
  refine isClosed_iInter fun r => ?_
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ => (circleFunctional r).isClosed_ker

theorem dirichletH2_le : dirichletH2 ≤ dirichletSpace := inf_le_left

instance : CompleteSpace dirichletSpace := isClosed_dirichletSpace.completeSpace_coe

instance : CompleteSpace dirichletH2 := isClosed_dirichletH2.completeSpace_coe

/-- **Lemma L5B.16a**: `H(ℂ)` is separable (a subspace of the separable space `L²(ℝ²; ℝ²)`). -/
theorem separableSpace_dirichletSpace : TopologicalSpace.SeparableSpace dirichletSpace := inferInstance

/-- **Lemma L5B.16a**: `H₂(ℂ)` is separable. -/
theorem separableSpace_dirichletH2 : TopologicalSpace.SeparableSpace dirichletH2 := inferInstance

/-- An orthonormal set in a separable inner product space is countable (distinct elements are at distance `√2`). -/
theorem countable_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {w : Set H} (hw : Orthonormal ℝ ((↑) : w → H)) : w.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => ball x (1 / 2)) ?_ (fun _ _ => isOpen_ball)
    (fun x _ => ⟨x, mem_ball_self (by norm_num)⟩)
  intro x hx y hy hxy
  refine ball_disjoint_ball ?_
  have hx1 : ‖x‖ = 1 := hw.1 ⟨x, hx⟩
  have hy1 : ‖y‖ = 1 := hw.1 ⟨y, hy⟩
  have hxy0 : ⟪x, y⟫ = 0 := hw.2 (fun h => hxy (congrArg Subtype.val h : (⟨x, hx⟩ : w).1 = (⟨y, hy⟩ : w).1))
  have hsq : ‖x - y‖ ^ 2 = 2 := by rw [@norm_sub_sq_real, hx1, hy1, hxy0]; ring
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

/-- **Lemma L5B.16a**: `H₂(ℂ)` has a countable orthonormal (Hilbert) basis. -/
theorem exists_countable_hilbertBasis_dirichletH2 :
    ∃ (w : Set dirichletH2) (b : HilbertBasis w ℝ dirichletH2), ⇑b = ((↑) : w → dirichletH2) ∧ w.Countable := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ dirichletH2
  refine ⟨w, b, hb, countable_of_orthonormal ?_⟩
  rw [← hb]
  exact b.orthonormal

/-- **Lemma L5B.16a, last sentence**: a smooth `f` of finite Dirichlet energy lies in `H₂(ℂ)` iff its circle mean is
constant. -/
theorem gradient_mem_dirichletH2_iff {f : Rd 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : MemLp (gradient f) 2 volume) :
    hg.toLp (gradient f) ∈ dirichletH2 ↔ ∀ r : ℝ, 0 < r → circleMean f r = circleMean f 1 := by
  have hmem : hg.toLp (gradient f) ∈ dirichletSpace :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, hg, rfl⟩)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  simp only [dirichletH2, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, hmem, true_and]
  refine forall₂_congr fun r hr => ?_
  rw [ContinuousLinearMap.coe_coe, circleFunctional_gradient hf1 hg hr, sub_eq_zero]

end LBMHigherDim.DMS.Lateral
