import NonposCharge.Proofs.S08MeanCat

/-!
# Proposition 8.5 (`prop:conc`), part 4: the length of a graph

`lr_step`: second order upper bound for the length when the noise is shifted. `deriv_le_of_step`: a derivative from a one-sided bound for the increments.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ}

/-- `ℋ¹` -/
abbrev H1 (d : ℕ) : Measure (Space d) := Measure.hausdorffMeasure 1

theorem integrableOn_dens (ξ : ℝ) (a : ℕ) (f : C(Space d, ℝ)) {A : Set (Space d)} (hA : A ∈ segGraphs d) : IntegrableOn (dens ξ a f) A (H1 d) := by
  refine ⟨(measurable_dens ξ a f.continuous).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => dens_nonneg ξ a f x)]
  exact graphLen_lt_top ξ a f.continuous hA

theorem lr_eq (ξ : ℝ) (a n : ℕ) (f : Fld d) (A : Set (Space d)) : lr ξ a n f A = ∫ x in A, dens ξ a (f n) x ∂(H1 d) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => dens_nonneg ξ a _ x) (measurable_dens ξ a (f n).continuous).aestronglyMeasurable]
  rfl

theorem exp_le_quad {x c : ℝ} (h : |x| ≤ c) (hc : c ≤ 1) : Real.exp x ≤ 1 + x + c ^ 2 := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h.trans hc))).2
  have h2 : x ^ 2 ≤ c ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

variable (K : NoiseKernel d)

/-- the derivative of the length in the direction `v` -/
def dlen (ξ : ℝ) (a n : ℕ) (f : Fld d) (A : Set (Space d)) (v : WhiteNoiseIndex d) : ℝ :=
  ξ * ∫ x in A, dens ξ a (f n) x * ⟪v, bandKer K 0 (n : ℝ) x⟫ ∂(H1 d)

theorem integrableOn_dlen (ξ : ℝ) (a n : ℕ) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) (v : WhiteNoiseIndex d) :
    IntegrableOn (fun x => dens ξ a (f n) x * ⟪v, bandKer K 0 (n : ℝ) x⟫) A (H1 d) :=
  (integrableOn_dens ξ a (f n) hA).mul_bdd (c := √n * ‖v‖) ((continuous_const.inner (continuous_bandKer K _ _)).aestronglyMeasurable)
    (ae_of_all _ fun x => abs_inner_bandKer_le n v x)

/-- second order upper bound for the length -/
theorem lr_step {ξ : ℝ} (hξ : 0 < ξ) (a n : ℕ) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) (v : WhiteNoiseIndex d) {t : ℝ} (ht : 0 ≤ t)
    (htc : t * (ξ * (√n * ‖v‖)) ≤ 1) :
    lr ξ a n (f + kf K (t • v)) A ≤ lr ξ a n f A + t * dlen K ξ a n f A v + (t * (ξ * (√n * ‖v‖))) ^ 2 * lr ξ a n f A := by
  set c := ξ * (√n * ‖v‖)
  have h1 := integrableOn_dens ξ a (f n) hA
  have h2 := integrableOn_dlen K ξ a n f hA v
  have e : ∫ x in A, (dens ξ a (f n) x + t * ξ * (dens ξ a (f n) x * ⟪v, bandKer K 0 (n : ℝ) x⟫) + (t * c) ^ 2 * dens ξ a (f n) x) ∂(H1 d) =
      lr ξ a n f A + t * dlen K ξ a n f A v + (t * c) ^ 2 * lr ξ a n f A := by
    have h12 : IntegrableOn (fun x => dens ξ a (f n) x + t * ξ * (dens ξ a (f n) x * ⟪v, bandKer K 0 (n : ℝ) x⟫)) A (H1 d) := h1.add (h2.const_mul _)
    rw [integral_add h12 (h1.const_mul _), integral_add h1 (h2.const_mul _), integral_const_mul, integral_const_mul, lr_eq, dlen, mul_assoc]
  rw [← e, lr_eq]
  refine integral_mono (integrableOn_dens ξ a ((f + kf K (t • v)) n) hA) ((h1.add (h2.const_mul _)).add (h1.const_mul _)) fun x => ?_
  have h3 : dens ξ a ((f + kf K (t • v)) n) x = dens ξ a (f n) x * Real.exp (t * (ξ * ⟪v, bandKer K 0 (n : ℝ) x⟫)) := by
    rw [dens, dens, mul_assoc, ← Real.exp_add, Pi.add_apply, ContinuousMap.add_apply, kf_apply, inner_smul_left]
    simp only [conj_trivial]; ring_nf
  have h4 : |t * (ξ * ⟪v, bandKer K 0 (n : ℝ) x⟫)| ≤ t * c := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos hξ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_inner_bandKer_le n v x) hξ.le) ht
  have h5 := mul_le_mul_of_nonneg_left (exp_le_quad h4 htc) (dens_nonneg ξ a (f n) x)
  refine h3.le.trans (h5.trans (le_of_eq ?_))
  ring

/-- A derivative is bounded by a one-sided bound for the increments. -/
theorem deriv_le_of_step {φ : ℝ → ℝ} {A B C t₀ : ℝ} (h : HasDerivAt φ A 0) (ht₀ : 0 < t₀) (hs : ∀ t, 0 < t → t < t₀ → φ t - φ 0 ≤ t * B + t ^ 2 * C) : A ≤ B := by
  have h1 : Tendsto (fun t => t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) (𝓝 A) := by
    have := h.tendsto_slope_zero_right
    simpa using this
  have h2 : Tendsto (fun t : ℝ => B + t * C) (𝓝[>] 0) (𝓝 B) := by
    have : Tendsto (fun t : ℝ => B + t * C) (𝓝 0) (𝓝 (B + 0 * C)) := (Continuous.tendsto (by fun_prop) 0)
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  rw [inv_mul_le_iff₀ ht.1]
  linarith [hs t ht.1 ht.2]

end NonposCharge.Proofs.Mean
