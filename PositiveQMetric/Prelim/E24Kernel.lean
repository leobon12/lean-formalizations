import HigherDimLFPP.Field.BandsGraph
import HigherDimLFPP.TwoD.RemainderVar
import PositiveQMetric.Field.WhiteNoise

/-!
# The actual coarse-increment kernels in Lemma 2.9

The cutoff is positive and the kernel satisfies the source assumptions.
Pinning cancels in increments. All scale integrals are over `[c,∞)`.
-/

noncomputable section

open MeasureTheory Set Filter
open HigherDimLFPP
open scoped RealInnerProductSpace

namespace PositiveQMetric

/-- The white-noise integrand of `G_c(x)-G_c(z)`, after the common pinning
scalar cancels. It is square integrable at infinity by cancellation. -/
def e24CoarseVector {d : ℕ} (K : NoiseKernel d) (c : Scale) (x z : Rd d) : WN d :=
  bandVecM K.1 (Ici c.1) (Measure.dirac x) (Measure.dirac z)

theorem e24_coarse_pairable {d : ℕ} (K : NoiseKernel d) (c : Scale) (x z : Rd d) :
    IsPairable K.1 (Ici c.1) (Measure.dirac x) (Measure.dirac z) := by
  apply isPairable_of_subset_Ici K.2 measurableSet_Ici c.2 subset_rfl
    (Measure.dirac x) (Measure.dirac z) (by simp)
    (D := max ‖x‖ ‖z‖)
  · exact (ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2
      (le_max_left _ _)
  · exact (ae_dirac_iff (measurableSet_le continuous_norm.measurable measurable_const)).2
      (le_max_right _ _)

/-- The integrand of the source coarse increment, with no implicit
field-realization or covariance assumption. -/
theorem e24_coarse_representative {d : ℕ} (K : NoiseKernel d) (c : Scale) (x z : Rd d) :
    (e24CoarseVector K c x z : ℝ × Rd d → ℝ) =ᵐ[volume]
      fun p => (Ici c.1).indicator
        (fun s => scaleKernel K.1 s (x - p.2) - scaleKernel K.1 s (z - p.2)) p.1 := by
  refine (coeFn_bandVecM (e24_coarse_pairable K c x z)).trans ?_
  exact Eventually.of_forall fun p => by
    simp only [Pi.sub_apply, bandFun_apply, scaleConv, integral_dirac]
    by_cases hp : p.1 ∈ Ici c.1 <;> simp [hp]

/-- A single deterministic kernel constant controls every coarse increment
at every positive cutoff. This is the source translation estimate integrated
over scales, and is independent of Q. -/
theorem e24_coarse_norm_bound {d : ℕ} (K : NoiseKernel d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : Scale) (x z : Rd d),
      ‖e24CoarseVector K c x z‖ ^ 2 ≤ A * ‖x - z‖ ^ 2 / c.1 ^ 2 := by
  obtain ⟨L, hL, hLK⟩ := exists_one_sub_autoCorr_le K.2
  refine ⟨L + 1, by linarith, fun c x z => ?_⟩
  have hp := e24_coarse_pairable K c x z
  have hS : Ici c.1 ⊆ Ioi 0 := fun t ht => c.2.trans_le ht
  have hb : ∀ t ∈ Ici c.1,
      scalePair K.1 t (Measure.dirac x) (Measure.dirac z) (Measure.dirac x) (Measure.dirac z) ≤
        (2 * L * ‖x-z‖ ^ 2) * t ^ (-3 : ℝ) := by
    intro t ht
    have ht0 := hS ht
    have h := scalePair_dirac_self_le K.2 (fun v => (hLK v).2) ht0 x z
    simpa only [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_natCast, div_eq_mul_inv] using h
  have hi : IntegrableOn (fun t : ℝ => (2 * L * ‖x-z‖ ^ 2) * t ^ (-3 : ℝ)) (Ici c.1) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) c.2).const_mul _)
  have he : (∫ t in Ici c.1, (2 * L * ‖x-z‖ ^ 2) * t ^ (-3 : ℝ)) =
      L * ‖x-z‖ ^ 2 / c.1 ^ 2 := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) c.2,
      show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg c.2.le, Real.rpow_natCast]
    field_simp
    ring
  rw [e24CoarseVector, ← scaleCov_self,
    scaleCov_eq_integral K.2 measurableSet_Ici hS hp hp]
  calc
    _ ≤ ∫ t in Ici c.1, (2 * L * ‖x-z‖ ^ 2) * t ^ (-3 : ℝ) :=
      setIntegral_mono_on (integrableOn_scalePair K.2 measurableSet_Ici hS hp hp)
        hi measurableSet_Ici hb
    _ = L * ‖x-z‖ ^ 2 / c.1 ^ 2 := he
    _ ≤ (L+1) * ‖x-z‖ ^ 2 / c.1 ^ 2 := by gcongr; linarith

/-- Changing the first endpoint changes the anchored vector by precisely
the increment between those endpoints. -/
theorem e24_coarse_sub {d : ℕ} (K : NoiseKernel d) (c : Scale) (x y z : Rd d) :
    e24CoarseVector K c x z - e24CoarseVector K c y z = e24CoarseVector K c x y := by
  rw [e24CoarseVector, e24CoarseVector,
    bandVecM_sub_bandVecM K.2 (e24_coarse_pairable K c x z) (e24_coarse_pairable K c y z),
    add_comm (Measure.dirac z) (Measure.dirac y), bandVecM_add_right K.2]
  rfl

theorem e24_coarse_norm_le {d : ℕ} (K : NoiseKernel d) :
    ∃ H : ℝ, 0 < H ∧ ∀ (c : Scale) (x z : Rd d),
      ‖e24CoarseVector K c x z‖ ≤ H * ‖x-z‖ / c.1 := by
  obtain ⟨A, hA, ha⟩ := e24_coarse_norm_bound K
  refine ⟨Real.sqrt A, Real.sqrt_pos.2 hA, fun c x z => ?_⟩
  have hc0 := c.2
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
  simpa only [div_pow, mul_pow, Real.sq_sqrt hA.le] using ha c x z

/-- The covariance of two coarse increments only uses their common
scale range. This is the scale-space projection step in the source proof. -/
theorem e24_coarse_inner_common {d : ℕ} (K : NoiseKernel d) (c c' : Scale)
    (hcc : c.1 ≤ c'.1) (x z y w : Rd d) :
    ⟪e24CoarseVector K c x z, e24CoarseVector K c' y w⟫ =
      ⟪e24CoarseVector K c' x z, e24CoarseVector K c' y w⟫ := by
  have hs : Ici c'.1 ⊆ Ici c.1 := Ici_subset_Ici.2 hcc
  have hs0 : Ici c.1 ⊆ Ioi 0 := fun t ht => c.2.trans_le ht
  exact (TwoD.inner_bandVecM_of_subset K.2 measurableSet_Ici hs hs0
    (e24_coarse_pairable K c x z) (e24_coarse_pairable K c' y w)).2.trans
    (scaleCov_eq_integral K.2 measurableSet_Ici
      (fun t ht => c'.2.trans_le ht) (e24_coarse_pairable K c' x z)
      (e24_coarse_pairable K c' y w)).symm

/-- Absolute covariance bound for arbitrary locations and positive cutoffs.
In particular no independence of the deleted coarse fields is used. -/
theorem e24_coarse_inner_bound {d : ℕ} (K : NoiseKernel d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c c' : Scale) (x z y w : Rd d),
      |⟪e24CoarseVector K c x z, e24CoarseVector K c' y w⟫| ≤
        A * ‖x-z‖ * ‖y-w‖ / (max c.1 c'.1) ^ 2 := by
  obtain ⟨H, hH, hn⟩ := e24_coarse_norm_le K
  have ho (c c' : Scale) (hcc : c.1 ≤ c'.1) (x z y w : Rd d) :
      |⟪e24CoarseVector K c x z, e24CoarseVector K c' y w⟫| ≤
        H ^ 2 * ‖x-z‖ * ‖y-w‖ / c'.1 ^ 2 := by
    have hc0 := c'.2
    rw [e24_coarse_inner_common K c c' hcc]
    calc
      _ ≤ ‖e24CoarseVector K c' x z‖ * ‖e24CoarseVector K c' y w‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (H * ‖x-z‖ / c'.1) * (H * ‖y-w‖ / c'.1) :=
        mul_le_mul (hn c' x z) (hn c' y w) (norm_nonneg _) (by positivity)
      _ = H ^ 2 * ‖x-z‖ * ‖y-w‖ / c'.1 ^ 2 := by ring
  refine ⟨H^2, by positivity, fun c c' x z y w => ?_⟩
  rcases le_total c.1 c'.1 with h | h
  · simpa only [max_eq_right h] using ho c c' h x z y w
  · rw [real_inner_comm, max_eq_left h]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using ho c' c h y w x z

#print axioms e24_coarse_norm_bound
#print axioms e24_coarse_inner_bound

end PositiveQMetric
