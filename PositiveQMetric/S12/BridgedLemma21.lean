import PositiveQMetric.S12.Inputs
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Conv
import LQGMetric.Field.CircleAvgIndep

/-!
# Lemma 2.1, (2.5): `CoarseIncrementGaussianInput` for the actual coarse increments

SV-12.6 (paper p. 47, text lines 2484–2489: "The field's exact scale law and Gaussian
increment bound give `Var(h_{r_j}(y_j) − h_r(z)) ≤ j log 2 + C_geom`") consumes the named
input `CoarseIncrementGaussianInput μ Δ V C`: every increment `Δ j n` is centred Gaussian
with variance `V j ≤ j log 2 + C`. F-0 (Lemma 2.1, landed with no inputs) works with the
whole-space field `h`, a `HigherDimLQGMetric.IsWholeSpaceLGF` (the law `wholeSpaceLaw d`
of F-0 is characterized by `IsNormalizedLGF id`, whose first clause is `IsWholeSpaceLGF`).

`coarseIncrementGaussianInput_of_wholeSpaceLGF` proves the input for the literal sphere-average
increments `Δ j n = h^n_{2^{-j} r}(y_j) − h^n_r(z)` of any sequence of whole-space LGFs `h^n`
on the coupling, whenever the dyadic points stay within a fixed multiple of `r` of `z`
(`‖y_j − z‖ ≤ L r`, the normalized displacement of the boundary geometry). The variance is
the exact formula `IsWholeSpaceLGF.variance_sphereAvg_sub_eq` (independent of `n`), bounded
by `exists_abs_variance_sphereAvg_sub_sub_log_le`; Gaussianity: the increment is the a.s.
limit of pairings with zero-mass tests `sphMol − sphMol`, which are centred Gaussian by the
definition of `IsWholeSpaceLGF`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- The difference of two sphere averages of a whole-space LGF is centred Gaussian. -/
theorem hasGaussianLaw_sphereAvg_sub {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (z w : Space d) :
    HasGaussianLaw (fun ω => sphereAvg (h ω) r z - sphereAvg (h ω) R w) P ∧
      P[fun ω => sphereAvg (h ω) r z - sphereAvg (h ω) R w] = 0 := by
  have hd1 : 1 ≤ d := by omega
  let φ : ℕ → TestRd0 d := fun n =>
    ⟨sphMol ((2 : ℝ) ^ n)⁻¹ z r - sphMol ((2 : ℝ) ^ n)⁻¹ w R, by
      have hε : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
      have h1 := integral_sphMol hd1 hε z r
      have h2 := integral_sphMol hd1 hε w R
      have hi1 : Integrable (sphMol ((2 : ℝ) ^ n)⁻¹ z r : Space d → ℝ) :=
        (sphMol ((2 : ℝ) ^ n)⁻¹ z r).contDiff.continuous.integrable_of_hasCompactSupport
          (sphMol ((2 : ℝ) ^ n)⁻¹ z r).hasCompactSupport
      have hi2 : Integrable (sphMol ((2 : ℝ) ^ n)⁻¹ w R : Space d → ℝ) :=
        (sphMol ((2 : ℝ) ^ n)⁻¹ w R).contDiff.continuous.integrable_of_hasCompactSupport
          (sphMol ((2 : ℝ) ^ n)⁻¹ w R).hasCompactSupport
      change ∫ x, ((sphMol ((2 : ℝ) ^ n)⁻¹ z r : Space d → ℝ) x -
        (sphMol ((2 : ℝ) ^ n)⁻¹ w R : Space d → ℝ) x) = 0
      rw [integral_sub hi1 hi2, h1, h2, sub_self]⟩
  have hY : ∀ n, HasGaussianLaw (fun ω => h ω (φ n).1) P := fun n =>
    hh.gaussian.hasGaussianLaw_eval (φ n)
  have hc : ∀ n, P[fun ω => h ω (φ n).1] = 0 := fun n => hh.centered (φ n)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (φ n).1) atTop
      (𝓝 (sphereAvg (h ω) r z - sphereAvg (h ω) R w)) := by
    filter_upwards [hh.ae_exists_tendsto_sphereAvgSeq hd hr z,
      hh.ae_exists_tendsto_sphereAvgSeq hd hR w] with ω h1 h2
    have t := (tendsto_sphereAvgSeq_sphereAvg h1).sub (tendsto_sphereAvgSeq_sphereAvg h2)
    have heq : (fun n => h ω (φ n).1) =
        fun n => sphereAvgSeq (h ω) r z n - sphereAvgSeq (h ω) R w n := by
      funext n
      rw [sphereAvgSeq_eq_apply_sphMol, sphereAvgSeq_eq_apply_sphMol]
      exact map_sub (h ω) _ _
    rw [heq]
    exact t
  have hZ : AEMeasurable (fun ω => sphereAvg (h ω) r z - sphereAvg (h ω) R w) P :=
    (((measurable_sphereAvg_left r z).comp hh.measurable).sub
      ((measurable_sphereAvg_left R w).comp hh.measurable)).aemeasurable
  obtain ⟨hG, hm, -⟩ := LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hY hc hZ hlim
  exact ⟨hG, hm⟩

/-- The `n`-independent variance of the coarse increment `h_{r'}(y) − h_r(z)`. -/
def coarseIncrementVariance (d : ℕ) (r' r : ℝ) (y z : Space d) : ℝ :=
  Real.log (r / r') + 2 * sphEnergy d -
    2 * ∫ u, sphPot d (r⁻¹ • (y + r' • u - z)) ∂(unitSphereProb d)

/-- **Lemma 2.1, (2.5) ⟹ `CoarseIncrementGaussianInput`.** For whole-space LGFs `h n`
on the coupling, the literal coarse increments `h^n_{2^{-j} r}(y_j) − h^n_r(z)` with
`‖y_j − z‖ ≤ L r` are centred Gaussian with one variance `V j ≤ j log 2 + C` for all `n`. -/
theorem coarseIncrementGaussianInput_of_wholeSpaceLGF {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℕ → Ω → DistRd d) (hh : ∀ n, IsWholeSpaceLGF (h n) μ)
    {r : ℝ} (hr : 0 < r) (z : Space d) (y : ℕ → Space d) (L : ℝ)
    (hy : ∀ j, ‖y j - z‖ ≤ L * r) :
    ∃ C : ℝ, CoarseIncrementGaussianInput μ
      (fun j n ω => sphereAvg (h n ω) ((2 : ℝ) ^ (-(j : ℝ)) * r) (y j) -
        sphereAvg (h n ω) r z)
      (fun j => (coarseIncrementVariance d ((2 : ℝ) ^ (-(j : ℝ)) * r) r (y j) z).toNNReal) C := by
  obtain ⟨K, hK⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le hd L
  have hrj : ∀ j : ℕ, 0 < (2 : ℝ) ^ (-(j : ℝ)) * r := fun j => by positivity
  have hrjle : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ)) * r ≤ r := fun j => by
    have : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    nlinarith
  have hvar : ∀ (j n : ℕ), Var[fun ω => sphereAvg (h n ω) ((2 : ℝ) ^ (-(j : ℝ)) * r) (y j) -
      sphereAvg (h n ω) r z; μ] = coarseIncrementVariance d ((2 : ℝ) ^ (-(j : ℝ)) * r) r (y j) z :=
    fun j n => (hh n).variance_sphereAvg_sub_eq hd (hrj j) hr (y j) z
  refine ⟨K, fun j n => ?_, fun j => ?_⟩
  · obtain ⟨hG, hm⟩ := hasGaussianLaw_sphereAvg_sub hd (hh n) (hrj j) hr (y j) z
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, hm, hvar j n]
  · have hb := hK (hh 0) (hrj j) (hrjle j) (y j) z (hy j)
    rw [hvar j 0] at hb
    have hlog : Real.log (r / ((2 : ℝ) ^ (-(j : ℝ)) * r)) = (j : ℝ) * Real.log 2 := by
      have : r / ((2 : ℝ) ^ (-(j : ℝ)) * r) = (2 : ℝ) ^ (j : ℝ) := by
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
        rw [Real.rpow_neg (by norm_num)]
        field_simp
      rw [this, Real.log_rpow (by norm_num)]
    rw [hlog] at hb
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hb
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have := (abs_le.mp hb).2
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.hasGaussianLaw_sphereAvg_sub
#print axioms PositiveQMetric.coarseIncrementGaussianInput_of_wholeSpaceLGF
