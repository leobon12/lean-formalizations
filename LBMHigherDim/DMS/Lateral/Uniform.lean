import LBMHigherDim.Prototype.DMS
import HigherDimLQGMetric.Sphere.Cont
import Mathlib

/-!
# Uniform convergence of the mollified sphere averages of continuous and radial functions (blueprint L5B, Lemma L5B.20(b))

The mollified sphere averages `g^{(n)}_r(z) = ∫ ⟨g, ψ_{n, z + r u}⟩ dσ(u)` (host `sphereAvgSeq`) of
* a continuous function `f` converge to the spherical mean `∫ f(z + r u) dσ(u)` uniformly in `r ∈ [−M, M]`
  (`tendstoUniformlyOn_sphereAvgSeq_ofCont`; the pointwise statement is the host's `tendsto_sphereAvgSeq_ofCont`);
* a radial function `x ↦ R(|x|)`, `R` continuous on `(0, ∞)` and `x ↦ R(|x|)` locally integrable, converge at `z = 0` to `R(r)`
  uniformly in `r ∈ [a, b]`, `0 < a` (`tendstoUniformlyOn_sphereAvgSeq_ofFun_radial`): the uniform version of GMCTilings'
  `Cone.tendsto_sphereAvgSeq_ofFun_radial` (Cone/RadialDist.lean:129), by the same comparison with the continuous function
  `x ↦ R(max(|x|, a/2))` (blueprint L5B, proof of Lemma L5B.20(b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric

namespace LBMHigherDim.DMS.Lateral

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem unitSphereProb_real_univ_le_one (d : ℕ) : (unitSphereProb d).real univ ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using unitSphereProb_univ_le_one d)

/-- `(2^n)⁻¹ < c` for all large `n`, when `0 < c`. -/
theorem eventually_two_pow_inv_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ < c := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  exact h.eventually_lt_const hc

/-- **Uniform version of `tendsto_sphereAvgSeq_ofCont`**: for continuous `f`, the mollified sphere averages converge to the
spherical means uniformly in `r ∈ [−M, M]`. -/
theorem tendstoUniformlyOn_sphereAvgSeq_ofCont (f : C(Rd d, ℝ)) (z : Rd d) (M : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (r : ℝ) => sphereAvgSeq (ofCont f) r z n)
      (fun r => ∫ u, f (z + r • u) ∂(unitSphereProb d)) atTop (Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hK : IsCompact (closedBall z (|M| + 1)) := isCompact_closedBall z _
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous f.continuous.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [eventually_two_pow_inv_lt (lt_min hδ one_pos)] with n hpow r hr
  have hrM : |r| ≤ |M| := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2, le_abs_self M, neg_abs_le M]
  have hpt : ∀ u ∈ sphere (0 : Rd d) 1, |f (z + r • u) - ofCont f (bumpTest n (z + r • u))| ≤ ε / 2 := by
    intro u hu
    rw [abs_sub_comm]
    refine abs_ofCont_bumpTest_sub_le f fun y hy => ?_
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hru : ‖r • u‖ = |r| := by rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
    have hx : z + r • u ∈ closedBall z (|M| + 1) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hru]; linarith
    have hy' : y ∈ closedBall z (|M| + 1) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖y - z‖ ≤ ‖y - (z + r • u)‖ + ‖r • u‖ := by
        calc ‖y - z‖ = ‖(y - (z + r • u)) + r • u‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h2 : ‖y - (z + r • u)‖ < 1 := hy.trans (hpow.trans_le (min_le_right _ _))
      linarith
    have := hfδ y hy' (z + r • u) hx (by rw [dist_eq_norm]; exact hy.trans (hpow.trans_le (min_le_left _ _)))
    rw [Real.dist_eq] at this
    exact this.le
  have hint1 := integrable_apply_bumpTest_sphere (ofCont f) n r z
  have hint2 : Integrable (fun u => f (z + r • u)) (unitSphereProb d) :=
    integrable_unitSphereProb_of_continuous (by fun_prop)
  rw [Real.dist_eq, sphereAvgSeq, ← integral_sub hint2 hint1]
  have hb : ∀ᵐ u ∂(unitSphereProb d), ‖f (z + r • u) - ofCont f (bumpTest n (z + r • u))‖ ≤ ε / 2 := by
    filter_upwards [ae_unitSphereProb_mem_sphere d] with u hu
    rw [Real.norm_eq_abs]; exact hpt u hu
  have h1 := norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at h1
  have h2 := unitSphereProb_real_univ_le_one d
  calc _ ≤ ε / 2 * (unitSphereProb d).real univ := h1
    _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left h2 (half_pos hε).le
    _ < ε := by linarith

/-- **Uniform version of GMCTilings' `tendsto_sphereAvgSeq_ofFun_radial`** (blueprint L5B, proof of Lemma L5B.20(b)): for `R`
continuous on `(0, ∞)` with `x ↦ R(|x|)` locally integrable, the mollified sphere averages at `0` of the radial distribution
`x ↦ R(|x|)` converge to `R(r)` uniformly in `r ∈ [a, b]`, `0 < a`. -/
theorem tendstoUniformlyOn_sphereAvgSeq_ofFun_radial (hd : 1 ≤ d) {R : ℝ → ℝ} (hc : ContinuousOn R (Ioi 0))
    (hL : LocallyIntegrable (fun x : Rd d => R ‖x‖) volume) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun (n : ℕ) (r : ℝ) => sphereAvgSeq (Distribution.ofFun ⊤ (fun x : Rd d => R ‖x‖) volume ⊤ : DistRd d) r 0 n)
      R atTop (Icc a b) := by
  have ha2 : 0 < a / 2 := half_pos ha
  let f : C(Rd d, ℝ) := ⟨fun x => R (max ‖x‖ (a / 2)), hc.comp_continuous (by fun_prop) fun x =>
    lt_of_lt_of_le ha2 (le_max_right _ _)⟩
  have hLon : LocallyIntegrableOn (fun x : Rd d => R ‖x‖) ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume :=
    GMCTilings.Cone.locallyIntegrableOn_top_iff.2 hL
  -- for large `n` the two mollified values agree on every sphere of radius `r ≥ a`
  have hpair : ∀ᶠ n : ℕ in atTop, EqOn
      (fun r => sphereAvgSeq (ofCont f) r 0 n)
      (fun r => sphereAvgSeq (Distribution.ofFun ⊤ (fun x : Rd d => R ‖x‖) volume ⊤ : DistRd d) r 0 n) (Icc a b) := by
    filter_upwards [eventually_two_pow_inv_lt ha2] with n hn r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    simp only
    unfold sphereAvgSeq
    refine integral_congr_ae ?_
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    rw [Distribution.ofFun_apply hLon, ofCont_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    by_cases hy : ((2 : ℝ) ^ n)⁻¹ ≤ ‖y - (0 + r • u)‖
    · rw [show (bumpTest n (0 + r • u)) y = 0 from bumpTest_eq_zero hy]
      simp
    · have hyu : ‖y - (0 + r • u)‖ < a / 2 := lt_trans (not_le.1 hy) hn
      have hnorm : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      rw [zero_add] at hyu
      have htri : ‖r • u‖ ≤ ‖y‖ + ‖y - r • u‖ := by
        calc ‖r • u‖ = ‖y - (y - r • u)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      rw [hnorm] at htri
      have hmax : max ‖y‖ (a / 2) = ‖y‖ := max_eq_left (by linarith [hr.1])
      show _ * R (max ‖y‖ (a / 2)) = _ * R ‖y‖
      rw [hmax]
  have hlim : EqOn (fun r => ∫ u, f (0 + r • u) ∂(unitSphereProb d)) R (Icc a b) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    have := isProbabilityMeasure_unitSphereProb hd
    have hae : (fun u => f (0 + r • u)) =ᵐ[unitSphereProb d] fun _ => R r := by
      filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
      show R (max ‖0 + r • u‖ (a / 2)) = R r
      have hnorm : ‖0 + r • u‖ = r := by rw [zero_add, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      rw [hnorm, max_eq_left (by linarith [hr.1])]
    simp only
    rw [integral_congr_ae hae]
    simp
  have hsub : Icc a b ⊆ Icc (-b) b := fun r hr => ⟨by linarith [hr.1, hr.2], hr.2⟩
  exact (((tendstoUniformlyOn_sphereAvgSeq_ofCont f 0 b).mono hsub).congr hpair).congr_right hlim

end LBMHigherDim.DMS.Lateral
