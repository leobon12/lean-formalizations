import LBMHigherDim.TimeChange.Spectral.Main

/-!
# Properties of the Liouville heat kernel (blueprint L2A, Theorem L2A.11(c), (d))

For any Borel `p` as in `HasHeatKernel Q µ`:
* `lintegral_time_heatKernel` (Theorem L2A.11(d)): `∫_0^∞ ψ(t) P_t f(x) dt = ∫ f(y) (∫_0^∞ ψ(t) p_t(x,y) dt) µ(dy)` for Borel
  `ψ, f ≥ 0`, every `x`;
* `ae_chapmanKolmogorov` (Theorem L2A.11(c)), for the LBM of `ν` with Hypothesis L2A.1:
  `p_{t+s}(x, y) = ∫ p_t(x, z) p_s(z, y) ν(dz)` for `ν`-a.e. `y`, every `x`, `s, t > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

theorem lintegral_eval_heatKernel {Q : Euc d → Measure (PathSpace d)} {μ : Measure (Euc d)}
    {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p)
    (hpk : ∀ t : ℝ≥0, 0 < t → ∀ x, (Q x).map (fun q => q.path t) = μ.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞))
    {t : ℝ≥0} (ht : 0 < t) (x : Euc d) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f (q.path t) ∂Q x = ∫⁻ y, f y * (p ((t : ℝ), x, y) : ℝ≥0∞) ∂μ := by
  have hpm : Measurable fun y => (p ((t : ℝ), x, y) : ℝ≥0∞) :=
    (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).coe_nnreal_ennreal
  rw [← lintegral_map hf (PathSpace.measurable_eval t), hpk t ht x, lintegral_withDensity_eq_lintegral_mul _ hpm hf]
  exact lintegral_congr fun y => mul_comm _ _

/-- **Theorem L2A.11(d)**: time integrals of the semigroup have the time-integrated heat kernel as density. -/
theorem lintegral_time_heatKernel {Q : Euc d → Measure (PathSpace d)} {μ : Measure (Euc d)} [SFinite μ]
    {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p)
    (hpk : ∀ t : ℝ≥0, 0 < t → ∀ x, (Q x).map (fun q => q.path t) = μ.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞))
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) (x : Euc d) :
    ∫⁻ t in Ioi (0 : ℝ), ψ t * ∫⁻ q, f (q.path t.toNNReal) ∂Q x =
      ∫⁻ y, f y * (∫⁻ t in Ioi (0 : ℝ), ψ t * (p (t, x, y) : ℝ≥0∞)) ∂μ := by
  have e : ∀ t ∈ Ioi (0 : ℝ), ψ t * ∫⁻ q, f (q.path t.toNNReal) ∂Q x =
      ∫⁻ y, ψ t * (f y * (p (t, x, y) : ℝ≥0∞)) ∂μ := by
    intro t ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
    have hm1 : Measurable fun y => f y * (p (t, x, y) : ℝ≥0∞) :=
      hf.mul (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).coe_nnreal_ennreal
    rw [lintegral_eval_heatKernel hp hpk ht' x hf, Real.coe_toNNReal _ (le_of_lt ht), lintegral_const_mul _ hm1]
  rw [setLIntegral_congr_fun measurableSet_Ioi e]
  have hm : Measurable (Function.uncurry fun (t : ℝ) (y : Euc d) => ψ t * (f y * (p (t, x, y) : ℝ≥0∞))) :=
    (hψ.comp measurable_fst).mul ((hf.comp measurable_snd).mul
      (hp.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).coe_nnreal_ennreal)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hm2 : Measurable fun t : ℝ => ψ t * (p (t, x, y) : ℝ≥0∞) :=
    hψ.mul (hp.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).coe_nnreal_ennreal
  rw [← lintegral_const_mul _ hm2]
  exact lintegral_congr fun t => by ring

/-- **Theorem L2A.11(c)** (Chapman–Kolmogorov) for the LBM of `ν` with Hypothesis L2A.1 and any Borel heat kernel `p`:
`p_{t+s}(x, y) = ∫ p_t(x, z) p_s(z, y) ν(dz)` for `ν`-a.e. `y`. -/
theorem ae_chapmanKolmogorov (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν)
    {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p)
    (hpk : ∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom ν x).map (fun q => q.path t) =
      ν.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞))
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (x : Euc d) :
    ∀ᵐ y ∂ν, (p (((t + s : ℝ≥0) : ℝ), x, y) : ℝ≥0∞) =
      ∫⁻ z, (p ((t : ℝ), x, z) : ℝ≥0∞) * (p ((s : ℝ), z, y) : ℝ≥0∞) ∂ν := by
  have := hν.1.1
  have hP : ∀ (u : ℝ≥0), Measurable fun q : Euc d × Euc d => (p ((u : ℝ), q.1, q.2) : ℝ≥0∞) := fun u =>
    (hp.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).coe_nnreal_ennreal
  have hP1 : ∀ (u : ℝ≥0) (x : Euc d), Measurable fun y => (p ((u : ℝ), x, y) : ℝ≥0∞) := fun u x =>
    (hP u).comp (measurable_const.prodMk measurable_id)
  have hR : Measurable fun y => ∫⁻ z, (p ((t : ℝ), x, z) : ℝ≥0∞) * (p ((s : ℝ), z, y) : ℝ≥0∞) ∂ν := by
    have : Measurable fun q : Euc d × Euc d => (p ((t : ℝ), x, q.2) : ℝ≥0∞) * (p ((s : ℝ), q.2, q.1) : ℝ≥0∞) :=
      ((hP1 t x).comp measurable_snd).mul ((hP s).comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hP1 _ x) hR fun A hA _ => ?_
  have hA1 : Measurable (A.indicator (1 : Euc d → ℝ≥0∞)) := measurable_one.indicator hA
  have hsg : ∀ (u : ℝ≥0), 0 < u → ∀ (z : Euc d) {f : Euc d → ℝ≥0∞}, Measurable f →
      lbmSemigroup ν u f z = ∫⁻ y, f y * (p ((u : ℝ), z, y) : ℝ≥0∞) ∂ν := fun u hu z f hf =>
    lintegral_eval_heatKernel hp hpk hu z hf
  have hPs : Measurable (lbmSemigroup ν s (A.indicator 1)) :=
    (measurable_lbmSemigroup hd hν.1 hν.2 hA1).comp (measurable_const.prodMk measurable_id)
  have key := lbmSemigroup_add hd hν.1 hν.2 s t hA1 x
  rw [hsg _ (add_pos ht hs) x hA1, hsg t ht x hPs] at key
  rw [← lintegral_indicator hA, ← lintegral_indicator hA]
  have e1 : ∀ y, A.indicator (fun y => (p (((t + s : ℝ≥0) : ℝ), x, y) : ℝ≥0∞)) y =
      A.indicator 1 y * (p (((t + s : ℝ≥0) : ℝ), x, y) : ℝ≥0∞) := fun y => by
    by_cases hy : y ∈ A <;> simp [hy]
  simp_rw [e1, key]
  simp_rw [hsg s hs _ hA1]
  have hm : Measurable (Function.uncurry fun (z y : Euc d) =>
      (p ((t : ℝ), x, z) : ℝ≥0∞) * (A.indicator 1 y * (p ((s : ℝ), z, y) : ℝ≥0∞))) :=
    ((hP1 t x).comp measurable_fst).mul ((hA1.comp measurable_snd).mul (hP s))
  calc ∫⁻ z, (∫⁻ y, A.indicator 1 y * (p ((s : ℝ), z, y) : ℝ≥0∞) ∂ν) * (p ((t : ℝ), x, z) : ℝ≥0∞) ∂ν
      = ∫⁻ z, ∫⁻ y, (p ((t : ℝ), x, z) : ℝ≥0∞) * (A.indicator 1 y * (p ((s : ℝ), z, y) : ℝ≥0∞)) ∂ν ∂ν := by
        refine lintegral_congr fun z => ?_
        have hm3 : Measurable fun y => A.indicator (1 : Euc d → ℝ≥0∞) y * (p ((s : ℝ), z, y) : ℝ≥0∞) :=
          hA1.mul (hP1 s z)
        rw [mul_comm, ← lintegral_const_mul _ hm3]
    _ = ∫⁻ y, ∫⁻ z, (p ((t : ℝ), x, z) : ℝ≥0∞) * (A.indicator 1 y * (p ((s : ℝ), z, y) : ℝ≥0∞)) ∂ν ∂ν :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, A.indicator (fun y => ∫⁻ z, (p ((t : ℝ), x, z) : ℝ≥0∞) * (p ((s : ℝ), z, y) : ℝ≥0∞) ∂ν) y ∂ν := by
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ A <;> simp [hy]

end LBMHigherDim.Spectral
