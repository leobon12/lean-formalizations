import AllChargeCovariance.CloPair
import AllChargeCovariance.CloSw

/-!
# Convergence of the pushed fields

* `ConfTo φ`: the conformal maps `φ_k : U_k → V_k` are defined on every compact set for large `k`, and `φ_k → id`, `λ_{φ_k} → 1` uniformly on compact sets.
* `ConfTo.chartTo`: such maps, together with their inverses, are charts in the sense of `ChartTo`.
* `push_L2`, `push_prob`: `⟨η_k^{φ_k}, f⟩ - ⟨η_k, f⟩ → 0` in `L²` and in probability. No recentering is needed: the pairing of the pushed field is, up to the deterministic number
  `q ∫ f log λ → 0`, the pairing of `η_k` with a test function of the same integral.

The equality of the laws modulo constants is `Adm.map_nrm_eq`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Clo

variable {d : ℕ} {U V : ℕ → Opens (Space d)}

/-- `φ_k → id` with the conformal factors, uniformly on compact sets. -/
structure ConfTo (φ : ∀ k, ConformalDiffeo (U k) (V k)) : Prop where
  dom : ∀ K : Set (Space d), IsCompact K → ∀ᶠ k in atTop, K ⊆ U k
  unif : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn (fun k => (φ k).toFun) id atTop K
  lam : ∀ K : Set (Space d), IsCompact K → TendstoUniformlyOn (fun k => (φ k).lam) (fun _ => 1) atTop K

variable {φ : ∀ k, ConformalDiffeo (U k) (V k)}

theorem ConfTo.chartTo (h : ConfTo φ) (h' : ConfTo fun k => (φ k).symm) : ChartTo fun k => (φ k).toFun :=
  ChartTo.of_inverse h.unif h'.unif fun K hK => (h'.dom K hK).mono fun k hk y hy => (φ k).right_inv y (hk hy)

theorem jac_eq (hd : 1 ≤ d) {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (x : Space d) : |(fderiv ℝ φ.toFun x).det| = φ.lam x ^ d := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [ConformalDiffeo.lam, finrank_euclideanSpace_fin, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)]

/-- The test function on `ℝ^d` with which `η` is paired. -/
def pulled {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (f : 𝓓(V, ℝ)) : 𝓓((⊤ : Opens (Space d)), ℝ) :=
  TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) (φ.symm.pushTest f)

theorem pulled_apply {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (f : 𝓓(V, ℝ)) (x : Space d) : pulled φ f x = φ.symm.pushFun f x :=
  congrFun (ST.coe_mono le_top (φ.symm.pushTest f)) x

theorem integral_pulled {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (f : 𝓓(V, ℝ)) : ∫ x, pulled φ f x = ∫ x, f x := by
  simp only [pulled_apply]
  exact Adm.integral_push_one φ.symm f

/-- The deterministic part `q ∫ f log λ_{φ⁻¹}`. -/
def shift (q : ℝ) {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (f : Space d → ℝ) : ℝ := ∫ y, f y * (q * Real.log (φ.symm.lam y))

theorem confPush_apply (q : ℝ) {U V : Opens (Space d)} (φ : ConformalDiffeo U V) (h : 𝓓'((⊤ : Opens (Space d)), ℝ)) (f : 𝓓(V, ℝ)) :
    confPush q φ (restr U h) f = h (pulled φ f) + shift q φ f := by
  have hl : LocallyIntegrableOn (fun y => q * Real.log (φ.symm.lam y)) V volume := (ST.continuousOn_log_lam q φ.symm).locallyIntegrableOn V.isOpen.measurableSet
  change h (pulled φ f) + Distribution.ofFun V (fun y => q * Real.log (φ.symm.lam y)) volume ⊤ f = _
  rw [Distribution.ofFun_apply hl]
  rfl

variable {f : 𝓓((⊤ : Opens (Space d)), ℝ)} {fk : ∀ k, 𝓓(V k, ℝ)}

theorem isCompact_nbhd (f : 𝓓((⊤ : Opens (Space d)), ℝ)) : IsCompact (Metric.cthickening 1 (tsupport f)) := f.hasCompactSupport.isCompact.cthickening

theorem pulled_supp (h' : ConfTo fun k => (φ k).symm) (hf : ∀ᶠ k in atTop, ⇑(fk k) = f) :
    ∀ᶠ k in atTop, ∀ x ∉ Metric.cthickening 1 (tsupport f), pulled (φ k) (fk k) x = f x := by
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 (h'.unif _ f.hasCompactSupport.isCompact) 1 one_pos] with k h1 h2 x hx
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (Metric.self_subset_cthickening _ h), pulled_apply]
  by_cases hxU : x ∈ U k
  · rw [(φ k).symm.pushFun_of_mem _ hxU, h1]
    refine mul_eq_zero_of_right _ (by_contra fun h => hx ?_)
    have hy : (φ k).toFun x ∈ tsupport f := subset_tsupport _ h
    have h3 : dist ((φ k).toFun x) ((φ k).invFun ((φ k).toFun x)) < 1 := h2 _ hy
    rw [(φ k).left_inv x hxU, dist_comm] at h3
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hy h3.le
  · exact (φ k).symm.pushFun_of_notMem _ hxU

theorem pulled_unif (hd : 1 ≤ d) (h : ConfTo φ) (hf : ∀ᶠ k in atTop, ⇑(fk k) = f) {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k => ⇑(pulled (φ k) (fk k))) f atTop K := by
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfu : UniformContinuous f := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1 hfu (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', h2⟩ := Metric.continuousAt_iff.1 ((continuous_pow d (M := ℝ)).continuousAt (x := 1)) (ε / 2 / (M + 1)) (by positivity)
  filter_upwards [hf, h.dom K hK, Metric.tendstoUniformlyOn_iff.1 (h.unif K hK) δ hδ, Metric.tendstoUniformlyOn_iff.1 (h.lam K hK) δ' hδ'] with k g1 g2 g3 g4 x hx
  have e : pulled (φ k) (fk k) x = (φ k).lam x ^ d * f ((φ k).toFun x) := by
    rw [pulled_apply, (φ k).symm.pushFun_of_mem _ (g2 hx), g1, ← jac_eq hd]; rfl
  have k1 := h1 (g3 x hx)
  have k2 := h2 ((dist_comm _ _).trans_lt (g4 x hx))
  rw [one_pow, Real.dist_eq] at k2
  rw [Real.dist_eq] at k1
  have k3 := hM ((φ k).toFun x)
  rw [Real.norm_eq_abs] at k3
  rw [e, Real.dist_eq]
  have k4 : |f x - f ((φ k).toFun x)| < ε / 2 := k1
  have k5 : |((φ k).lam x ^ d - 1) * f ((φ k).toFun x)| ≤ ε / 2 := by
    rw [abs_mul]
    calc _ ≤ ε / 2 / (M + 1) * (M + 1) := mul_le_mul k2.le (k3.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  calc _ = |(f x - f ((φ k).toFun x)) - ((φ k).lam x ^ d - 1) * f ((φ k).toFun x)| := by congr 1; ring
    _ ≤ |f x - f ((φ k).toFun x)| + |((φ k).lam x ^ d - 1) * f ((φ k).toFun x)| := abs_sub _ _
    _ < ε := by linarith

theorem shift_tendsto (q : ℝ) (h' : ConfTo fun k => (φ k).symm) (hf : ∀ᶠ k in atTop, ⇑(fk k) = f) :
    Tendsto (fun k => shift q (φ k) (fk k)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKc := f.hasCompactSupport.isCompact
  set v := (volume : Measure (Space d)).real (tsupport f) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  have hA : 0 < M * |q| * v + 1 := by positivity
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_log one_ne_zero) (ε / 2 / (M * |q| * v + 1)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and (Metric.tendstoUniformlyOn_iff.1 (h'.lam _ hKc) δ hδ))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨g1, g2⟩ := hN k hk.le
  rw [dist_zero_right, shift, g1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  have h2 : ∀ y ∈ tsupport f, ‖f y * (q * Real.log ((φ k).symm.lam y))‖ ≤ M * (|q| * (ε / 2 / (M * |q| * v + 1))) := fun y hy => by
    have h3 := h1 ((dist_comm _ _).trans_lt (g2 y hy))
    rw [Real.log_one, dist_zero_right] at h3
    rw [norm_mul, norm_mul, Real.norm_eq_abs q]
    exact mul_le_mul (hM y) (mul_le_mul_of_nonneg_left h3.le (abs_nonneg q)) (by positivity) hM0
  refine (norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top h2).trans_lt ?_
  rw [← hv]
  calc M * (|q| * (ε / 2 / (M * |q| * v + 1))) * v = ε / 2 * ((M * |q| * v) / (M * |q| * v + 1)) := by ring
    _ ≤ ε / 2 * 1 := by gcongr; exact (div_le_one hA).2 (by linarith)
    _ < ε := by linarith

section Main
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {η : ∀ k, Ω k → 𝓓'((⊤ : Opens (Space d)), ℝ)}

omit [∀ k, MeasurableSpace (Ω k)] in
theorem push_eq (q : ℝ) (k : ℕ) (ω : Ω k) : confPush q (φ k) (restr (U k) (η k ω)) (fk k) - η k ω f = (η k ω (pulled (φ k) (fk k)) - η k ω f) + shift q (φ k) (fk k) := by
  rw [confPush_apply]; ring

/-- **Convergence of the pushed fields**, in `L²`. `fk k` is `f` as a test function on `V_k`. -/
theorem push_L2 (hd : 1 ≤ d) (q : ℝ) (h : ConfTo φ) (h' : ConfTo fun k => (φ k).symm) (hη : ∀ k, IsWholeSpaceField (η k) (P k)) (hf : ∀ᶠ k in atTop, ⇑(fk k) = f) :
    (∀ᶠ k in atTop, MemLp (fun ω => confPush q (φ k) (restr (U k) (η k ω)) (fk k) - η k ω f) 2 (P k)) ∧
      Tendsto (fun k => ∫ ω, (confPush q (φ k) (restr (U k) (η k ω)) (fk k) - η k ω f) ^ 2 ∂P k) atTop (𝓝 0) := by
  have hpr : ∀ k, IsProbabilityMeasure (P k) := fun k => (hη k).gaussian.isProbabilityMeasure
  have hint : ∀ᶠ k in atTop, ∫ x, pulled (φ k) (fk k) x = ∫ x, f x := hf.mono fun k hk => by rw [integral_pulled, hk]
  have h1 := pairing_L2 hd hη hint (isCompact_nbhd f) (pulled_supp h' hf) (pulled_unif hd h hf (isCompact_nbhd f))
  have h2 := (shift_tendsto q h' hf).pow 2
  constructor
  · filter_upwards [hint] with k hk
    simp only [push_eq]
    exact (pairing_moment (hη k) hk).1.add (memLp_const _)
  · have h3 := h1.add h2
    rw [zero_pow two_ne_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hint] with k hk
    obtain ⟨m1, m2, -⟩ := pairing_moment (hη k) hk
    set c := shift q (φ k) (fk k)
    have e : ∀ ω, (confPush q (φ k) (restr (U k) (η k ω)) (fk k) - η k ω f) ^ 2 =
        (η k ω (pulled (φ k) (fk k)) - η k ω f) ^ 2 + (2 * c * (η k ω (pulled (φ k) (fk k)) - η k ω f) + c ^ 2) := fun ω => by rw [push_eq]; ring
    simp only [e]
    have i1 : Integrable (fun ω => 2 * c * (η k ω (pulled (φ k) (fk k)) - η k ω f)) (P k) := (m1.integrable one_le_two).const_mul _
    have i2 : Integrable (fun ω => 2 * c * (η k ω (pulled (φ k) (fk k)) - η k ω f) + c ^ 2) (P k) := i1.add (integrable_const _)
    rw [integral_add m1.integrable_sq i2, integral_add i1 (integrable_const _), integral_const_mul, m2]
    simp

/-- **Convergence of the pushed fields**, in probability. -/
theorem push_prob (hd : 1 ≤ d) (q : ℝ) (h : ConfTo φ) (h' : ConfTo fun k => (φ k).symm) (hη : ∀ k, IsWholeSpaceField (η k) (P k)) (hf : ∀ᶠ k in atTop, ⇑(fk k) = f)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun k => P k {ω | ε ≤ |confPush q (φ k) (restr (U k) (η k ω)) (fk k) - η k ω f|}) atTop (𝓝 0) :=
  prob_of_L2 (push_L2 hd q h h' hη hf).1 (push_L2 hd q h h' hη hf).2 hε

end Main

end AllChargeCovariance.Clo
