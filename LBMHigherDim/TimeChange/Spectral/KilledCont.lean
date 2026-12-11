import LBMHigherDim.TimeChange.Spectral.Resolvent

/-!
# Continuity in time of the killed semigroup and the Gamma limit (blueprint L2A, Lemmas L2A.3(d), L2A.5(d))

For `f` continuous, bounded, vanishing off `D = B(0,R)`: `t ↦ P^R_t f(x)` is continuous at every `s > 0`
(`continuousAt_ksg`; at `t = e_D(p)` the path sits on `∂D`, where `f = 0`), hence
`∫ gammaDens n ((n+1)/s) (t) P^R_t f(x) dt → P^R_s f(x)` (`tendsto_tint_gammaDens`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

open Classical in
/-- The real killed integrand `f(p_t) 1{t < e_D(p)}`. -/
noncomputable def kv (R : ℝ) (f : Euc d → ℝ) (t : ℝ) (p : PathSpace d) : ℝ :=
  if ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p then f (p.path t.toNNReal) else 0

theorem continuous_coe_toNNReal : Continuous fun t : ℝ => ((t.toNNReal : ℝ≥0) : ℝ≥0∞) :=
  ENNReal.continuous_coe.comp continuous_real_toNNReal

/-- Every killed path `t ↦ f(p_t) 1{t < e_D(p)}` is continuous on `(0, ∞)` when `f` vanishes off `D`. -/
theorem continuousAt_kv {R : ℝ} {f : Euc d → ℝ} (hf : Continuous f) (hfD : ∀ y, y ∉ ball (0 : Euc d) R → f y = 0)
    (p : PathSpace d) (s : ℝ) : ContinuousAt (fun t => kv R f t p) s := by
  classical
  have hg : Continuous fun t : ℝ => f (p.path t.toNNReal) :=
    hf.comp (p.path.continuous.comp continuous_real_toNNReal)
  rcases lt_trichotomy ((s.toNNReal : ℝ≥0) : ℝ≥0∞) (pexit R p) with h | h | h
  · have hev : ∀ᶠ t in 𝓝 s, ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p :=
      continuous_coe_toNNReal.continuousAt.eventually (gt_mem_nhds h)
    refine (hg.continuousAt).congr ?_
    filter_upwards [hev] with t ht
    simp [kv, ht]
  · have hfin : pexit R p ≠ ⊤ := h ▸ ENNReal.coe_ne_top
    have hnot := PCAF.exitBall_not_mem hfin
    have hgs : f (p.path s.toNNReal) = 0 := by
      apply hfD
      have : (pexit R p).toNNReal = s.toNNReal := by rw [← h, ENNReal.toNNReal_coe]
      rw [← this]
      exact hnot
    have hks : kv R f s p = 0 := by simp [kv, h]
    show Tendsto (fun t => kv R f t p) (𝓝 s) (𝓝 (kv R f s p))
    rw [hks]
    have hg0 : Tendsto (fun t : ℝ => f (p.path t.toNNReal)) (𝓝 s) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => f (p.path t.toNNReal)) (𝓝 s) (𝓝 (f (p.path s.toNNReal))) :=
        hg.continuousAt (x := s)
      rwa [hgs] at this
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hg0.norm)
    unfold kv
    split_ifs
    · exact le_rfl
    · simp
  · have hev : ∀ᶠ t in 𝓝 s, pexit R p < ((t.toNNReal : ℝ≥0) : ℝ≥0∞) :=
      continuous_coe_toNNReal.continuousAt.eventually (lt_mem_nhds h)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hev] with t ht
    simp [kv, not_lt.2 ht.le]

theorem measurable_kv (R : ℝ) {f : Euc d → ℝ} (hf : Measurable f) (t : ℝ) : Measurable (kv R f t) := by
  classical
  unfold kv
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pexit R))
    (hf.comp (PathSpace.measurable_eval _)) measurable_const

theorem abs_kv_le {R : ℝ} {f : Euc d → ℝ} {B : ℝ} (hB : ∀ y, |f y| ≤ B) (hB0 : 0 ≤ B) (t : ℝ) (p : PathSpace d) :
    |kv R f t p| ≤ B := by
  unfold kv; split_ifs
  · exact hB _
  · simpa using hB0

theorem killVal_ofReal (R : ℝ) {f : Euc d → ℝ} (t : ℝ) (p : PathSpace d) :
    killVal R (fun y => ENNReal.ofReal (f y)) t.toNNReal p = ENNReal.ofReal (kv R f t p) := by
  unfold killVal kv
  by_cases h : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p
  · rw [indicator_of_mem (show p ∈ {p : PathSpace d | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p} from h), if_pos h]
  · rw [indicator_of_notMem (show p ∉ {p : PathSpace d | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p} from h),
      if_neg h, ENNReal.ofReal_zero]

variable {κ : Kernel (Euc d) (PathSpace d)} [IsMarkovKernel κ]

theorem ksg_ofReal_eq {R : ℝ} {f : Euc d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (t : ℝ) (x : Euc d) :
    ksg κ R t.toNNReal (fun y => ENNReal.ofReal (f y)) x = ENNReal.ofReal (∫ p, kv R f t p ∂κ x) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hint : Integrable (kv R f t) (κ x) :=
    Integrable.of_bound (measurable_kv R hf t).aestronglyMeasurable B
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact abs_kv_le hB hB0 t p)
  have hnn : 0 ≤ᵐ[κ x] kv R f t := Eventually.of_forall fun p => by
    unfold kv; split_ifs <;> simp [hf0]
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, ksg]
  exact lintegral_congr fun p => killVal_ofReal R t p

/-- **Lemma L2A.3(d)**: `t ↦ P^R_t f(x)` is continuous at every `s` (`f` continuous, bounded, `0` off `D`). -/
theorem continuousAt_ksg {R : ℝ} {f : Euc d → ℝ} (hf : Continuous f)
    (hfD : ∀ y, y ∉ ball (0 : Euc d) R → f y = 0) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (x : Euc d) (s : ℝ) :
    ContinuousAt (fun t => ∫ p, kv R f t p ∂κ x) s := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine continuousAt_of_dominated (bound := fun _ => B)
    (Eventually.of_forall fun t => (measurable_kv R hf.measurable t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact abs_kv_le hB hB0 t p) (integrable_const B)
    (Eventually.of_forall fun p => continuousAt_kv hf hfD p s)

/-- **Lemma L2A.5(d)** (with Lemma L2A.5(c)): the Gamma mixtures of `P^R_t f(x)` converge to `P^R_s f(x)`. -/
theorem tendsto_tint_gammaDens {R : ℝ} {f : Euc d → ℝ} (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y)
    (hfD : ∀ y, y ∉ ball (0 : Euc d) R → f y = 0) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (x : Euc d) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (tint κ R (fun t => ENNReal.ofReal (gammaDens n ((n + 1) / s) t))
      (fun y => ENNReal.ofReal (f y)) x).toReal) atTop (𝓝 (∫ p, kv R f s p ∂κ x)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set φ : ℝ → ℝ := fun t => ∫ p, kv R f t p ∂κ x with hφ
  have hkv0 : ∀ t p, 0 ≤ kv R f t p := fun t p => by unfold kv; split_ifs <;> simp [hf0]
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => integral_nonneg (hkv0 t)
  have hφe : ∀ t, ksg κ R t.toNNReal (fun y => ENNReal.ofReal (f y)) x = ENNReal.ofReal (φ t) :=
    fun t => ksg_ofReal_eq hf.measurable hf0 hB t x
  have hφm : Measurable φ := by
    have h1 : Measurable fun t : ℝ => ksg κ R t.toNNReal (fun y => ENNReal.ofReal (f y)) x :=
      (measurable_ksg_real R hf.measurable.ennreal_ofReal).comp (measurable_id.prodMk measurable_const)
    have e : φ = fun t => (ksg κ R t.toNNReal (fun y => ENNReal.ofReal (f y)) x).toReal := by
      funext t; rw [hφe t, ENNReal.toReal_ofReal (hφ0 t)]
    rw [e]; exact h1.ennreal_toReal
  have hφB : ∀ t, |φ t| ≤ B := fun t => by
    rw [abs_of_nonneg (hφ0 t)]
    calc φ t ≤ ∫ _p, B ∂κ x := integral_mono_of_nonneg (Eventually.of_forall (hkv0 t)) (integrable_const B)
          (Eventually.of_forall fun p => (le_abs_self _).trans (abs_kv_le hB hB0 t p))
      _ = B := by simp
  have hlim := tendsto_integral_gammaDens hφm hφB hs (continuousAt_ksg hf hfD hB x s)
  refine hlim.congr fun n => ?_
  have hlam : 0 < ((n : ℝ) + 1) / s := by positivity
  have hg := (integral_pow_mul_gammaDens n 0 hlam).1
  simp only [pow_zero, one_mul] at hg
  have hint : IntegrableOn (fun t => gammaDens n ((n + 1) / s) t * φ t) (Ioi 0) :=
    hg.mul_bdd hφm.aestronglyMeasurable (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hφB t)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => gammaDens n ((n + 1) / s) t * φ t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
      mul_nonneg (gammaDens_nonneg n hlam.le (le_of_lt ht)) (hφ0 t))
  rw [tint]
  simp_rw [hφe]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => (ENNReal.ofReal_mul
      (gammaDens_nonneg n hlam.le (le_of_lt ht))).symm),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end LBMHigherDim.Spectral
