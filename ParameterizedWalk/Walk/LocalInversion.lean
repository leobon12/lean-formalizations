import ParameterizedWalk.Walk.LocalRenewal
import ParameterizedWalk.Joint.LaplaceLaws

/-!
# Laplace transforms determine right continuous functions (PW-WP3C)

`eq_of_forall_laplaceInt_eq`: bounded, measurable, right continuous `m, m' : [0,∞) → [0,1]` with the same Laplace transform
`laplaceInt λ` for every `λ > 0` agree. (Uses the determination of finite measures by a multiplicative family,
`ext_of_forall_integral_eq_of_multiplicative`, PW-WP8A.)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

/-- Lebesgue measure on `[0,∞)`, as a measure on `ℝ≥0`. -/
noncomputable def lebNN : Measure ℝ≥0 := ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal

lemma lintegral_lebNN {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂lebNN = ∫⁻ x in Ici (0 : ℝ), f x.toNNReal :=
  lintegral_map hf measurable_real_toNNReal

lemma laplaceInt_eq_lintegral_lebNN (lam : ℝ) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    laplaceInt lam f = ∫⁻ t, ENNReal.ofReal (Real.exp (-lam * t)) * f t ∂lebNN := by
  rw [lintegral_lebNN (by fun_prop), laplaceInt]
  refine setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  have hx' : (0 : ℝ) ≤ x := hx
  simp only [Real.coe_toNNReal x hx']

lemma lebNN_Ioo_ne_zero {a b : ℝ≥0} (hab : a < b) : lebNN (Ioo a b) ≠ 0 := by
  rw [lebNN, Measure.map_apply measurable_real_toNNReal measurableSet_Ioo,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioo)]
  have hsub : Ioo (a : ℝ) b ⊆ Real.toNNReal ⁻¹' Ioo a b ∩ Ici 0 := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := a.coe_nonneg.trans hx.1.le
    refine ⟨⟨?_, ?_⟩, hx0⟩
    · exact (Real.lt_toNNReal_iff_coe_lt).2 hx.1
    · exact (Real.toNNReal_lt_iff_lt_coe hx0).2 hx.2
  have hpos : (0 : ℝ≥0∞) < volume (Ioo (a : ℝ) b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 hab))
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- The exponential on `[0,∞)`, as a bounded continuous function. -/
noncomputable def expBCF (s : ℝ≥0) : BoundedContinuousFunction ℝ≥0 ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ≥0 => Real.exp (-(s : ℝ) * t)) (by fun_prop) 1 fun t => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg s.coe_nonneg t.coe_nonneg]

lemma expBCF_apply (s t : ℝ≥0) : expBCF s t = Real.exp (-(s : ℝ) * t) := rfl

/-- **Finite measures on `[0,∞)` are determined by their Laplace transforms.** -/
theorem measure_eq_of_forall_lintegral_exp_eq {N N' : Measure ℝ≥0} [IsFiniteMeasure N] [IsFiniteMeasure N']
    (h : ∀ s : ℝ≥0, ∫⁻ t, ENNReal.ofReal (Real.exp (-(s : ℝ) * t)) ∂N =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(s : ℝ) * t)) ∂N') : N = N' := by
  refine ext_of_forall_integral_eq_of_multiplicative (Λ := ℝ≥0) expBCF ?_ ?_ ?_ ?_
  · ext t
    simp [expBCF_apply]
  · intro a b
    ext t
    simp only [expBCF_apply, BoundedContinuousFunction.coe_mul, Pi.mul_apply, ← Real.exp_add]
    congr 1
    push_cast
    ring
  · intro x y hxy
    refine ⟨1, fun heq => hxy ?_⟩
    simp only [expBCF_apply] at heq
    have := Real.exp_injective heq
    push_cast at this
    exact NNReal.coe_injective (by linarith)
  · intro s
    have hnn : ∀ (M : Measure ℝ≥0), 0 ≤ᵐ[M] fun t => expBCF s t := fun M =>
      ae_of_all _ fun t => (Real.exp_pos _).le
    have hm : ∀ (M : Measure ℝ≥0), AEStronglyMeasurable (fun t => expBCF s t) M := fun M =>
      (expBCF s).continuous.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (hnn N) (hm N), integral_eq_lintegral_of_nonneg_ae (hnn N') (hm N')]
    exact congrArg _ (h s)

/-- **Laplace transforms determine bounded right continuous functions.** -/
theorem eq_of_forall_laplaceInt_eq {m m' : ℝ≥0 → ℝ≥0∞} (hm : Measurable m) (hm' : Measurable m') (h1 : ∀ t, m t ≤ 1)
    (h1' : ∀ t, m' t ≤ 1) (h : ∀ lam : ℝ, 0 < lam → laplaceInt lam m = laplaceInt lam m')
    (hr : ∀ t, Tendsto m (𝓝[>] t) (𝓝 (m t))) (hr' : ∀ t, Tendsto m' (𝓝[>] t) (𝓝 (m' t))) : m = m' := by
  have hd : ∀ {f : ℝ≥0 → ℝ≥0∞}, Measurable f → Measurable fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-1 * t)) * f t :=
    fun hf => Measurable.mul (by fun_prop) hf
  have hfin : ∀ {f : ℝ≥0 → ℝ≥0∞}, Measurable f → (∀ t, f t ≤ 1) →
      ∫⁻ t, ENNReal.ofReal (Real.exp (-1 * t)) * f t ∂lebNN ≠ ⊤ := fun hf hf1 => by
    rw [← laplaceInt_eq_lintegral_lebNN _ hf]
    exact (laplaceInt_lt_top one_pos hf1).ne
  let N := lebNN.withDensity fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-1 * t)) * m t
  let N' := lebNN.withDensity fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-1 * t)) * m' t
  have : IsFiniteMeasure N := isFiniteMeasure_withDensity (hfin hm h1)
  have : IsFiniteMeasure N' := isFiniteMeasure_withDensity (hfin hm' h1')
  have hint : ∀ {f : ℝ≥0 → ℝ≥0∞}, Measurable f → ∀ s : ℝ≥0,
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(s : ℝ) * t)) ∂(lebNN.withDensity fun t : ℝ≥0 =>
        ENNReal.ofReal (Real.exp (-1 * t)) * f t) = laplaceInt (s + 1) f := by
    intro f hf s
    rw [lintegral_withDensity_eq_lintegral_mul _ (hd hf) (by fun_prop), laplaceInt_eq_lintegral_lebNN _ hf]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply]
    rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hNN : N = N' := measure_eq_of_forall_lintegral_exp_eq fun s => by
    rw [hint hm s, hint hm' s]
    exact h _ (by positivity)
  have hae := (withDensity_eq_iff (hd hm).aemeasurable (hd hm').aemeasurable (hfin hm h1)).1 hNN
  have hae' : ∀ᵐ t ∂lebNN, m t = m' t := by
    filter_upwards [hae] with t ht
    have hne : ENNReal.ofReal (Real.exp (-1 * t)) ≠ 0 := by simpa using Real.exp_pos _
    exact (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).1 ht
  funext t
  -- points of agreement accumulate at `t` from the right
  have hfreq : ∃ᶠ s in 𝓝[>] t, m s = m' s := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨b, hb, hbU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t)).1 hU
    by_contra hcon
    push Not at hcon
    have hsub : Ioo t b ⊆ {s | ¬ m s = m' s} := fun s hs => hcon s (hbU hs)
    exact lebNN_Ioo_ne_zero hb (measure_mono_null hsub (ae_iff.1 hae'))
  refine tendsto_nhds_unique_of_frequently_eq (hr t) (hr' t) hfreq

end ParameterizedWalk
