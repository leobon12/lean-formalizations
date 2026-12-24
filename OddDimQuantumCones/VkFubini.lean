import GMCTilings.Field.MovingAverageLaw

/-!
# The second moment of `∫ g(v) B_v dv` (general isometry)

For a two-sided Brownian motion `B` and `g` with `∫ |g(v)| (1 + |v|) dv < ∞`,
`E (∫ g(v) B_v dv)² = ∫ (∫ g(v) (1_{x<v} - 1_{x<0}) dv)² dx`.
Both sides are the double integral `∫∫ g(u) g(v) (|u| + |v| - |u-v|)/2 du dv`, by one Fubini lemma which is applied once to
the probability space and once to Lebesgue measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OddDimQuantumCones.Vk

open GMCTilings

/-! ### Fubini for a process with second moments `|v|` -/

lemma aestronglyMeasurable_of_weight {g : ℝ → ℝ} (hg : Integrable fun v => g v * (1 + |v|)) :
    AEStronglyMeasurable g volume := by
  have hc : Continuous fun v : ℝ => (1 + |v|)⁻¹ :=
    (by fun_prop : Continuous fun v : ℝ => 1 + |v|).inv₀ fun v => by positivity
  refine (hg.1.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun v => ?_)
  have : (1 + |v|) ≠ 0 := by positivity
  simp only [Pi.mul_apply]
  field_simp

section Abstract

variable {S : Type*} [MeasurableSpace S] {m : Measure S} [SFinite m] {X : S → ℝ → ℝ} {g : ℝ → ℝ}

lemma integrable_triple (hX : Measurable (Function.uncurry X)) (hi : ∀ v, Integrable (fun s => X s v ^ 2) m)
    (hsq : ∀ v, ∫ s, X s v ^ 2 ∂m = |v|) (hg : Integrable fun v => g v * (1 + |v|)) :
    Integrable (fun p : S × (ℝ × ℝ) => (g p.2.1 * X p.1 p.2.1) * (g p.2.2 * X p.1 p.2.2))
      (m.prod ((volume : Measure ℝ).prod volume)) := by
  have hgm := aestronglyMeasurable_of_weight hg
  have hXv : ∀ v, Measurable fun s => X s v := fun v => hX.comp (measurable_id.prodMk measurable_const)
  have hL : ∀ v, MemLp (fun s => X s v) 2 m := fun v =>
    (memLp_two_iff_integrable_sq (hXv v).aestronglyMeasurable).2 (hi v)
  have hm : AEStronglyMeasurable (fun p : S × (ℝ × ℝ) => (g p.2.1 * X p.1 p.2.1) * (g p.2.2 * X p.1 p.2.2))
      (m.prod ((volume : Measure ℝ).prod volume)) := by
    have g1 : AEStronglyMeasurable (fun p : S × (ℝ × ℝ) => g p.2.1) (m.prod ((volume : Measure ℝ).prod volume)) :=
      (hgm.comp_fst (ν := (volume : Measure ℝ))).comp_snd (μ := m)
    have g2 : AEStronglyMeasurable (fun p : S × (ℝ × ℝ) => g p.2.2) (m.prod ((volume : Measure ℝ).prod volume)) :=
      (hgm.comp_snd (μ := (volume : Measure ℝ))).comp_snd (μ := m)
    have x1 : Measurable fun p : S × (ℝ × ℝ) => X p.1 p.2.1 :=
      hX.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have x2 : Measurable fun p : S × (ℝ × ℝ) => X p.1 p.2.2 :=
      hX.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (g1.mul x1.aestronglyMeasurable).mul (g2.mul x2.aestronglyMeasurable)
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun p => ?_, ?_⟩
  · have := ((hL p.1).integrable_mul (hL p.2)).const_mul (g p.1 * g p.2)
    refine this.congr (ae_of_all _ fun s => ?_)
    simp only [Pi.mul_apply]
    ring
  · refine Integrable.mono' (hg.norm.mul_prod hg.norm) hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h1 : ∫ s, ‖(g p.1 * X s p.1) * (g p.2 * X s p.2)‖ ∂m ≤
        ∫ s, |g p.1| * |g p.2| * ((X s p.1 ^ 2 + X s p.2 ^ 2) / 2) ∂m := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((((hi p.1).add (hi p.2)).div_const 2).const_mul _) (ae_of_all _ fun s => ?_)
      simp only [norm_mul, Real.norm_eq_abs]
      have : |X s p.1| * |X s p.2| ≤ (X s p.1 ^ 2 + X s p.2 ^ 2) / 2 := by
        nlinarith [sq_nonneg (|X s p.1| - |X s p.2|), sq_abs (X s p.1), sq_abs (X s p.2)]
      calc |g p.1| * |X s p.1| * (|g p.2| * |X s p.2|) = |g p.1| * |g p.2| * (|X s p.1| * |X s p.2|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    refine h1.trans ?_
    rw [integral_const_mul, integral_div, integral_add (hi _) (hi _), hsq, hsq]
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : 0 < 1 + |p.1|), abs_of_pos (by positivity : 0 < 1 + |p.2|)]
    have h2 : (|p.1| + |p.2|) / 2 ≤ (1 + |p.1|) * (1 + |p.2|) := by
      nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
    calc |g p.1| * |g p.2| * ((|p.1| + |p.2|) / 2) ≤ |g p.1| * |g p.2| * ((1 + |p.1|) * (1 + |p.2|)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

lemma integral_sq_eq_double (hX : Measurable (Function.uncurry X)) (hi : ∀ v, Integrable (fun s => X s v ^ 2) m)
    (hsq : ∀ v, ∫ s, X s v ^ 2 ∂m = |v|) (hg : Integrable fun v => g v * (1 + |v|)) :
    ∫ s, (∫ v, g v * X s v) ^ 2 ∂m = ∫ p : ℝ × ℝ, g p.1 * g p.2 * ∫ s, X s p.1 * X s p.2 ∂m := by
  have hsw := integral_integral_swap
    (f := fun (s : S) (p : ℝ × ℝ) => (g p.1 * X s p.1) * (g p.2 * X s p.2)) (integrable_triple hX hi hsq hg)
  have e1 : ∀ s, ∫ p : ℝ × ℝ, (g p.1 * X s p.1) * (g p.2 * X s p.2) = (∫ v, g v * X s v) ^ 2 := fun s => by
    rw [sq]
    exact integral_prod_mul (fun v => g v * X s v) (fun v => g v * X s v)
  have e2 : ∀ p : ℝ × ℝ, ∫ s, (g p.1 * X s p.1) * (g p.2 * X s p.2) ∂m =
      g p.1 * g p.2 * ∫ s, X s p.1 * X s p.2 ∂m := fun p => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  simp_rw [← e1, ← e2]
  exact hsw

lemma memLp_integral_mul_abstract (hX : Measurable (Function.uncurry X))
    (hi : ∀ v, Integrable (fun s => X s v ^ 2) m) (hsq : ∀ v, ∫ s, X s v ^ 2 ∂m = |v|)
    (hg : Integrable fun v => g v * (1 + |v|)) : MemLp (fun s => ∫ v, g v * X s v) 2 m := by
  have hm : AEStronglyMeasurable (fun p : S × ℝ => g p.2 * X p.1 p.2) (m.prod volume) :=
    ((aestronglyMeasurable_of_weight hg).comp_snd (μ := m)).mul hX.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm.integral_prod_right').2 ?_
  refine (integrable_triple hX hi hsq hg).integral_prod_left.congr (ae_of_all _ fun s => ?_)
  simp only [sq]
  exact integral_prod_mul (fun v => g v * X s v) (fun v => g v * X s v)

end Abstract

/-! ### The deterministic model of the covariance -/

/-- `1_{x<v} - 1_{x<0}`: the signed indicator of the interval between `0` and `v`. -/
noncomputable def stp (x v : ℝ) : ℝ := (if x < v then 1 else 0) - (if x < 0 then 1 else 0)

lemma abs_stp_le (x v : ℝ) : |stp x v| ≤ 1 := by
  unfold stp; split_ifs <;> simp

lemma measurable_stp : Measurable (Function.uncurry stp) := by
  unfold stp Function.uncurry
  exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const)

lemma sq_ite_sub (a b : ℝ) : (fun x : ℝ => ((if x < a then (1 : ℝ) else 0) - (if x < b then 1 else 0)) ^ 2) =
    (Ico (min a b) (max a b)).indicator fun _ => 1 := by
  funext x
  have e : x ∈ Ico (min a b) (max a b) ↔ (a ≤ x ∨ b ≤ x) ∧ (x < a ∨ x < b) := by
    rw [mem_Ico, min_le_iff, lt_max_iff]
  by_cases h1 : x < a <;> by_cases h2 : x < b
  · rw [indicator_of_notMem fun h => (e.1 h).1.elim (not_le.2 h1) (not_le.2 h2)]; simp [h1, h2]
  · rw [indicator_of_mem (e.2 ⟨Or.inr (not_lt.1 h2), Or.inl h1⟩)]; simp [h1, h2]
  · rw [indicator_of_mem (e.2 ⟨Or.inl (not_lt.1 h1), Or.inr h2⟩)]; simp [h1, h2]
  · rw [indicator_of_notMem fun h => (e.1 h).2.elim h1 h2]; simp [h1, h2]

lemma integrable_sq_ite_sub (a b : ℝ) :
    Integrable fun x : ℝ => ((if x < a then (1 : ℝ) else 0) - (if x < b then 1 else 0)) ^ 2 := by
  rw [sq_ite_sub, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

lemma integral_sq_ite_sub (a b : ℝ) :
    ∫ x : ℝ, ((if x < a then (1 : ℝ) else 0) - (if x < b then 1 else 0)) ^ 2 = |a - b| := by
  rw [sq_ite_sub, integral_indicator measurableSet_Ico]
  simp [max_sub_min_eq_abs']

lemma integral_stp_mul (a b : ℝ) : ∫ x, stp x a * stp x b = (|a| + |b| - |a - b|) / 2 := by
  have h1 := integrable_sq_ite_sub a 0
  have h2 := integrable_sq_ite_sub b 0
  have h3 := integrable_sq_ite_sub a b
  have h12 : Integrable fun x : ℝ => ((if x < a then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)) ^ 2 +
      ((if x < b then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)) ^ 2 := h1.add h2
  have e : ∀ x, stp x a * stp x b = (((if x < a then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)) ^ 2 +
      ((if x < b then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)) ^ 2 -
      ((if x < a then (1 : ℝ) else 0) - (if x < b then 1 else 0)) ^ 2) / 2 := fun x => by
    unfold stp; ring
  simp_rw [e]
  rw [integral_div, integral_sub h12 h3, integral_add h1 h2, integral_sq_ite_sub, integral_sq_ite_sub,
    integral_sq_ite_sub, sub_zero, sub_zero]

/-! ### Brownian motion -/

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω} {g : ℝ → ℝ}

lemma integral_mul_eval (hB : IsBMPath B P) (a b : ℝ) :
    ∫ ω, B ω a * B ω b ∂P = (|a| + |b| - |a - b|) / 2 := by
  have := hB.isProbabilityMeasure
  rw [← hB.covariance_eq, covariance_eq_sub (hB.memLp_eval a) (hB.memLp_eval b)]
  simp [hB.centered]

lemma integral_sq_eval (hB : IsBMPath B P) (a : ℝ) : ∫ ω, B ω a ^ 2 ∂P = |a| := by
  simp_rw [sq]
  rw [integral_mul_eval hB]
  simp

lemma measurable_uncurry_eval (hB : IsBMPath B P) : Measurable (Function.uncurry fun ω v => B ω v) :=
  hB.measurable_uncurry continuous_id

/-- `v ↦ g(v) B_v` is integrable, almost surely. -/
lemma ae_integrable_mul (hB : IsBMPath B P) (hg : Integrable fun v => g v * (1 + |v|)) :
    ∀ᵐ ω ∂P, Integrable fun v => g v * B ω v := by
  have := hB.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun p : Ω × ℝ => g p.2 * B p.1 p.2) (P.prod volume) :=
    ((aestronglyMeasurable_of_weight hg).comp_snd (μ := P)).mul (measurable_uncurry_eval hB).aestronglyMeasurable
  have hint : Integrable (fun p : Ω × ℝ => g p.2 * B p.1 p.2) (P.prod volume) := by
    refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun v => ((hB.memLp_eval v).integrable one_le_two).const_mul (g v), ?_⟩
    refine Integrable.mono' hg.norm hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h1 : ∫ ω, ‖g v * B ω v‖ ∂P ≤ ∫ ω, |g v| * ((1 + B ω v ^ 2) / 2) ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((((integrable_const 1).add (hB.memLp_eval v).integrable_sq).div_const 2).const_mul _)
        (ae_of_all _ fun ω => ?_)
      simp only [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      nlinarith [sq_nonneg (|B ω v| - 1), sq_abs (B ω v)]
    refine h1.trans ?_
    rw [integral_const_mul, integral_div, integral_add (integrable_const 1) (hB.memLp_eval v).integrable_sq,
      integral_sq_eval hB, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + |v|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp
    linarith [abs_nonneg v]
  exact hint.prod_right_ae

lemma memLp_integral_mul (hB : IsBMPath B P) (hg : Integrable fun v => g v * (1 + |v|)) :
    MemLp (fun ω => ∫ v, g v * B ω v) 2 P := by
  have := hB.isProbabilityMeasure
  exact memLp_integral_mul_abstract (measurable_uncurry_eval hB) (fun v => (hB.memLp_eval v).integrable_sq)
    (integral_sq_eval hB) hg

/-- **The general isometry**: `E (∫ g(v) B_v dv)² = ∫ (∫ g(v) (1_{x<v} - 1_{x<0}) dv)² dx`. -/
theorem integral_sq_integral_mul (hB : IsBMPath B P) (hg : Integrable fun v => g v * (1 + |v|)) :
    ∫ ω, (∫ v, g v * B ω v) ^ 2 ∂P = ∫ x, (∫ v, g v * stp x v) ^ 2 := by
  have := hB.isProbabilityMeasure
  rw [integral_sq_eq_double (measurable_uncurry_eval hB) (fun v => (hB.memLp_eval v).integrable_sq)
      (integral_sq_eval hB) hg,
    integral_sq_eq_double measurable_stp (fun v => integrable_sq_ite_sub v 0)
      (fun v => by simpa [stp] using integral_sq_ite_sub v 0) hg]
  simp_rw [integral_mul_eval hB, integral_stp_mul]

section Comb

variable {ι : Type*} {s : Finset ι} {c : ι → ℝ} {f : ι → ℝ → ℝ}

lemma integrable_comb (hf : ∀ i ∈ s, Integrable fun v => f i v * (1 + |v|)) :
    Integrable fun v => (∑ i ∈ s, c i * f i v) * (1 + |v|) := by
  refine (integrable_finsetSum s fun i hi => (hf i hi).const_mul (c i)).congr (ae_of_all _ fun v => ?_)
  simp only [Finset.sum_mul, mul_assoc]

lemma integral_comb_mul {φ : ℝ → ℝ} (h : ∀ i ∈ s, Integrable fun v => f i v * φ v) :
    ∫ v, (∑ i ∈ s, c i * f i v) * φ v = ∑ i ∈ s, c i * ∫ v, f i v * φ v := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s fun i hi => (h i hi).const_mul (c i)]
  simp only [Finset.sum_mul, mul_assoc]

lemma ae_comb (hB : IsBMPath B P) (hf : ∀ i ∈ s, Integrable fun v => f i v * (1 + |v|)) :
    ∀ᵐ ω ∂P, ∫ v, (∑ i ∈ s, c i * f i v) * B ω v = ∑ i ∈ s, c i * ∫ v, f i v * B ω v := by
  have : ∀ᵐ ω ∂P, ∀ i ∈ s, Integrable fun v => f i v * B ω v :=
    (ae_ball_iff s.countable_toSet).2 fun i hi => ae_integrable_mul hB (hf i hi)
  filter_upwards [this] with ω hω using integral_comb_mul hω

/-- The isometry for a finite linear combination. -/
theorem integral_sq_comb (hB : IsBMPath B P) (hf : ∀ i ∈ s, Integrable fun v => f i v * (1 + |v|)) :
    ∫ ω, (∑ i ∈ s, c i * ∫ v, f i v * B ω v) ^ 2 ∂P = ∫ x, (∑ i ∈ s, c i * ∫ v, f i v * stp x v) ^ 2 := by
  have h := integral_sq_integral_mul hB (integrable_comb (c := c) hf)
  have e1 : ∫ ω, (∑ i ∈ s, c i * ∫ v, f i v * B ω v) ^ 2 ∂P =
      ∫ ω, (∫ v, (∑ i ∈ s, c i * f i v) * B ω v) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_comb (c := c) hB hf] with ω hω
    rw [hω]
  rw [e1, h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_comb_mul fun i hi => ?_]
  have hm : AEStronglyMeasurable (fun v => f i v * stp x v) volume :=
    (aestronglyMeasurable_of_weight (hf i hi)).mul
      (measurable_stp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine Integrable.mono' (hf i hi).norm hm (ae_of_all _ fun v => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + |v|)]
  linarith [abs_stp_le x v, abs_nonneg v]

lemma memLp_comb (hB : IsBMPath B P) (hf : ∀ i ∈ s, Integrable fun v => f i v * (1 + |v|)) :
    MemLp (fun ω => ∑ i ∈ s, c i * ∫ v, f i v * B ω v) 2 P :=
  (memLp_congr_ae (ae_comb (c := c) hB hf)).1 (memLp_integral_mul hB (integrable_comb (c := c) hf))

end Comb

end OddDimQuantumCones.Vk
