import GMCTilings.Environment.ErgodicLLN

/-!
# Lemma 7.1 with the exponential marks, in `L¹` and in probability, and the change of initial law

T6's Lemma 7.1 concerns `s_n = ∑_{j<n} g(η_j) E_j` with i.i.d. marks `E_j` of mean one, independent of the chain. On the product
`P ⊗ ρ^{⊗ℕ}`:

* `IsStationaryChain.tendsto_integral_abs_avg_marks`: `n⁻¹ s_n → ∫ g dμ` in `L¹` (T6 Lemma 7.1 under `Q_jump`, Remark 7.4.a(a)).
  The marks are handled by truncation: `∑ g_L(η_j)(E_j - 1)` has second moment `∑ g_L(η_j)² Var E ≤ n L² Var E`.
* `tendsto_measure_of_tendsto_integral_abs`: `L¹` convergence gives convergence in probability (Markov's inequality).
* `tendsto_measure_of_withDensity`: convergence in probability passes from `D · P` to `P` when `D > 0` a.e. This is the transfer
  from `Q_jump` to `Q_cell` in Lemma 7.1, whose path laws differ by the density `(dQ_cell/dQ_jump)(η_0)` (Remark 7.4.a(b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace GMCTilings.Environment

section Marks

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The i.i.d. marks. -/
noncomputable abbrev marksLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => ρ

lemma memLp_mark_sub_one (hρ2 : MemLp id 2 ρ) (j : ℕ) : MemLp (fun e : ℕ → ℝ => e j - 1) 2 (marksLaw ρ) := by
  have h : MemLp (fun x : ℝ => x - 1) 2 ρ := hρ2.sub (memLp_const 1)
  exact h.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j)

lemma memLp_mark (hρ2 : MemLp id 2 ρ) (j : ℕ) : MemLp (fun e : ℕ → ℝ => e j) 2 (marksLaw ρ) :=
  hρ2.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j)

lemma integral_mark_comp {f : ℝ → ℝ} (hf : Measurable f) (j : ℕ) :
    ∫ e, f (e j) ∂(marksLaw ρ) = ∫ x, f x ∂ρ := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j).map_eq
  calc ∫ e, f (e j) ∂(marksLaw ρ) = ∫ x, f x ∂((marksLaw ρ).map (Function.eval j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable (by rw [h]; exact hf.aestronglyMeasurable)).symm
    _ = ∫ x, f x ∂ρ := by rw [h]

/-- `E[(∑_{j<n} a_j (E_j - 1))²] = (∑ a_j²) · E[(E - 1)²]` for deterministic weights and i.i.d. marks of mean one. -/
lemma integral_sq_sum_marks (hρ1 : ∫ x, x ∂ρ = 1) (hρ2 : MemLp id 2 ρ) (a : ℕ → ℝ) (n : ℕ) :
    ∫ e, (∑ j ∈ range n, a j * (e j - 1)) ^ 2 ∂(marksLaw ρ) = (∑ j ∈ range n, a j ^ 2) * ∫ x, (x - 1) ^ 2 ∂ρ := by
  set v := ∫ x, (x - 1) ^ 2 ∂ρ
  have hind : iIndepFun (fun j (e : ℕ → ℝ) => e j - 1) (marksLaw ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ (x : ℝ) => x - 1) fun _ => by fun_prop
  have hmean : ∀ j, ∫ e, (e j - 1) ∂(marksLaw ρ) = 0 := by
    intro j
    have hi : Integrable (fun x : ℝ => x) ρ := hρ2.integrable (by norm_num)
    rw [integral_mark_comp (f := fun x => x - 1) (by fun_prop), integral_sub hi (integrable_const _), hρ1]
    simp
  have hcorr : ∀ i j, ∫ e, (e i - 1) * (e j - 1) ∂(marksLaw ρ) = if i = j then v else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have h := integral_mark_comp (ρ := ρ) (f := fun x => (x - 1) ^ 2) (by fun_prop) i
      show ∫ e, (e i - 1) * (e i - 1) ∂marksLaw ρ = ∫ x, (x - 1) ^ 2 ∂ρ
      rw [← h]; congr 1; ext e; ring
    · have hm : ∀ k, AEStronglyMeasurable (fun e : ℕ → ℝ => e k - 1) (marksLaw ρ) := fun k =>
        ((measurable_pi_apply k).sub measurable_const).aestronglyMeasurable
      rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral (hm i) (hm j), hmean, zero_mul]
  have hint : ∀ i j, Integrable (fun e : ℕ → ℝ => a i * a j * ((e i - 1) * (e j - 1))) (marksLaw ρ) := by
    intro i j
    have := (memLp_mark_sub_one hρ2 i).integrable_mul (memLp_mark_sub_one hρ2 j) (p := 2) (q := 2)
    exact this.const_mul _
  have e1 : (fun e : ℕ → ℝ => (∑ j ∈ range n, a j * (e j - 1)) ^ 2) =
      fun e => ∑ i ∈ range n, ∑ j ∈ range n, a i * a j * ((e i - 1) * (e j - 1)) := by
    ext e
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have e2 : ∀ i ∈ range n, ∫ e, ∑ j ∈ range n, a i * a j * ((e i - 1) * (e j - 1)) ∂(marksLaw ρ) = a i ^ 2 * v := by
    intro i hi
    rw [integral_finsetSum _ fun j _ => hint i j]
    simp_rw [integral_const_mul, hcorr]
    simp only [mul_ite, mul_zero, sum_ite_eq, hi, ↓reduceIte]
    ring
  rw [sum_congr rfl e2, sum_mul]

end Marks


section MarkedLLN

variable {E : Type*} [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
  {K : Kernel E E} [IsMarkovKernel K] {μ : Measure E} [IsProbabilityMeasure μ]
  {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → Ω → E} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The per-environment bound for the centred marks: `E|n⁻¹ ∑_{j<n} a_j (E_j - 1)| ≤ L √(Var E / n)` when `|a_j| ≤ L`. -/
lemma integral_abs_avg_marks_le (hρ1 : ∫ x, x ∂ρ = 1) (hρ2 : MemLp id 2 ρ) (a : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ j, |a j| ≤ L) {n : ℕ} (hn : 0 < n) :
    ∫ e, |(n : ℝ)⁻¹ * ∑ j ∈ range n, a j * (e j - 1)| ∂(marksLaw ρ) ≤
      L * Real.sqrt ((∫ x, (x - 1) ^ 2 ∂ρ) / n) := by
  set v := ∫ x, (x - 1) ^ 2 ∂ρ
  have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : (fun e : ℕ → ℝ => (n : ℝ)⁻¹ * ∑ j ∈ range n, a j * (e j - 1)) =
      fun e => ∑ j ∈ range n, ((n : ℝ)⁻¹ * a j) * (e j - 1) := by
    ext e; rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
  have hmem : MemLp (fun e : ℕ → ℝ => ∑ j ∈ range n, ((n : ℝ)⁻¹ * a j) * (e j - 1)) 2 (marksLaw ρ) :=
    memLp_finsetSum _ fun j _ => (memLp_mark_sub_one hρ2 j).const_mul ((n : ℝ)⁻¹ * a j)
  have h1 := sq_integral_abs_le hmem
  rw [integral_sq_sum_marks hρ1 hρ2] at h1
  have h2 : (∑ j ∈ range n, ((n : ℝ)⁻¹ * a j) ^ 2) * v ≤ (L * Real.sqrt (v / n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hv hnpos.le)]
    have : ∑ j ∈ range n, ((n : ℝ)⁻¹ * a j) ^ 2 ≤ ∑ _j ∈ range n, ((n : ℝ)⁻¹ * L) ^ 2 := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_pow, mul_pow]
      have : a j ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    rw [sum_const, card_range, nsmul_eq_mul] at this
    calc (∑ j ∈ range n, ((n : ℝ)⁻¹ * a j) ^ 2) * v ≤ (n * ((n : ℝ)⁻¹ * L) ^ 2) * v := by gcongr
      _ = L ^ 2 * (v / n) := by field_simp
  have h3 : 0 ≤ L * Real.sqrt (v / n) := mul_nonneg hL (Real.sqrt_nonneg _)
  have e2 : ∫ e, |(n : ℝ)⁻¹ * ∑ j ∈ range n, a j * (e j - 1)| ∂(marksLaw ρ) =
      ∫ e, |∑ j ∈ range n, ((n : ℝ)⁻¹ * a j) * (e j - 1)| ∂(marksLaw ρ) := by
    refine integral_congr_ae (Eventually.of_forall fun e => ?_)
    simp only
    rw [congrFun e1 e]
  rw [e2]
  exact (abs_le_of_sq_le_sq' (h1.trans h2) h3).2


/-- **T6 Lemma 7.1 with marks, under the stationary law, in `L¹`.** For integrable `g ≥ 0` and i.i.d. marks `E_j ≥ 0` of mean one
and finite variance, independent of the chain, `n⁻¹ ∑_{j<n} g(η_j) E_j → ∫ g dμ` in `L¹(P ⊗ ρ^{⊗ℕ})`. -/
theorem IsStationaryChain.tendsto_integral_abs_avg_marks (hc : IsStationaryChain K μ P η) (hK : K.Invariant μ)
    (hH : HarmonicConst K μ) (hρ0 : ∀ᵐ x ∂ρ, 0 ≤ x) (hρ1 : ∫ x, x ∂ρ = 1) (hρ2 : MemLp id 2 ρ)
    {g : E → ℝ} (hg : Measurable g) (hg0 : 0 ≤ g) (hgi : Integrable g μ) :
    Tendsto (fun n : ℕ => ∫ z, |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j z.1) * z.2 j - ∫ x, g x ∂μ|
      ∂(P.prod (marksLaw ρ))) atTop (𝓝 0) := by
  set v := ∫ x, (x - 1) ^ 2 ∂ρ with hvdef
  have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
  set gL : ℕ → E → ℝ := fun L x => min (g x) L with hgLdef
  have hgLm : ∀ L, Measurable (gL L) := fun L => hg.min measurable_const
  have hgL0 : ∀ L x, 0 ≤ gL L x := fun L x => le_min (hg0 x) (Nat.cast_nonneg L)
  have hgLle : ∀ L x, gL L x ≤ L := fun L x => min_le_right _ _
  have hgLg : ∀ L x, gL L x ≤ g x := fun L x => min_le_left _ _
  have hgLi : ∀ L, Integrable (gL L) μ := fun L =>
    Integrable.of_bound (hgLm L).aestronglyMeasurable L (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgL0 L x)]; exact hgLle L x)
  have hdiff : Tendsto (fun L : ℕ => ∫ x, (g x - gL L x) ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℕ => ∫ x, (g x - gL L x) ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence g (fun L => (hg.sub (hgLm L)).aestronglyMeasurable) hgi
        (fun L => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hgLg L x))]
        linarith [hgL0 L x]
      · obtain ⟨L₀, hL₀⟩ := exists_nat_ge (g x)
        refine tendsto_atTop_of_eventually_const (i₀ := L₀) fun L hL => ?_
        simp only [hgLdef]
        rw [min_eq_left (hL₀.trans (by exact_mod_cast hL)), sub_self]
    simpa using this
  have habs1 : ∫ x, |x| ∂ρ = 1 := by
    rw [integral_congr_ae (hρ0.mono fun x hx => abs_of_nonneg hx)]; exact hρ1
  have hmarkabs : ∀ j, ∫ e, |e j| ∂(marksLaw ρ) = 1 := fun j => by
    rw [integral_mark_comp (f := fun x => |x|) (by fun_prop)]; exact habs1
  have hmarkint : ∀ j, Integrable (fun e : ℕ → ℝ => e j) (marksLaw ρ) := fun j =>
    (memLp_mark hρ2 j).integrable (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.1 hdiff) (ε / 6) (by positivity)
  have hL' : ∫ x, (g x - gL L x) ∂μ < ε / 6 := by
    have := hL L le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hT2 := hc.tendsto_integral_abs_avg hK hH (hgLm L) (hgL0 L) (hgLi L)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hT2) (ε / 3) (by positivity)
  have hT1 : Tendsto (fun n : ℕ => (L : ℝ) * Real.sqrt (v / n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => v / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at h2
    simpa using h2.const_mul (L : ℝ)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hT1) (ε / 3) (by positivity)
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hnN2 : N2 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN1' : (L : ℝ) * Real.sqrt (v / n) < ε / 3 := by
    have := hN1 n hnN1
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hN2' : ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, gL L (η j ω) - ∫ x, gL L x ∂μ| ∂P < ε / 3 := by
    have := hN2 n hnN2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => abs_nonneg _)]
  set cL := ∫ x, gL L x ∂μ with hcLdef
  set c := ∫ x, g x ∂μ with hcdef
  -- the three terms
  set T1 : Ω × (ℕ → ℝ) → ℝ := fun z => (n : ℝ)⁻¹ * ∑ j ∈ range n, gL L (η j z.1) * (z.2 j - 1) with hT1def
  set T2 : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, gL L (η j ω) - cL with hT2def
  set T3 : Ω × (ℕ → ℝ) → ℝ := fun z => (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j z.1) - gL L (η j z.1)) * |z.2 j|
    with hT3def
  have hpt : ∀ z : Ω × (ℕ → ℝ), |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j z.1) * z.2 j - c| ≤
      |T1 z| + |T2 z.1| + T3 z + ∫ x, (g x - gL L x) ∂μ := by
    intro z
    have hc' : c = cL + ∫ x, (g x - gL L x) ∂μ := by
      rw [integral_sub hgi (hgLi L)]; ring
    have e : (n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j z.1) * z.2 j - c =
        T1 z + T2 z.1 + (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j z.1) - gL L (η j z.1)) * z.2 j -
          ∫ x, (g x - gL L x) ∂μ := by
      simp only [hT1def, hT2def, hc']
      have hsum : ∑ j ∈ range n, g (η j z.1) * z.2 j = ∑ j ∈ range n, gL L (η j z.1) * (z.2 j - 1) +
          ∑ j ∈ range n, gL L (η j z.1) + ∑ j ∈ range n, (g (η j z.1) - gL L (η j z.1)) * z.2 j := by
        rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [hsum]; ring
    rw [e]
    have hnn2 : 0 ≤ ∫ x, (g x - gL L x) ∂μ := integral_nonneg fun x => sub_nonneg.2 (hgLg L x)
    have h3 : |(n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j z.1) - gL L (η j z.1)) * z.2 j| ≤ T3 z := by
      simp only [hT3def]
      rw [abs_mul, abs_of_pos (inv_pos.2 hnpos)]
      gcongr
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hgLg L _))]
    calc _ ≤ |T1 z + T2 z.1 + (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j z.1) - gL L (η j z.1)) * z.2 j| +
          |∫ x, (g x - gL L x) ∂μ| := abs_sub _ _
      _ ≤ |T1 z| + |T2 z.1| + T3 z + ∫ x, (g x - gL L x) ∂μ := by
          rw [abs_of_nonneg hnn2]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h3)
  -- integrability
  have hgη : ∀ j, Integrable (fun ω => g (η j ω)) P := fun j => hc.integrable_comp hgi j
  have hgLη : ∀ j, Integrable (fun ω => gL L (η j ω)) P := fun j => hc.integrable_comp (hgLi L) j
  have hsubη : ∀ j, Integrable (fun ω => g (η j ω) - gL L (η j ω)) P := fun j => (hgη j).sub (hgLη j)
  have hm1 : ∀ j, Integrable (fun e : ℕ → ℝ => e j - 1) (marksLaw ρ) := fun j =>
    (hmarkint j).sub (integrable_const _)
  have hiT1 : Integrable T1 (P.prod (marksLaw ρ)) := by
    refine (integrable_finsetSum _ fun j _ => ?_).const_mul _
    exact (hgLη j).mul_prod (hm1 j)
  have hiT2 : Integrable T2 P :=
    ((integrable_finsetSum _ fun j _ => hgLη j).const_mul _).sub (integrable_const _)
  have hiT2' : Integrable (fun z : Ω × (ℕ → ℝ) => T2 z.1) (P.prod (marksLaw ρ)) := hiT2.comp_fst _
  have hiT3 : Integrable T3 (P.prod (marksLaw ρ)) := by
    refine (integrable_finsetSum _ fun j _ => ?_).const_mul _
    exact (hsubη j).mul_prod (hmarkint j).abs
  have hiMain : Integrable (fun z : Ω × (ℕ → ℝ) => |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j z.1) * z.2 j - c|)
      (P.prod (marksLaw ρ)) := by
    refine (((integrable_finsetSum _ fun j _ => ?_).const_mul _).sub (integrable_const _)).abs
    exact (hgη j).mul_prod (hmarkint j)
  have hiSum : Integrable (fun z : Ω × (ℕ → ℝ) => |T1 z| + |T2 z.1| + T3 z) (P.prod (marksLaw ρ)) :=
    (hiT1.abs.add hiT2'.abs).add hiT3
  -- the three integrals
  have hI1 : ∫ z, |T1 z| ∂(P.prod (marksLaw ρ)) ≤ L * Real.sqrt (v / n) := by
    rw [integral_prod _ hiT1.abs]
    calc ∫ ω, ∫ e, |T1 (ω, e)| ∂(marksLaw ρ) ∂P ≤ ∫ _ω, (L : ℝ) * Real.sqrt (v / n) ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun ω => integral_nonneg fun e => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω => ?_)
          exact integral_abs_avg_marks_le hρ1 hρ2 (fun j => gL L (η j ω)) (Nat.cast_nonneg L)
            (fun j => by rw [abs_of_nonneg (hgL0 L _)]; exact hgLle L _) hn1
      _ = L * Real.sqrt (v / n) := by simp
  have hI2 : ∫ z, |T2 z.1| ∂(P.prod (marksLaw ρ)) = ∫ ω, |T2 ω| ∂P := by
    rw [integral_fun_fst (fun ω => |T2 ω|)]; simp
  have hI3 : ∫ z, T3 z ∂(P.prod (marksLaw ρ)) = ∫ x, (g x - gL L x) ∂μ := by
    simp only [hT3def]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hsubη j).mul_prod (hmarkint j).abs]
    have : ∀ j ∈ range n, ∫ z, (g (η j z.1) - gL L (η j z.1)) * |z.2 j| ∂(P.prod (marksLaw ρ)) =
        ∫ x, (g x - gL L x) ∂μ := by
      intro j _
      rw [integral_prod_mul (fun ω => g (η j ω) - gL L (η j ω)) (fun e : ℕ → ℝ => |e j|), hmarkabs j, mul_one]
      exact hc.integral_comp (hg.sub (hgLm L)) j
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    field_simp
  calc ∫ z, |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j z.1) * z.2 j - c| ∂(P.prod (marksLaw ρ))
      ≤ ∫ z, (|T1 z| + |T2 z.1| + T3 z + ∫ x, (g x - gL L x) ∂μ) ∂(P.prod (marksLaw ρ)) :=
        integral_mono hiMain (hiSum.add (integrable_const _)) hpt
    _ = ∫ z, |T1 z| ∂(P.prod (marksLaw ρ)) + ∫ z, |T2 z.1| ∂(P.prod (marksLaw ρ)) +
          ∫ z, T3 z ∂(P.prod (marksLaw ρ)) + ∫ x, (g x - gL L x) ∂μ := by
        have h12 : Integrable (fun z : Ω × (ℕ → ℝ) => |T1 z| + |T2 z.1|) (P.prod (marksLaw ρ)) :=
          hiT1.abs.add hiT2'.abs
        rw [integral_add hiSum (integrable_const _), integral_add h12 hiT3,
          integral_add hiT1.abs hiT2'.abs, integral_const]
        simp
    _ < ε / 3 + ε / 3 + ε / 6 + ε / 6 := by
        rw [hI2, hI3]
        have h2 : ∫ ω, |T2 ω| ∂P < ε / 3 := hN2'
        linarith
    _ = ε := by ring

end MarkedLLN


section Probability

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- Markov's inequality: `L¹` convergence to `0` gives convergence in probability. -/
lemma tendsto_measure_le_abs_of_tendsto_integral {Q : Measure Ω'} {X : ℕ → Ω' → ℝ} (hX : ∀ n, Integrable (X n) Q)
    (h : Tendsto (fun n => ∫ z, |X n z| ∂Q) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Q {z | δ ≤ |X n z|}) atTop (𝓝 0) := by
  have hb : ∀ n, Q {z | δ ≤ |X n z|} ≤ ENNReal.ofReal (∫ z, |X n z| ∂Q) / ENNReal.ofReal δ := by
    intro n
    have hm : AEMeasurable (fun z => ENNReal.ofReal |X n z|) Q :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hX n).aemeasurable.abs
    have h1 := meas_ge_le_lintegral_div hm (ε := ENNReal.ofReal δ) (by simpa using hδ) ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal (hX n).abs (Eventually.of_forall fun z => abs_nonneg _)] at h1
    refine le_trans (measure_mono fun z hz => ?_) h1
    exact ENNReal.ofReal_le_ofReal hz
  have hlim : Tendsto (fun n => ENNReal.ofReal (∫ z, |X n z| ∂Q) / ENNReal.ofReal δ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ENNReal.ofReal (∫ z, |X n z| ∂Q)) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h
      rw [ENNReal.ofReal_zero] at h1
      exact h1
    simpa using ENNReal.Tendsto.div_const h0 (Or.inr (by simpa using hδ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) hb

/-- Convergence in probability passes from `Q.withDensity D` to `Q` when `D > 0` almost everywhere (the transfer from
`Q_jump` to `Q_cell` in T6 Lemma 7.1). -/
lemma tendsto_measure_of_withDensity {Q : Measure Ω'} [IsFiniteMeasure Q] {D : Ω' → ℝ≥0∞} (hD : Measurable D)
    (hD0 : ∀ᵐ z ∂Q, 0 < D z) {A : ℕ → Set Ω'} (hA : ∀ n, MeasurableSet (A n))
    (h : Tendsto (fun n => Q.withDensity D (A n)) atTop (𝓝 0)) : Tendsto (fun n => Q (A n)) atTop (𝓝 0) := by
  set B : ℕ → Set Ω' := fun k => {z | D z < ((k : ℝ≥0∞) + 1)⁻¹}
  have hBm : ∀ k, MeasurableSet (B k) := fun k => measurableSet_lt hD measurable_const
  have hBanti : Antitone B := by
    intro k l hkl z hz
    simp only [B, Set.mem_ofPred_eq] at hz ⊢
    refine hz.trans_le (ENNReal.inv_le_inv.2 ?_)
    gcongr
  have hBinter : Q (⋂ k, B k) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hD0)
    simp only [Set.mem_iInter, B, Set.mem_ofPred_eq] at hz
    simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
    by_contra hne
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
    have := hz k
    have h2 : ((k : ℝ≥0∞) + 1)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 (by simp)
    exact absurd (this.trans_le h2) (not_lt.2 hk.le)
  have hBlim : Tendsto (fun k => Q (B k)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := Q) (fun k => (hBm k).nullMeasurableSet) hBanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hBinter] at this
  rw [ENNReal.tendsto_atTop_zero] at h hBlim ⊢
  intro ε hε
  obtain ⟨k, hk⟩ := hBlim (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N, hN⟩ := h (ε / 2 / ((k : ℝ≥0∞) + 1)) (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by simp))
  refine ⟨N, fun n hn => ?_⟩
  have hsplit : Q (A n) ≤ Q (B k) + Q (A n ∩ (B k)ᶜ) := by
    calc Q (A n) ≤ Q (B k ∪ (A n ∩ (B k)ᶜ)) := measure_mono fun z hz => by
          by_cases hzB : z ∈ B k
          · exact Or.inl hzB
          · exact Or.inr ⟨hz, hzB⟩
      _ ≤ _ := measure_union_le _ _
  have hcomp : Q (A n ∩ (B k)ᶜ) ≤ ((k : ℝ≥0∞) + 1) * Q.withDensity D (A n) := by
    rw [withDensity_apply _ (hA n)]
    calc Q (A n ∩ (B k)ᶜ) = ∫⁻ _z in A n ∩ (B k)ᶜ, 1 ∂Q := by simp
      _ ≤ ∫⁻ z in A n ∩ (B k)ᶜ, ((k : ℝ≥0∞) + 1) * D z ∂Q := by
          refine setLIntegral_mono (by fun_prop) fun z hz => ?_
          have hz2 : ((k : ℝ≥0∞) + 1)⁻¹ ≤ D z := by simpa [B] using hz.2
          calc (1 : ℝ≥0∞) = ((k : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 1)⁻¹ :=
                (ENNReal.mul_inv_cancel (by simp) (by simp)).symm
            _ ≤ ((k : ℝ≥0∞) + 1) * D z := by gcongr
      _ ≤ ∫⁻ z in A n, ((k : ℝ≥0∞) + 1) * D z ∂Q := lintegral_mono_set Set.inter_subset_left
      _ = ((k : ℝ≥0∞) + 1) * ∫⁻ z in A n, D z ∂Q := lintegral_const_mul _ hD
  calc Q (A n) ≤ Q (B k) + Q (A n ∩ (B k)ᶜ) := hsplit
    _ ≤ ε / 2 + ((k : ℝ≥0∞) + 1) * (ε / 2 / ((k : ℝ≥0∞) + 1)) := add_le_add (hk k le_rfl) (hcomp.trans (by gcongr; exact hN n hn))
    _ = ε := by rw [ENNReal.mul_div_cancel (by simp) (by simp), ENNReal.add_halves]

end Probability

end GMCTilings.Environment
