import GMCTilings.Environment.MarkovOperator

/-!
# The law of large numbers along a stationary ergodic Markov chain (T6 Lemma 7.1, abstract form)

A process `η` on `(Ω, P)` is a *stationary chain* for `(K, μ)` when each `η j` has law `μ` and the two-time correlations are those
of the Markov operator: `E[φ(η_i) ψ(η_{i+m})] = ∫ φ · K^m ψ dμ` for bounded measurable `φ, ψ` (`IsStationaryChain`). Under the
hypothesis that bounded harmonic functions are constant (`HarmonicConst`, T5 Proposition 6.6(a)):

* `IsStationaryChain.tendsto_integral_sq_avg`: for bounded `g` of mean zero, `E[(n⁻¹ ∑_{j<n} g(η_j))²] → 0`. The variance is
  `n⁻² ∑_{k<n} (2 S_{k+1} - a_0)` with `a_m = ⟨g, K^m g⟩` and `S_k = ∑_{m<k} a_m = k ⟨g, A_k g⟩`, and the Birkhoff averages
  `A_k g` tend to `0` by von Neumann's theorem (`tendsto_birkhoffAverage_markovL2`);
* `IsStationaryChain.tendsto_integral_abs_avg`: for integrable `g ≥ 0`, `n⁻¹ ∑_{j<n} g(η_j) → ∫ g dμ` in `L¹(P)`, by truncation.

This is T6's Lemma 7.1 under `Q_jump` in `L¹` (Remark 7.4.a(a)), proved from von Neumann's theorem only (ruling G11).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace GMCTilings.Environment

variable {E : Type*} [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]

/-- `η` is a stationary Markov chain with kernel `K` and one-time law `μ`, in two-time form. -/
structure IsStationaryChain (K : Kernel E E) (μ : Measure E) (P : Measure Ω) (η : ℕ → Ω → E) : Prop where
  measurable : ∀ j, Measurable (η j)
  map_eq : ∀ j, P.map (η j) = μ
  twoTime : ∀ (i m : ℕ) (φ ψ : E → ℝ), Measurable φ → Measurable ψ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
    (∃ C : ℝ, ∀ x, |ψ x| ≤ C) → ∫ ω, φ (η i ω) * ψ (η (i + m) ω) ∂P = ∫ x, φ x * (markovOp K)^[m] ψ x ∂μ

/-- `(∑_{j<n} x_j)² = ∑_{k<n} (2 x_k ∑_{j<k} x_j + x_k²)`. -/
lemma sq_sum_range_eq {R : Type*} [CommRing R] (x : ℕ → R) (n : ℕ) :
    (∑ j ∈ range n, x j) ^ 2 = ∑ k ∈ range n, (2 * (x k * ∑ j ∈ range k, x j) + x k ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ← ih]; ring

lemma markovOp_iterate_congr_ae {K : Kernel E E} {μ : Measure E} (hK : K.Invariant μ) {f g : E → ℝ} (hfg : f =ᵐ[μ] g)
    (m : ℕ) : (markovOp K)^[m] f =ᵐ[μ] (markovOp K)^[m] g := by
  induction m with
  | zero => simpa using hfg
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact markovOp_congr_ae hK ih


section Bounded

variable {K : Kernel E E} [IsMarkovKernel K] {μ : Measure E} [IsProbabilityMeasure μ]
  {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → Ω → E}

lemma integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

/-- The second moment of the empirical mean of a bounded mean-zero observable tends to `0`. -/
theorem IsStationaryChain.tendsto_integral_sq_avg (hc : IsStationaryChain K μ P η) (hK : K.Invariant μ)
    (hH : HarmonicConst K μ) {g : E → ℝ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hg0 : ∫ x, g x ∂μ = 0) :
    Tendsto (fun n : ℕ => ∫ ω, ((n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hgb
  have hgL : MemLp g 2 μ :=
    (MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)).mono_exponent le_top
  set f : Lp ℝ 2 μ := hgL.toLp g with hfdef
  set T := markovL2 hK with hTdef
  set a : ℕ → ℝ := fun m => ∫ x, g x * (markovOp K)^[m] g x ∂μ with hadef
  have h1 : (f : E → ℝ) =ᵐ[μ] g := hgL.coeFn_toLp
  have ha : ∀ m, a m = inner ℝ f (T^[m] f) := by
    intro m
    rw [L2.inner_def]
    have h2 : ((T^[m] f : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] (markovOp K)^[m] g :=
      (markovL2_iterate_ae_eq hK f m).trans (markovOp_iterate_congr_ae hK h1 m)
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x e1 e2
    rw [RCLike.inner_apply, conj_trivial, e1, e2, mul_comm]
  have hS : ∀ k, ∑ m ∈ range k, a m = inner ℝ f (birkhoffSum T _root_.id k f) := by
    intro k
    simp only [birkhoffSum, ha, inner_sum, id]
  have hSb : ∀ k : ℕ, |∑ m ∈ range k, a m| ≤ ‖f‖ * (k * ‖birkhoffAverage ℝ T _root_.id k f‖) := by
    intro k
    rw [hS]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [birkhoffSum]
    · rw [birkhoffAverage, norm_smul, ← mul_assoc, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
        mul_inv_cancel₀ (by positivity), one_mul]
  have hxm : ∀ j, Measurable fun ω => g (η j ω) := fun j => hg.comp (hc.measurable j)
  have hint : ∀ j k, Integrable (fun ω => g (η j ω) * g (η k ω)) P := fun j k =>
    integrable_of_abs_le ((hxm j).mul (hxm k)) (C * C) fun ω => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC (η j ω)))
  have hcorr : ∀ j k, j < k → ∫ ω, g (η j ω) * g (η k ω) ∂P = a (k - j) := by
    intro j k hjk
    have := hc.twoTime j (k - j) g g hg hg ⟨C, hC⟩ ⟨C, hC⟩
    rwa [Nat.add_sub_cancel' hjk.le] at this
  have hdiag : ∀ k, ∫ ω, g (η k ω) ^ 2 ∂P = a 0 := by
    intro k
    have := hc.twoTime k 0 g g hg hg ⟨C, hC⟩ ⟨C, hC⟩
    show ∫ ω, g (η k ω) ^ 2 ∂P = ∫ x, g x * (markovOp K)^[0] g x ∂μ
    simpa [sq] using this
  have hET : ∀ n, ∫ ω, (∑ j ∈ range n, g (η j ω)) ^ 2 ∂P =
      ∑ k ∈ range n, (2 * ∑ m ∈ range k, a (m + 1) + a 0) := by
    intro n
    simp_rw [sq_sum_range_eq]
    have hint2 : ∀ k, Integrable (fun ω => g (η k ω) * ∑ j ∈ range k, g (η j ω)) P := by
      intro k
      simp_rw [mul_sum]
      exact integrable_finsetSum _ fun j _ => hint k j
    have hint3 : ∀ k, Integrable (fun ω => g (η k ω) ^ 2) P := fun k => by
      simpa [sq] using hint k k
    have hint4 : ∀ k, Integrable (fun ω => 2 * (g (η k ω) * ∑ j ∈ range k, g (η j ω)) + g (η k ω) ^ 2) P :=
      fun k => ((hint2 k).const_mul 2).add (hint3 k)
    rw [integral_finsetSum _ fun k _ => hint4 k]
    refine sum_congr rfl fun k _ => ?_
    have hint5 : Integrable (fun ω => 2 * (g (η k ω) * ∑ j ∈ range k, g (η j ω))) P := (hint2 k).const_mul 2
    rw [integral_add hint5 (hint3 k), integral_const_mul, hdiag]
    congr 2
    have e0 : (fun ω => g (η k ω) * ∑ j ∈ range k, g (η j ω)) = fun ω => ∑ j ∈ range k, g (η k ω) * g (η j ω) := by
      ext ω; rw [mul_sum]
    rw [e0, integral_finsetSum _ fun j _ => hint k j]
    have e1 : ∀ j ∈ range k, ∫ ω, g (η k ω) * g (η j ω) ∂P = a (k - 1 - j + 1) := by
      intro j hj
      have hjk : j < k := mem_range.1 hj
      rw [show k - 1 - j + 1 = k - j by omega, ← hcorr j k hjk]
      congr 1; ext ω; ring
    rw [sum_congr rfl e1, sum_range_reflect (fun m => a (m + 1)) k]
  have ha0 : 0 ≤ a 0 := integral_nonneg fun x => by simpa [← sq] using sq_nonneg (g x)
  -- the bound
  set u : ℕ → ℝ := fun k => ‖f‖ * ‖birkhoffAverage ℝ T _root_.id (k + 1) f‖ with hudef
  have hu : Tendsto u atTop (𝓝 0) := by
    have hA := tendsto_birkhoffAverage_markovL2 hK hH f (by rw [integral_congr_ae h1]; exact hg0)
    have : Tendsto (fun k => ‖birkhoffAverage ℝ T _root_.id (k + 1) f‖) atTop (𝓝 0) := by
      exact ((tendsto_norm_zero.comp hA).comp (tendsto_add_atTop_nat 1))
    simpa using this.const_mul ‖f‖
  have hbound : ∀ n : ℕ, ∫ ω, ((n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω)) ^ 2 ∂P ≤
      2 * ((n : ℝ)⁻¹ * ∑ k ∈ range n, u k) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have e : ∫ ω, ((n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω)) ^ 2 ∂P =
        ((n : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ j ∈ range n, g (η j ω)) ^ 2 ∂P := by
      rw [← integral_const_mul]; congr 1; ext ω; ring
    rw [e, hET]
    have hk' : ∀ k ∈ range n, 2 * ∑ m ∈ range k, a (m + 1) + a 0 ≤ 2 * (n * u k) := by
      intro k hk
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast (mem_range.1 hk)
      have hu0 : 0 ≤ u k := by positivity
      have h1 : 2 * ∑ m ∈ range k, a (m + 1) + a 0 ≤ 2 * |∑ m ∈ range (k + 1), a m| := by
        rw [sum_range_succ']
        have := le_abs_self (∑ m ∈ range k, a (m + 1) + a 0)
        linarith
      have h2 := hSb (k + 1)
      have h3 : ‖f‖ * (((k + 1 : ℕ) : ℝ) * ‖birkhoffAverage ℝ T _root_.id (k + 1) f‖) = ((k : ℝ) + 1) * u k := by
        simp only [hudef]; push_cast; ring
      rw [h3] at h2
      nlinarith
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ k ∈ range n, (2 * ∑ m ∈ range k, a (m + 1) + a 0)
        ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ k ∈ range n, 2 * (n * u k) := by
          gcongr with k hk; exact hk' k hk
      _ = 2 * ((n : ℝ)⁻¹ * ∑ k ∈ range n, u k) := by
          rw [← mul_sum, ← mul_sum]
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
  have hlim : Tendsto (fun n : ℕ => 2 * ((n : ℝ)⁻¹ * ∑ k ∈ range n, u k)) atTop (𝓝 0) := by
    simpa using hu.cesaro.const_mul 2
  exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hbound hlim

end Bounded


section Integrable

variable {K : Kernel E E} [IsMarkovKernel K] {μ : Measure E} [IsProbabilityMeasure μ]
  {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → Ω → E}

/-- `(E|X|)² ≤ E[X²]` on a probability space. -/
lemma sq_integral_abs_le {X : Ω → ℝ} (hX : MemLp X 2 P) : (∫ ω, |X ω| ∂P) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  set c := ∫ ω, |X ω| ∂P
  have hX1 : Integrable X P := hX.integrable (by norm_num)
  have hXa : Integrable (fun ω => |X ω|) P := hX1.abs
  have hX2 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have h0 : 0 ≤ ∫ ω, (|X ω| - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have e : (fun ω => (|X ω| - c) ^ 2) = fun ω => X ω ^ 2 - 2 * c * |X ω| + c ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have hi1 : Integrable (fun ω => X ω ^ 2 - 2 * c * |X ω|) P := hX2.sub (hXa.const_mul _)
  rw [e, integral_add hi1 (integrable_const _), integral_sub hX2 (hXa.const_mul _), integral_const_mul,
    integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  nlinarith

omit [IsMarkovKernel K] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma IsStationaryChain.integrable_comp (hc : IsStationaryChain K μ P η) {g : E → ℝ}
    (hgi : Integrable g μ) (j : ℕ) : Integrable (fun ω => g (η j ω)) P := by
  have : Integrable g (P.map (η j)) := by rw [hc.map_eq j]; exact hgi
  exact this.comp_measurable (hc.measurable j)

omit [IsMarkovKernel K] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma IsStationaryChain.integral_comp (hc : IsStationaryChain K μ P η) {g : E → ℝ} (hg : Measurable g) (j : ℕ) :
    ∫ ω, g (η j ω) ∂P = ∫ x, g x ∂μ := by
  rw [← hc.map_eq j, integral_map (hc.measurable j).aemeasurable hg.aestronglyMeasurable]

/-- `L¹` convergence for bounded mean-zero observables. -/
theorem IsStationaryChain.tendsto_integral_abs_avg_of_bounded (hc : IsStationaryChain K μ P η) (hK : K.Invariant μ)
    (hH : HarmonicConst K μ) {g : E → ℝ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hg0 : ∫ x, g x ∂μ = 0) :
    Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω)| ∂P) atTop (𝓝 0) := by
  have h2 := hc.tendsto_integral_sq_avg hK hH hg hgb hg0
  obtain ⟨C, hC⟩ := hgb
  have hmem : ∀ n : ℕ, MemLp (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω)) 2 P := by
    intro n
    refine MemLp.of_bound ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      hg.comp (hc.measurable j))).aestronglyMeasurable) (|(n : ℝ)⁻¹| * (n * C)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    calc |∑ j ∈ range n, g (η j ω)| ≤ ∑ j ∈ range n, |g (η j ω)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range n, C := sum_le_sum fun j _ => hC _
      _ = n * C := by simp
  have hsq : Tendsto (fun n : ℕ => Real.sqrt (∫ ω, ((n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω)) ^ 2 ∂P)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h
    exact h
  refine squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) (fun n => ?_) hsq
  exact Real.le_sqrt_of_sq_le (sq_integral_abs_le (hmem n))

/-- **T6 Lemma 7.1, abstract form (under the stationary law, in `L¹`).** For integrable `g ≥ 0`,
`n⁻¹ ∑_{j<n} g(η_j) → ∫ g dμ` in `L¹(P)`. -/
theorem IsStationaryChain.tendsto_integral_abs_avg (hc : IsStationaryChain K μ P η) (hK : K.Invariant μ)
    (hH : HarmonicConst K μ) {g : E → ℝ} (hg : Measurable g) (hg0 : 0 ≤ g) (hgi : Integrable g μ) :
    Tendsto (fun n : ℕ => ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω) - ∫ x, g x ∂μ| ∂P) atTop (𝓝 0) := by
  -- truncations
  set gL : ℕ → E → ℝ := fun L x => min (g x) L with hgLdef
  have hgLm : ∀ L, Measurable (gL L) := fun L => hg.min measurable_const
  have hgLi : ∀ L, Integrable (gL L) μ := fun L =>
    Integrable.of_bound (hgLm L).aestronglyMeasurable L (Eventually.of_forall fun x => by
      simp only [hgLdef, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg L))]
      exact min_le_right _ _)
  have hdiff : Tendsto (fun L : ℕ => ∫ x, (g x - gL L x) ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℕ => ∫ x, (g x - gL L x) ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence g (fun L => (hg.sub (hgLm L)).aestronglyMeasurable) hgi
        (fun L => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · have h0x : (0 : ℝ) ≤ g x := hg0 x
        have h1 : (0 : ℝ) ≤ min (g x) L := le_min h0x (Nat.cast_nonneg L)
        simp only [hgLdef, Real.norm_eq_abs]
        rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        linarith
      · obtain ⟨L₀, hL₀⟩ := exists_nat_ge (g x)
        refine tendsto_atTop_of_eventually_const (i₀ := L₀) fun L hL => ?_
        simp only [hgLdef]
        rw [min_eq_left (hL₀.trans (by exact_mod_cast hL)), sub_self]
    simpa using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.1 hdiff) (ε / 4) (by positivity)
  have hL' : ∫ x, (g x - gL L x) ∂μ < ε / 4 := by
    have := hL L le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  set cL := ∫ x, gL L x ∂μ
  have hbd : ∃ C : ℝ, ∀ x, |gL L x - cL| ≤ C := ⟨L + |cL|, fun x => by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    simp only [hgLdef]
    rw [abs_of_nonneg (le_min (hg0 x) (Nat.cast_nonneg L))]
    exact min_le_right _ _⟩
  have hmean : ∫ x, (gL L x - cL) ∂μ = 0 := by
    rw [integral_sub (hgLi L) (integrable_const _), integral_const]; simp [cL]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hc.tendsto_integral_abs_avg_of_bounded hK hH ((hgLm L).sub measurable_const)
    hbd hmean)) (ε / 4) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hN' := hN n hnN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)] at hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  -- pointwise decomposition
  have hpt : ∀ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω) - ∫ x, g x ∂μ| ≤
      |(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL)| + (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω)) +
        ∫ x, (g x - gL L x) ∂μ := by
    intro ω
    have hc' : ∫ x, g x ∂μ = cL + ∫ x, (g x - gL L x) ∂μ := by
      rw [integral_sub hgi (hgLi L)]; ring
    have e : (n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω) - ∫ x, g x ∂μ =
        (n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL) + (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω)) -
          ∫ x, (g x - gL L x) ∂μ := by
      rw [hc', sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
      ring
    rw [e]
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω)) :=
      mul_nonneg (by positivity) (sum_nonneg fun j _ => sub_nonneg.2 (min_le_left _ _))
    have hnn2 : 0 ≤ ∫ x, (g x - gL L x) ∂μ := integral_nonneg fun x => sub_nonneg.2 (min_le_left _ _)
    calc _ ≤ |(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL) + (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω))| +
          |∫ x, (g x - gL L x) ∂μ| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg hnn2]
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hnn])
  have hi1 : Integrable (fun ω => |(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL)|) P :=
    ((integrable_finsetSum _ fun j _ => (hc.integrable_comp (hgLi L) j).sub (integrable_const _)).const_mul _).abs
  have hi2 : Integrable (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω))) P :=
    (integrable_finsetSum _ fun j _ => (hc.integrable_comp hgi j).sub (hc.integrable_comp (hgLi L) j)).const_mul _
  have hi3 : Integrable (fun ω => |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω) - ∫ x, g x ∂μ|) P :=
    (((integrable_finsetSum _ fun j _ => hc.integrable_comp hgi j).const_mul _).sub (integrable_const _)).abs
  have hE2 : ∫ ω, (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω)) ∂P = ∫ x, (g x - gL L x) ∂μ := by
    have hij : ∀ j ∈ range n, Integrable (fun ω => g (η j ω) - gL L (η j ω)) P := fun j _ =>
      (hc.integrable_comp hgi j).sub (hc.integrable_comp (hgLi L) j)
    rw [integral_const_mul, integral_finsetSum _ hij]
    have : ∀ j ∈ range n, ∫ ω, (g (η j ω) - gL L (η j ω)) ∂P = ∫ x, (g x - gL L x) ∂μ := fun j _ =>
      hc.integral_comp (hg.sub (hgLm L)) j
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hi12 : Integrable (fun ω => |(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL)| +
      (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω))) P := hi1.add hi2
  have hN'' : ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL)| ∂P < ε / 4 := by
    simpa only [Pi.sub_apply] using hN'
  calc ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (η j ω) - ∫ x, g x ∂μ| ∂P
      ≤ ∫ ω, (|(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL)| +
          (n : ℝ)⁻¹ * ∑ j ∈ range n, (g (η j ω) - gL L (η j ω)) + ∫ x, (g x - gL L x) ∂μ) ∂P :=
        integral_mono hi3 (hi12.add (integrable_const _)) hpt
    _ = ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ range n, (gL L (η j ω) - cL)| ∂P + ∫ x, (g x - gL L x) ∂μ +
          ∫ x, (g x - gL L x) ∂μ := by
        rw [integral_add hi12 (integrable_const _), integral_add hi1 hi2, hE2, integral_const]
        simp
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

end Integrable

end GMCTilings.Environment
