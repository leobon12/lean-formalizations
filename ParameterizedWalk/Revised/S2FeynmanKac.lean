import ParameterizedWalk.Walk.KilledMarks
import ParameterizedWalk.Revised.S2Setting

/-!
# The finite-graph Feynman–Kac formula: Prop 2.15 of the revised paper (packet PW2-S2)

Revised paper, PDF p. 12: on a finite graph, with `(X_n)` the random walk weighted by `a`, `(Y_n)` the walk killed with
probability `b(v)/(π(v)+b(v))` at each visit to `v`, and `τ = inf{n ≥ 0 : X_n ∈ ∂V}`, the unique solution of
`-Δ^G_a u + bu = f` in `V̇`, `u = φ` on `∂V` is
`u(v) = E_v[φ(Y_τ)] + E_v[∑_{j < τ} f(Y_j)/(π(X_j) + b(X_j))]` (2.33), with `f(Cemetery) = 0`.

The killing marks are realised as in `Walk/KilledMarks.lean`: i.i.d. `Exp(1)` variables `e_n` independent of the walk, and
the visit at time `n` survives iff `e_n > log(1 + b/π)(X_n)`, which has conditional probability `π/(π+b)(X_n)`
(`expMarks_real_forall_lt`).

* `rwKernel`, `killedRWLaw`, `killedRW`: the walk weighted by `a`, the joint law with the marks, and `Y_n`;
* `truncFK`: the truncated functionals `Ψ_n` (first-step recursion), `integral_truncFK`: `E_x[Ψ_n] = u(x)`;
* `lintegral_hitIndex_lt_top`: `E_x[τ] < ∞`, from the Green bound `chainLaw_tsum_before_hit_le`;
* `feynmanKac_walk`: (2.33) for the walk with the survival weights `∏ π/(π+b)`;
* `feynmanKac_killed`: (2.33) for the killed walk `Y`, by Fubini over the marks.

The paper conditions on the first step for the candidate (2.33); here the solution `u` (which exists and is unique by
`existsUnique_solvesKilledPoisson`) is shown to equal (2.33): `u(x) = E_x[Ψ_n]` for the stopped functionals `Ψ_n`, and
`Ψ_n → (2.33)` dominated by `‖g‖ τ + ‖u‖`, which is integrable as `E_x[τ] < ∞`.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk.Revised.S2

open ReflectedWalk ReflectedWalk.MarkovChain ParameterizedWalk

/-! ### The convention `h(Cemetery) = 0` -/

/-- A function `h : V → ℝ` extended to `V ∪ {Cemetery}` by `h(Cemetery) = 0` (the convention after Def 2.8); the cemetery is
`none : Option V`. -/
def cemeteryExt {V : Type*} (h : V → ℝ) (y : Option V) : ℝ := y.elim 0 h

@[simp] lemma cemeteryExt_some {V : Type*} (h : V → ℝ) (y : V) : cemeteryExt h (some y) = h y := rfl

@[simp] lemma cemeteryExt_none {V : Type*} (h : V → ℝ) : cemeteryExt h none = 0 := rfl

/-! ### Exponential marks indexed by time -/

/-- i.i.d. `Exp(1)` marks `(e_n)_{n ≥ 0}`. -/
noncomputable def expMarks : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => expMeasure 1

instance : IsProbabilityMeasure expMarks := by
  unfold expMarks
  infer_instance

/-- `P(e_j > t_j for all j ∈ F) = ∏_{j ∈ F} exp(-t_j)`: the marks are independent, with `P(e_j > t) = exp(-t)`. -/
lemma expMarks_real_forall_lt (F : Finset ℕ) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j) :
    expMarks.real {e : ℕ → ℝ | ∀ j ∈ F, t j < e j} = ∏ j ∈ F, Real.exp (-t j) := by
  have hset : {e : ℕ → ℝ | ∀ j ∈ F, t j < e j} = (↑F : Set ℕ).pi fun j => Ioi (t j) := by
    ext e
    simp [Set.mem_pi]
  rw [hset, measureReal_def, expMarks, Measure.infinitePi_pi _ (fun j _ => measurableSet_Ioi),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← measureReal_def, expMeasure_real_Ioi (ht j)]

/-! ### Deterministic path functionals -/

section Paths

variable {V : Type*} (A : Finset V) (g k : V → ℝ)

/-- The killed sum `∑_{j < τ_A(p)} g(p_j) ∏_{i < j} k(p_i)` of a path. -/
noncomputable def killedSum (p : ℕ → V) : ℝ :=
  ∑ j ∈ Finset.range (hitIndex (↑A : Set V) p), g (p j) * ∏ i ∈ Finset.range j, k (p i)

open Classical in
/-- The truncated Feynman–Kac functionals: `Ψ_0(p) = u(p_0)`; `Ψ_{n+1}(p) = u(p_0)` if `p_0 ∈ A`, and
`g(p_0) + k(p_0) Ψ_n(θ_1 p)` otherwise. -/
noncomputable def truncFK (u : V → ℝ) : ℕ → (ℕ → V) → ℝ
  | 0, p => u (p 0)
  | n + 1, p => if p 0 ∈ A then u (p 0) else g (p 0) + k (p 0) * truncFK u n (walkShift 1 p)

variable {A g k}

lemma hitTime_walkShift_of_not_mem {p : ℕ → V} (h0 : p 0 ∉ (↑A : Set V)) {m : ℕ}
    (h : hitTime (↑A : Set V) p = ↑(m + 1)) : hitTime (↑A : Set V) (walkShift 1 p) = ↑m :=
  (hitTime_eq_succ_iff_walkShift h0).1 h

lemma killedSum_succ {p : ℕ → V} {m : ℕ} (hidx : hitIndex (↑A : Set V) p = m + 1)
    (hidxq : hitIndex (↑A : Set V) (walkShift 1 p) = m) :
    killedSum A g k p = g (p 0) + k (p 0) * killedSum A g k (walkShift 1 p) := by
  simp only [killedSum, hidx, hidxq, walkShift_apply]
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.prod_range_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_range_succ']
  simp only [add_comm 1]
  ring

lemma prod_succ_walkShift (u : V → ℝ) (p : ℕ → V) (m : ℕ) :
    u (p (m + 1)) * ∏ i ∈ Finset.range (m + 1), k (p i) =
      k (p 0) * (u (walkShift 1 p m) * ∏ i ∈ Finset.range m, k (walkShift 1 p i)) := by
  simp only [walkShift_apply, Finset.prod_range_succ', add_comm 1]
  ring

/-- Once `n ≥ τ_A(p) = m`, the truncated functional is `∑_{j < m} g(p_j) ∏_{i < j} k(p_i) + u(p_m) ∏_{i < m} k(p_i)`. -/
lemma truncFK_eq_of_hitTime (u : V → ℝ) : ∀ (m : ℕ) (p : ℕ → V) (n : ℕ), hitTime (↑A : Set V) p = ↑m → m ≤ n →
    truncFK A g k u n p = killedSum A g k p + u (p m) * ∏ i ∈ Finset.range m, k (p i) := by
  intro m
  induction m with
  | zero =>
    intro p n hp _
    have h0 : p 0 ∈ (↑A : Set V) := by
      have := (hitTime_eq_coe_iff.mp hp).1
      exact this
    have hidx : hitIndex (↑A : Set V) p = 0 := hitIndex_eq_of_eq hp
    cases n with
    | zero => simp [truncFK, killedSum, hidx]
    | succ n =>
      simp only [truncFK, killedSum, hidx, Finset.range_zero, Finset.sum_empty, Finset.prod_empty, mul_one,
        zero_add]
      rw [ite_eq_left (Finset.mem_coe.mp h0)]
  | succ m ih =>
    intro p n hp hmn
    have h0 : p 0 ∉ (↑A : Set V) := by
      intro h
      have := hitTime_eq_zero_of_mem h
      rw [hp] at this
      exact absurd (WithTop.coe_injective this) (Nat.succ_ne_zero m)
    have hq := hitTime_walkShift_of_not_mem h0 hp
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hrec := ih (walkShift 1 p) n hq (by omega)
    have hidx : hitIndex (↑A : Set V) p = m + 1 := hitIndex_eq_of_eq hp
    have hidxq : hitIndex (↑A : Set V) (walkShift 1 p) = m := hitIndex_eq_of_eq hq
    simp only [truncFK]
    rw [ite_eq_right (fun h => h0 (Finset.mem_coe.mpr h)), hrec, killedSum_succ hidx hidxq, prod_succ_walkShift]
    ring

/-- A global bound `|Ψ_n| ≤ n Cg + Cu`. -/
lemma abs_truncFK_le {u : V → ℝ} {Cg Cu : ℝ} (hg : ∀ v, |g v| ≤ Cg) (hu : ∀ v, |u v| ≤ Cu) (hk0 : ∀ v, 0 ≤ k v)
    (hk1 : ∀ v, k v ≤ 1) : ∀ (n : ℕ) (p : ℕ → V), |truncFK A g k u n p| ≤ n * Cg + Cu := by
  intro n
  induction n with
  | zero => intro p; simpa [truncFK] using hu (p 0)
  | succ n ih =>
    intro p
    have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hg (p 0))
    simp only [truncFK]
    split_ifs
    · have := hu (p 0)
      have : (0 : ℝ) ≤ (↑(n + 1) : ℝ) * Cg := mul_nonneg (Nat.cast_nonneg _) hCg
      linarith
    · have h1 := hg (p 0)
      have h2 := ih (walkShift 1 p)
      have h3 : |k (p 0) * truncFK A g k u n (walkShift 1 p)| ≤ |truncFK A g k u n (walkShift 1 p)| := by
        rw [abs_mul, abs_of_nonneg (hk0 _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hk1 _)
      calc |g (p 0) + k (p 0) * truncFK A g k u n (walkShift 1 p)|
          ≤ |g (p 0)| + |k (p 0) * truncFK A g k u n (walkShift 1 p)| := abs_add_le _ _
        _ ≤ Cg + (n * Cg + Cu) := add_le_add h1 (h3.trans h2)
        _ = ↑(n + 1) * Cg + Cu := by push_cast; ring

/-- The pathwise bound `|Ψ_n(p)| ≤ τ_A(p) Cg + Cu`, for paths which hit `A`. -/
lemma abs_truncFK_le_hitIndex {u : V → ℝ} {Cg Cu : ℝ} (hg : ∀ v, |g v| ≤ Cg) (hu : ∀ v, |u v| ≤ Cu)
    (hk0 : ∀ v, 0 ≤ k v) (hk1 : ∀ v, k v ≤ 1) :
    ∀ (n : ℕ) (p : ℕ → V), hitTime (↑A : Set V) p ≠ ⊤ →
      |truncFK A g k u n p| ≤ hitIndex (↑A : Set V) p * Cg + Cu := by
  intro n
  induction n with
  | zero =>
    intro p _
    have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hg (p 0))
    have := hu (p 0)
    have : (0 : ℝ) ≤ (hitIndex (↑A : Set V) p : ℝ) * Cg := mul_nonneg (Nat.cast_nonneg _) hCg
    simp only [truncFK]
    linarith
  | succ n ih =>
    intro p hp
    have hCg : 0 ≤ Cg := (abs_nonneg _).trans (hg (p 0))
    simp only [truncFK]
    split_ifs with h0
    · have := hu (p 0)
      have : (0 : ℝ) ≤ (hitIndex (↑A : Set V) p : ℝ) * Cg := mul_nonneg (Nat.cast_nonneg _) hCg
      linarith
    · have h0' : p 0 ∉ (↑A : Set V) := fun h => h0 (Finset.mem_coe.mp h)
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hp
      cases m with
      | zero =>
        exact absurd ((hitTime_eq_coe_iff.mp hm.symm).1) h0'
      | succ m =>
        have hq := hitTime_walkShift_of_not_mem h0' hm.symm
        have hidx : hitIndex (↑A : Set V) p = m + 1 := hitIndex_eq_of_eq hm.symm
        have hidxq : hitIndex (↑A : Set V) (walkShift 1 p) = m := hitIndex_eq_of_eq hq
        have h2 := ih (walkShift 1 p) (by rw [hq]; exact WithTop.coe_ne_top)
        rw [hidxq] at h2
        have h3 : |k (p 0) * truncFK A g k u n (walkShift 1 p)| ≤ |truncFK A g k u n (walkShift 1 p)| := by
          rw [abs_mul, abs_of_nonneg (hk0 _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hk1 _)
        rw [hidx]
        calc |g (p 0) + k (p 0) * truncFK A g k u n (walkShift 1 p)|
            ≤ |g (p 0)| + |k (p 0) * truncFK A g k u n (walkShift 1 p)| := abs_add_le _ _
          _ ≤ Cg + (m * Cg + Cu) := add_le_add (hg _) (h3.trans h2)
          _ = ↑(m + 1) * Cg + Cu := by push_cast; ring

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

lemma measurable_truncFK (u : V → ℝ) : ∀ n, Measurable (truncFK A g k u n) := by
  intro n
  induction n with
  | zero => exact (measurable_of_countable u).comp (measurable_pi_apply 0)
  | succ n ih =>
    have hset : MeasurableSet {p : ℕ → V | p 0 ∈ A} :=
      (measurable_pi_apply 0) (Set.to_countable (↑A : Set V)).measurableSet
    refine Measurable.ite hset ((measurable_of_countable u).comp (measurable_pi_apply 0)) ?_
    exact ((measurable_of_countable g).comp (measurable_pi_apply 0)).add
      (((measurable_of_countable k).comp (measurable_pi_apply 0)).mul (ih.comp (measurable_walkShift 1)))

lemma measurable_killedSum : Measurable (killedSum A g k) := by
  have h : Measurable fun q : ℕ × (ℕ → V) =>
      ∑ j ∈ Finset.range q.1, g (q.2 j) * ∏ i ∈ Finset.range j, k (q.2 i) := by
    refine measurable_from_prod_countable_right fun n => ?_
    show Measurable fun y : ℕ → V => ∑ j ∈ Finset.range n, g (y j) * ∏ i ∈ Finset.range j, k (y i)
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_of_countable g).comp (measurable_pi_apply j)).mul
      (Finset.measurable_prod _ fun i _ => (measurable_of_countable k).comp (measurable_pi_apply i))
  exact h.comp ((measurable_hitIndex _).prodMk measurable_id)

/-- **`E_x[Ψ_n] = u(x)`**, for every `n`, if `u = g + k ∫ u dκ` off `A`. -/
lemma integral_truncFK (κ : Kernel V V) [IsMarkovKernel κ] {u : V → ℝ} {Cg Cu : ℝ} (hg : ∀ v, |g v| ≤ Cg)
    (hu : ∀ v, |u v| ≤ Cu) (hk0 : ∀ v, 0 ≤ k v) (hk1 : ∀ v, k v ≤ 1)
    (hmean : ∀ x, x ∉ A → u x = g x + k x * ∫ y, u y ∂κ x) :
    ∀ (n : ℕ) (x : V), ∫ p, truncFK A g k u n p ∂chainLaw κ x = u x := by
  intro n
  induction n with
  | zero =>
    intro x
    have hae : ∀ᵐ p ∂chainLaw κ x, truncFK A g k u 0 p = u x := by
      filter_upwards [chainLaw_ae_start κ x] with p hp
      simp [truncFK, hp]
    rw [integral_congr_ae hae]
    simp
  | succ n ih =>
    intro x
    by_cases hx : x ∈ A
    · have hae : ∀ᵐ p ∂chainLaw κ x, truncFK A g k u (n + 1) p = u x := by
        filter_upwards [chainLaw_ae_start κ x] with p hp
        simp only [truncFK]
        rw [ite_eq_left (by rw [hp]; exact hx), hp]
      rw [integral_congr_ae hae]
      simp
    · have hae : ∀ᵐ p ∂chainLaw κ x,
          truncFK A g k u (n + 1) p = g x + k x * truncFK A g k u n (walkShift 1 p) := by
        filter_upwards [chainLaw_ae_start κ x] with p hp
        simp only [truncFK]
        rw [ite_eq_right (by rw [hp]; exact hx), hp]
      have hbd := abs_truncFK_le (A := A) hg hu hk0 hk1 n
      have hmeas := measurable_truncFK (A := A) (g := g) (k := k) u n
      have hint : Integrable (fun p => truncFK A g k u n (walkShift 1 p)) (chainLaw κ x) :=
        integrable_of_bounded _ (hmeas.comp (measurable_walkShift 1)).aestronglyMeasurable _
          fun p => hbd (walkShift 1 p)
      rw [integral_congr_ae hae, integral_add (integrable_const _) (hint.const_mul _), integral_const,
        integral_const_mul, integral_walkShift_one κ x hmeas _ hbd]
      simp only [probReal_univ, one_smul]
      have : ∫ y, ∫ p, truncFK A g k u n p ∂chainLaw κ y ∂κ x = ∫ y, u y ∂κ x :=
        integral_congr_ae (ae_of_all _ fun y => ih y)
      rw [this, ← hmean x hx]

end Paths

/-! ### The walk weighted by `a` on a finite graph -/

section Finite

variable {V : Type*} [Finite V]

/-- All of `V`, as a finset. -/
noncomputable def univFinset (V : Type*) [Finite V] : Finset V := (Set.finite_univ (α := V)).toFinset

lemma mem_univFinset (x : V) : x ∈ univFinset V := (Set.finite_univ).mem_toFinset.2 (mem_univ x)

lemma coe_univFinset : (↑(univFinset V) : Set V) = univ := Set.Finite.coe_toFinset _

lemma univFinset_nonempty [Nonempty V] : (univFinset V).Nonempty :=
  ⟨Classical.arbitrary V, mem_univFinset _⟩

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] (G : ConductanceGraph V)
  (hG : G.toSimpleGraph.Connected)

/-- **The random walk weighted by `a`** on a finite connected graph: the Markov chain with transition probabilities
`p(v, w) = a(v, w)/π(v)` (`rwKernel_singleton`). It is the kernel of the chain `Yⁿ` of [GS25, §3] with vertex set `V`. -/
noncomputable def rwKernel : Kernel V V := G.stepKernel hG univFinset_nonempty

instance : IsMarkovKernel (rwKernel G hG) := by
  unfold rwKernel
  infer_instance

lemma rwKernel_singleton (x y : V) : rwKernel G hG x {y} = ENNReal.ofReal (G.c x y / G.pi x) := by
  rw [rwKernel, G.stepKernel_singleton, G.transProb_of_mem hG (mem_univFinset x)]

lemma integral_rwKernel (x : V) (u : V → ℝ) :
    ∫ y, u y ∂rwKernel G hG x = ∑' y, G.c x y / G.pi x * u y := by
  rw [rwKernel, G.integral_stepKernel hG _ x Integrable.of_finite]
  exact tsum_congr fun y => by rw [G.transProb_of_mem hG (mem_univFinset x)]

lemma stepsOn_rwKernel : StepsOn (rwKernel G hG) G.toSimpleGraph (univFinset V) := by
  refine G.stepsOn hG _ ?_
  rw [coe_univFinset]
  exact (G.toSimpleGraph.induceUnivIso).connected_iff.2 hG

/-- The mean-value form of `-Δu + bu = f` at `x`: `u(x) = f(x)/(π(x)+b(x)) + π(x)/(π(x)+b(x)) ∫ u dκ(x)`. -/
lemma eq_add_killFactor_mul_integral (b : V → ℝ≥0) {u f : V → ℝ} {x : V}
    (hx : -graphLaplacian G u x + b x * u x = f x) :
    u x = f x / (G.pi x + b x) + killFactor G b x * ∫ y, u y ∂rwKernel G hG x := by
  have hπ := G.pi_pos_of_connected hG x
  have hpb : 0 < G.pi x + b x := add_pos_of_pos_of_nonneg hπ (b x).2
  rw [integral_rwKernel]
  have hsum1 : Summable fun y => G.c x y * u y := Summable.of_finite
  have hsum2 : Summable fun y => G.c x y * u x := Summable.of_finite
  have hlap : graphLaplacian G u x = ∑' y, G.c x y * u y - G.pi x * u x := by
    rw [graphLaplacian]
    simp only [ConductanceGraph.lapTerm, mul_sub]
    rw [hsum1.tsum_sub hsum2, tsum_mul_right]
    rfl
  have hint : ∑' y, G.c x y / G.pi x * u y = (∑' y, G.c x y * u y) / G.pi x := by
    rw [← tsum_div_const]
    exact tsum_congr fun y => by ring
  rw [hint, killFactor]
  have hπ' := hπ.ne'
  have hpb' := hpb.ne'
  field_simp
  linarith [hx, hlap]

open Classical in
/-- **`E_x[τ_A] < ∞`** on a finite connected graph, for a non-empty `A`: by the Green bound
`chainLaw_tsum_before_hit_le` with `f ≡ 1`. -/
lemma lintegral_hitIndex_lt_top {A : Finset V} (hA : A.Nonempty) (x : V) :
    ∫⁻ p, (hitIndex (↑A : Set V) p : ℝ≥0∞) ∂chainLaw (rwKernel G hG) x < ⊤ := by
  have hhit := hitTime_ae_ne_top (stepsOn_rwKernel G hG) (fun y _ => mem_univFinset y) hA x
  by_cases hx : x ∈ A
  · have hae : ∀ᵐ p ∂chainLaw (rwKernel G hG) x, (hitIndex (↑A : Set V) p : ℝ≥0∞) = 0 := by
      filter_upwards [chainLaw_ae_start (rwKernel G hG) x] with p hp
      have h0 : p 0 ∈ (↑A : Set V) := by rw [hp]; exact Finset.mem_coe.mpr hx
      rw [hitIndex_eq_of_eq (hitTime_eq_zero_of_mem h0)]
      simp
    rw [lintegral_congr_ae hae]
    simp
  · have hbound := chainLaw_tsum_before_hit_le hG univFinset_nonempty A (f := fun _ => 1)
      (fun y _ => mem_univFinset y) hA (fun _ => zero_le_one) (fun y hy => absurd (mem_univFinset y) hy) hx
    refine lt_of_le_of_lt ?_ (hbound.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_mono_ae ?_
    filter_upwards [hhit] with p hp
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hp
    have hm' := hitTime_eq_coe_iff.mp hm.symm
    rw [hitIndex_eq_of_eq hm.symm]
    have hterm : ∀ j, ENNReal.ofReal ((fun _ => (1 : ℝ)) (p j)) *
        killedProduct (fun y => if y ∈ A then 0 else 1) p j = if j < m then 1 else 0 := by
      intro j
      simp only [ENNReal.ofReal_one, one_mul, killedProduct]
      split_ifs with hj
      · refine Finset.prod_eq_one fun i hi => ?_
        have hi' : i < m := by rw [Finset.mem_range] at hi; omega
        rw [ite_eq_right]
        exact fun h => hm'.2 i hi' (Finset.mem_coe.mpr h)
      · refine Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr (by omega)) ?_
        rw [ite_eq_left (Finset.mem_coe.mp hm'.1)]
    rw [tsum_congr hterm, tsum_eq_sum (s := Finset.range m) (fun j hj => by
      rw [ite_eq_right]; simpa using hj)]
    rw [Finset.sum_ite_of_true (fun j hj => Finset.mem_range.mp hj)]
    simp

lemma integrable_hitIndex {A : Finset V} (hA : A.Nonempty) (x : V) :
    Integrable (fun p => (hitIndex (↑A : Set V) p : ℝ)) (chainLaw (rwKernel G hG) x) := by
  refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_hitIndex _)).aestronglyMeasurable,
    ?_⟩
  rw [HasFiniteIntegral]
  simp only [Real.enorm_natCast]
  exact lintegral_hitIndex_lt_top G hG hA x

/-- **(2.33) for the walk, with survival weights.** Let `u` solve `-Δu + bu = f` off the non-empty `A`, `u = φ` on `A`. With
`k = π/(π+b)` and `g = f/(π+b)`: `u(x) = E_x[φ(X_τ) ∏_{i < τ} k(X_i)] + E_x[∑_{j < τ} g(X_j) ∏_{i < j} k(X_i)]`, and both
integrands are integrable. -/
theorem feynmanKac_walk (b : V → ℝ≥0) {A : Finset V} (hA : A.Nonempty) {f φ u : V → ℝ}
    (hu : ∀ v, v ∉ A → -graphLaplacian G u v + b v * u v = f v) (huA : ∀ v ∈ A, u v = φ v) (x : V) :
    Integrable (fun p => φ (hitVertex (↑A : Set V) p) * killProd (↑A : Set V) (killFactor G b) p)
      (chainLaw (rwKernel G hG) x) ∧
    Integrable (killedSum A (fun v => f v / (G.pi v + b v)) (killFactor G b)) (chainLaw (rwKernel G hG) x) ∧
    u x = (∫ p, φ (hitVertex (↑A : Set V) p) * killProd (↑A : Set V) (killFactor G b) p
        ∂chainLaw (rwKernel G hG) x) +
      ∫ p, killedSum A (fun v => f v / (G.pi v + b v)) (killFactor G b) p ∂chainLaw (rwKernel G hG) x := by
  cases nonempty_fintype V
  set κ := rwKernel G hG with hκ
  set g : V → ℝ := fun v => f v / (G.pi v + b v) with hgdef
  set k : V → ℝ := killFactor G b with hkdef
  have hk0 : ∀ v, 0 ≤ k v := killFactor_nonneg G b
  have hk1 : ∀ v, k v ≤ 1 := killFactor_le_one G b
  set Cg : ℝ := ∑ v, |g v| with hCg
  set Cu : ℝ := ∑ v, |u v| with hCu
  set Cφ : ℝ := ∑ v, |φ v| with hCφ
  have hgC : ∀ v, |g v| ≤ Cg := fun v =>
    Finset.single_le_sum (f := fun v => |g v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have huC : ∀ v, |u v| ≤ Cu := fun v =>
    Finset.single_le_sum (f := fun v => |u v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hφC : ∀ v, |φ v| ≤ Cφ := fun v =>
    Finset.single_le_sum (f := fun v => |φ v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hmean : ∀ y, y ∉ A → u y = g y + k y * ∫ z, u z ∂κ y := fun y hy =>
    eq_add_killFactor_mul_integral G hG b (hu y hy)
  have hint := integral_truncFK (A := A) (g := g) (k := k) κ hgC huC hk0 hk1 hmean
  have hhit := hitTime_ae_ne_top (stepsOn_rwKernel G hG) (fun y _ => mem_univFinset y) hA x
  have hT := integrable_hitIndex G hG hA x
  -- the two limits
  set Φ₁ : (ℕ → V) → ℝ := fun p => φ (hitVertex (↑A : Set V) p) * killProd (↑A : Set V) k p with hΦ₁
  have hΦ₁meas : Measurable Φ₁ :=
    ((measurable_of_countable φ).comp (measurable_hitVertex _)).mul (measurable_killProd _ _)
  have hΦ₂meas : Measurable (killedSum A g k) := measurable_killedSum
  have hΦ₁int : Integrable Φ₁ (chainLaw κ x) := by
    refine integrable_of_bounded _ hΦ₁meas.aestronglyMeasurable Cφ fun p => ?_
    rw [hΦ₁, abs_mul, abs_of_nonneg (killProd_nonneg hk0 p)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (killProd_le_one hk0 hk1 p)).trans (hφC _)
  have hΦ₂bd : ∀ p, |killedSum A g k p| ≤ hitIndex (↑A : Set V) p * Cg := by
    intro p
    rw [killedSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ Finset.range (hitIndex (↑A : Set V) p),
        |g (p j) * ∏ i ∈ Finset.range j, k (p i)| ≤ Cg := by
      intro j _
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hk0 _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun i _ => hk0 _)
        fun i _ => hk1 _)).trans (hgC _)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hΦ₂int : Integrable (killedSum A g k) (chainLaw κ x) := by
    refine (hT.mul_const Cg).mono' hΦ₂meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hΦ₂bd p
  refine ⟨hΦ₁int, hΦ₂int, ?_⟩
  rw [← integral_add hΦ₁int hΦ₂int]
  have hlim : Tendsto (fun n => ∫ p, truncFK A g k u n p ∂chainLaw κ x) atTop
      (𝓝 (∫ p, (Φ₁ p + killedSum A g k p) ∂chainLaw κ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => (hitIndex (↑A : Set V) p : ℝ) * Cg + Cu)
      (fun n => (measurable_truncFK u n).aestronglyMeasurable)
      ((hT.mul_const Cg).add (integrable_const Cu)) (fun n => ?_) ?_
    · filter_upwards [hhit] with p hp
      rw [Real.norm_eq_abs]
      exact abs_truncFK_le_hitIndex hgC huC hk0 hk1 n p hp
    · filter_upwards [hhit] with p hp
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hp
      have hm' := hm.symm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [truncFK_eq_of_hitTime u m p n hm' hn]
      have hv : p m ∈ A := Finset.mem_coe.mp (hitTime_eq_coe_iff.mp hm').1
      have hidx : hitIndex (↑A : Set V) p = m := hitIndex_eq_of_eq hm'
      simp only [hΦ₁, hitVertex, killProd, hidx, huA _ hv]
      ring
  have hconst : (fun n => ∫ p, truncFK A g k u n p ∂chainLaw κ x) = fun _ => u x :=
    funext fun n => hint n x
  rw [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-! ### The killed walk `Y` and its law -/

/-- The law of the pair (walk weighted by `a` from `x`, i.i.d. `Exp(1)` marks). -/
noncomputable def killedRWLaw (x : V) : Measure ((ℕ → V) × (ℕ → ℝ)) :=
  (chainLaw (rwKernel G hG) x).prod expMarks

instance (x : V) : IsProbabilityMeasure (killedRWLaw G hG x) := by
  unfold killedRWLaw
  infer_instance

/-- **The killed walk `Y_n`** of Prop 2.15: `X_n` if the walk survived its visits at the times `0, …, n - 1`, the cemetery
`none` otherwise. The visit at time `j` survives iff `e_j > log(1 + b/π)(X_j)`, an event of conditional probability
`π(X_j)/(π(X_j) + b(X_j))` given the walk, independently over `j` (`expMarks_real_survive`): each visit to `v` kills with
probability `b(v)/(π(v)+b(v))`. -/
noncomputable def killedRW (b : V → ℝ≥0) (ω : (ℕ → V) × (ℕ → ℝ)) (n : ℕ) : Option V :=
  if ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j then some (ω.1 n) else none

omit [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V] in
include hG in
/-- The conditional law of the marks: given the walk, the first `n` visits survive with probability
`∏_{j < n} π/(π+b)(X_j)`. -/
lemma expMarks_real_survive (b : V → ℝ≥0) (p : ℕ → V) (n : ℕ) :
    expMarks.real {e : ℕ → ℝ | ∀ j < n, killThreshold G b (p j) < e j} =
      ∏ j ∈ Finset.range n, killFactor G b (p j) := by
  have hset : {e : ℕ → ℝ | ∀ j < n, killThreshold G b (p j) < e j} =
      {e : ℕ → ℝ | ∀ j ∈ Finset.range n, killThreshold G b (p j) < e j} := by
    ext e
    simp
  rw [hset, expMarks_real_forall_lt _ (fun j => killThreshold_nonneg G b (p j))]
  exact Finset.prod_congr rfl fun j _ => exp_neg_killThreshold G b hG (p j)

omit [Nontrivial V] in
lemma measurableSet_survive (b : V → ℝ≥0) (n : ℕ) :
    MeasurableSet {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j} := by
  have hset : {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j} =
      ⋂ j ∈ Finset.range n, {ω | killThreshold G b (ω.1 j) < ω.2 j} := by
    ext ω
    simp
  rw [hset]
  refine Finset.measurableSet_biInter _ fun j _ => measurableSet_lt ?_ ?_
  · exact (measurable_of_countable (killThreshold G b)).comp ((measurable_pi_apply j).comp measurable_fst)
  · exact (measurable_pi_apply j).comp measurable_snd

omit [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] in
lemma cemeteryExt_killedRW_eq_indicator (b : V → ℝ≥0) (h : V → ℝ) (ω : (ℕ → V) × (ℕ → ℝ)) (n : ℕ) :
    cemeteryExt h (killedRW G b ω n) =
      {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j}.indicator (fun ω => h (ω.1 n)) ω := by
  by_cases hω : ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j
  · rw [indicator_of_mem (show ω ∈ {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j}
      from hω)]
    simp only [killedRW, ite_eq_left hω, cemeteryExt_some]
  · rw [indicator_of_notMem (show ω ∉ {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j}
      from hω)]
    simp only [killedRW, ite_eq_right hω, cemeteryExt_none]

omit [Nontrivial V] in
lemma measurable_cemeteryExt_killedRW (b : V → ℝ≥0) (h : V → ℝ) (n : ℕ) :
    Measurable fun ω : (ℕ → V) × (ℕ → ℝ) => cemeteryExt h (killedRW G b ω n) := by
  have : (fun ω : (ℕ → V) × (ℕ → ℝ) => cemeteryExt h (killedRW G b ω n)) =
      {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j}.indicator (fun ω => h (ω.1 n)) :=
    funext fun ω => cemeteryExt_killedRW_eq_indicator G b h ω n
  rw [this]
  exact Measurable.indicator ((measurable_of_countable h).comp ((measurable_pi_apply n).comp measurable_fst))
    (measurableSet_survive G b n)

omit [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V] in
lemma abs_cemeteryExt_le (h : V → ℝ) {C : ℝ} (hC : ∀ v, |h v| ≤ C) (y : Option V) (v₀ : V) :
    |cemeteryExt h y| ≤ C := by
  cases y with
  | none => exact (abs_nonneg _).trans (by simpa using hC v₀) |>.trans' (by simp)
  | some y => exact hC y

/-- The first term of (2.33) as a function on the sample space. -/
noncomputable def fkTerm₁ (b : V → ℝ≥0) (A : Finset V) (φ : V → ℝ) (ω : (ℕ → V) × (ℕ → ℝ)) : ℝ :=
  cemeteryExt φ (killedRW G b ω (hitIndex (↑A : Set V) ω.1))

/-- The second term of (2.33) as a function on the sample space. -/
noncomputable def fkTerm₂ (b : V → ℝ≥0) (A : Finset V) (f : V → ℝ) (ω : (ℕ → V) × (ℕ → ℝ)) : ℝ :=
  ∑ j ∈ Finset.range (hitIndex (↑A : Set V) ω.1), cemeteryExt f (killedRW G b ω j) / (G.pi (ω.1 j) + b (ω.1 j))

omit [Nontrivial V] in
lemma measurable_fkTerm₁ (b : V → ℝ≥0) (A : Finset V) (φ : V → ℝ) : Measurable (fkTerm₁ G b A φ) := by
  have h : Measurable fun q : ℕ × ((ℕ → V) × (ℕ → ℝ)) => cemeteryExt φ (killedRW G b q.2 q.1) :=
    measurable_from_prod_countable_right fun n => measurable_cemeteryExt_killedRW G b φ n
  have heq : fkTerm₁ G b A φ = (fun q : ℕ × ((ℕ → V) × (ℕ → ℝ)) => cemeteryExt φ (killedRW G b q.2 q.1)) ∘
      (fun ω : (ℕ → V) × (ℕ → ℝ) => (hitIndex (↑A : Set V) ω.1, ω)) := rfl
  rw [heq]
  exact h.comp (((measurable_hitIndex _).comp measurable_fst).prodMk measurable_id)

omit [Nontrivial V] in
lemma measurable_fkSum (b : V → ℝ≥0) (f : V → ℝ) (n : ℕ) :
    Measurable fun y : (ℕ → V) × (ℕ → ℝ) =>
      ∑ j ∈ Finset.range n, cemeteryExt f (killedRW G b y j) / (G.pi (y.1 j) + b (y.1 j)) := by
  have hden : ∀ j, Measurable fun y : (ℕ → V) × (ℕ → ℝ) => G.pi (y.1 j) + (b (y.1 j) : ℝ) := fun j =>
    (measurable_of_countable fun v => G.pi v + (b v : ℝ)).comp ((measurable_pi_apply j).comp measurable_fst)
  have hj : ∀ j, Measurable fun y : (ℕ → V) × (ℕ → ℝ) =>
      cemeteryExt f (killedRW G b y j) / (G.pi (y.1 j) + b (y.1 j)) := fun j =>
    Measurable.div (measurable_cemeteryExt_killedRW G b f j) (hden j)
  exact Finset.measurable_sum (Finset.range n) fun j _ => hj j

omit [Nontrivial V] in
lemma measurable_fkTerm₂ (b : V → ℝ≥0) (A : Finset V) (f : V → ℝ) : Measurable (fkTerm₂ G b A f) := by
  have h : Measurable fun q : ℕ × ((ℕ → V) × (ℕ → ℝ)) => ∑ j ∈ Finset.range q.1,
      cemeteryExt f (killedRW G b q.2 j) / (G.pi (q.2.1 j) + b (q.2.1 j)) :=
    measurable_from_prod_countable_right fun n => measurable_fkSum G b f n
  have heq : fkTerm₂ G b A f = (fun q : ℕ × ((ℕ → V) × (ℕ → ℝ)) => ∑ j ∈ Finset.range q.1,
      cemeteryExt f (killedRW G b q.2 j) / (G.pi (q.2.1 j) + b (q.2.1 j))) ∘
        (fun ω : (ℕ → V) × (ℕ → ℝ) => (hitIndex (↑A : Set V) ω.1, ω)) := rfl
  rw [heq]
  exact h.comp (((measurable_hitIndex _).comp measurable_fst).prodMk measurable_id)

include hG in
/-- `∫ φ(Y_n) d(marks) = φ(X_n) ∏_{j < n} π/(π+b)(X_j)`, for a fixed walk path. -/
lemma integral_cemeteryExt_killedRW (b : V → ℝ≥0) (φ : V → ℝ) (p : ℕ → V) (n : ℕ) :
    ∫ e, cemeteryExt φ (killedRW G b (p, e) n) ∂expMarks =
      φ (p n) * ∏ j ∈ Finset.range n, killFactor G b (p j) := by
  have hrw : (fun e => cemeteryExt φ (killedRW G b (p, e) n)) =
      {e : ℕ → ℝ | ∀ j < n, killThreshold G b (p j) < e j}.indicator (fun _ => φ (p n)) := by
    funext e
    rw [cemeteryExt_killedRW_eq_indicator]
    by_cases h : ∀ j < n, killThreshold G b (p j) < e j
    · rw [indicator_of_mem (show (p, e) ∈ {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j}
        from h), indicator_of_mem (show e ∈ {e : ℕ → ℝ | ∀ j < n, killThreshold G b (p j) < e j} from h)]
    · rw [indicator_of_notMem (show (p, e) ∉ {ω : (ℕ → V) × (ℕ → ℝ) | ∀ j < n, killThreshold G b (ω.1 j) < ω.2 j}
        from h), indicator_of_notMem (show e ∉ {e : ℕ → ℝ | ∀ j < n, killThreshold G b (p j) < e j} from h)]
  have hmeas : MeasurableSet {e : ℕ → ℝ | ∀ j < n, killThreshold G b (p j) < e j} :=
    (measurableSet_survive G b n).preimage measurable_prodMk_left
  rw [hrw, integral_indicator hmeas, setIntegral_const, smul_eq_mul, expMarks_real_survive G hG, mul_comm]

/-- Fubini for the first term: `E_x[φ(Y_τ)] = E_x[φ(X_τ) ∏_{i < τ} π/(π+b)(X_i)]`. -/
lemma integral_fkTerm₁ (b : V → ℝ≥0) (A : Finset V) (φ : V → ℝ) (x : V)
    (hint : Integrable (fkTerm₁ G b A φ) (killedRWLaw G hG x)) :
    ∫ ω, fkTerm₁ G b A φ ω ∂killedRWLaw G hG x =
      ∫ p, φ (hitVertex (↑A : Set V) p) * killProd (↑A : Set V) (killFactor G b) p ∂chainLaw (rwKernel G hG) x := by
  rw [killedRWLaw, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show ∫ e, cemeteryExt φ (killedRW G b (p, e) (hitIndex (↑A : Set V) p)) ∂expMarks = _
  exact integral_cemeteryExt_killedRW G hG b φ p (hitIndex (↑A : Set V) p)

/-- Fubini for the second term: `E_x[∑_{j < τ} f(Y_j)/(π+b)(X_j)] = E_x[∑_{j < τ} g(X_j) ∏_{i < j} π/(π+b)(X_i)]`. -/
lemma integral_fkTerm₂ (b : V → ℝ≥0) (A : Finset V) (f : V → ℝ) (x : V)
    (hint : Integrable (fkTerm₂ G b A f) (killedRWLaw G hG x)) :
    ∫ ω, fkTerm₂ G b A f ω ∂killedRWLaw G hG x =
      ∫ p, killedSum A (fun v => f v / (G.pi v + b v)) (killFactor G b) p ∂chainLaw (rwKernel G hG) x := by
  cases nonempty_fintype V
  rw [killedRWLaw, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [fkTerm₂, killedSum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_cemeteryExt_killedRW G hG b f p j]
    ring
  · intro j _
    refine Integrable.div_const ?_ _
    refine integrable_of_bounded _
      ((measurable_cemeteryExt_killedRW G b f j).comp measurable_prodMk_left).aestronglyMeasurable
      (∑ v, |f v|) fun e => abs_cemeteryExt_le f (fun v => Finset.single_le_sum (f := fun v => |f v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ v)) _ (p 0)

/-- **(2.33) for the killed walk** (Prop 2.15, the formula): with `τ = inf{n : X_n ∈ A}` and `f(Cemetery) = φ(Cemetery) = 0`,
`τ < ∞` a.s., both integrands are integrable, and `u(x) = E_x[φ(Y_τ)] + E_x[∑_{j < τ} f(Y_j)/(π(X_j) + b(X_j))]`. -/
theorem feynmanKac_killed (b : V → ℝ≥0) {A : Finset V} (hA : A.Nonempty) {f φ u : V → ℝ}
    (hu : ∀ v, v ∉ A → -graphLaplacian G u v + b v * u v = f v) (huA : ∀ v ∈ A, u v = φ v) (x : V) :
    (∀ᵐ ω ∂killedRWLaw G hG x, hitTime (↑A : Set V) ω.1 ≠ ⊤) ∧
    Integrable (fkTerm₁ G b A φ) (killedRWLaw G hG x) ∧ Integrable (fkTerm₂ G b A f) (killedRWLaw G hG x) ∧
    u x = (∫ ω, fkTerm₁ G b A φ ω ∂killedRWLaw G hG x) + ∫ ω, fkTerm₂ G b A f ω ∂killedRWLaw G hG x := by
  cases nonempty_fintype V
  obtain ⟨-, -, h3⟩ := feynmanKac_walk G hG b hA hu huA x
  have hhit := hitTime_ae_ne_top (stepsOn_rwKernel G hG) (fun y _ => mem_univFinset y) hA x
  have hT := integrable_hitIndex G hG hA x
  have hgC : ∀ v, |f v / (G.pi v + b v)| ≤ ∑ w, |f w / (G.pi w + b w)| := fun v =>
    Finset.single_le_sum (f := fun w => |f w / (G.pi w + b w)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hφC : ∀ v, |φ v| ≤ ∑ w, |φ w| := fun v =>
    Finset.single_le_sum (f := fun w => |φ w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hF₁int : Integrable (fkTerm₁ G b A φ) (killedRWLaw G hG x) :=
    integrable_of_bounded _ (measurable_fkTerm₁ G b A φ).aestronglyMeasurable _
      fun ω => abs_cemeteryExt_le φ hφC _ (ω.1 0)
  have hF₂bd : ∀ ω, |fkTerm₂ G b A f ω| ≤ hitIndex (↑A : Set V) ω.1 * ∑ w, |f w / (G.pi w + b w)| := by
    intro ω
    simp only [fkTerm₂]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ Finset.range (hitIndex (↑A : Set V) ω.1),
        |cemeteryExt f (killedRW G b ω j) / (G.pi (ω.1 j) + b (ω.1 j))| ≤ ∑ w, |f w / (G.pi w + b w)| := by
      intro j _
      by_cases hω : ∀ i < j, killThreshold G b (ω.1 i) < ω.2 i
      · simp only [killedRW, ite_eq_left hω, cemeteryExt_some]
        exact hgC (ω.1 j)
      · simp only [killedRW, ite_eq_right hω, cemeteryExt_none, zero_div, abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hF₂int : Integrable (fkTerm₂ G b A f) (killedRWLaw G hG x) := by
    refine ((hT.mul_const (∑ w, |f w / (G.pi w + b w)|)).comp_fst expMarks).mono'
      (measurable_fkTerm₂ G b A f).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hF₂bd ω
  refine ⟨Measure.quasiMeasurePreserving_fst.ae hhit, hF₁int, hF₂int, ?_⟩
  rw [integral_fkTerm₁ G hG b A φ x hF₁int, integral_fkTerm₂ G hG b A f x hF₂int]
  exact h3

end Finite

end ParameterizedWalk.Revised.S2
