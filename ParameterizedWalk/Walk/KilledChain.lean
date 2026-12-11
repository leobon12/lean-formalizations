import ParameterizedWalk.Discrete.WellPosedness
import ReflectedWalk.ApproximatingChain

/-!
# Feynman–Kac for the approximating chain `Yⁿ`

Blueprint Lemma 2.10, the step "`b` vanishes off a finite set". For a Markov chain, a non-empty finite set `A` which is
hit almost surely, and weights `0 ≤ d ≤ 1`:

* `killProd A d p = ∏_{i < τ_A(p)} d(p_i)`, the survival weight of Paper (2.17);
* `eq_integral_hitVertex_mul_killProd`: a bounded `u` with `u = d ∫ u dκ` off `A` is
  `u(x) = E_x[u(Y_{τ_A}) ∏_{i < τ_A} d(Y_i)]`;
* `IsKilledMinimizer.eq_integral_killProd`: the energy minimiser with killing `b` supported in the vertex set `S` of `Yⁿ`
  and with finite boundary `B ⊆ S` satisfies Paper (2.17) for `Yⁿ`, with `d = π/(π + b)`.

The martingale of the blueprint is replaced by a uniqueness argument: the difference of the two sides of the formula is
bounded by a multiple of the survival probabilities, which vanish in the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.MarkovChain

section Weights

variable {V : Type*}

/-- The survival weight `∏_{i < τ_A(p)} d(p_i)` of a path, Paper (2.17). -/
noncomputable def killProd (A : Set V) (d : V → ℝ) (p : ℕ → V) : ℝ :=
  ∏ i ∈ Finset.range (hitIndex A p), d (p i)

/-- The weight `π/(π + b)`: the probability of surviving one visit, Paper Setup 2.5.A. -/
noncomputable def killFactor (G : ConductanceGraph V) (b : V → ℝ≥0) (v : V) : ℝ :=
  G.pi v / (G.pi v + b v)

lemma killFactor_nonneg (G : ConductanceGraph V) (b : V → ℝ≥0) (v : V) : 0 ≤ killFactor G b v :=
  div_nonneg (G.pi_nonneg v) (add_nonneg (G.pi_nonneg v) (b v).2)

lemma killFactor_le_one (G : ConductanceGraph V) (b : V → ℝ≥0) (v : V) : killFactor G b v ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (b v).2) (add_nonneg (G.pi_nonneg v) (b v).2)

lemma killProd_nonneg {A : Set V} {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) (p : ℕ → V) : 0 ≤ killProd A d p :=
  Finset.prod_nonneg fun _ _ => h0 _

lemma killProd_le_one {A : Set V} {d : V → ℝ} (h0 : ∀ v, 0 ≤ d v) (h1 : ∀ v, d v ≤ 1) (p : ℕ → V) :
    killProd A d p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _

lemma killProd_of_mem {A : Set V} {d : V → ℝ} {p : ℕ → V} (h : p 0 ∈ A) : killProd A d p = 1 := by
  rw [killProd, hitIndex_eq_of_eq (hitTime_eq_zero_of_mem h)]
  simp

lemma killProd_walkShift {A : Set V} {d : V → ℝ} {p : ℕ → V} (h0 : p 0 ∉ A) (h : hitTime A p ≠ ⊤) :
    killProd A d p = d (p 0) * killProd A d (walkShift 1 p) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
  have hn' := hn.symm
  cases n with
  | zero => exact absurd (hitTime_eq_coe_iff.mp hn').1 h0
  | succ m =>
    have hm : hitTime A (walkShift 1 p) = WithTop.some m :=
      (hitTime_eq_succ_iff_walkShift h0).mp hn'
    rw [killProd, killProd, hitIndex_eq_of_eq hn', hitIndex_eq_of_eq hm, Finset.prod_range_succ']
    simp only [walkShift_apply, Nat.add_comm 1]
    ring

lemma measurable_killProd [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    (A : Set V) (d : V → ℝ) : Measurable (killProd A d) := by
  have h : Measurable fun q : ℕ × (ℕ → V) => ∏ i ∈ Finset.range q.1, d (q.2 i) := by
    refine measurable_from_prod_countable_right fun n => ?_
    show Measurable fun y : ℕ → V => ∏ i ∈ Finset.range n, d (y i)
    exact Finset.measurable_fun_prod _ fun i _ =>
      (measurable_of_countable d).comp (measurable_pi_apply i)
  exact h.comp ((measurable_hitIndex A).prodMk measurable_id)

end Weights

section Chain

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
  {κ : Kernel V V} [IsMarkovKernel κ] {Γ : SimpleGraph V} {S A : Finset V}

/-- A bounded function vanishing on `A` with `|g| ≤ ∫ |g| dκ` off `A` vanishes, if `A` is hit almost surely. -/
theorem eq_zero_of_abs_le_integral_abs (hst : StepsOn κ Γ S) (hAS : A ⊆ S) (hA : A.Nonempty) {g : V → ℝ}
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) (h0 : ∀ a ∈ A, g a = 0)
    (hmean : ∀ x, x ∉ A → |g x| ≤ ∫ y, |g y| ∂κ x) (x : V) : g x = 0 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hbound : ∀ j y, |g y| ≤ C * survProb κ (↑A : Set V) j y := by
    intro j
    induction j with
    | zero =>
      intro y
      by_cases hy : y ∈ A
      · rw [h0 y hy, abs_zero]
        exact mul_nonneg hC0 (survProb_nonneg _ _ _ _)
      · have hone : survProb κ (↑A : Set V) 0 y = 1 := by
          have hae : ∀ᵐ ω ∂chainLaw κ y, survives (↑A : Set V) 0 ω := by
            filter_upwards [chainLaw_ae_start κ y] with ω hω i hi
            have : i = 0 := by omega
            subst this
            rw [hω]
            exact fun h => hy (Finset.mem_coe.mp h)
          rw [survProb, (mem_ae_iff_prob_eq_one (measurableSet_survives _ 0)).mp hae]
          simp
        rw [hone, mul_one]
        exact hC y
    | succ j ih =>
      intro y
      by_cases hy : y ∈ A
      · rw [h0 y hy, abs_zero]
        exact mul_nonneg hC0 (survProb_nonneg _ _ _ _)
      · rw [survProb_succ κ (↑A : Set V) (fun h => hy (Finset.mem_coe.mp h)) j, ← integral_const_mul]
        refine (hmean y hy).trans (integral_mono ?_ ?_ ih)
        · exact integrable_of_bounded _ (measurable_of_countable _).aestronglyMeasurable C
            fun v => by rw [abs_abs]; exact hC v
        · refine integrable_of_bounded _ (measurable_of_countable _).aestronglyMeasurable (C * 1)
            fun v => ?_
          rw [abs_mul, abs_of_nonneg hC0, abs_of_nonneg (survProb_nonneg _ _ _ _)]
          exact mul_le_mul_of_nonneg_left (survProb_le_one _ _ _ _) hC0
  have hlim := (survProb_tendsto κ (↑A : Set V) x).const_mul C
  rw [survLim_eq_zero hst hAS hA x, mul_zero] at hlim
  exact abs_nonpos_iff.mp (ge_of_tendsto' hlim fun j => hbound j x)

/-- **Feynman–Kac for a Markov chain.** If `A` is hit almost surely, a bounded `u` with `u = d ∫ u dκ` off `A` is given
by `u(x) = E_x[u(Y_{τ_A}) ∏_{i < τ_A} d(Y_i)]`. -/
theorem eq_integral_hitVertex_mul_killProd (hst : StepsOn κ Γ S) (hAS : A ⊆ S) (hA : A.Nonempty)
    {d u : V → ℝ} (hd0 : ∀ v, 0 ≤ d v) (hd1 : ∀ v, d v ≤ 1) {C : ℝ} (hC : ∀ x, |u x| ≤ C)
    (hmean : ∀ x, x ∉ A → u x = d x * ∫ y, u y ∂κ x) (x : V) :
    u x = ∫ ω, u (hitVertex (↑A : Set V) ω) * killProd (↑A : Set V) d ω ∂chainLaw κ x := by
  set Φ : (ℕ → V) → ℝ := fun ω => u (hitVertex (↑A : Set V) ω) * killProd (↑A : Set V) d ω with hΦ
  have hΦ_meas : Measurable Φ :=
    ((measurable_of_countable u).comp (measurable_hitVertex _)).mul (measurable_killProd _ _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hΦ_bdd : ∀ ω, |Φ ω| ≤ C := fun ω => by
    rw [hΦ]
    simp only
    rw [abs_mul, abs_of_nonneg (killProd_nonneg hd0 ω)]
    exact (mul_le_mul_of_nonneg_left (killProd_le_one hd0 hd1 ω) (abs_nonneg _)).trans
      (by rw [mul_one]; exact hC _)
  set f : V → ℝ := fun y => ∫ ω, Φ ω ∂chainLaw κ y with hf
  have hf_bdd : ∀ y, |f y| ≤ C := by
    intro y
    have h := norm_integral_le_of_norm_le_const (μ := chainLaw κ y) (C := C)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hΦ_bdd ω)
    rw [show (chainLaw κ y).real Set.univ = 1 by simp [measureReal_def], mul_one,
      Real.norm_eq_abs] at h
    exact h
  have hfA : ∀ a ∈ A, f a = u a := by
    intro a ha
    have hae : ∀ᵐ ω ∂chainLaw κ a, Φ ω = u a := by
      filter_upwards [chainLaw_ae_start κ a] with ω h0
      have h0A : ω 0 ∈ (↑A : Set V) := by rw [h0]; exact Finset.mem_coe.mpr ha
      simp only [hΦ, hitVertex_of_mem_zero h0A, h0, killProd_of_mem h0A, mul_one]
    show ∫ ω, Φ ω ∂chainLaw κ a = u a
    rw [integral_congr_ae hae]
    simp [integral_const, measureReal_def]
  have hfmean : ∀ y, y ∉ A → f y = d y * ∫ w, f w ∂κ y := by
    intro y hy
    have hae : ∀ᵐ ω ∂chainLaw κ y, Φ ω = d y * Φ (walkShift 1 ω) := by
      filter_upwards [chainLaw_ae_start κ y, hitTime_ae_ne_top hst hAS hA y] with ω h0 hne
      have h0A : ω 0 ∉ (↑A : Set V) := by
        rw [h0]
        exact fun h => hy (Finset.mem_coe.mp h)
      simp only [hΦ, hitVertex_walkShift h0A hne, killProd_walkShift h0A hne, h0]
      ring
    show ∫ ω, Φ ω ∂chainLaw κ y = d y * ∫ w, (∫ ω, Φ ω ∂chainLaw κ w) ∂κ y
    rw [integral_congr_ae hae, integral_const_mul, integral_walkShift_one κ y hΦ_meas C hΦ_bdd]
  have hint : ∀ {h : V → ℝ} {D : ℝ}, (∀ v, |h v| ≤ D) → ∀ y, Integrable h (κ y) := fun hD _ =>
    integrable_of_bounded _ (measurable_of_countable _).aestronglyMeasurable _ hD
  have hg := eq_zero_of_abs_le_integral_abs hst hAS hA (g := fun v => u v - f v) (C := C + C)
    (fun v => (abs_sub _ _).trans (add_le_add (hC v) (hf_bdd v)))
    (fun a ha => by rw [hfA a ha, sub_self])
    (fun y hy => by
      have heq : u y - f y = d y * ∫ w, (u w - f w) ∂κ y := by
        rw [integral_sub (hint hC y) (hint hf_bdd y), mul_sub, ← hmean y hy, ← hfmean y hy]
      rw [heq, abs_mul, abs_of_nonneg (hd0 y)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hd1 y)).trans (abs_integral_le_integral_abs))
    x
  exact sub_eq_zero.mp hg

end Chain

section Minimizer

variable {V : Type*} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  {G : ConductanceGraph V} {b : V → ℝ≥0} {S B : Finset V} {φ u : V → ℝ}

/-- The first-step identity of Paper (2.21): the minimiser satisfies `u = (π/(π+b)) ∫ u dκ` off the boundary, for the
kernel of `Yⁿ` with vertex set `S ⊇ supp b`. The case `x ∉ S` is the restriction property of minimisers together with
the harmonic-measure identity ([GS25] v2 Lemma 2.4), as in request Q39. -/
theorem IsKilledMinimizer.eq_killFactor_mul_integral (hG : G.toSimpleGraph.Connected) (hS : S.Nonempty)
    (hBne : B.Nonempty) (hBS : B ⊆ S) (hb : ∀ v, v ∉ S → b v = 0)
    (hu : IsKilledMinimizer G b (↑B : Set V) φ u) {x : V} (hx : x ∉ B) :
    u x = killFactor G b x * ∫ y, u y ∂G.stepKernel hG hS x := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, |u y| ≤ C :=
    ⟨∑ a ∈ B, |φ a|, fun y => hu.abs_le hG hBne
      (fun z hz => Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _)
        (Finset.mem_coe.mp hz)) y⟩
  have hπ : 0 < G.pi x := G.pi_pos_of_connected hG x
  by_cases hxS : x ∈ S
  · have hpde := hu.neg_laplacian_add_eq_zero (v := x) fun h => hx (Finset.mem_coe.mp h)
    have huE := hasFiniteEnergy_of_killedEnergy_lt_top hu.lt_top
    have habs : Summable fun y => G.lapTerm u x y := by
      have := (G.absSummableAt_iff u x).mp (G.absSummableAt_of_hasFiniteEnergy huE x)
      exact Summable.of_norm (this.congr fun y => by rw [Real.norm_eq_abs])
    have hs2 : Summable fun y => G.c x y * u x := (G.summable_c x).mul_right _
    have hkey : ∑' y, G.c x y * u y = (G.pi x + b x) * u x := by
      have heq : (fun y => G.c x y * u y) = fun y => G.lapTerm u x y + G.c x y * u x := by
        funext y
        rw [ConductanceGraph.lapTerm]
        ring
      rw [heq, habs.tsum_add hs2, tsum_mul_right]
      have hlap : ∑' y, G.lapTerm u x y = b x * u x := by
        have : graphLaplacian G u x = b x * u x := by linarith
        exact this
      rw [hlap]
      show (b x : ℝ) * u x + (∑' y, G.c x y) * u x = _
      rw [show (∑' y, G.c x y) = G.pi x from rfl]
      ring
    rw [G.integral_stepKernel hG hS x
      (integrable_of_bounded _ (measurable_of_countable _).aestronglyMeasurable C hC)]
    have hsum : ∑' y, G.transProb hG S x y * u y = (∑' y, G.c x y * u y) / G.pi x := by
      rw [← tsum_div_const]
      exact tsum_congr fun y => by rw [G.transProb_of_mem hG hxS]; ring
    have hne : G.pi x + b x ≠ 0 := (add_pos_of_pos_of_nonneg hπ (b x).2).ne'
    rw [hsum, hkey, killFactor]
    field_simp
  · have hE := hu.eq_energyMin hG hS (fun z hz => hBS (Finset.mem_coe.mp hz)) hb
    have h := G.integral_stepKernel_energyMin_of_not_mem hG hS hS (Finset.Subset.refl S) u hxS
    rw [← hE] at h
    have h1 : killFactor G b x = 1 := by
      rw [killFactor, hb x hxS]
      simp [hπ.ne']
    rw [h1, one_mul, h]

/-- **Paper Lemma 2.10 for `Yⁿ`.** If the killing `b` vanishes off the vertex set `S` of `Yⁿ`, and `B ⊆ S`, then the
minimiser `u` with `u = φ` on `B` satisfies `u(x) = E_x[φ(Yⁿ_τ) ∏_{i < τ} π/(π+b)(Yⁿ_i)]`, `τ = τ_B`. -/
theorem IsKilledMinimizer.eq_integral_killProd (hG : G.toSimpleGraph.Connected) (hS : S.Nonempty)
    (hconn : (G.toSimpleGraph.induce (↑S : Set V)).Connected) (hBne : B.Nonempty) (hBS : B ⊆ S)
    (hb : ∀ v, v ∉ S → b v = 0) (hu : IsKilledMinimizer G b (↑B : Set V) φ u) (x : V) :
    u x = ∫ ω, φ (hitVertex (↑B : Set V) ω) * killProd (↑B : Set V) (killFactor G b) ω
      ∂chainLaw (G.stepKernel hG hS) x := by
  have hst := G.stepsOn hG hS hconn
  have hC : ∀ y, |u y| ≤ ∑ a ∈ B, |φ a| := fun y => hu.abs_le hG hBne
    (fun z hz => Finset.single_le_sum (f := fun a => |φ a|) (fun a _ => abs_nonneg _)
      (Finset.mem_coe.mp hz)) y
  rw [eq_integral_hitVertex_mul_killProd hst hBS hBne (killFactor_nonneg G b)
    (killFactor_le_one G b) hC (fun y hy => hu.eq_killFactor_mul_integral hG hS hBne hBS hb hy) x]
  refine integral_congr_ae ?_
  filter_upwards [hitTime_ae_ne_top hst hBS hBne x] with ω hne
  rw [hu.eqOn (hitVertex_mem hne)]

end Minimizer

end ParameterizedWalk
