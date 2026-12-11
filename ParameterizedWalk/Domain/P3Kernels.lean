import ParameterizedWalk.Coupling.ContinuousConvergence
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Weak convergence of `µ_n Q_n` and `µ_n ⊗ Q_n` (packet PW2-P3; Paper Proposition 9.19)

For second countable, pseudo-metrizable Borel spaces `X`, `Y` (e.g. Polish spaces), probability measures `L_n → L` weakly
and Markov kernels `κ_n`, `κ : X → P(Y)` with `x_n → x ⇒ κ_n(x_n) → κ(x)` weakly ((9.48)):

* `tendsto_of_forall_seq_tendsto`: (9.48) along the full sequence implies it along every `u(k) → ∞` (choose, for each
  `n`, the worst of the finitely many `k` with `u(k) = n`);
* `weakTendsto_compProd_of_continuous_convergence`: `L_n ⊗ κ_n → L ⊗ κ` (the extended continuous mapping theorem
  `tendsto_integral_of_continuous_convergence`, twice: in `x` for `x ↦ ∫ φ(x, y) dκ_n(x)(y)`, and in `y`);
* `weakTendsto_bind_of_continuous_convergence`: `L_n κ_n → L κ` (second marginal).

The printed proof cites [Kal02, Cor 5.28]; it is not used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction TopologicalSpace
open scoped ENNReal

namespace ParameterizedWalk.P3

/-- **Continuous convergence along subsequences.** If `f n (x_n) → c` for every sequence `x_n → x`, then
`f (u k) (y_k) → c` for every `y_k → x` and every `u(k) → ∞` (not necessarily monotone or injective). -/
theorem tendsto_of_forall_seq_tendsto {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ} {c : ℝ} {x : X}
    (h : ∀ xs : ℕ → X, Tendsto xs atTop (𝓝 x) → Tendsto (fun n => f n (xs n)) atTop (𝓝 c))
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {ys : ℕ → X} (hys : Tendsto ys atTop (𝓝 x)) :
    Tendsto (fun k => f (u k) (ys k)) atTop (𝓝 c) := by
  classical
  -- for each `n`, the indices `k` with `u k = n` are below `K n`
  have hK : ∀ n, ∃ K, ∀ k, K ≤ k → n < u k := fun n => by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 hu (n + 1))
    exact ⟨K, fun k hk => hK k hk⟩
  choose K hKn using hK
  set S : ℕ → Finset ℕ := fun n => (Finset.range (K n)).filter (fun k => u k = n) with hS
  have hmemS : ∀ k, k ∈ S (u k) := fun k => by
    simp only [hS, Finset.mem_filter, Finset.mem_range, and_true]
    by_contra hk
    exact lt_irrefl _ (hKn (u k) k (not_lt.1 hk))
  -- the worst index with `u k = n`
  have hmax : ∀ n, (S n).Nonempty → ∃ k ∈ S n, ∀ k' ∈ S n, |f n (ys k') - c| ≤ |f n (ys k) - c| :=
    fun n hn => (S n).exists_max_image (fun k => |f n (ys k) - c|) hn
  choose! km hkmS hkm using hmax
  set xs : ℕ → X := fun n => if (S n).Nonempty then ys (km n) else x with hxs_def
  have hxs : Tendsto xs atTop (𝓝 x) := by
    intro V hV
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hys hV)
    refine eventually_atTop.2 ⟨(Finset.range K₀).sup u + 1, fun n hn => ?_⟩
    simp only [hxs_def]
    split_ifs with hne
    · have hk := hkmS n hne
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hk
      apply hK₀
      by_contra hlt
      push Not at hlt
      have : u (km n) ≤ (Finset.range K₀).sup u := Finset.le_sup (Finset.mem_range.2 hlt)
      omega
    · exact mem_of_mem_nhds hV
  have he : Tendsto (fun k => |f (u k) (xs (u k)) - c|) atTop (𝓝 0) := by
    have h1 := ((h xs hxs).comp hu).sub_const c
    simp only [sub_self] at h1
    simpa using h1.abs
  have hle : ∀ k, |f (u k) (ys k) - c| ≤ |f (u k) (xs (u k)) - c| := fun k => by
    have hne : (S (u k)).Nonempty := ⟨k, hmemS k⟩
    have hxk : xs (u k) = ys (km (u k)) := by simp [hxs_def, hne]
    rw [hxk]
    exact hkm (u k) hne k (hmemS k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hle k) he

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [PseudoMetrizableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [PseudoMetrizableSpace Y]

/-- **`L_n ⊗ κ_n → L ⊗ κ`** under weak convergence `L_n → L` and continuous convergence of the Markov kernels
((9.48) of Paper Proposition 9.19). -/
theorem weakTendsto_compProd_of_continuous_convergence {Ls : ℕ → Measure X} {L : Measure X}
    [∀ n, IsProbabilityMeasure (Ls n)] [IsProbabilityMeasure L] (hL : WeakTendsto atTop Ls L)
    {κs : ℕ → Kernel X Y} {κ : Kernel X Y} [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]
    (hκ : ∀ (xs : ℕ → X) (x : X), Tendsto xs atTop (𝓝 x) → WeakTendsto atTop (fun n => κs n (xs n)) (κ x)) :
    WeakTendsto atTop (fun n => Ls n ⊗ₘ κs n) (L ⊗ₘ κ) := by
  intro φ
  have hφm : Measurable fun p : X × Y => φ p := φ.continuous.measurable
  have hφsm : StronglyMeasurable fun p : X × Y => φ p := hφm.stronglyMeasurable
  have hbound : ∀ p, ‖φ p‖ ≤ ‖φ‖ := φ.norm_coe_le_norm
  have hint : ∀ {M : Measure X} [IsProbabilityMeasure M] {η : Kernel X Y} [IsMarkovKernel η],
      ∫ p, φ p ∂(M ⊗ₘ η) = ∫ x, ∫ y, φ (x, y) ∂η x ∂M := by
    intro M _ η _
    refine Measure.integral_compProd (f := fun p => φ p) ?_
    exact (integrable_const ‖φ‖).mono' hφsm.aestronglyMeasurable (Eventually.of_forall fun _ => hbound _)
  simp only [hint]
  have hmeas : ∀ (η : Kernel X Y) [IsMarkovKernel η], Measurable fun x => ∫ y, φ (x, y) ∂η x := fun η _ =>
    (hφsm.integral_kernel_prod_right' (κ := η)).measurable
  have hbd : ∀ (η : Kernel X Y) [IsMarkovKernel η] (x : X), |∫ y, φ (x, y) ∂η x| ≤ ‖φ‖ := by
    intro η _ x
    have := norm_integral_le_of_norm_le_const (μ := η x) (Eventually.of_forall fun y => hbound (x, y))
    simpa using this
  refine tendsto_integral_of_continuous_convergence hL (S := fun _ => univ) (by simp)
    (fun n => hmeas _) (hmeas _) (C := ‖φ‖) (fun n => hbd _) (hbd _) (N := ∅) (by simp) ?_
  intro x _ u hu xk _ hxk
  have hweak : WeakTendsto atTop (fun k => κs (u k) (xk k)) (κ x) := fun g =>
    tendsto_of_forall_seq_tendsto (f := fun n x' => ∫ y, g y ∂κs n x') (fun xs hxs => hκ xs x hxs g) hu hxk
  refine tendsto_integral_of_continuous_convergence hweak (S := fun _ => univ) (by simp)
    (fun k => hφm.comp measurable_prodMk_left) (hφm.comp measurable_prodMk_left) (C := ‖φ‖)
    (fun _ _ => hbound _) (fun _ => hbound _) (N := ∅) (by simp) ?_
  intro y _ v hv yk _ hyk
  have hpair : Tendsto (fun j => (xk (v j), yk j)) atTop (𝓝 (x, y)) := (hxk.comp hv).prodMk_nhds hyk
  exact φ.continuous.continuousAt.tendsto.comp hpair

/-- Weak convergence passes to images under continuous maps. -/
theorem WeakTendsto.map_of_continuous {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    {Ls : ℕ → Measure Z} {L : Measure Z} (hL : WeakTendsto atTop Ls L) {f : Z → W} (hf : Continuous f) :
    WeakTendsto atTop (fun n => (Ls n).map f) (L.map f) := by
  intro g
  have hint : ∀ M : Measure Z, ∫ w, g w ∂(M.map f) = ∫ z, g (f z) ∂M := fun M =>
    integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable
  simp only [hint]
  exact hL (g.compContinuous ⟨f, hf⟩)

/-- **`L_n κ_n → L κ`** (the second marginal of `weakTendsto_compProd_of_continuous_convergence`). -/
theorem weakTendsto_bind_of_continuous_convergence {Ls : ℕ → Measure X} {L : Measure X}
    [∀ n, IsProbabilityMeasure (Ls n)] [IsProbabilityMeasure L] (hL : WeakTendsto atTop Ls L)
    {κs : ℕ → Kernel X Y} {κ : Kernel X Y} [∀ n, IsMarkovKernel (κs n)] [IsMarkovKernel κ]
    (hκ : ∀ (xs : ℕ → X) (x : X), Tendsto xs atTop (𝓝 x) → WeakTendsto atTop (fun n => κs n (xs n)) (κ x)) :
    WeakTendsto atTop (fun n => κs n ∘ₘ Ls n) (κ ∘ₘ L) := by
  have h := WeakTendsto.map_of_continuous (weakTendsto_compProd_of_continuous_convergence hL hκ) continuous_snd
  have e : ∀ n, (Ls n ⊗ₘ κs n).map Prod.snd = κs n ∘ₘ Ls n := fun n => Measure.snd_compProd _ _
  have e' : (L ⊗ₘ κ).map Prod.snd = κ ∘ₘ L := Measure.snd_compProd _ _
  simp only [e, e'] at h
  exact h

end ParameterizedWalk.P3
