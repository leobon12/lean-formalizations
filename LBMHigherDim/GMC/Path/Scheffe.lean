import Mathlib

/-!
# Measure-theoretic helpers for the path GMC (blueprint L1, proof of Prop L1.14)

* `tendsto_lintegral_mul_of_tendsto_lintegral` (Scheffé's lemma, `ℝ≥0∞` form): if `X_k → Y` a.e., `E X_k → E Y < ∞`, then
  `E[f X_k] → E[f Y]` for every bounded measurable `f`. This replaces the uniform second-moment bound of GMCTilings'
  `tendsto_lintegral_mul_of_sq_bound` (which needs the `L²` phase) by the first moment.
* `isSFiniteKernel_of_ne_top`: a kernel with finite measures is s-finite.
* `measurable_measure_of_Ioc`: a family of finite measures on `ℝ` is measurable if its values on the intervals `(a, b]` and on
  `ℝ` are.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

/-- **Scheffé's lemma** (`ℝ≥0∞` form). -/
theorem tendsto_lintegral_mul_of_tendsto_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)))
    (hmean : Tendsto (fun k => ∫⁻ ω, X k ω ∂P) atTop (𝓝 (∫⁻ ω, Y ω ∂P))) (hYfin : ∫⁻ ω, Y ω ∂P ≠ ⊤)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hfM : ∀ ω, f ω ≤ M) :
    Tendsto (fun k => ∫⁻ ω, f ω * X k ω ∂P) atTop (𝓝 (∫⁻ ω, f ω * Y ω ∂P)) := by
  set m : ℕ → Ω → ℝ≥0∞ := fun k ω => min (X k ω) (Y ω) with hmdef
  have hmm : ∀ k, Measurable (m k) := fun k => (hX k).min hY
  have hmlim : ∀ᵐ ω ∂P, Tendsto (fun k => m k ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hlim] with ω hω
    have := hω.min (tendsto_const_nhds (x := Y ω))
    simpa [hmdef] using this
  -- (a) the means of `m k`
  have ha : Tendsto (fun k => ∫⁻ ω, m k ω ∂P) atTop (𝓝 (∫⁻ ω, Y ω ∂P)) :=
    tendsto_lintegral_of_dominated_convergence Y hmm (fun k => ae_of_all _ fun ω => min_le_right _ _) hYfin hmlim
  -- (b) the weighted means of `m k`
  have hb : Tendsto (fun k => ∫⁻ ω, f ω * m k ω ∂P) atTop (𝓝 (∫⁻ ω, f ω * Y ω ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => M * Y ω) (fun k => hf.mul (hmm k))
      (fun k => ae_of_all _ fun ω => mul_le_mul' (hfM ω) (min_le_right _ _)) ?_ ?_
    · rw [lintegral_const_mul _ hY]
      exact ENNReal.mul_ne_top hM hYfin
    · filter_upwards [hmlim] with ω hω
      exact ENNReal.Tendsto.const_mul hω (Or.inr (ne_top_of_le_ne_top hM (hfM ω)))
  -- (c) the remainders `X k - m k`
  have hmfin : ∀ k, ∫⁻ ω, m k ω ∂P ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hYfin (lintegral_mono fun ω => min_le_right _ _)
  have hr : Tendsto (fun k => ∫⁻ ω, (X k ω - m k ω) ∂P) atTop (𝓝 0) := by
    have e : ∀ k, ∫⁻ ω, (X k ω - m k ω) ∂P = ∫⁻ ω, X k ω ∂P - ∫⁻ ω, m k ω ∂P := fun k =>
      lintegral_sub (hmm k) (hmfin k) (ae_of_all _ fun ω => min_le_left _ _)
    simp_rw [e]
    have := ENNReal.Tendsto.sub hmean ha (Or.inl hYfin)
    rwa [tsub_self] at this
  have hfr : Tendsto (fun k => ∫⁻ ω, f ω * (X k ω - m k ω) ∂P) atTop (𝓝 0) := by
    have hup : Tendsto (fun k => M * ∫⁻ ω, (X k ω - m k ω) ∂P) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hr (Or.inr hM)
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => zero_le) fun k => ?_
    calc ∫⁻ ω, f ω * (X k ω - m k ω) ∂P ≤ ∫⁻ ω, M * (X k ω - m k ω) ∂P :=
          lintegral_mono fun ω => mul_le_mul' (hfM ω) le_rfl
      _ = M * ∫⁻ ω, (X k ω - m k ω) ∂P := lintegral_const_mul _ ((hX k).sub (hmm k))
  -- (d) assemble
  have e : ∀ k, ∫⁻ ω, f ω * X k ω ∂P = ∫⁻ ω, f ω * m k ω ∂P + ∫⁻ ω, f ω * (X k ω - m k ω) ∂P := by
    intro k
    have hfm : Measurable fun ω => f ω * m k ω := hf.mul (hmm k)
    rw [← lintegral_add_left hfm]
    refine lintegral_congr fun ω => ?_
    rw [← mul_add, add_tsub_cancel_of_le (min_le_left _ _)]
  simp_rw [e]
  simpa using hb.add hfr

/-- **A kernel whose measures are finite is s-finite.** -/
theorem isSFiniteKernel_of_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (κ : ProbabilityTheory.Kernel α β)
    (h : ∀ a, κ a univ ≠ ⊤) : ProbabilityTheory.IsSFiniteKernel κ := by
  classical
  set s : ℕ → Set α := fun n => {a | κ a univ ∈ Ico (n : ℝ≥0∞) (n + 1)} with hsdef
  have hs : ∀ n, MeasurableSet (s n) := fun n => (κ.measurable_coe MeasurableSet.univ) measurableSet_Ico
  set κs : ℕ → ProbabilityTheory.Kernel α β := fun n => ProbabilityTheory.Kernel.piecewise (hs n) κ 0 with hκs
  have hfin : ∀ n, ProbabilityTheory.IsFiniteKernel (κs n) := by
    intro n
    refine ⟨⟨n + 1, ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩ |>.lt_top, fun a => ?_⟩⟩
    rw [hκs, ProbabilityTheory.Kernel.piecewise_apply]
    split_ifs with ha
    · exact ha.2.le
    · simp
  -- every `a` lies in exactly one `s n`
  have hmem : ∀ a n, a ∈ s n ↔ n = ⌊(κ a univ).toNNReal⌋₊ := by
    intro a n
    have hv : κ a univ = ((κ a univ).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (h a)).symm
    simp only [hsdef, mem_ofPred_eq, mem_Ico]
    rw [hv, eq_comm, Nat.floor_eq_iff (by simp)]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine ⟨⟨κs, hfin, ?_⟩⟩
  ext a t ht
  rw [ProbabilityTheory.Kernel.sum_apply, Measure.sum_apply _ ht, tsum_eq_single ⌊(κ a univ).toNNReal⌋₊]
  · rw [hκs, ProbabilityTheory.Kernel.piecewise_apply, if_pos ((hmem a _).2 rfl)]
  · intro n hn
    rw [hκs, ProbabilityTheory.Kernel.piecewise_apply, if_neg (fun ha => hn ((hmem a n).1 ha))]
    simp

/-- **Measurability of a family of finite measures on `ℝ` from the intervals.** -/
theorem measurable_measure_of_Ioc {X : Type*} [MeasurableSpace X] {μ : X → Measure ℝ} [∀ x, IsFiniteMeasure (μ x)]
    (hI : ∀ a b : ℝ, Measurable fun x => μ x (Ioc a b)) (hu : Measurable fun x => μ x univ) : Measurable μ := by
  refine Measure.measurable_of_measurable_coe μ fun s hs => ?_
  have hgen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom {S | ∃ l u : ℝ, l < u ∧ Ioc l u = S} := by
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact borel_eq_generateFrom_Ioc ℝ
  refine MeasurableSpace.induction_on_inter (C := fun s _ => Measurable fun x => μ x s) hgen
    (isPiSystem_Ioc (id : ℝ → ℝ) id) (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨l, u, -, rfl⟩
    exact hI l u
  · intro t htm ht
    have e : (fun x => μ x tᶜ) = fun x => μ x univ - μ x t := funext fun x => measure_compl htm (measure_ne_top _ _)
    rw [e]
    exact hu.sub ht
  · intro f hdisj hfm hf
    have e : (fun x => μ x (⋃ i, f i)) = fun x => ∑' i, μ x (f i) := funext fun x => measure_iUnion hdisj hfm
    rw [e]
    exact Measurable.tsum hf

end LBMHigherDim
