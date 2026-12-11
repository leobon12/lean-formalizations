import ParameterizedWalk.Coupling.KernelChain

/-!
# Chains obtained by iterating a first step on path space

Blueprint W4 §7, *Kernels*: the chains `(x_k, T_k - T_{k-1})` of the Brownian motion and of the walk are Markov chains. We obtain both
from one abstract statement: a path functional `val` (the value of the first step) with a shift `shift` (the path after the first
step), and a family of laws `Q y` of the path restarted at the state `y`, with the first-step Markov property

  `E[G(val f, shift f)] = E[E_{val f}[G(val f, ·)]]`.

The iterated functional then has the law of the chain with kernel `(Q y).map val` (`map_stepTuple_eq_chainLaw`,
`map_firstStepTuple_eq_chainLaw`). Only the Markov property at the first step is used, so no stopping-time property of the later times
is needed.

* `chainCons`, `lintegral_chainLaw_succ_eq_cons`: the chain law, decomposed at the first step;
* `stepValues`, `stepTuple`, `firstStepTuple`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace ParameterizedWalk

section Cons

variable {E : Type*}

/-- Prepending a state to a history. -/
def chainCons {m : ℕ} (p : E × (Fin (m + 1) → E)) : Fin (m + 2) → E := Fin.cons (α := fun _ => E) p.1 p.2

@[simp] lemma chainCons_zero {m : ℕ} (p : E × (Fin (m + 1) → E)) : chainCons p 0 = p.1 := rfl

@[simp] lemma chainCons_succ {m : ℕ} (p : E × (Fin (m + 1) → E)) (i : Fin (m + 1)) : chainCons p i.succ = p.2 i := rfl

lemma measurable_chainCons [MeasurableSpace E] {m : ℕ} : Measurable (chainCons (E := E) (m := m)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.cases with
  | zero => simpa using measurable_fst
  | succ j => simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd (α := E))

lemma chainSnoc_chainCons {m : ℕ} (y₀ : E) (y : Fin (m + 1) → E) (y' : E) :
    chainSnoc (chainCons (y₀, y), y') = chainCons (y₀, chainSnoc (y, y')) := by
  simp only [chainSnoc, chainCons]
  exact (Fin.cons_snoc_eq_snoc_cons (β := E) y₀ y y').symm

lemma chainCons_last {m : ℕ} (y₀ : E) (y : Fin (m + 1) → E) :
    chainCons (y₀, y) (Fin.last (m + 1)) = y (Fin.last m) := by
  rw [← Fin.succ_last]
  rfl

end Cons

variable {E : Type*} [MeasurableSpace E]

lemma lintegral_chainLaw_zero (ν : Measure E) {P : Kernel E E} {g : (Fin 1 → E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂chainLaw ν P 0 = ∫⁻ y₀, g (fun _ => y₀) ∂ν := by
  exact lintegral_map hg measurable_const_fin

lemma lintegral_chainLaw_succ (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P] (m : ℕ)
    {g : (Fin (m + 2) → E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂chainLaw ν P (m + 1) = ∫⁻ y, ∫⁻ y', g (chainSnoc (y, y')) ∂P (y (Fin.last m)) ∂chainLaw ν P m := by
  change ∫⁻ y, g y ∂((chainLaw ν P m ⊗ₘ lastKernel P m).map chainSnoc) = _
  rw [lintegral_map hg measurable_chainSnoc]
  exact Measure.lintegral_compProd (hg.comp measurable_chainSnoc)

/-- The law of a chain decomposed at its first step: `∫ g dLaw(y₀, …, y_{m+1}) = ∫ ν(dy₀) ∫ g(y₀, ·) dLaw_{P y₀}(y₁, …, y_{m+1})`. -/
theorem lintegral_chainLaw_succ_eq_cons (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P] (m : ℕ)
    {g : (Fin (m + 2) → E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂chainLaw ν P (m + 1) = ∫⁻ y₀, ∫⁻ y, g (chainCons (y₀, y)) ∂chainLaw (P y₀) P m ∂ν := by
  induction m with
  | zero =>
    rw [lintegral_chainLaw_succ ν P 0 hg, lintegral_chainLaw_zero ν (P := P)]
    · refine lintegral_congr fun y₀ => ?_
      rw [lintegral_chainLaw_zero (P y₀) (P := P) (g := fun y => g (chainCons (y₀, y)))
        (hg.comp (measurable_chainCons.comp measurable_prodMk_left))]
      refine lintegral_congr fun y' => ?_
      congr 1
      ext i
      fin_cases i
      · simp [chainSnoc, chainCons, Fin.snoc]
      · simp [chainSnoc, chainCons, Fin.snoc]
    · exact (hg.comp measurable_chainSnoc).lintegral_kernel_prod_right' (κ := lastKernel P 0)
  | succ m ih =>
    have hG : Measurable fun y : Fin (m + 2) → E => ∫⁻ y', g (chainSnoc (y, y')) ∂P (y (Fin.last (m + 1))) :=
      (hg.comp measurable_chainSnoc).lintegral_kernel_prod_right' (κ := lastKernel P (m + 1))
    rw [lintegral_chainLaw_succ ν P (m + 1) hg, ih hG]
    refine lintegral_congr fun y₀ => ?_
    rw [lintegral_chainLaw_succ (P y₀) P m (g := fun y => g (chainCons (y₀, y)))
      (hg.comp (measurable_chainCons.comp measurable_prodMk_left))]
    refine lintegral_congr fun y => ?_
    simp only [chainCons_last, chainSnoc_chainCons]

/-- Laws on a countably generated space are determined by integrals; used below for `Measure.ext`. -/
lemma measure_eq_of_lintegral_eq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : ∀ g : X → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂μ = ∫⁻ x, g x ∂ν) : μ = ν := by
  refine Measure.ext fun s hs => ?_
  have := h (s.indicator 1) (measurable_one.indicator hs)
  simpa [lintegral_indicator hs] using this

section Iterate

variable {W : Type*} [MeasurableSpace W]

/-- The values of the iterated first step: `stepValues val shift k f` is `val` of `shift^k f`. -/
def stepValues (val : W → E) (shift : W → W) : ℕ → W → E
  | 0, f => val f
  | k + 1, f => stepValues val shift k (shift f)

lemma measurable_stepValues {val : W → E} {shift : W → W} (hval : Measurable val) (hshift : Measurable shift) (k : ℕ) :
    Measurable (stepValues val shift k) := by
  induction k with
  | zero => exact hval
  | succ k ih => exact ih.comp hshift

/-- The first `m + 1` values of the iterated first step. -/
def stepTuple (val : W → E) (shift : W → W) (m : ℕ) (f : W) : Fin (m + 1) → E := fun i => stepValues val shift i f

lemma measurable_stepTuple {val : W → E} {shift : W → W} (hval : Measurable val) (hshift : Measurable shift) (m : ℕ) :
    Measurable (stepTuple val shift m) :=
  measurable_pi_iff.mpr fun _ => measurable_stepValues hval hshift _

omit [MeasurableSpace E] [MeasurableSpace W] in
lemma stepTuple_succ (val : W → E) (shift : W → W) (m : ℕ) (f : W) :
    stepTuple val shift (m + 1) f = chainCons (val f, stepTuple val shift m (shift f)) := by
  ext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- The first-step Markov property of a probability measure `μ` on paths, for the step `(val, shift)` and the laws `Q y` of the
paths restarted at `y`. -/
def FirstStepMarkov (μ : Measure W) (val : W → E) (shift : W → W) (Q : E → Measure W) : Prop :=
  ∀ G : E × W → ℝ≥0∞, Measurable G →
    ∫⁻ f, G (val f, shift f) ∂μ = ∫⁻ f, ∫⁻ f', G (val f, f') ∂Q (val f) ∂μ

variable {val val₀ : W → E} {shift shift₀ : W → W} (hval : Measurable val) (hshift : Measurable shift)
  {Q : Kernel E W} [IsMarkovKernel Q]

include hval hshift in
/-- The law of the iterated step from `y`, when the first-step Markov property holds from every state: it is the chain with
kernel `(Q y).map val`. -/
theorem map_stepTuple_eq_chainLaw (hM : ∀ y, FirstStepMarkov (Q y) val shift Q) (m : ℕ) (y : E) :
    (Q y).map (stepTuple val shift m) = chainLaw ((Q y).map val) (Q.map val) m := by
  have hP : ∀ y, (Q.map val) y = (Q y).map val := fun y => Q.map_apply hval y
  have : IsMarkovKernel (Q.map val) := Kernel.IsMarkovKernel.map Q hval
  have : ∀ y, IsProbabilityMeasure ((Q y).map val) := fun y => by
    rw [← hP]; infer_instance
  induction m generalizing y with
  | zero =>
    refine measure_eq_of_lintegral_eq fun g hg => ?_
    rw [lintegral_map hg (measurable_stepTuple hval hshift 0), lintegral_chainLaw_zero _ hg,
      lintegral_map (f := fun y₀ => g fun _ => y₀) (hg.comp measurable_const_fin) hval]
    refine lintegral_congr fun f => ?_
    congr 1
    ext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | succ m ih =>
    refine measure_eq_of_lintegral_eq fun g hg => ?_
    rw [lintegral_map hg (measurable_stepTuple hval hshift (m + 1)), lintegral_chainLaw_succ_eq_cons _ _ m hg]
    have hgc : Measurable fun p : E × (Fin (m + 1) → E) => g (chainCons p) := hg.comp measurable_chainCons
    have hGm : Measurable fun p : E × W => g (chainCons (p.1, stepTuple val shift m p.2)) :=
      hgc.comp (measurable_fst.prodMk ((measurable_stepTuple hval hshift m).comp measurable_snd))
    simp only [stepTuple_succ]
    rw [hM y _ hGm]
    have hinner : ∀ y₀ : E, ∫⁻ f', g (chainCons (y₀, stepTuple val shift m f')) ∂Q y₀ =
        ∫⁻ y, g (chainCons (y₀, y)) ∂chainLaw ((Q.map val) y₀) (Q.map val) m := by
      intro y₀
      rw [hP y₀, ← ih y₀, lintegral_map (f := fun y => g (chainCons (y₀, y))) (hgc.comp measurable_prodMk_left)
        (measurable_stepTuple hval hshift m)]
    simp only [hinner]
    have hmeas : Measurable fun y₀ : E => ∫⁻ f', g (chainCons (y₀, stepTuple val shift m f')) ∂Q y₀ :=
      (hGm.lintegral_kernel_prod_right' (κ := Q))
    have hmeas' : Measurable fun y₀ : E => ∫⁻ y, g (chainCons (y₀, y)) ∂chainLaw ((Q.map val) y₀) (Q.map val) m :=
      by simpa only [hinner] using hmeas
    rw [lintegral_map hmeas' hval]

include hval hshift in
/-- The law of a first step `(val₀, shift₀)` followed by the iterated step `(val, shift)`. -/
theorem map_firstStepTuple_eq_chainLaw {μ : Measure W} [IsProbabilityMeasure μ] (hval₀ : Measurable val₀)
    (hshift₀ : Measurable shift₀) (hM₀ : FirstStepMarkov μ val₀ shift₀ Q)
    (hM : ∀ y, FirstStepMarkov (Q y) val shift Q) (m : ℕ) :
    μ.map (fun f => chainCons (val₀ f, stepTuple val shift m (shift₀ f))) =
      chainLaw (μ.map val₀) (Q.map val) (m + 1) := by
  have hP : ∀ y, (Q.map val) y = (Q y).map val := fun y => Q.map_apply hval y
  have : IsMarkovKernel (Q.map val) := Kernel.IsMarkovKernel.map Q hval
  have : IsProbabilityMeasure (μ.map val₀) :=
    (Measure.isProbabilityMeasure_map_iff hval₀.aemeasurable).mpr inferInstance
  refine measure_eq_of_lintegral_eq fun g hg => ?_
  have hgc : Measurable fun p : E × (Fin (m + 1) → E) => g (chainCons p) := hg.comp measurable_chainCons
  have hGm : Measurable fun p : E × W => g (chainCons (p.1, stepTuple val shift m p.2)) :=
    hgc.comp (measurable_fst.prodMk ((measurable_stepTuple hval hshift m).comp measurable_snd))
  have hmap : Measurable fun f => chainCons (val₀ f, stepTuple val shift m (shift₀ f)) :=
    measurable_chainCons.comp (hval₀.prodMk ((measurable_stepTuple hval hshift m).comp hshift₀))
  rw [lintegral_map hg hmap, lintegral_chainLaw_succ_eq_cons _ _ m hg, hM₀ _ hGm]
  have hinner : ∀ y₀ : E, ∫⁻ f', g (chainCons (y₀, stepTuple val shift m f')) ∂Q y₀ =
      ∫⁻ y, g (chainCons (y₀, y)) ∂chainLaw ((Q.map val) y₀) (Q.map val) m := by
    intro y₀
    rw [hP y₀, ← map_stepTuple_eq_chainLaw hval hshift hM m y₀,
      lintegral_map (f := fun y => g (chainCons (y₀, y))) (hgc.comp measurable_prodMk_left)
        (measurable_stepTuple hval hshift m)]
  simp only [hinner]
  have hmeas : Measurable fun y₀ : E => ∫⁻ f', g (chainCons (y₀, stepTuple val shift m f')) ∂Q y₀ :=
    (hGm.lintegral_kernel_prod_right' (κ := Q))
  have hmeas' : Measurable fun y₀ : E => ∫⁻ y, g (chainCons (y₀, y)) ∂chainLaw ((Q.map val) y₀) (Q.map val) m :=
    by simpa only [hinner] using hmeas
  rw [lintegral_map hmeas' hval₀]

include hval hshift in
/-- The first-step Markov property follows from its case of rectangles. -/
theorem firstStepMarkov_of_rect {μ : Measure W} [IsProbabilityMeasure μ]
    (hrect : ∀ {C : Set E} {B : Set W}, MeasurableSet C → MeasurableSet B →
      μ (val ⁻¹' C ∩ shift ⁻¹' B) = ∫⁻ f in val ⁻¹' C, Q (val f) B ∂μ) :
    FirstStepMarkov μ val shift Q := by
  have hpair : Measurable fun f => (val f, shift f) := hval.prodMk hshift
  have hM : μ.map (fun f => (val f, shift f)) = (μ.map val) ⊗ₘ Q := by
    have : IsFiniteMeasure (μ.map fun f => (val f, shift f)) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (μ.map val) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {C B} hC hB => ?_
    rw [Measure.map_apply hpair (hC.prod hB), Measure.compProd_apply_prod hC hB,
      setLIntegral_map hC (Kernel.measurable_coe Q hB) hval]
    exact hrect hC hB
  intro G hG
  calc ∫⁻ f, G (val f, shift f) ∂μ = ∫⁻ p, G p ∂μ.map fun f => (val f, shift f) := (lintegral_map hG hpair).symm
    _ = ∫⁻ p, G p ∂(μ.map val) ⊗ₘ Q := by rw [hM]
    _ = ∫⁻ y, ∫⁻ f', G (y, f') ∂Q y ∂μ.map val := Measure.lintegral_compProd hG
    _ = _ := lintegral_map (hG.lintegral_kernel_prod_right' (κ := Q)) hval

end Iterate

end ParameterizedWalk
