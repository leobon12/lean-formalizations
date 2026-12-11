import LBMHigherDim.Prototype.PCAF

/-!
# Path operations for the PCAF block (blueprint L2, §Brownian motion)

* `stopPath t ω = ω(· ∧ t)`, `revPath T ω = ω((T − ·)₊)` (time reversal, Lemma L2.11).
* `measurable_pathSigma_of_stop`: a Borel functional of the path that depends only on `ω|[0,t]` is `𝓕⁰_t`-measurable.
* `pathSigma d t ≤ 𝓕⁰_∞`, `pathSigmaPlus` is monotone, `𝓕⁰_t ≤ 𝓕⁺_t`; the filtration `plusFiltration d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The path stopped at time `t`: `(stopPath t ω)(s) = ω(s ∧ t)`. -/
def stopPath (t : ℝ≥0) (ω : BrownianPath d) : BrownianPath d := ω.comp ⟨fun s => min s t, by fun_prop⟩

@[simp] theorem stopPath_apply (t : ℝ≥0) (ω : BrownianPath d) (s : ℝ≥0) : stopPath t ω s = ω (min s t) := rfl

/-- The path reversed at time `T`: `(revPath T ω)(s) = ω((T − s)₊)` (Lemma L2.11). -/
def revPath (T : ℝ≥0) (ω : BrownianPath d) : BrownianPath d := ω.comp ⟨fun s => T - s, by fun_prop⟩

@[simp] theorem revPath_apply (T : ℝ≥0) (ω : BrownianPath d) (s : ℝ≥0) : revPath T ω s = ω (T - s) := rfl

theorem measurable_stopPath (t : ℝ≥0) : Measurable (stopPath (d := d) t) :=
  ContinuousMap.measurable_iff_eval.mpr fun s => (continuous_eval_const (min s t)).measurable

theorem measurable_revPath (T : ℝ≥0) : Measurable (revPath (d := d) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun s => (continuous_eval_const (T - s)).measurable

theorem stopPath_stopPath (t : ℝ≥0) (ω : BrownianPath d) : stopPath t (stopPath t ω) = stopPath t ω := by
  ext s; simp

theorem revPath_revPath (T : ℝ≥0) (ω : BrownianPath d) : revPath T (revPath T ω) = stopPath T ω := by
  ext s : 1
  simp only [revPath_apply, stopPath_apply]
  congr 1
  rcases le_total s T with h | h
  · rw [min_eq_left h, tsub_tsub_cancel_of_le h]
  · rw [min_eq_right h, tsub_eq_zero_of_le h, tsub_zero]

/-! ### `𝓕⁰_t` and `𝓕⁺_t` -/

theorem measurable_eval_pathSigma {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[pathSigma d t] fun ω : BrownianPath d => ω s := by
  have h1 : Measurable[pathSigma d t] fun (ω : BrownianPath d) (u : Set.Iic t) => ω u :=
    comap_measurable _
  exact (measurable_pi_apply (⟨s, hst⟩ : Set.Iic t)).comp h1

/-- The stopped path is `𝓕⁰_t`-measurable. -/
theorem measurable_stopPath_pathSigma (t : ℝ≥0) :
    @Measurable _ _ (pathSigma d t) _ (stopPath (d := d) t) := by
  let _ : MeasurableSpace (BrownianPath d) := pathSigma d t
  exact ContinuousMap.measurable_iff_eval.mpr fun s => measurable_eval_pathSigma (min_le_right s t)

/-- **A Borel functional that depends only on `ω|[0,t]` is `𝓕⁰_t`-measurable.** -/
theorem measurable_pathSigma_of_stop {β : Type*} [MeasurableSpace β] {t : ℝ≥0} {F : BrownianPath d → β}
    (hF : Measurable F) (h : ∀ ω, F (stopPath t ω) = F ω) : Measurable[pathSigma d t] F := by
  have : F = F ∘ stopPath t := funext fun ω => (h ω).symm
  rw [this]
  exact hF.comp (measurable_stopPath_pathSigma t)

theorem pathSigma_le (t : ℝ≥0) : pathSigma d t ≤ (inferInstance : MeasurableSpace (BrownianPath d)) := by
  refine (measurable_iff_comap_le).mp ?_
  exact measurable_pi_iff.mpr fun u => (continuous_eval_const (u : ℝ≥0)).measurable

theorem pathSigma_mono {s t : ℝ≥0} (hst : s ≤ t) : pathSigma d s ≤ pathSigma d t := by
  refine (@measurable_iff_comap_le _ _ (pathSigma d t) _ _).mp ?_
  exact @measurable_pi_iff _ _ _ (pathSigma d t) _ _ |>.mpr fun u =>
    measurable_eval_pathSigma ((u.2 : (u : ℝ≥0) ≤ s).trans hst)

theorem pathSigma_le_pathSigmaPlus (t : ℝ≥0) : pathSigma d t ≤ pathSigmaPlus d t :=
  le_iInf₂ fun _ hu => pathSigma_mono (le_of_lt hu)

theorem pathSigmaPlus_le_pathSigma {t u : ℝ≥0} (htu : t < u) : pathSigmaPlus d t ≤ pathSigma d u :=
  iInf₂_le u htu

theorem pathSigmaPlus_mono {s t : ℝ≥0} (hst : s ≤ t) : pathSigmaPlus d s ≤ pathSigmaPlus d t :=
  le_iInf₂ fun u hu => iInf₂_le u (lt_of_le_of_lt hst hu)

theorem pathSigmaPlus_le (t : ℝ≥0) : pathSigmaPlus d t ≤ (inferInstance : MeasurableSpace (BrownianPath d)) :=
  (pathSigmaPlus_le_pathSigma (lt_add_one t)).trans (pathSigma_le _)

/-- The right-continuous filtration `(𝓕⁺_t)` as a Mathlib filtration. -/
def plusFiltration (d : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (BrownianPath d)) where
  seq := pathSigmaPlus d
  mono' := fun _ _ h => pathSigmaPlus_mono h
  le' := pathSigmaPlus_le

theorem plusFiltration_apply (t : ℝ≥0) : plusFiltration d t = pathSigmaPlus d t := rfl

end LBMHigherDim.PCAF
