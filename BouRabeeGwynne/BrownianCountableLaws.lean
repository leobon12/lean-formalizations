import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Tactic.FunProp
import Lean.Elab.Tactic.Omega

/-!
# Actual Brownian laws at countably many prescribed times

The finite Gaussian laws are disintegrated into history-dependent kernels and
assembled by Ionescu--Tulcea. This constructs the countable law directly; it
does not assume a projective-limit or continuous-modification theorem.
-/

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped NNReal

namespace BouRabeeGwynne.BrownianCountable

abbrev History (n : ℕ) := Finset.Iic n → ℝ

def splitHistory (n : ℕ) (x : History (n + 1)) : History n × ℝ :=
  (frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) (Nat.le_succ n) x,
    x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)

def appendHistory (n : ℕ) (p : History n × ℝ) : History (n + 1) :=
  fun i ↦ if h : (i : ℕ) ≤ n then p.1 ⟨i, Finset.mem_Iic.mpr h⟩ else p.2

lemma measurable_splitHistory (n : ℕ) : Measurable (splitHistory n) := by
  unfold splitHistory
  exact (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ ℝ) (Nat.le_succ n)).prodMk
    (measurable_pi_apply _)

lemma measurable_appendHistory (n : ℕ) : Measurable (appendHistory n) := by
  apply measurable_pi_lambda
  intro i
  unfold appendHistory
  split_ifs <;> fun_prop

lemma append_splitHistory (n : ℕ) (x : History (n + 1)) :
    appendHistory n (splitHistory n x) = x := by
  funext i
  by_cases hi : (i : ℕ) ≤ n
  · simp [appendHistory, splitHistory, hi, frestrictLe₂]
  · have heq : (i : ℕ) = n + 1 := by
      have := Finset.mem_Iic.mp i.2
      omega
    simp only [appendHistory, dif_neg hi, splitHistory]
    exact congrArg x (Subtype.ext heq.symm)

lemma append_split_restrict (n : ℕ) (x : ℕ → ℝ) :
    appendHistory n (frestrictLe n x, x (n + 1)) = frestrictLe (n + 1) x := by
  exact append_splitHistory n (frestrictLe (n + 1) x)

noncomputable def prefixTimes (t : ℕ → ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Finset.Iic n).image t

def prefixValues (t : ℕ → ℝ≥0) (n : ℕ) (x : prefixTimes t n → ℝ) : History n :=
  fun i ↦ x ⟨t i, Finset.mem_image_of_mem t i.2⟩

lemma measurable_prefixValues (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (prefixValues t n) := by
  unfold prefixValues
  fun_prop

/-- The actual Gaussian distribution of the first `n + 1` chosen time values.
Repeated times are allowed and produce the corresponding degenerate law. -/
noncomputable def prefixLaw (t : ℕ → ℝ≥0) (n : ℕ) : Measure (History n) :=
  (BrownianReal.projectiveFamily (prefixTimes t n)).map (prefixValues t n)

instance prefixLaw_isProbabilityMeasure (t : ℕ → ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (prefixLaw t n) := by
  unfold prefixLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_prefixValues t n).aemeasurable).mpr inferInstance

lemma prefixTimes_mono (t : ℕ → ℝ≥0) {a b : ℕ} (hab : a ≤ b) :
    prefixTimes t a ⊆ prefixTimes t b :=
  Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hab)

/-- Consistency is proved from the actual finite Gaussian projective family. -/
lemma prefixLaw_map_restrict (t : ℕ → ℝ≥0) {a b : ℕ} (hab : a ≤ b) :
    (prefixLaw t b).map (frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) hab) = prefixLaw t a := by
  have hsub := prefixTimes_mono t hab
  have hfun : frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) hab ∘ prefixValues t b =
      prefixValues t a ∘ Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ) hsub := by
    rfl
  rw [prefixLaw, Measure.map_map (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ ℝ) hab)
    (measurable_prefixValues t b), hfun,
    ← Measure.map_map (measurable_prefixValues t a)
      (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 ↦ ℝ) hsub),
    (BrownianReal.measurePreserving_restrict_projectiveFamily hsub).map_eq]
  rfl

noncomputable def jointLaw (t : ℕ → ℝ≥0) (n : ℕ) : Measure (History n × ℝ) :=
  (prefixLaw t (n + 1)).map (splitHistory n)

instance jointLaw_isProbabilityMeasure (t : ℕ → ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (jointLaw t n) := by
  unfold jointLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_splitHistory n).aemeasurable).mpr inferInstance

lemma jointLaw_fst (t : ℕ → ℝ≥0) (n : ℕ) :
    (jointLaw t n).fst = prefixLaw t n := by
  rw [Measure.fst, jointLaw, Measure.map_map measurable_fst (measurable_splitHistory n)]
  exact prefixLaw_map_restrict t (Nat.le_succ n)

/-- Actual conditional next-coordinate distribution obtained by disintegration. -/
noncomputable def nextKernel (t : ℕ → ℝ≥0) (n : ℕ) : Kernel (History n) ℝ :=
  (jointLaw t n).condKernel

instance nextKernel_isMarkovKernel (t : ℕ → ℝ≥0) (n : ℕ) :
    IsMarkovKernel (nextKernel t n) := by
  unfold nextKernel
  infer_instance

lemma prefixLaw_compProd_nextKernel (t : ℕ → ℝ≥0) (n : ℕ) :
    prefixLaw t n ⊗ₘ nextKernel t n = jointLaw t n := by
  rw [← jointLaw_fst t n, nextKernel, Measure.disintegrate]

noncomputable def initialLaw (t : ℕ → ℝ≥0) : Measure ℝ :=
  (prefixLaw t 0).map (fun x ↦ x ⟨0, by simp⟩)

instance initialLaw_isProbabilityMeasure (t : ℕ → ℝ≥0) :
    IsProbabilityMeasure (initialLaw t) := by
  unfold initialLaw
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pi_apply (⟨0, by simp⟩ : Finset.Iic 0)).aemeasurable)).mpr inferInstance

/-- The countable Brownian Gaussian law is an actual Ionescu--Tulcea measure. -/
noncomputable def law (t : ℕ → ℝ≥0) : Measure (ℕ → ℝ) :=
  Kernel.trajMeasure (initialLaw t) (nextKernel t)

instance law_isProbabilityMeasure (t : ℕ → ℝ≥0) : IsProbabilityMeasure (law t) := by
  unfold law
  infer_instance

/-- Every initial finite marginal of the constructed law is the prescribed
Brownian Gaussian law. Thus the kernels above introduce no extra law assumptions. -/
theorem law_map_prefix (t : ℕ → ℝ≥0) (n : ℕ) :
    (law t).map (frestrictLe n) = prefixLaw t n := by
  induction n with
  | zero =>
    rw [law, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp, initialLaw,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm ∘
        (fun x : History 0 ↦ x ⟨0, by simp⟩)) = id := by
      funext x i
      change x default = x i
      exact congrArg x (Subsingleton.elim _ _)
    rw [hid, Measure.map_id]
  | succ n ih =>
    have hpair : (law t).map (fun x ↦ (frestrictLe n x, x (n + 1))) =
        jointLaw t n := by
      change (Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (initialLaw t) (nextKernel t)).map
        (fun x ↦ (frestrictLe n x, x (n + 1))) = _
      rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      change (law t).map (frestrictLe n) ⊗ₘ nextKernel t n = _
      rw [ih]
      exact prefixLaw_compProd_nextKernel t n
    have happ := congrArg (fun μ : Measure (History n × ℝ) ↦
      μ.map (appendHistory n)) hpair
    rw [Measure.map_map (measurable_appendHistory n) (by fun_prop), jointLaw,
      Measure.map_map (measurable_appendHistory n) (measurable_splitHistory n)] at happ
    simpa only [Function.comp_def, append_split_restrict, append_splitHistory,
      Measure.map_id'] using happ

end BouRabeeGwynne.BrownianCountable
