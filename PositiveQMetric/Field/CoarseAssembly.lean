import PositiveQMetric.Field.WhiteNoise
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Assembling smooth coordinate derivatives

This deterministic finite dimensional lemma is used for the continuous versions of all
coordinate derivatives of the coarse white-noise field.  It does not require a separate
multilinearity assumption on the array of coordinate derivatives.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace PositiveQMetric

private theorem hasFDerivAt_of_continuous_pi_partials (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (g : Fin d → (Fin d → ℝ) → ℝ)
    (hg : ∀ i, Continuous (g i))
    (hD : ∀ i x, HasDerivAt (fun t => f (Function.update x i t)) (g i x) (x i))
    (x : Fin d → ℝ) :
    HasFDerivAt f (∑ i, g i x • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
  induction d with
  | zero =>
    simpa using hasFDerivAt_of_subsingleton (𝕜 := ℝ) f x
  | succ d ih =>
    let e : (ℝ × (Fin d → ℝ)) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
      (Fin.consLinearEquiv ℝ (fun _ : Fin (d + 1) => ℝ)).toContinuousLinearEquiv
    let f₁ : ℝ → (Fin d → ℝ) → ℝ →L[ℝ] ℝ :=
      fun a b => g 0 (Fin.cons a b) • ContinuousLinearMap.id ℝ ℝ
    let f₂ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ :=
      fun a b => ∑ i, g i.succ (Fin.cons a b) • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)
    have h₁ : ∀ a b, HasFDerivAt (fun t => f (Fin.cons t b)) (f₁ a b) a := by
      intro a b
      apply hasFDerivAt_iff_hasDerivAt.mpr
      have heq : (fun t => f (Function.update (Fin.cons a b) 0 t)) =
          (fun t => f (Fin.cons t b)) := by
        ext t
        congr 1
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.update, Fin.cons]
      simpa [heq, f₁, Fin.cons] using hD 0 (Fin.cons a b)
    have h₂ : ∀ a b, HasFDerivAt (fun z => f (Fin.cons a z)) (f₂ a b) b := by
      intro a b
      apply ih (fun z => f (Fin.cons a z)) (fun i z => g i.succ (Fin.cons a z))
      · intro i
        exact (hg i.succ).comp (continuous_const.finCons continuous_id)
      · intro i z
        have heq : (fun t => f (Function.update (Fin.cons a z) i.succ t)) =
            (fun t => f (Fin.cons a (Function.update z i t))) := by
          ext t
          congr 1
          ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · have hz : (0 : Fin (d + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
            simp [Function.update, Fin.cons, hz]
          · simp [Function.update, Fin.cons]
        simpa only [heq, Fin.cons_succ] using hD i.succ (Fin.cons a z)
    have hc₁ : Continuous (Function.uncurry f₁) := by
      exact ((hg 0).comp (continuous_fst.finCons continuous_snd)).smul continuous_const
    have hc₂ : Continuous (Function.uncurry f₂) := by
      apply continuous_finsetSum
      intro i hi
      exact ((hg i.succ).comp (continuous_fst.finCons continuous_snd)).smul continuous_const
    have h := (hasStrictFDerivAt_uncurry_coprod (f := fun a b => f (Fin.cons a b)) (f₁ := f₁) (f₂ := f₂)
      (Filter.Eventually.of_forall fun p => h₁ p.1 p.2)
      (Filter.Eventually.of_forall fun p => h₂ p.1 p.2)
      hc₁.continuousAt hc₂.continuousAt).hasFDerivAt.comp x (e.symm.hasFDerivAt)
    have hfun : ((↿fun a b => f (Fin.cons a b)) ∘ e.symm) = f := by
      ext y
      exact congrArg f (e.apply_symm_apply y)
    have hlin : (↿f₁ (e.symm x)).coprod (↿f₂ (e.symm x)) ∘L
        e.symm.toContinuousLinearMap =
        ∑ i, g i x • (ContinuousLinearMap.proj i : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) := by
      ext y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply]
      dsimp only [f₁, f₂, Function.HasUncurry.uncurry, Function.hasUncurryInduction,
        Function.hasUncurryBase]
      simp [e, Fin.sum_univ_succ, Fin.tail]
    simpa only [hfun, hlin] using h

/-- A continuous family of all coordinate derivatives determines a smooth function.
The directional derivatives are stated at zero, matching the stochastic difference quotients. -/
theorem contDiff_of_continuous_coordinate_derivatives {d : ℕ}
    (F : (n : ℕ) → (Fin n → Fin d) → Space d → ℝ)
    (hC : ∀ n v, Continuous (F n v))
    (hD : ∀ n v i x,
      HasDerivAt (fun t : ℝ => F n v (x + t • WithLp.toLp 2 (Pi.single i (1 : ℝ))))
        (F (n + 1) (Fin.cons i v) x) 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F 0 Fin.elim0) := by
  let e : Space d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let G : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℝ :=
    fun n v x => F n v (e.symm x)
  have hGC : ∀ n v, Continuous (G n v) :=
    fun n v => (hC n v).comp e.symm.continuous
  have hGD : ∀ n v i x,
      HasDerivAt (fun t => G n v (Function.update x i t))
        (G (n + 1) (Fin.cons i v) x) (x i) := by
    intro n v i x
    have h := (hD n v i (e.symm x)).comp_of_eq (x i)
      ((hasDerivAt_id (x i)).sub_const (x i)) (by simp)
    have heq : (fun t => F n v (e.symm x + (t - x i) •
        WithLp.toLp 2 (Pi.single i (1 : ℝ)))) =
        (fun t => G n v (Function.update x i t)) := by
      ext t
      congr 1
      ext j
      by_cases hij : j = i
      · subst j
        simp [e, Function.update]
      · simp [e, Function.update, hij]
    dsimp only [Function.comp_def, id] at h
    rw [heq] at h
    simpa only [mul_one, G] using h
  have hGF : ∀ n v x,
      HasFDerivAt (G n v)
        (∑ i, G (n + 1) (Fin.cons i v) x •
          (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
    intro n v x
    exact hasFDerivAt_of_continuous_pi_partials d (G n v)
      (fun i => G (n + 1) (Fin.cons i v))
      (fun i => hGC (n + 1) (Fin.cons i v)) (hGD n v) x
  have hSmooth : ∀ m : ℕ, ∀ n v, ContDiff ℝ m (G n v) := by
    intro m
    induction m with
    | zero => exact fun n v => contDiff_zero.mpr (hGC n v)
    | succ m ih =>
      intro n v
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp]
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨fun x => (hGF n v x).differentiableAt, ?_, fun y => ?_⟩
      · simp
      · have heq : (fun x => fderiv ℝ (G n v) x y) =
            (fun x => ∑ i, G (n + 1) (Fin.cons i v) x * y i) := by
          ext x
          rw [(hGF n v x).fderiv]
          simp
        rw [heq]
        apply ContDiff.sum
        intro i hi
        exact (ih (n + 1) (Fin.cons i v)).mul contDiff_const
  have htop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G 0 Fin.elim0) :=
    contDiff_infty.mpr (fun m => hSmooth m 0 Fin.elim0)
  simpa only [G, Function.comp_def, e.symm_apply_apply] using htop.comp e.contDiff

end PositiveQMetric
