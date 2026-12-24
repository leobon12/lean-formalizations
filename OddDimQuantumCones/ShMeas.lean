import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import LQGMetric.Prob.PolishContinuousMap

/-!
# Measurability of the set of `C^{j,1-}` paths and of the top derivative

The primitive `(c, g) ↦ c + ∫_0^· g` is a measurable injection between standard Borel spaces, hence a measurable embedding
(Lusin–Souslin). The set `good (j+1)` is the image of `ℝ × good j`, and `iteratedDeriv (j+1)` is `iteratedDeriv j` of the
second coordinate of the inverse. This is what lets the regularity in Theorem 7.1 pass from the moving average to the field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Sh

instance polish_path : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _

/-- Locally `α`-Hölder for every `α ∈ (0, 1)`. -/
def HolderPath (g : ℝ → ℝ) : Prop :=
  ∀ α ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |g s - g t| ≤ C * |s - t| ^ α

/-- A countable description of `HolderPath`. -/
lemma holderPath_iff (g : ℝ → ℝ) : HolderPath g ↔ ∀ n k : ℕ, ∃ C : ℕ, ∀ s ∈ Icc (-(k : ℝ)) k, ∀ t ∈ Icc (-(k : ℝ)) k,
    |g s - g t| ≤ C * |s - t| ^ (1 - 1 / ((n : ℝ) + 2)) := by
  constructor
  · intro h n k
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h2]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨C, hC⟩ := h (1 - 1 / ((n : ℝ) + 2)) ⟨by linarith, by linarith [one_div_pos.2 h2]⟩ k
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact ⟨N, fun s hs t ht => (hC s hs t ht).trans
      (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (abs_nonneg _) _))⟩
  · intro h α hα T
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - α))
    obtain ⟨k, hk⟩ := exists_nat_ge T
    obtain ⟨C, hC⟩ := h n k
    have h1α : 0 < 1 - α := by linarith [hα.2]
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hβ : 1 / ((n : ℝ) + 2) ≤ 1 - α := by
      rw [div_le_iff₀ h2]
      rw [div_lt_iff₀ h1α] at hn
      nlinarith
    set β := 1 - 1 / ((n : ℝ) + 2) with hβd
    refine ⟨C * (2 * k) ^ (β - α), fun s hs t ht => ?_⟩
    have hsk : s ∈ Icc (-(k : ℝ)) k := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have htk : t ∈ Icc (-(k : ℝ)) k := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (hC s hsk t htk).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases (abs_nonneg (s - t)).eq_or_lt with h0 | h0
    · have hβ0 : β ≠ 0 := by have := hα.1; intro hh; linarith
      rw [← h0, Real.zero_rpow hβ0]
      positivity
    · have e : |s - t| ^ β = |s - t| ^ (β - α) * |s - t| ^ α := by
        rw [← Real.rpow_add h0]; ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le ?_ (by linarith)) (Real.rpow_nonneg h0.le _)
      rw [abs_le]; constructor <;> linarith [hsk.1, hsk.2, htk.1, htk.2]

lemma measurableSet_holderPath : MeasurableSet {g : C(ℝ, ℝ) | HolderPath g} := by
  have e : {g : C(ℝ, ℝ) | HolderPath g} = ⋂ (n : ℕ) (k : ℕ), ⋃ C : ℕ, ⋂ (s : ℝ) (_ : s ∈ Icc (-(k : ℝ)) k) (t : ℝ)
      (_ : t ∈ Icc (-(k : ℝ)) k), {g : C(ℝ, ℝ) | |g s - g t| ≤ C * |s - t| ^ (1 - 1 / ((n : ℝ) + 2))} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact holderPath_iff g
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun C => IsClosed.measurableSet ?_
  refine isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_eval_const s).sub (continuous_eval_const t)).abs continuous_const

/-- The primitive with prescribed value at `0`. -/
noncomputable def prim (p : ℝ × C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => p.1 + ∫ u in (0 : ℝ)..t, p.2 u,
    continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => p.2.continuous.intervalIntegrable _ _) 0)⟩

lemma prim_apply (p : ℝ × C(ℝ, ℝ)) (t : ℝ) : prim p t = p.1 + ∫ u in (0 : ℝ)..t, p.2 u := rfl

lemma hasDerivAt_prim (p : ℝ × C(ℝ, ℝ)) (t : ℝ) : HasDerivAt (prim p) (p.2 t) t :=
  (intervalIntegral.integral_hasDerivAt_right (p.2.continuous.intervalIntegrable _ _)
    (p.2.continuous.stronglyMeasurableAtFilter _ _) p.2.continuous.continuousAt).const_add p.1

lemma deriv_prim (p : ℝ × C(ℝ, ℝ)) : deriv (prim p) = p.2 := funext fun t => (hasDerivAt_prim p t).deriv

lemma prim_injective : Function.Injective prim := by
  intro p q h
  refine Prod.ext ?_ ?_
  · have := DFunLike.congr_fun h 0
    simpa [prim_apply] using this
  · refine DFunLike.coe_injective ?_
    rw [← deriv_prim p, ← deriv_prim q, h]

lemma measurable_primitive {X : Type*} [MeasurableSpace X] {g : X × ℝ → ℝ} (hg : Measurable g) (r : ℝ) :
    Measurable fun x => ∫ v in (0 : ℝ)..r, g (x, v) := by
  unfold intervalIntegral
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 r))).measurable.sub
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc r 0))).measurable

lemma measurable_prim : Measurable prim := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have he : Measurable fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := ContinuousEval.continuous_eval.measurable
  have hg : Measurable fun q : (ℝ × C(ℝ, ℝ)) × ℝ => q.1.2 q.2 := by
    have h := he.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd :
      Measurable fun q : (ℝ × C(ℝ, ℝ)) × ℝ => (q.1.2, q.2))
    simpa only [Function.comp_def] using h
  exact measurable_fst.add (measurable_primitive hg t)

lemma measurableEmbedding_prim : MeasurableEmbedding prim := measurable_prim.measurableEmbedding prim_injective

/-- The paths of class `C^j` whose `j`-th derivative is locally `α`-Hölder for every `α < 1`. -/
def good (j : ℕ) : Set C(ℝ, ℝ) := {f | ContDiff ℝ (j : WithTop ℕ∞) f ∧ HolderPath (iteratedDeriv j f)}

lemma contDiff_prim (j : ℕ) (p : ℝ × C(ℝ, ℝ)) :
    ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (prim p) ↔ ContDiff ℝ (j : WithTop ℕ∞) p.2 := by
  have hd : Differentiable ℝ (prim p) := fun t => (hasDerivAt_prim p t).differentiableAt
  push_cast
  rw [contDiff_succ_iff_deriv, deriv_prim]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨hd, by simp, h⟩

lemma iteratedDeriv_prim (j : ℕ) (p : ℝ × C(ℝ, ℝ)) : iteratedDeriv (j + 1) (prim p) = iteratedDeriv j p.2 := by
  rw [iteratedDeriv_succ', deriv_prim]

lemma prim_mem_good (j : ℕ) (p : ℝ × C(ℝ, ℝ)) : prim p ∈ good (j + 1) ↔ p.2 ∈ good j := by
  simp only [good, mem_ofPred_eq, contDiff_prim, iteratedDeriv_prim]

/-- Every `C¹` path is a primitive. -/
lemma mem_range_prim {j : ℕ} {f : C(ℝ, ℝ)} (hf : f ∈ good (j + 1)) : f ∈ range prim := by
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by push_cast; exact le_add_self)
  have hc : Continuous (deriv f) := hf1.continuous_deriv le_rfl
  refine ⟨(f 0, ⟨deriv f, hc⟩), ?_⟩
  ext t
  rw [prim_apply]
  have := intervalIntegral.integral_deriv_eq_sub (f := f) (a := 0) (b := t)
    (fun x _ => (hf1.differentiable one_ne_zero) x) (hc.intervalIntegrable _ _)
  simp only [ContinuousMap.coe_mk]
  rw [this]; ring

/-- The set of these paths is measurable. -/
theorem measurableSet_good (j : ℕ) : MeasurableSet (good j) := by
  induction j with
  | zero =>
    have : good 0 = {g : C(ℝ, ℝ) | HolderPath g} := by
      ext f
      simp only [good, mem_ofPred_eq, iteratedDeriv_zero, Nat.cast_zero, contDiff_zero, f.continuous, true_and]
    rw [this]; exact measurableSet_holderPath
  | succ j ih =>
    have : good (j + 1) = prim '' (Prod.snd ⁻¹' good j) := by
      ext f
      constructor
      · intro hf
        obtain ⟨p, rfl⟩ := mem_range_prim hf
        exact ⟨p, (prim_mem_good j p).1 hf, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact (prim_mem_good j p).2 hp
    rw [this]
    exact measurableEmbedding_prim.measurableSet_image' (measurable_snd ih)

/-- The `j`-th derivative at a fixed time is a measurable function on this set. -/
theorem measurable_topDerivEval (j : ℕ) (s : ℝ) :
    Measurable ((good j).indicator fun f : C(ℝ, ℝ) => iteratedDeriv j f s) := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (continuous_eval_const s).measurable.indicator (measurableSet_good 0)
  | succ j ih =>
    have e : (good (j + 1)).indicator (fun f : C(ℝ, ℝ) => iteratedDeriv (j + 1) f s) =
        Function.extend prim (fun p => (good j).indicator (fun f : C(ℝ, ℝ) => iteratedDeriv j f s) p.2) 0 := by
      funext f
      by_cases hf : f ∈ range prim
      · obtain ⟨p, rfl⟩ := hf
        rw [prim_injective.extend_apply]
        by_cases hp : p.2 ∈ good j
        · rw [indicator_of_mem ((prim_mem_good j p).2 hp), indicator_of_mem hp, iteratedDeriv_prim]
        · rw [indicator_of_notMem (mt (prim_mem_good j p).1 hp), indicator_of_notMem hp]
      · rw [Function.extend_apply' _ _ _ hf, indicator_of_notMem (fun h => hf (mem_range_prim h))]
        rfl
    rw [e]
    exact measurableEmbedding_prim.measurable_extend (ih.comp measurable_snd) measurable_zero

/-- `measurableSet_good` for `j = m - 1`, written out. -/
theorem measurableSet_holderCm (m : ℕ) : MeasurableSet {f : C(ℝ, ℝ) |
    ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) f ∧ ∀ α ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |iteratedDeriv (m - 1) f s - iteratedDeriv (m - 1) f t| ≤ C * |s - t| ^ α} := measurableSet_good (m - 1)

end OddDimQuantumCones.Sh
