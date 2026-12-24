import OddDimQuantumCones.Frozen.IsWienerIntegral
import GMCTilings.Field.Moments
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The Wiener isometry `L²(ℝ) → L²(P)` of a two-sided Brownian motion

`stepFn x = 1_{(0,x]} − 1_{(x,0]}` is the function whose Wiener integral is `B_x − B_0 = B_x`. The map `stepFn x ↦ B_x` is an
isometry on the span of the `stepFn x`, which is dense in `L²(ℝ)`; `wienerL2` is its continuous extension.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OddDimQuantumCones.Wi

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

/-- The copy of the definition of Brownian motion used in the main statements is the one of `GMCTilings`. -/
lemma toGMC (h : LBMHigherDim.Copy.IsBMPath B P) : GMCTilings.IsBMPath B P :=
  ⟨h.measurable, h.gaussian, h.centered, h.zero, h.covariance_eq⟩

lemma ofGMC (h : GMCTilings.IsBMPath B P) : LBMHigherDim.Copy.IsBMPath B P :=
  ⟨h.measurable, h.gaussian, h.centered, h.zero, h.covariance_eq⟩

/-- `1_{(0,x]} − 1_{(x,0]}`. -/
def stepFn (x s : ℝ) : ℝ := (Ioc 0 x).indicator (fun _ => (1 : ℝ)) s - (Ioc x 0).indicator (fun _ => (1 : ℝ)) s

lemma stepFn_zero (s : ℝ) : stepFn 0 s = 0 := by simp [stepFn]

lemma stepFn_sub_of_le {a b : ℝ} (h : a ≤ b) (s : ℝ) :
    stepFn b s - stepFn a s = (Ioc a b).indicator (fun _ => (1 : ℝ)) s := by
  simp only [stepFn, indicator_apply, mem_Ioc]
  split_ifs <;> first | (exfalso; grind) | norm_num

lemma measurable_stepFn_uncurry : Measurable fun p : ℝ × ℝ => stepFn p.1 p.2 := by
  unfold stepFn
  refine Measurable.sub ?_ ?_
  · have : (fun p : ℝ × ℝ => (Ioc 0 p.1).indicator (fun _ => (1 : ℝ)) p.2) =
        {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator fun _ => 1 := by
      ext p; simp [indicator_apply]
    rw [this]
    exact measurable_const.indicator ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
  · have : (fun p : ℝ × ℝ => (Ioc p.1 0).indicator (fun _ => (1 : ℝ)) p.2) =
        {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ 0}.indicator fun _ => 1 := by
      ext p; simp [indicator_apply]
    rw [this]
    exact measurable_const.indicator ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

lemma memLp_Ioc (a b c : ℝ) : MemLp ((Ioc a b).indicator fun _ => c) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioc c (Or.inr (by simp))

lemma memLp_stepFn (x : ℝ) : MemLp (stepFn x) 2 volume := (memLp_Ioc 0 x 1).sub (memLp_Ioc x 0 1)

/-- `stepFn x` as a vector of `L²(ℝ)`. -/
def stepL (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) := (memLp_stepFn x).toLp

/-- `B_x` as a vector of `L²(P)`. -/
def bmL (hB : GMCTilings.IsBMPath B P) (x : ℝ) : Lp ℝ 2 P := (hB.memLp_eval x).toLp

lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]; simp [sq]

lemma toLp_eq_zero_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ)
    (h : f =ᵐ[μ] 0) : hf.toLp = 0 := (MemLp.toLp_congr hf MemLp.zero h).trans (MemLp.toLp_zero _)

lemma norm_stepL_sub_sq (x y : ℝ) : ‖stepL x - stepL y‖ ^ 2 = |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [norm_sub_rev, this y x (le_of_not_ge h), abs_sub_comm]
  unfold stepL
  rw [← MemLp.toLp_sub, norm_toLp_sq, abs_of_nonneg (sub_nonneg.2 h)]
  have : (fun s => (stepFn x - stepFn y) s ^ 2) = (Ioc y x).indicator fun _ => (1 : ℝ) := by
    ext s
    rw [Pi.sub_apply, stepFn_sub_of_le h]
    by_cases hs : s ∈ Ioc y x <;> simp [hs]
  rw [this, integral_indicator_const _ measurableSet_Ioc]
  simp [h]

lemma stepL_zero : stepL 0 = 0 := toLp_eq_zero_of_ae _ (ae_of_all _ stepFn_zero)

lemma norm_bmL_sub_sq (hB : GMCTilings.IsBMPath B P) (x y : ℝ) : ‖bmL hB x - bmL hB y‖ ^ 2 = |x - y| := by
  unfold bmL
  rw [← MemLp.toLp_sub, norm_toLp_sq, ← hB.integral_incr_sq x y]
  rfl

lemma bmL_zero (hB : GMCTilings.IsBMPath B P) : bmL hB 0 = 0 := toLp_eq_zero_of_ae _ hB.zero

lemma inner_bmL (hB : GMCTilings.IsBMPath B P) (x y : ℝ) :
    inner ℝ (bmL hB x) (bmL hB y) = inner ℝ (stepL x) (stepL y) := by
  have e1 := norm_bmL_sub_sq hB x y
  have e2 := norm_stepL_sub_sq x y
  have a1 := norm_bmL_sub_sq hB x 0
  have a2 := norm_stepL_sub_sq x 0
  have b1 := norm_bmL_sub_sq hB y 0
  have b2 := norm_stepL_sub_sq y 0
  rw [bmL_zero, sub_zero] at a1 b1
  rw [stepL_zero, sub_zero] at a2 b2
  rw [norm_sub_sq_real] at e1 e2
  linarith

/-- Finite combinations of the `stepFn x`. -/
def stepComb : (ℝ →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) := Finsupp.linearCombination ℝ stepL

/-- Finite combinations of the `B_x`. -/
def bmComb (hB : GMCTilings.IsBMPath B P) : (ℝ →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P := Finsupp.linearCombination ℝ (bmL hB)

lemma norm_bmComb (hB : GMCTilings.IsBMPath B P) (c : ℝ →₀ ℝ) : ‖bmComb hB c‖ = ‖stepComb c‖ := by
  have h : ‖bmComb hB c‖ ^ 2 = ‖stepComb c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [bmComb, stepComb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, inner_bmL]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma eq_zero_of_orthogonal (g : Lp ℝ 2 (volume : Measure ℝ)) (h : ∀ x, inner ℝ (stepL x) g = 0) : g = 0 := by
  have hloc : LocallyIntegrable g volume := (Lp.memLp g).locallyIntegrable one_le_two
  have hI : ∀ a b : ℝ, a ≤ b → ∫ s in a..b, g s = 0 := by
    intro a b hab
    have h1 : inner ℝ (stepL b - stepL a) g = 0 := by rw [inner_sub_left, h, h, sub_zero]
    rw [L2.inner_def] at h1
    rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc, ← h1]
    refine integral_congr_ae ?_
    have e : stepL b - stepL a = ((memLp_stepFn b).sub (memLp_stepFn a)).toLp := (MemLp.toLp_sub _ _).symm
    filter_upwards [((memLp_stepFn b).sub (memLp_stepFn a)).coeFn_toLp] with s hs
    rw [e, hs, Pi.sub_apply, stepFn_sub_of_le hab]
    by_cases hs' : s ∈ Ioc a b <;> simp [hs']
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
  have h2 := hx (x - 1)
  have h3 : HasDerivAt (fun y => ∫ s in (x - 1)..y, g s) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show x - 1 < x by linarith)] with y hy using hI _ _ (le_of_lt hy)
  exact h2.unique h3

lemma denseRange_stepComb : DenseRange stepComb := by
  have hd : (LinearMap.range stepComb).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    refine eq_zero_of_orthogonal g fun x => ?_
    refine (Submodule.mem_orthogonal _ g).1 hg _ ⟨Finsupp.single x 1, ?_⟩
    simp [stepComb]
  have := (Submodule.dense_iff_topologicalClosure_eq_top).2 hd
  rwa [LinearMap.coe_range] at this

/-- **The Wiener isometry** `f ↦ ∫ f dB` from `L²(ℝ)` to `L²(P)`. -/
def wienerL2 (hB : GMCTilings.IsBMPath B P) : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (bmComb hB).extendOfIsometry denseRange_stepComb (norm_bmComb hB)

lemma wienerL2_stepL (hB : GMCTilings.IsBMPath B P) (x : ℝ) : wienerL2 hB (stepL x) = bmL hB x := by
  have := (bmComb hB).extendOfIsometry_eq denseRange_stepComb (norm_bmComb hB) (Finsupp.single x 1)
  simpa [stepComb, bmComb, wienerL2] using this

end OddDimQuantumCones.Wi
