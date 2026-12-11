import ParameterizedWalk.Brownian.ExitTimes

/-!
# The Laplace transform of the exit time of a ball (Paper Lemma 6.8)

The elementary bound replacing the Bessel formula (6.14) of the paper:

* `martingale_discount`: if `M` is a martingale, then so is `e^{-ct} M_t + c ∫_0^t e^{-cu} M_u du` (the stochastic integral
  `∫ e^{-cu} dM_u`, integrated by parts);
* `integral_exp_neg_mul_exit_eq`: the discounted Dynkin formula `E_x[e^{-c τ_U} f(B_{τ_U})] = f(x)` if `Δf = c f` near
  the closure of the bounded open set `U`;
* `laplacian_exp_inner`: `Δ e^{a·y} = |a|² e^{a·y}`;
* `integral_exp_neg_mul_pathExitTime_ball_le`: Paper Lemma 6.8, `E_x[e^{-λ T_r}] ≤ 2d e^{-r √(λ/d)}`;
* `integral_exp_neg_mul_pathExitTime_le_of_ball_subset`: the same bound for the exit time of every set containing the ball.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

section Abstract

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

/-- `c ∫_s^t e^{-cu} du = e^{-cs} - e^{-ct}`. -/
lemma mul_integral_exp_neg_mul (c s t : ℝ) :
    c * ∫ u in s..t, Real.exp (-c * u) = Real.exp (-c * s) - Real.exp (-c * t) := by
  rw [← intervalIntegral.integral_const_mul]
  have h : ∀ u ∈ uIcc s t, HasDerivAt (fun u : ℝ => -Real.exp (-c * u)) (c * Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) u := by simpa using (hasDerivAt_id u).const_mul (-c)
    have h3 := h1.exp.fun_neg
    have e : -(Real.exp (-c * u) * -c) = c * Real.exp (-c * u) := by ring
    rw [e] at h3
    exact h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · ring
  · exact (by fun_prop : Continuous fun u : ℝ => c * Real.exp (-c * u)).intervalIntegrable _ _

/-- **The discounted martingale.** If `M` is a martingale with continuous paths, bounded on bounded time intervals, then
`e^{-ct} M_t + c ∫_0^t e^{-cu} M_u du` is a martingale, for `c ≥ 0`. -/
theorem martingale_discount [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) (hc : ∀ ω, Continuous fun t => M t ω)
    (hb : BoundedOnBoundedTimes M) {c : ℝ} (hc0 : 0 ≤ c) :
    Martingale (fun (t : ℝ≥0) ω => Real.exp (-c * (t : ℝ)) * M t ω +
      c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t) 𝓕 P := by
  have hexp : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) := by fun_prop
  have hexple : ∀ u : ℝ≥0, Real.exp (-c * (u : ℝ)) ≤ 1 := fun u => by
    rw [Real.exp_le_one_iff]
    nlinarith [u.coe_nonneg]
  have hDa : StronglyAdapted 𝓕 fun (u : ℝ≥0) ω => Real.exp (-c * (u : ℝ)) * M u ω := fun u =>
    (hM.1 u).const_mul _
  have hDc : ∀ ω, Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω := fun ω => hexp.mul (hc ω)
  have hDb : BoundedOnBoundedTimes fun (u : ℝ≥0) ω => Real.exp (-c * (u : ℝ)) * M u ω := by
    intro T
    obtain ⟨C, hC⟩ := hb T
    refine ⟨C, fun t ht ω => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ |M t ω| := abs_nonneg _
    exact (mul_le_of_le_one_left h0 (hexple t)).trans (hC t ht ω)
  have hTa := stronglyAdapted_timeIntegral hDa hDc
  have hTb := hDb.timeIntegral
  have hIa : StronglyAdapted 𝓕 fun (t : ℝ≥0) ω =>
      Real.exp (-c * (t : ℝ)) * M t ω + c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t := fun t =>
    (hDa t).add ((hTa t).const_mul c)
  have hDi : ∀ t : ℝ≥0, Integrable (fun ω => Real.exp (-c * (t : ℝ)) * M t ω) P := integrable_of_bounded hDa hDb
  have hTi : ∀ t : ℝ≥0, Integrable (fun ω => timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t) P :=
    integrable_of_bounded hTa hTb
  refine martingale_of_setIntegral_eq hIa (fun t => (hDi t).add ((hTi t).const_mul c)) ?_
  intro s t hst A hA
  have hAm : MeasurableSet A := 𝓕.le s _ hA
  set a : ℝ := ∫ ω in A, M s ω ∂P with ha
  have hmart : ∀ u, s ≤ u → ∫ ω in A, M u ω ∂P = a := fun u hu => (hM.setIntegral_eq hu hA).symm
  obtain ⟨C, hC⟩ := hb t
  -- Fubini on `[s,t]`
  have hswap : ∫ ω in A, (timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t -
      timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) s) ∂P =
      (∫ u in (s : ℝ)..t, Real.exp (-c * u)) * a := by
    have h1 := integral_intervalIntegral_swap (ν := P.restrict A)
      (F := fun (u : ℝ) ω => Real.exp (-c * (u.toNNReal : ℝ)) * M u.toNNReal ω) (s := s) (t := t) (C := C)
      (fun u => ((hDa _).mono (𝓕.le _)).measurable) (fun ω => (hDc ω).comp continuous_real_toNNReal)
      (fun u hu ω => by
        rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)] at hu
        have hut : u.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1.le)]
          exact hu.2
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h0 : 0 ≤ |M u.toNNReal ω| := abs_nonneg _
        exact (mul_le_of_le_one_left h0 (hexple _)).trans (hC _ hut ω))
    have h2 : ∀ ω, timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t -
        timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) s =
        ∫ u in (s : ℝ)..t, Real.exp (-c * (u.toNNReal : ℝ)) * M u.toNNReal ω :=
      fun ω => timeIntegral_sub (hDc ω) s t
    simp_rw [h2]
    rw [h1, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu
    have hu0 : (0 : ℝ) ≤ u := s.coe_nonneg.trans hu.1
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
      exact hu.1
    rw [integral_const_mul, hmart _ hsu, Real.coe_toNNReal _ hu0]
  have hexpand : ∀ r : ℝ≥0, ∫ ω in A, (Real.exp (-c * (r : ℝ)) * M r ω +
      c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) r) ∂P =
      Real.exp (-c * (r : ℝ)) * ∫ ω in A, M r ω ∂P +
        c * ∫ ω in A, timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) r ∂P := by
    intro r
    rw [integral_add (hDi r).integrableOn ((hTi r).const_mul c).integrableOn, integral_const_mul, integral_const_mul]
  have hsub : ∫ ω in A, timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t ∂P -
      ∫ ω in A, timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) s ∂P =
      (∫ u in (s : ℝ)..t, Real.exp (-c * u)) * a := by
    rw [← hswap, integral_sub (hTi t).integrableOn (hTi s).integrableOn]
  rw [hexpand, hexpand, hmart t hst]
  have hk := mul_integral_exp_neg_mul c s t
  have : c * (∫ ω in A, timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) t ∂P -
      ∫ ω in A, timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * M u ω) s ∂P) =
      (Real.exp (-c * (s : ℝ)) - Real.exp (-c * (t : ℝ))) * a := by
    rw [hsub, ← hk]
    ring
  linear_combination this

end Abstract

section Exit

variable {d : ℕ}

/-- Integration by parts, pathwise: `e^{-ct} J(t) + c ∫_0^t e^{-cu} J(u) du = ∫_0^t e^{-cu} J'(u) du`, `J = ∫_0^· a`. -/
lemma exp_mul_timeIntegral_add {a : ℝ≥0 → ℝ} (ha : Continuous a) (c : ℝ) (t : ℝ≥0) :
    Real.exp (-c * (t : ℝ)) * timeIntegral a t +
        c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * timeIntegral a u) t =
      timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * a u) t := by
  have hexp : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) := by fun_prop
  have hG₁ : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * timeIntegral a u := hexp.mul (continuous_timeIntegral ha)
  have hG₂ : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * a u := hexp.mul ha
  have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ => Real.exp (-c * r) * ∫ s in (0 : ℝ)..r, a s.toNNReal)
      (-c * (Real.exp (-c * (u.toNNReal : ℝ)) * timeIntegral a u.toNNReal) +
        Real.exp (-c * (u.toNNReal : ℝ)) * a u.toNNReal) u := by
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) u := by simpa using (hasDerivAt_id u).const_mul (-c)
    have h2 := h1.exp.mul (hasDerivAt_primitive ha u)
    rw [Real.coe_toNNReal _ hu.1, timeIntegral_toNNReal hu.1]
    have e : Real.exp (-c * u) * -c * (∫ s in (0 : ℝ)..u, a s.toNNReal) + Real.exp (-c * u) * a u.toNNReal =
        -c * (Real.exp (-c * u) * ∫ s in (0 : ℝ)..u, a s.toNNReal) + Real.exp (-c * u) * a u.toNNReal := by ring
    rw [e] at h2
    exact h2
  have hint₁ := intervalIntegrable_comp_toNNReal hG₁ 0 t
  have hint₂ := intervalIntegrable_comp_toNNReal hG₂ 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hint₁.const_mul (-c)).add hint₂)
  rw [intervalIntegral.integral_add (hint₁.const_mul (-c)) hint₂, intervalIntegral.integral_const_mul] at h
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at h
  simp only [timeIntegral] at h ⊢
  linarith

/-- The discounted Dynkin process `e^{-ct} M_t + c ∫_0^t e^{-cu} M_u du` for `M` the Dynkin process of `φ`. -/
noncomputable def discountedDynkin (φ : Euc d → ℝ) (c : ℝ) (x : Euc d) (t : ℝ≥0) (ω : BrownianPath d) : ℝ :=
  Real.exp (-c * (t : ℝ)) * dynkinProcess φ x t ω +
    c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * dynkinProcess φ x u ω) t

/-- The pathwise formula: `discountedDynkin = e^{-ct} φ(B_t) - φ(x) + ∫_0^t e^{-cu} (c φ(B_u) - Δφ(B_u)) du`. -/
lemma discountedDynkin_eq {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (c : ℝ) (x : Euc d) (t : ℝ≥0) (ω : BrownianPath d) :
    discountedDynkin φ c x t ω = Real.exp (-c * (t : ℝ)) * φ (startAt x ω t) - φ x +
      timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * (c * φ (startAt x ω u) - Δ φ (startAt x ω u))) t := by
  have hexp : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) := by fun_prop
  have hB : Continuous fun u => φ (startAt x ω u) := continuous_comp_startAt hφ.continuous x ω
  have hL : Continuous fun u => Δ φ (startAt x ω u) := continuous_comp_startAt (continuous_laplacian hφ) x ω
  have hJ := continuous_timeIntegral hL
  have hparts := exp_mul_timeIntegral_add hL c t
  -- the constant `φ(x)`
  have hconst : Real.exp (-c * (t : ℝ)) + c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ))) t = 1 := by
    have h := mul_integral_exp_neg_mul c 0 t
    have h2 : timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ))) t = ∫ u in (0 : ℝ)..t, Real.exp (-c * u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le t.coe_nonneg] at hu
      simp only
      rw [Real.coe_toNNReal _ hu.1]
    rw [h2, h]
    simp
  have e₁ : timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * dynkinProcess φ x u ω) t =
      timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * φ (startAt x ω u)) t -
        φ x * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ))) t -
        timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * timeIntegral (fun v => Δ φ (startAt x ω v)) u) t := by
    have h₁ : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * φ (startAt x ω u) := hexp.mul hB
    have h₂ : Continuous fun u : ℝ≥0 => φ x * Real.exp (-c * (u : ℝ)) := continuous_const.mul hexp
    have h₃ : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * timeIntegral (fun v => Δ φ (startAt x ω v)) u :=
      hexp.mul hJ
    have h₁₂ : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * φ (startAt x ω u) - φ x * Real.exp (-c * (u : ℝ)) :=
      h₁.sub h₂
    rw [← timeIntegral_const_mul, ← timeIntegral_sub_fun h₁ h₂, ← timeIntegral_sub_fun h₁₂ h₃]
    congr 1
    funext u
    simp only [dynkinProcess]
    ring
  have e₂ : timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * (c * φ (startAt x ω u) - Δ φ (startAt x ω u))) t =
      c * timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * φ (startAt x ω u)) t -
        timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * Δ φ (startAt x ω u)) t := by
    have h₁ : Continuous fun u : ℝ≥0 => c * (Real.exp (-c * (u : ℝ)) * φ (startAt x ω u)) :=
      continuous_const.mul (hexp.mul hB)
    have h₂ : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * Δ φ (startAt x ω u) := hexp.mul hL
    rw [← timeIntegral_const_mul, ← timeIntegral_sub_fun h₁ h₂]
    congr 1
    funext u
    ring
  rw [discountedDynkin, e₁, e₂, ← hparts]
  simp only [dynkinProcess]
  linear_combination (-φ x) * hconst

section Facts

variable {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) {c : ℝ} (hc0 : 0 ≤ c) (x : Euc d)

include hφ hs hc0 in
theorem martingale_discountedDynkin :
    Martingale (discountedDynkin φ c x) (speedTwoFiltration d) (euclideanWienerLaw d) :=
  martingale_discount (martingale_dynkinProcess hφ hs x) (continuous_dynkinProcess hφ x)
    (boundedOnBoundedTimes_dynkinProcess hφ hs x) hc0

include hφ in
lemma continuous_discountedDynkin (ω : BrownianPath d) : Continuous fun t => discountedDynkin φ c x t ω := by
  have hD : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) * dynkinProcess φ x u ω :=
    (by fun_prop : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ))).mul (continuous_dynkinProcess hφ x ω)
  exact hD.add (continuous_const.mul (continuous_timeIntegral hD))

include hφ hs hc0 in
lemma boundedOnBoundedTimes_discountedDynkin : BoundedOnBoundedTimes (discountedDynkin φ c x) := by
  have hexple : ∀ u : ℝ≥0, Real.exp (-c * (u : ℝ)) ≤ 1 := fun u => by
    rw [Real.exp_le_one_iff]
    nlinarith [u.coe_nonneg]
  have hDb : BoundedOnBoundedTimes fun (u : ℝ≥0) ω => Real.exp (-c * (u : ℝ)) * dynkinProcess φ x u ω := by
    intro T
    obtain ⟨C, hC⟩ := boundedOnBoundedTimes_dynkinProcess hφ hs x T
    refine ⟨C, fun t ht ω => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hexple t)).trans (hC t ht ω)
  intro T
  obtain ⟨C₁, hC₁⟩ := hDb T
  obtain ⟨C₂, hC₂⟩ := hDb.timeIntegral T
  refine ⟨C₁ + |c| * C₂, fun t ht ω => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hC₁ t ht ω) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC₂ t ht ω) (abs_nonneg _)

include hφ hs hc0 in
/-- Optional stopping for the discounted Dynkin process at the bounded time `τ ∧ T`. -/
theorem integral_discounted_stopping (hx : ∀ᵐ ω ∂euclideanWienerLaw d, startAt x ω 0 = x) {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ) (T : ℝ≥0) :
    ∫ ω, discountedDynkin φ c x (stopTimeAt τ T ω) ω ∂euclideanWienerLaw d = 0 := by
  rw [integral_comp_stopping_eq (martingale_discountedDynkin hφ hs hc0 x) (continuous_discountedDynkin hφ x)
    (boundedOnBoundedTimes_discountedDynkin hφ hs hc0 x) (isStoppingTime_stopTimeAt hτ T) (stopTimeAt_le τ T)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hx] with ω hω
  simp [discountedDynkin, dynkinProcess, hω]

end Facts

/-- **The discounted Dynkin formula.** If `Δf = c f` on the closure of the bounded open set `U`, `f ∈ C²` near it, `c ≥ 0`,
`x ∈ U`, then `E_x[e^{-c τ_U} f(B_{τ_U})] = f(x)`. -/
theorem integral_exp_neg_mul_exit_eq (hd : 1 ≤ d) {U W : Set (Euc d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hW : IsOpen W) (hUW : closure U ⊆ W) {f : Euc d → ℝ} (hf : ContDiffOn ℝ 2 f W) {c : ℝ} (hc0 : 0 ≤ c)
    (hΔ : ∀ y ∈ closure U, Δ f y = c * f y) {x : Euc d} (hx : x ∈ U) :
    ∫ ω, Real.exp (-c * ((pathExitTime U (startAt x ω)).toReal)) *
      f (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) ∂euclideanWienerLaw d = f x := by
  obtain ⟨ψ, hψ, hψc, hEq⟩ := exists_compactSupport_eq_on_closure hUb.isCompact_closure hW hUW hf
  obtain ⟨C, hC⟩ := hψc.exists_bound_of_continuous hψ.continuous
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime U (startAt x ω) with hτdef
  have hτ : IsStoppingTime (speedTwoFiltration d) τ := isStoppingTime_pathExitTime hU x
  have hae := ae_forall_le_exit_mem_closure hU hx
  have hfin : ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤ := ae_pathExitTime_ne_top hd hUb x
  -- the process `e^{-ct} ψ(B_t)` at the stopped times
  let X : ℝ≥0 → BrownianPath d → ℝ := fun t ω => Real.exp (-c * (t : ℝ)) * ψ (startAt x ω t)
  have hXa : StronglyAdapted (speedTwoFiltration d) X := fun t =>
    (stronglyAdapted_comp_startAt hψ.continuous x t).const_mul _
  have hXc : ∀ ω, Continuous fun t => X t ω := fun ω =>
    (by fun_prop : Continuous fun u : ℝ≥0 => Real.exp (-c * (u : ℝ))).mul (continuous_comp_startAt hψ.continuous x ω)
  have hXb : ∀ t ω, ‖X t ω‖ ≤ C := fun t ω => by
    have hle : Real.exp (-c * (t : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [t.coe_nonneg]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (hC _)
  have hSa := stronglyAdapted_stoppedAt hXa hXc hτ
  have hSmeas : ∀ T, AEStronglyMeasurable (stoppedAt X τ T) (euclideanWienerLaw d) := fun T =>
    ((hSa T).mono ((speedTwoFiltration d).le T)).aestronglyMeasurable
  -- the identity at the times `τ ∧ T`
  have hid : ∀ T : ℝ≥0, ∫ ω, stoppedAt X τ T ω ∂euclideanWienerLaw d = f x := by
    intro T
    have h0 := integral_discounted_stopping hψ hψc hc0 x (ae_startAt_zero x) hτ T
    have hcongr : (fun ω => discountedDynkin ψ c x (stopTimeAt τ T ω) ω) =ᵐ[euclideanWienerLaw d]
        fun ω => stoppedAt X τ T ω - f x := by
      filter_upwards [hae] with ω hω
      rw [discountedDynkin_eq hψ, (hEq x (subset_closure hx)).1, stoppedAt]
      have hzero : timeIntegral (fun u : ℝ≥0 => Real.exp (-c * (u : ℝ)) *
          (c * ψ (startAt x ω u) - Δ ψ (startAt x ω u))) (stopTimeAt τ T ω) = 0 := by
        rw [timeIntegral_congr (b := fun _ => 0) fun u hu => ?_]
        · simpa using timeIntegral_const (0 : ℝ) (stopTimeAt τ T ω)
        · have hmem := hω u ((ENNReal.coe_le_coe.2 hu).trans (by rw [coe_stopTimeAt]; exact min_le_left _ _))
          rw [(hEq _ hmem).1, (hEq _ hmem).2.1, hΔ _ hmem]
          ring
      rw [hzero, add_zero]
    have hSi : Integrable (fun ω => stoppedAt X τ T ω) (euclideanWienerLaw d) :=
      Integrable.of_bound (hSmeas T) C (Eventually.of_forall fun ω => hXb _ ω)
    rw [integral_congr_ae hcongr, integral_sub hSi (integrable_const _), integral_const] at h0
    simpa [sub_eq_zero] using h0
  -- let `T → ∞`
  have hlim : ∀ᵐ ω ∂euclideanWienerLaw d, Tendsto (fun n : ℕ => stoppedAt X τ (n : ℝ≥0) ω) atTop
      (𝓝 (X (τ ω).toNNReal ω)) := by
    filter_upwards [hfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_stopTimeAt_eq hω] with n hn
    rw [stoppedAt, hn]
  have hint := tendsto_integral_of_dominated_convergence (fun _ => C) (fun n : ℕ => hSmeas (n : ℝ≥0))
    (integrable_const C) (fun n => Eventually.of_forall fun ω => hXb _ ω) hlim
  simp only [hid] at hint
  have hval := tendsto_nhds_unique hint tendsto_const_nhds
  rw [← hval]
  refine integral_congr_ae ?_
  filter_upwards [hae, hfin] with ω hω hω'
  have hle : (((τ ω).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ τ ω := by rw [ENNReal.coe_toNNReal hω']
  have hmem := hω _ hle
  simp only [X, hτdef]
  rw [(hEq _ hmem).1]
  rfl

/-- `Δ e^{a·(y-x)} = |a|² e^{a·(y-x)}`. -/
theorem laplacian_exp_inner (a x y : Euc d) :
    Δ (fun z : Euc d => Real.exp ⟪a, z - x⟫) y = ‖a‖ ^ 2 * Real.exp ⟪a, y - x⟫ := by
  have hC : ContDiff ℝ 2 fun z : Euc d => Real.exp ⟪a, z - x⟫ :=
    (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).exp
  rw [laplacian_eq_sum_coordinate_second isOpen_univ hC.contDiffOn (mem_univ y)]
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  have hder : ∀ w : Euc d, HasFDerivAt (fun z : Euc d => Real.exp ⟪a, z - x⟫)
      (Real.exp ⟪a, w - x⟫ • innerSL ℝ a) w := by
    intro w
    have h : HasFDerivAt (fun z : Euc d => ⟪a, z - x⟫) (innerSL ℝ a) w :=
      ((innerSL ℝ a).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const x)).congr_fderiv (by ext; simp)
    exact h.exp
  have h : ∀ i : Fin d, fderiv ℝ (fun w : Euc d => fderiv ℝ (fun z : Euc d => Real.exp ⟪a, z - x⟫) w (b i)) y (b i) =
      ⟪a, b i⟫ ^ 2 * Real.exp ⟪a, y - x⟫ := by
    intro i
    have hf : (fun w : Euc d => fderiv ℝ (fun z : Euc d => Real.exp ⟪a, z - x⟫) w (b i)) =
        fun w => Real.exp ⟪a, w - x⟫ * ⟪a, b i⟫ := by
      funext w
      rw [(hder w).fderiv]
      simp
    rw [hf, ((hder y).mul_const ⟪a, b i⟫).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  congr 1
  have := b.sum_sq_norm_inner_right a
  simp only [Real.norm_eq_abs, sq_abs] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- **Paper Lemma 6.8** (elementary bound with rate `r √(λ/d)`, no Bessel functions): for the Brownian motion `B` of speed
2, `E_x[e^{-λ T_r}] ≤ 2d e^{-r √(λ/d)}`, where `T_r` is the exit time of `B_r(x)`. -/
theorem integral_exp_neg_mul_pathExitTime_ball_le (hd : 1 ≤ d) (x : Euc d) {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * (pathExitTime (Metric.ball x r) (startAt x ω)).toReal) ∂euclideanWienerLaw d ≤
      2 * d * Real.exp (-(r * Real.sqrt (lam / d))) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hU : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have hUb : Bornology.IsBounded (Metric.ball x r) := Metric.isBounded_ball
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  set τ : BrownianPath d → ℝ≥0∞ := fun ω => pathExitTime (Metric.ball x r) (startAt x ω) with hτdef
  have hτ : IsStoppingTime (speedTwoFiltration d) τ := isStoppingTime_pathExitTime hU x
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hb
  set s := Real.sqrt lam with hs
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam
  -- one exponential
  have hone : ∀ a : Euc d, ‖a‖ ^ 2 = lam → ∫ ω, Real.exp (-lam * (τ ω).toReal) *
      Real.exp ⟪a, startAt x ω (τ ω).toNNReal - x⟫ ∂euclideanWienerLaw d = 1 := by
    intro a ha
    have hC : ContDiff ℝ 2 fun z : Euc d => Real.exp ⟪a, z - x⟫ :=
      (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).exp
    have := integral_exp_neg_mul_exit_eq hd hU hUb isOpen_univ (subset_univ _) hC.contDiffOn hlam
      (fun y _ => by rw [laplacian_exp_inner, ha]) hx
    simpa using this
  have hτm : Measurable τ := hτ.measurable'
  have hnorm : ∀ j, ‖s • b j‖ ^ 2 = lam ∧ ‖(-s) • b j‖ ^ 2 = lam := fun j => by
    have h1 : ‖b j‖ = 1 := b.orthonormal.1 j
    constructor
    · rw [norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, hs2]
    · rw [norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, neg_sq, hs2]
  -- the integrable terms
  let term : Euc d → BrownianPath d → ℝ := fun a ω =>
    Real.exp (-lam * (τ ω).toReal) * Real.exp ⟪a, startAt x ω (τ ω).toNNReal - x⟫
  have hint : ∀ a : Euc d, ‖a‖ ^ 2 = lam → Integrable (term a) (euclideanWienerLaw d) := by
    intro a ha
    by_contra hni
    have h0 := integral_undef hni
    have h1 := hone a ha
    simp only [term] at h0
    rw [h0] at h1
    exact zero_ne_one h1
  let Z : BrownianPath d → ℝ := fun ω => ∑ j, (term (s • b j) ω + term ((-s) • b j) ω)
  have hZint : Integrable Z (euclideanWienerLaw d) :=
    integrable_finsetSum _ fun j _ => (hint _ (hnorm j).1).add (hint _ (hnorm j).2)
  have hZ : ∫ ω, Z ω ∂euclideanWienerLaw d = 2 * d := by
    simp only [Z]
    have hsplit := integral_finsetSum (μ := euclideanWienerLaw d) (Finset.univ : Finset (Fin d))
      (f := fun j ω => term (s • b j) ω + term ((-s) • b j) ω) fun j _ => (hint _ (hnorm j).1).add (hint _ (hnorm j).2)
    rw [hsplit]
    have : ∀ j, ∫ ω, (term (s • b j) ω + term ((-s) • b j) ω) ∂euclideanWienerLaw d = 2 := fun j => by
      rw [integral_add (hint _ (hnorm j).1) (hint _ (hnorm j).2)]
      simp only [term]
      rw [hone _ (hnorm j).1, hone _ (hnorm j).2]
      norm_num
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hE : Integrable (fun ω => Real.exp (-lam * (τ ω).toReal)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (hτm.ennreal_toReal.const_mul _).exp.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [ENNReal.toReal_nonneg (a := τ ω)]
  set ρ := r * Real.sqrt (lam / d) with hρ
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂euclideanWienerLaw d, Real.exp ρ * Real.exp (-lam * (τ ω).toReal) ≤ Z ω := by
    filter_upwards [ae_startAt_exit_mem_frontier hd hU hUb hx] with ω hω
    rw [frontier_ball x hr.ne', mem_sphere_iff_norm] at hω
    set z := startAt x ω (τ ω).toNNReal - x with hz
    have hzr : ‖z‖ = r := hω
    have hsum := b.sum_sq_norm_inner_right z
    simp only [Real.norm_eq_abs, sq_abs] at hsum
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, r ^ 2 / d ≤ ⟪b j, z⟫ ^ 2 := by
      by_contra hcon
      simp only [not_exists, not_le] at hcon
      have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun j _ => hcon j
      rw [hsum, hzr] at hlt
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      rw [mul_div_cancel₀ _ hdpos.ne'] at hlt
      exact lt_irrefl _ hlt
    have hρle : ρ ≤ s * |⟪b j, z⟫| := by
      have hsq : Real.sqrt (r ^ 2 / d) ≤ |⟪b j, z⟫| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hj
      have hsq' : Real.sqrt (r ^ 2 / d) = r / Real.sqrt d := by
        rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
      have hsd : Real.sqrt (lam / d) = s / Real.sqrt d := Real.sqrt_div hlam _
      have hsnn : 0 ≤ s := Real.sqrt_nonneg _
      calc ρ = s * (r / Real.sqrt d) := by rw [hρ, hsd]; ring
        _ ≤ s * |⟪b j, z⟫| := by rw [← hsq']; exact mul_le_mul_of_nonneg_left hsq hsnn
    have hterm : Real.exp (s * |⟪b j, z⟫|) ≤ Real.exp ⟪s • b j, z⟫ + Real.exp ⟪(-s) • b j, z⟫ := by
      simp only [real_inner_smul_left]
      rcases abs_cases ⟪b j, z⟫ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
        linarith [Real.exp_pos (-s * ⟪b j, z⟫)]
      · rw [h]
        have : s * -⟪b j, z⟫ = -s * ⟪b j, z⟫ := by ring
        rw [this]
        linarith [Real.exp_pos (s * ⟪b j, z⟫)]
    have htermpos : ∀ a ω', 0 ≤ term a ω' := fun a ω' => by
      simp only [term]
      positivity
    calc Real.exp ρ * Real.exp (-lam * (τ ω).toReal)
        ≤ Real.exp (s * |⟪b j, z⟫|) * Real.exp (-lam * (τ ω).toReal) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hρle) (Real.exp_pos _).le
      _ ≤ term (s • b j) ω + term ((-s) • b j) ω := by
          simp only [term]
          rw [← mul_add, mul_comm]
          exact mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
      _ ≤ Z ω := Finset.single_le_sum (f := fun j => term (s • b j) ω + term ((-s) • b j) ω)
          (fun i _ => add_nonneg (htermpos _ _) (htermpos _ _)) (Finset.mem_univ j)
  have hmono := integral_mono_ae (hE.const_mul (Real.exp ρ)) hZint hpt
  rw [integral_const_mul, hZ] at hmono
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Paper Lemma 6.8 for the exit time of any set containing the ball `B_r(x)`: `T_W` dominates the exit time of the ball. -/
theorem integral_exp_neg_mul_pathExitTime_le_of_ball_subset (hd : 1 ≤ d) (x : Euc d) {r lam : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) {W : Set (Euc d)} (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hsub : Metric.ball x r ⊆ W) :
    ∫ ω, Real.exp (-lam * (pathExitTime W (startAt x ω)).toReal) ∂euclideanWienerLaw d ≤
      2 * d * Real.exp (-(r * Real.sqrt (lam / d))) := by
  refine le_trans (integral_mono_ae ?_ ?_ ?_) (integral_exp_neg_mul_pathExitTime_ball_le hd x hr hlam)
  · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
    · exact ((isStoppingTime_pathExitTime hW x).measurable'.ennreal_toReal.const_mul _).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [ENNReal.toReal_nonneg (a := pathExitTime W (startAt x ω))]
  · refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
    · exact ((isStoppingTime_pathExitTime Metric.isOpen_ball x).measurable'.ennreal_toReal.const_mul _).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [ENNReal.toReal_nonneg (a := pathExitTime (Metric.ball x r) (startAt x ω))]
  · filter_upwards [ae_pathExitTime_ne_top hd hWb x] with ω hω
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith))
    exact ENNReal.toReal_mono hω (pathExitTime_le_of_subset hsub _)

end Exit

end ParameterizedWalk
