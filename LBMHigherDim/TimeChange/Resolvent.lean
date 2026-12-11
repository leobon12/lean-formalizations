import LBMHigherDim.TimeChange.Inputs

/-!
# Absolute continuity of the resolvent: Proposition 2.5′ (a), (b) (blueprint L2, Proposition 2.5′)

Under Hypothesis L2A.1, full support of `ν` (`IsOpenPosMeasure`), the `ν`-symmetry of `(P_t)` (Proposition L2.17) and the
strong Feller property of the resolvent (Theorem L2.18): for every `ν`-null Borel `A`, every `λ > 0` and EVERY `x`,
`R_λ(x, A) = ∫_0^∞ e^{−λt} P_t(x, A) dt = 0`, hence `P_t(x, A) = 0` for Lebesgue-a.e. `t > 0`.

Proof (blueprint): by symmetry `∫ P_t 1_A dν = ∫ 1_A P_t 1 dν = ν(A) = 0`, so `R_λ 1_A = 0` `ν`-a.e. (Tonelli); `R_λ 1_A` is
continuous (strong Feller), so `{R_λ 1_A > 0}` is open and `ν`-null, hence empty (full support).

* `resolventMass ν λ A x = ∫_0^∞ e^{−λt} P_t 1_A(x) dt ∈ [0,∞]`;
* `resolventMass_eq_zero_of_null` (Prop 2.5′(a)), `ae_lbmSemigroup_eq_zero_of_null` (Prop 2.5′(b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ} {ν : Measure (Euc d)}

variable (ν) in
/-- `R_λ(x, A) = ∫_0^∞ e^{−λt} P_t 1_A(x) dt`. -/
noncomputable def resolventMass (lam : ℝ) (A : Set (Euc d)) (x : Euc d) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t)) * lbmSemigroup ν t.toNNReal (A.indicator 1) x

section

variable (hd : 2 ≤ d) (hν : IsTCMeasure ν)
include hd hν

/-- `∫ P_t 1_A dν = 0` for `ν`-null `A`, by symmetry. -/
theorem lintegral_lbmSemigroup_indicator_eq_zero (hsym : IsSymmetricFamily (lbmLawFrom ν) ν) {A : Set (Euc d)}
    (hA : MeasurableSet A) (h0 : ν A = 0) (t : ℝ≥0) : ∫⁻ x, lbmSemigroup ν t (A.indicator 1) x ∂ν = 0 := by
  have h := hsym t (A.indicator 1) 1 (measurable_one.indicator hA) measurable_one
  simp only [Pi.one_apply, one_mul] at h
  have hP : ∀ x, ∫⁻ p, (1 : ℝ≥0∞) ∂(lbmLawFrom ν x) = 1 := fun x => by
    have := isProbabilityMeasure_lbmLawFrom hd hν.1 hν.2 x
    simp
  simp only [hP, mul_one] at h
  simp only [lbmSemigroup] at h ⊢
  rw [h, lintegral_indicator hA, setLIntegral_measure_zero _ _ h0]

theorem measurable_resolventIntegrand {A : Set (Euc d)} (hA : MeasurableSet A) (lam : ℝ) :
    Measurable fun q : Euc d × ℝ =>
      ENNReal.ofReal (Real.exp (-lam * q.2)) * lbmSemigroup ν q.2.toNNReal (A.indicator 1) q.1 := by
  have := hν.1.1
  refine (ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_snd).exp)).mul ?_
  exact (measurable_lbmSemigroup hd hν.1 hν.2 (measurable_one.indicator hA)).comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

/-- `R_λ 1_A = 0` `ν`-a.e. for `ν`-null `A`. -/
theorem ae_resolventMass_eq_zero (hsym : IsSymmetricFamily (lbmLawFrom ν) ν) {A : Set (Euc d)}
    (hA : MeasurableSet A) (h0 : ν A = 0) (lam : ℝ) : ∀ᵐ x ∂ν, resolventMass ν lam A x = 0 := by
  have hm := measurable_resolventIntegrand hd hν hA lam
  have := hν.1.1
  have hRm : Measurable (resolventMass ν lam A) := hm.lintegral_prod_right'
  have hzero : ∫⁻ x, resolventMass ν lam A x ∂ν = 0 := by
    simp only [resolventMass]
    rw [lintegral_lintegral_swap (f := fun x t => ENNReal.ofReal (Real.exp (-lam * t)) *
      lbmSemigroup ν t.toNNReal (A.indicator 1) x) hm.aemeasurable]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    have hPm : Measurable fun x => lbmSemigroup ν t.toNNReal (A.indicator 1) x :=
      (measurable_lbmSemigroup hd hν.1 hν.2 (measurable_one.indicator hA)).comp
        (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hPm, lintegral_lbmSemigroup_indicator_eq_zero hd hν hsym hA h0, mul_zero]
  exact (lintegral_eq_zero_iff hRm).1 hzero

/-- The Bochner resolvent of `1_A` (the form used by `HasStrongFellerResolvent`) is `R_λ(x, A)`. -/
theorem ofReal_resolvent_indicator {lam : ℝ} (hlam : 0 < lam) {A : Set (Euc d)} (hA : MeasurableSet A) (x : Euc d) :
    ENNReal.ofReal (∫ p, ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * A.indicator (1 : Euc d → ℝ) (p.path t.toNNReal)
      ∂volume ∂(lbmLawFrom ν x)) = resolventMass ν lam A x := by
  have := hν.1.1
  have hQ := isProbabilityMeasure_lbmLawFrom hd hν.1 hν.2 x
  set F : PathSpace d × ℝ → ℝ := fun q => Real.exp (-lam * q.2) * A.indicator (1 : Euc d → ℝ) (q.1.path q.2.toNNReal)
    with hFdef
  have hFm : Measurable F :=
    ((measurable_const.mul measurable_snd).exp).mul ((measurable_one.indicator hA).comp
      (measurable_pathSpace_uncurry.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  have hF0 : ∀ q, 0 ≤ F q := fun q => mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hFle : ∀ q, F q ≤ Real.exp (-lam * q.2) := fun q => by
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    by_cases h : q.1.path q.2.toNNReal ∈ A <;> simp [h]
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-lam * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hlam
  have hFi : ∀ p, IntegrableOn (fun t => F (p, t)) (Ioi 0) := fun p =>
    hexp.mono' (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]; exact hFle _)
  set h : PathSpace d → ℝ := fun p => ∫ t in Ioi (0 : ℝ), F (p, t) with hhdef
  have hhm : Measurable h := (hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hh0 : ∀ p, 0 ≤ h p := fun p => setIntegral_nonneg measurableSet_Ioi fun t _ => hF0 _
  have hhle : ∀ p, ‖h p‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) := fun p =>
    norm_integral_le_of_norm_le hexp (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 _)]; exact hFle _)
  have hhi : Integrable h (lbmLawFrom ν x) := Integrable.of_bound hhm.aestronglyMeasurable _ (Eventually.of_forall hhle)
  have e1 : ∀ p, ENNReal.ofReal (h p) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F (p, t)) := fun p =>
    ofReal_integral_eq_lintegral_ofReal (hFi p) (Eventually.of_forall fun t => hF0 _)
  have e2 : ∀ q : PathSpace d × ℝ, ENNReal.ofReal (F q) =
      ENNReal.ofReal (Real.exp (-lam * q.2)) * A.indicator (1 : Euc d → ℝ≥0∞) (q.1.path q.2.toNNReal) := by
    intro q
    by_cases hq : q.1.path q.2.toNNReal ∈ A <;> simp [hFdef, hq]
  show ENNReal.ofReal (∫ p, h p ∂(lbmLawFrom ν x)) = _
  rw [ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall hh0)]
  simp only [e1, e2]
  have hGm : Measurable fun q : PathSpace d × ℝ =>
      ENNReal.ofReal (Real.exp (-lam * q.2)) * A.indicator (1 : Euc d → ℝ≥0∞) (q.1.path q.2.toNNReal) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_snd).exp)).mul ((measurable_one.indicator hA).comp
      (measurable_pathSpace_uncurry.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  refine (lintegral_lintegral_swap (hGm.aemeasurable : AEMeasurable (Function.uncurry fun (p : PathSpace d) (t : ℝ) =>
    ENNReal.ofReal (Real.exp (-lam * t)) * A.indicator (1 : Euc d → ℝ≥0∞) (p.path t.toNNReal))
      ((lbmLawFrom ν x).prod (volume.restrict (Ioi (0 : ℝ)))))).trans ?_
  rw [resolventMass]
  refine lintegral_congr fun t => ?_
  have hIm : Measurable fun p : PathSpace d => A.indicator (1 : Euc d → ℝ≥0∞) (p.path t.toNNReal) :=
    (measurable_one.indicator hA).comp (PathSpace.measurable_eval _)
  rw [lintegral_const_mul _ hIm]
  rfl

/-- **Proposition 2.5′(a)**: for `ν`-null Borel `A`, `R_λ(x, A) = 0` for every `λ > 0` and EVERY `x`. -/
theorem resolventMass_eq_zero_of_null [ν.IsOpenPosMeasure] (hsym : IsSymmetricFamily (lbmLawFrom ν) ν)
    (hsf : HasStrongFellerResolvent (lbmLawFrom ν)) {A : Set (Euc d)} (hA : MeasurableSet A) (h0 : ν A = 0)
    {lam : ℝ} (hlam : 0 < lam) (x : Euc d) : resolventMass ν lam A x = 0 := by
  set g : Euc d → ℝ := fun x => ∫ p, ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
    A.indicator (1 : Euc d → ℝ) (p.path t.toNNReal) ∂volume ∂(lbmLawFrom ν x) with hgdef
  have hg : Continuous g := hsf lam hlam (A.indicator 1) (measurable_one.indicator hA)
    ⟨1, fun y => by by_cases hy : y ∈ A <;> simp [hy]⟩
  have hgR : ∀ x, ENNReal.ofReal (g x) = resolventMass ν lam A x := ofReal_resolvent_indicator hd hν hlam hA
  have hU : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg
  have hae := ae_resolventMass_eq_zero hd hν hsym hA h0 lam
  rw [ae_iff] at hae
  have hnull : ν {x | 0 < g x} = 0 := by
    refine measure_mono_null (fun y hy => ?_) hae
    simp only [mem_ofPred_eq] at hy ⊢
    rw [← hgR]
    exact (ENNReal.ofReal_pos.2 hy).ne'
  have hempty : {x | 0 < g x} = ∅ := by
    by_contra hne
    exact hU.measure_ne_zero ν (nonempty_iff_ne_empty.2 hne) hnull
  have hx : ¬ 0 < g x := fun h => by
    have : x ∈ {x | 0 < g x} := h
    rw [hempty] at this
    exact this
  rw [← hgR, ENNReal.ofReal_eq_zero]
  exact not_lt.1 hx

/-- **Proposition 2.5′(b)**: for `ν`-null Borel `A` and every `x`, `P_t(x, A) = 0` for Lebesgue-a.e. `t > 0`. -/
theorem ae_lbmSemigroup_eq_zero_of_null [ν.IsOpenPosMeasure] (hsym : IsSymmetricFamily (lbmLawFrom ν) ν)
    (hsf : HasStrongFellerResolvent (lbmLawFrom ν)) {A : Set (Euc d)} (hA : MeasurableSet A) (h0 : ν A = 0)
    (x : Euc d) : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), lbmSemigroup ν t.toNNReal (A.indicator 1) x = 0 := by
  have h := resolventMass_eq_zero_of_null hd hν hsym hsf hA h0 one_pos x
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-1 * t)) *
      lbmSemigroup ν t.toNNReal (A.indicator 1) x := (measurable_resolventIntegrand hd hν hA 1).comp
    ((measurable_const : Measurable fun _ : ℝ => x).prodMk measurable_id)
  rw [resolventMass, lintegral_eq_zero_iff hm] at h
  filter_upwards [h] with t ht
  rcases mul_eq_zero.1 ht with h1 | h1
  · exact absurd h1 (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · exact h1

end

end LBMHigherDim
