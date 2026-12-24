import OddDimQuantumCones.MmFiltration
import LBMHigherDim.Cone.Freeze

/-!
# Markov property and semigroup of a flow driven by Brownian increments

`futWienerLaw` is the law of the increments after `0` of a two-sided Brownian motion. Measurable flows `Φ_u : E × C(ℝ, ℝ) → E`
give the kernels `κ_u(x) = law of Φ_u(x, w)`, `w ~ futWienerLaw`.
* `condExp_flow`: if `X' = Φ(X, futAt t B)` a.s. and `X` is a.s. equal to a `noiseSigma B t`-measurable state, then
  `P[X' ∈ A | σ(B_v − B_s : s, v ≤ t)] = κ(X, A)` a.s.;
* `flow_semigroup`: the cocycle identity `Φ_{u+v}(x, w) = Φ_v(Φ_u(x, w), futAt u w)` gives `κ_{u+v} = κ_v ∘ₖ κ_u`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open GMCTilings.Forgetting (stopAt futAt measurable_stopAt measurable_futAt)
open LBMHigherDim (pastAt indepFun_pastAt_futAt)
open OddDimQuantumCones.Mm (futWienerLaw map_futAt noiseSigma noiseSigma_le indep_noiseSigma_futAt)

namespace OddDimQuantumCones.Mk

/-! ### The Markov property -/

section Markov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)} {E : Type*} [MeasurableSpace E]

/-- **The Markov property of a flow driven by the increments** (for the noise filtration, `t ∈ ℝ`). -/
theorem condExp_flow (hB : GMCTilings.IsBMPath B P) (t : ℝ) {Φ : E × C(ℝ, ℝ) → E} (hΦ : Measurable Φ)
    {κ : Kernel E E} (hκ : ∀ x, κ x = (futWienerLaw).map fun w => Φ (x, w)) {X X₀ X' : Ω → E}
    (hX₀ : Measurable[noiseSigma B t] X₀) (hX : X =ᵐ[P] X₀) (hX' : X' =ᵐ[P] fun ω => Φ (X ω, futAt t (B ω)))
    {A : Set E} (hA : MeasurableSet A) :
    condExp (noiseSigma B t) P (fun ω => A.indicator (fun _ => (1 : ℝ)) (X' ω)) =ᵐ[P] fun ω => (κ (X ω)).real A := by
  have := hB.isProbabilityMeasure
  have hf : Measurable fun p : E × C(ℝ, ℝ) => A.indicator (fun _ => (1 : ℝ)) (Φ p) :=
    (measurable_const.indicator hA).comp hΦ
  have key := LBMHigherDim.condExp_freeze (noiseSigma_le hB.measurable t) hX₀ ((measurable_futAt t).comp hB.measurable)
    (indep_noiseSigma_futAt hB t) hf (C := 1) (fun z => by
      by_cases h : Φ z ∈ A <;> simp [h])
  have h1 : (fun ω => A.indicator (fun _ => (1 : ℝ)) (X' ω)) =ᵐ[P]
      fun ω => A.indicator (fun _ => (1 : ℝ)) (Φ (X₀ ω, futAt t (B ω))) := by
    filter_upwards [hX, hX'] with ω h h'
    rw [h', h]
  refine (condExp_congr_ae h1).trans (key.trans ?_)
  filter_upwards [hX] with ω h
  have hm : Measurable fun w : C(ℝ, ℝ) => Φ (X₀ ω, w) := hΦ.comp measurable_prodMk_left
  rw [h, hκ, map_measureReal_apply hm hA, ← integral_indicator_one (hm hA)]
  have e : P.map ((futAt t) ∘ B) = futWienerLaw := map_futAt hB t
  rw [e]
  rfl

end Markov

/-! ### The semigroup property -/

section Semigroup

variable {E : Type*} [MeasurableSpace E]

lemma futAt_futAt_zero {u : ℝ} (hu : 0 ≤ u) (ω : C(ℝ, ℝ)) : futAt u (futAt 0 ω) = futAt u ω := by
  ext s
  have h1 : 0 ≤ u + max s 0 := add_nonneg hu (le_max_right _ _)
  simp [futAt, max_eq_left h1, max_eq_left hu]

lemma stopAt_futAt_zero {u : ℝ} (hu : 0 ≤ u) (ω : C(ℝ, ℝ)) :
    stopAt u (futAt 0 ω) = stopAt u (futAt 0 (pastAt u ω)) := by
  ext s
  have h1 : max (min s u) 0 ≤ u := max_le (min_le_right _ _) hu
  simp [stopAt, futAt, pastAt, min_eq_left h1, min_eq_left hu]

/-- **The Chapman–Kolmogorov identity of a flow driven by the increments.** -/
theorem flow_semigroup {u : ℝ} (hu : 0 ≤ u) {Φu Φv Φuv : E × C(ℝ, ℝ) → E} (hΦu : Measurable Φu) (hΦv : Measurable Φv)
    (hcoc : ∀ x w, Φuv (x, w) = Φv (Φu (x, w), futAt u w)) (hpast : ∀ x w, Φu (x, w) = Φu (x, stopAt u w))
    {κu κv κuv : Kernel E E} (hκu : ∀ x, κu x = (futWienerLaw).map fun w => Φu (x, w))
    (hκv : ∀ x, κv x = (futWienerLaw).map fun w => Φv (x, w)) (hκuv : ∀ x, κuv x = (futWienerLaw).map fun w => Φuv (x, w)) :
    κuv = κv ∘ₖ κu := by
  have hW : GMCTilings.IsBMPath (id : C(ℝ, ℝ) → C(ℝ, ℝ)) GMCTilings.twoSidedWienerLaw := GMCTilings.isBMPath_id
  have hprob : IsProbabilityMeasure GMCTilings.twoSidedWienerLaw := hW.isProbabilityMeasure
  have hsec : ∀ {Φ : E × C(ℝ, ℝ) → E}, Measurable Φ → ∀ x, Measurable fun w => Φ (x, w) := fun h x =>
    h.comp measurable_prodMk_left
  refine Kernel.ext fun x => ?_
  -- the state at time `u`, as a function of the past, and the increments after `u`
  set X : C(ℝ, ℝ) → E := fun ω => Φu (x, futAt 0 ω) with hXdef
  have hX : Measurable X := (hsec hΦu x).comp (measurable_futAt 0)
  have hXpast : X = (fun p => Φu (x, stopAt u (futAt 0 p))) ∘ fun ω => pastAt u (id ω) := by
    funext ω
    show Φu (x, futAt 0 ω) = Φu (x, stopAt u (futAt 0 (pastAt u ω)))
    rw [← stopAt_futAt_zero hu, ← hpast]
  have hind : IndepFun X (fun ω => futAt u ω) GMCTilings.twoSidedWienerLaw := by
    rw [hXpast]
    exact (indepFun_pastAt_futAt hW u).comp
      ((hsec hΦu x).comp ((measurable_stopAt u).comp (measurable_futAt 0))) measurable_id
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (measurable_futAt u).aemeasurable).1 hind
  have hlawV : GMCTilings.twoSidedWienerLaw.map (fun ω => futAt u ω) = futWienerLaw := map_futAt hW u
  have hlawX : GMCTilings.twoSidedWienerLaw.map X = κu x := by
    rw [hκu, futWienerLaw, Measure.map_map (hsec hΦu x) (measurable_futAt 0)]
    rfl
  rw [hlawX, hlawV] at hprod
  have h1 : κuv x = ((κu x).prod (futWienerLaw)).map Φv := by
    rw [← hprod, Measure.map_map hΦv (hX.prodMk (measurable_futAt u)), hκuv]
    have e : (fun w => Φuv (x, w)) = fun w => Φv (Φu (x, w), futAt u w) := funext fun w => hcoc x w
    have hm : Measurable fun w => Φv (Φu (x, w), futAt u w) :=
      hΦv.comp ((hsec hΦu x).prodMk (measurable_futAt u))
    rw [e, futWienerLaw, Measure.map_map hm (measurable_futAt 0)]
    congr 1
    funext ω
    show Φv (Φu (x, futAt 0 ω), futAt u (futAt 0 ω)) = Φv (Φu (x, futAt 0 ω), futAt u ω)
    rw [futAt_futAt_zero hu]
  ext A hA
  rw [h1, Measure.map_apply hΦv hA, Measure.prod_apply (hΦv hA), Kernel.comp_apply' _ _ _ hA]
  refine lintegral_congr fun y => ?_
  rw [hκv, Measure.map_apply (hsec hΦv y) hA]
  rfl

end Semigroup

end OddDimQuantumCones.Mk
