import ParameterizedWalk.Paper.S9Potential
import ParameterizedWalk.Domain.P2GreenBoundary
import ParameterizedWalk.Brownian.WeakMaximumPrinciple
import ParameterizedWalk.Domain.P2FeynmanKacMain
import ParameterizedWalk.Domain.P2DivergenceGreen

/-!
# The numbered entries of §9.1, part 2 (packet PW2-P2): Lemmas 9.8, 9.9, 9.10, Corollary 9.11

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §9.1 "PDEs involving Measures",
PDF pp. 58–60 (text lines 3677–3788). Rulings W30–W38 (track T3, W34).

Standing setting of §9.1 as in `Paper/S9Potential.lean` (packet PW2-P1): `Section91Setting µ A δ` (`A > 0`,
`0 < δ < 1`, (9.1)), `2 ≤ d`, `G_U = domainGreen U`, bounded domain = `IsBoundedDomain`, (bounded) `C²` domain =
`IsBoundedC2Domain`. "`-Δu + uµ = ν` in `U`" is the distributional equation: for every `φ ∈ C_c^∞` with
`tsupport φ ⊆ U`, `∫ u (-Δφ) dx + ∫ u φ dµ = ∫ φ dν`.

The standing hypotheses are stated in every entry even where its proof does not need them, so the unused-variable
linter is switched off in this file.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Set Metric InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## Lemma 9.8 -/

/-- **Lemma 9.8** (Divergence Theorem). Revised paper, PDF p. 58.
Printed: `µ` signed with `|µ|` satisfying (9.1); `u(x) = ∫_U G_U(x,y) dµ(y)`; for any closed polytope `P ⊆ U`, with `n`
the outward normal and `σ` the surface measure on `∂P`, `µ(P) = -∫_{∂P} (∇u · n) dσ` (9.18); "the same formula holds
for any distributional solution of `-Δu = µ` (with its `C¹_loc` representative)".
Lean: encoding: signed `µ = µ₁ - µ₂` with `µ₁`, `µ₂` satisfying (9.1) for the same `δ` (README §2: any two decaying
measures, not necessarily the Jordan decomposition, stronger in form; `µ₁` carries the standing setting, `µ₂` any
constant), `µ(P) = µ₁(P) - µ₂(P)`; `U` a bounded domain (standing, `IsBoundedDomain`); closed polytope (ruling W40) =
`ConvexPolytope d` (compact, convex, nonempty interior, finite halfspace representation: the paper's polytopes are its
closed convex tiles, §1, the only polytopes it defines and the ones Lemma 9.8 is applied to); `n =
polytopeOutwardNormal P` (the unit normal of the facet through the point, unique `H^{d-1}`-a.e. on `∂P`); `σ = H^{d-1}`
on `∂P = frontier P` (`μHE[d - 1]`); "distributional solution" = `w ∈ L¹_loc(U)` with `∫ w (-Δφ) = ∫ φ dµ₁ - ∫ φ dµ₂`
for `φ ∈ C_c^∞(U)`; the clause states that `w` has a `C¹(U)` representative and that (9.18) holds for every `C¹(U)`
representative.
Proof (not by mollifying `u`, blueprint W5 note 9.2): the flux identity, testing the weak equation against `1_P * ρ_b`
with the polytope Gauss–Green formula (`measure_sub_eq_neg_integral_frontier`; `P2Polytope`, `P2Divergence`, from BRG's
fiber calculus); `µ_i(∂P) = 0` from (9.1) (`measure_frontier_inter_eq_zero`); Prop 9.7
(`isC1HolderOn_domainGreenPotential`) and the weak equation of `G_U[µ_i]` (`integral_domainGreenPotential_mul_neg_laplacian`);
the `C¹` representative by Weyl's lemma for `L¹_loc` (`exists_contDiffOn_ae_eq_of_weaklyHarmonic`) applied to `w - u`. -/
theorem lemma_9_8 (hd : 2 ≤ d) {μ₁ μ₂ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ₁ A δ) {B : ℝ}
    (hμ₂ : HasDecayBound μ₂ δ B) {U : Set (Euc d)} (hU : IsBoundedDomain U) :
    (∀ P : ConvexPolytope d, P.carrier ⊆ U →
      (μ₁ P.carrier).toReal - (μ₂ P.carrier).toReal =
        -∫ x in frontier P.carrier,
          ⟪gradient (fun z => (∫ y in U, domainGreen U z y ∂μ₁) - ∫ y in U, domainGreen U z y ∂μ₂) x,
            polytopeOutwardNormal P x⟫ ∂μHE[d - 1]) ∧
    ∀ w : Euc d → ℝ, LocallyIntegrableOn w U →
      (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ x, w x * -Δ φ x = (∫ x, φ x ∂μ₁) - ∫ x, φ x ∂μ₂) →
      (∃ w' : Euc d → ℝ, ContDiffOn ℝ 1 w' U ∧ w =ᵐ[volume.restrict U] w') ∧
      ∀ w' : Euc d → ℝ, ContDiffOn ℝ 1 w' U → w =ᵐ[volume.restrict U] w' →
        ∀ P : ConvexPolytope d, P.carrier ⊆ U →
          (μ₁ P.carrier).toReal - (μ₂ P.carrier).toReal =
            -∫ x in frontier P.carrier, ⟪gradient w' x, polytopeOutwardNormal P x⟫ ∂μHE[d - 1] := by
  refine ⟨fun P hPU => ?_, fun w hw hweak => ⟨?_, fun w' hw' hww' P hPU => ?_⟩⟩
  · exact flux_domainGreenPotential_sub hd hU.isOpen hU.isBounded hS.decay hμ₂ hS.δ_pos hS.δ_lt_one P hPU
  · exact exists_contDiffOn_ae_eq_of_weak hd hU.isOpen hU.isBounded hS.decay hμ₂ hS.δ_pos hS.δ_lt_one hw hweak
  · exact flux_of_ae_eq_of_weak hd hU.isOpen hS.decay hμ₂ hS.δ_pos hS.δ_lt_one hweak hw' hww' P hPU

/-! ## Lemma 9.9 -/

/-- **Lemma 9.9**. Revised paper, PDF pp. 58–59.
Printed: `U` a `C²` domain; `u : Ū → ℝ`, `u(x) = ∫_U G_U(x,y) dµ(y)` for `x ∈ U` and `u(x) = 0` on `∂U`; then
`u ∈ C(Ū)`.
Lean: literal (the piecewise function `U.indicator (fun x => ∫_U G_U(x,y) dµ(y))`, which is `0` on `∂U`, is
continuous on `closure U`), with `G_U = domainGreen U`, `U` a bounded `C²`
domain (`IsBoundedC2Domain`; boundedness is the standing assumption of §9.1) and the standing setting of §9.1.
Proof: `continuousOn_closure_domainGreenPotential` (interior: Prop 9.7, `isC1HolderOn_domainGreenPotential`; boundary:
(9.23) `0 ≤ u(x) ≤ C₀ A d(x,∂U)`, `exists_domainGreenPotential_le`, from Lemma 9.2 under the exterior ball condition
`IsBoundedC2Domain.exists_hasExteriorBalls`, `domainGreen_le_of_hasExteriorBalls`, and (9.10) with `α = d - 1`). -/
theorem lemma_9_9 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) :
    ContinuousOn (U.indicator fun x => ∫ y in U, domainGreen U x y ∂μ) (closure U) := by
  obtain ⟨r, hEB⟩ := hU.exists_hasExteriorBalls
  have hU' := hU.toIsBoundedDomain
  have h := continuousOn_closure_domainGreenPotential hd hU'.isOpen hU'.isBounded hEB (hS.decay.restrict U)
    hS.δ_pos hS.δ_lt_one hS.A_pos.le
  refine h.congr fun x _ => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, domainGreenPotential]
  · rw [indicator_of_notMem hx, domainGreenPotential_of_notMem hx]

/-- Lemma 9.9 with the bound (9.23) of its proof: `0 ≤ u(x) ≤ K d(x, ∂U)` on `U`. -/
theorem lemma_9_9_bound (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ U, 0 ≤ ∫ y in U, domainGreen U x y ∂μ ∧
      ∫ y in U, domainGreen U x y ∂μ ≤ K * infDist x (frontier U) := by
  obtain ⟨r, hEB⟩ := hU.exists_hasExteriorBalls
  have hU' := hU.toIsBoundedDomain
  obtain ⟨C₀, hC₀, h⟩ := exists_domainGreenPotential_le hd hU'.isOpen hU'.isBounded hEB hS.δ_lt_one
  exact ⟨C₀ * A, mul_nonneg hC₀ hS.A_pos.le, fun x hx =>
    h μ A hS.A_pos.le (hS.decay.restrict U) x hx⟩

/-! ## Lemma 9.10 -/

/-- Lemma 9.10 with boundary data only continuous on `∂U` (the printed `g ∈ C¹(∂U)` is used only through its
continuity). -/
theorem lemma_9_10_of_continuousOn (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {g : Euc d → ℝ} (hg : ContinuousOn g (frontier U))
    {ν : Measure (Euc d)} {B : ℝ} (hB : 0 < B) (hν : HasDecayBound ν δ B) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) {Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAμ : IsRevuzPCAF D μ Aμ) (hAν : IsRevuzPCAF D ν Aν) :
    (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x, feynmanKacSourceValue Aμ Aν g U x * -Δ φ x) +
          ∫ x, feynmanKacSourceValue Aμ Aν g U x * φ x ∂μ = ∫ x, φ x ∂ν) ∧
      (∀ x ∈ frontier U, feynmanKacSourceValue Aμ Aν g U x = g x) ∧
      ContinuousOn (feynmanKacSourceValue Aμ Aν g U) (closure U) ∧
      IsC1HolderOn (feynmanKacSourceValue Aμ Aν g U) U (1 - δ).toNNReal ∧
      ∀ w : Euc d → ℝ, ContinuousOn w (closure U) →
        (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x, w x * -Δ φ x) + ∫ x, w x * φ x ∂μ = ∫ x, φ x ∂ν) →
        (∀ x ∈ frontier U, w x = g x) → ∀ x ∈ closure U, w x = feynmanKacSourceValue Aμ Aν g U x := by
  obtain ⟨r, hEB⟩ := hU.exists_hasExteriorBalls
  have hU' := hU.toIsBoundedDomain
  exact feynmanKacSourceValue_spec hd hU'.isOpen hU'.isBounded hEB hD hDb hUD hS.decay hν hS.δ_pos
    hS.δ_lt_one hS.A_pos hB hAμ hAν hg

/-- **Lemma 9.10** (Continuous Feynman–Kac Formula). Revised paper, PDF p. 59.
Printed: `U` a bounded `C²` domain, `g ∈ C¹(∂U)`, `ν` a nonnegative measure satisfying (9.1) with the same `δ` as
`µ`, `(A^ν_t)` the PCAF of `ν` under the Revuz correspondence, `T = inf{t ≥ 0 : B_t ∉ U}`; then
`u(x) := E_x[∫_0^T e^{-A^µ_t} dA^ν_t] + E_x[g(B_T) e^{-A^µ_T}]` (9.24) satisfies `-Δu + uµ = ν` in `U`, `u = g` on
`∂U` (9.25); additionally `u ∈ C(Ū) ∩ C^{1,1-δ}_loc(U)` and `u` is the unique `C(Ū)` solution of (9.25).
Lean: encoding: the PCAFs of `µ` and `ν` are any `A^µ`, `A^ν` with the frozen `IsRevuzPCAF D` for a bounded open
`D ⊇ Ū` (ruling W17, as in Lemma 9.3; such `A` exist and are unique up to indistinguishability); `u =
feynmanKacSourceValue A^µ A^ν g U`, which is literally the printed (9.24) (`feynmanKacSourceValue_def`), the first
term being the Lebesgue–Stieltjes integral `∫_{(0,T]} e^{-A^µ_t} dA^ν_t` (`stieltjesExpIntegral`, Mathlib
`StieltjesFunction.measure` of the path of `A^ν`); `g ∈ C¹(∂U)` = `g` agrees on `∂U` with a `C¹` function on `ℝ^d`
(for a `C²` boundary this is equivalent to `g|_{∂U} ∈ C¹(∂U)`; only the continuity of `g` on `∂U` is used, see
`lemma_9_10_of_continuousOn`); "(9.1) with the same `δ`" = `HasDecayBound ν δ B` for some `B > 0`; (9.25) in the
distributional sense (`∫ u(-Δφ) + ∫ uφ dµ = ∫ φ dν` for `φ ∈ C_c^∞(U)`), with `u = g` on `∂U`; `C^{1,1-δ}_loc` =
`IsC1HolderOn`; uniqueness among the functions continuous on `Ū` solving (9.25). The cited [FdLP88] is not used.
Proof (blueprint W5 Remark 9.10.C, from balls to (EB) domains, `C²` ⇒ (EB) by PW2-P1): mollified potentials
`V_k = µ^{(2^{-k})}`, `W_k = ν^{(2^{-k})}`; the Markov property at fixed times gives `u^g_k = h_g - G_U[V_k u^g_k]`
(`fkValue_eq_sub`) and `v_k = G_U[W_k] - G_U[V_k v_k]` (`sourceValue_eq_sub`); these are continuous on `Ū` (Kakutani's
`h_g` by a barrier, `continuousOn_closure_exitExpectation`; Lemma 9.9 for bounded densities); (9.5a) and the uniform
second moments give uniform convergence to (9.24) (`exists_abs_fkValue_sub_le`, `exists_abs_sourceValue_sub_le`, layer
cake `abs_stieltjesExpIntegral_sub_le_right`); in the limit `u + G_U[uµ] = h_g + G_U[ν]` (9.26–27)
(`feynmanKacSourceValue_add_eq`), hence (9.25) (`integral_feynmanKacSourceValue_mul_neg_laplacian`); regularity by
Cor 9.7.A (`isC1HolderOn_of_weak`), uniqueness by the maximum principle (`eqOn_closure_of_weak`);
`feynmanKacSourceValue_spec`. -/
theorem lemma_9_10 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {g : Euc d → ℝ}
    (hg : ∃ G : Euc d → ℝ, ContDiff ℝ 1 G ∧ ∀ x ∈ frontier U, G x = g x)
    {ν : Measure (Euc d)} {B : ℝ} (hB : 0 < B) (hν : HasDecayBound ν δ B) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) {Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAμ : IsRevuzPCAF D μ Aμ) (hAν : IsRevuzPCAF D ν Aν) :
    (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x, feynmanKacSourceValue Aμ Aν g U x * -Δ φ x) +
          ∫ x, feynmanKacSourceValue Aμ Aν g U x * φ x ∂μ = ∫ x, φ x ∂ν) ∧
      (∀ x ∈ frontier U, feynmanKacSourceValue Aμ Aν g U x = g x) ∧
      ContinuousOn (feynmanKacSourceValue Aμ Aν g U) (closure U) ∧
      IsC1HolderOn (feynmanKacSourceValue Aμ Aν g U) U (1 - δ).toNNReal ∧
      ∀ w : Euc d → ℝ, ContinuousOn w (closure U) →
        (∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x, w x * -Δ φ x) + ∫ x, w x * φ x ∂μ = ∫ x, φ x ∂ν) →
        (∀ x ∈ frontier U, w x = g x) → ∀ x ∈ closure U, w x = feynmanKacSourceValue Aμ Aν g U x := by
  obtain ⟨G, hG, hGg⟩ := hg
  have hgc : ContinuousOn g (frontier U) :=
    hG.continuous.continuousOn.congr fun x hx => (hGg x hx).symm
  exact lemma_9_10_of_continuousOn hd hS hU hgc hB hν hD hDb hUD hAμ hAν

/-! ## Corollary 9.11 -/

/-- **Corollary 9.11** (Maximum Principle). Revised paper, PDF p. 60.
Printed: `U` a `C²` domain, `u ∈ C(Ū)` with `-Δu + uµ = 0`; then `sup_{x ∈ Ū} |u(x)| = sup_{x ∈ ∂U} |u(x)|` (9.28)
("by the stopped expectation identity in the uniqueness proof of Lemma 9.10").
Lean: literal (ruling W44), with the suprema as `sSup` of the images of `Ū = closure U` and `∂U = frontier U` under `|u|` (both bounded
and nonempty), the equation in the distributional sense on `U`, `U` bounded and the standing setting of §9.1. The same holds
with the supremum over `U` on the left (`corollary_9_11_interior`). Proof: not via Lemma 9.10 (the printed justification rests on
[FdLP88, Corollary 8]; we use a self-contained route): the elementary weak maximum principle `abs_le_of_integral_mul_laplacian_eq` (mollification,
any bounded open `U`, any `µ`) gives `|u| ≤ sup_{∂U} |u|` on `Ū`, hence `≤`; `∂U ⊆ Ū` gives `≥`. -/
theorem corollary_9_11 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {u : Euc d → ℝ} (hu : ContinuousOn u (closure U))
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = 0) :
    sSup ((fun x => |u x|) '' closure U) = sSup ((fun x => |u x|) '' frontier U) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hU' := hU.toIsBoundedDomain
  have hcpt : IsCompact (closure U) := hU'.isBounded.isCompact_closure
  have habs : ContinuousOn (fun x => |u x|) (closure U) := hu.abs
  have hbddcl : BddAbove ((fun x => |u x|) '' closure U) := (hcpt.image_of_continuousOn habs).bddAbove
  have hbddF : BddAbove ((fun x => |u x|) '' frontier U) := hbddcl.mono (image_mono frontier_subset_closure)
  have hUne : U.Nonempty := hU'.isConnected.nonempty
  have hFne : (frontier U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hUne.ne_empty (eq_empty_of_frontier_eq_empty hd1 hU'.isBounded h)
  set M := sSup ((fun x => |u x|) '' frontier U) with hM
  have heq' : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * Δ φ x = ∫ x, u x * φ x ∂μ := by
    intro φ hφ hφc hφU
    have h := heq φ hφ hφc hφU
    simp only [mul_neg, integral_neg] at h
    linarith
  have hle := abs_le_of_integral_mul_laplacian_eq hd1 hU'.isOpen hU'.isBounded hu heq'
    (M := M) fun x hx => le_csSup hbddF (mem_image_of_mem _ hx)
  refine le_antisymm ?_ ?_
  · exact csSup_le (hUne.closure.image _) fun y ⟨x, hx, hxy⟩ => hxy ▸ hle x hx
  · exact csSup_le_csSup hbddcl (hFne.image _) (image_mono frontier_subset_closure)

/-- Corollary 9.11 with the supremum over `U` on the left, the form used in the proof of Lemma 9.14 ((9.40)): by continuity,
`sup_U |u| = sup_Ū |u|`. -/
theorem corollary_9_11_interior (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ} (hS : Section91Setting μ A δ)
    {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {u : Euc d → ℝ} (hu : ContinuousOn u (closure U))
    (heq : ∀ φ : Euc d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, u x * -Δ φ x) + ∫ x, u x * φ x ∂μ = 0) :
    sSup ((fun x => |u x|) '' U) = sSup ((fun x => |u x|) '' frontier U) := by
  rw [← corollary_9_11 hd hS hU hu heq]
  have hU' := hU.toIsBoundedDomain
  have habs : ContinuousOn (fun x => |u x|) (closure U) := hu.abs
  have hbddcl : BddAbove ((fun x => |u x|) '' closure U) :=
    (hU'.isBounded.isCompact_closure.image_of_continuousOn habs).bddAbove
  have hbddU : BddAbove ((fun x => |u x|) '' U) := hbddcl.mono (image_mono subset_closure)
  have hUne : U.Nonempty := hU'.isConnected.nonempty
  refine le_antisymm (csSup_le_csSup hbddcl (hUne.image _) (image_mono subset_closure)) ?_
  refine csSup_le (hUne.closure.image _) fun y ⟨x, hx, hxy⟩ => ?_
  rw [← hxy]
  have hmem : |u x| ∈ closure ((fun x => |u x|) '' U) := habs.image_closure (mem_image_of_mem _ hx)
  exact closure_minimal (fun z hz => le_csSup hbddU hz) isClosed_Iic hmem

end ParameterizedWalk.Paper
