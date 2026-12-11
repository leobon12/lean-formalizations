import ParameterizedWalk.Glue.AdmissibleMass
import ParameterizedWalk.Coupling.DeltaBound
import ParameterizedWalk.Coupling.ReferenceInput
import ParameterizedWalk.Frozen.WalkLaw
import ParameterizedWalk.Frozen.ShapeCondition
import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Frozen.StandingDomains

/-!
# The outer domain and the outer graph of Paper §§6–7

Blueprint W4, *Setup (S)* and *Setup* of §7: `U_∘ = B_{ρ₁}(U)`, the outer graph is the reference graph of `U_∘`, on which Theorem 7.1 is proved. Theorem 7.D(c) transfers to the reference
graph of `U` by Lemma 2.22 (`MainTheorems.lean`).

* `CouplingHypotheses`: (S) with (A) or (B);
* `IsOuterDomain`, `exists_isOuterDomain`, and its consequences;
* `Theorem71Statement`: Paper Theorem 7.1, (7.0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

variable {d : ℕ}

/-- The hypotheses (S) with (A) or (B) of blueprint W4, for the domain `U`: exactly the hypotheses of Theorems 1.8, 1.9, 1.10. The clock `A` is any strict PCAF of `μ` with full support. -/
structure CouplingHypotheses (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Prop where
  domains : StandingDomains d U D
  admissible : IsAdmissible D μ
  tilings : IsTilingSequenceFor G D
  pcaf : IsRevuzPCAF D μ A
  fullSupport : HasFullSupport D A
  /-- (A): `μ` is Lebesgue measure and (A1) `d = 2`, (A2) finite tilings with the volume condition, or (A3) the shape condition; (B): finite tilings and the shape condition. -/
  case : (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
    ((∀ n, Finite (G n).V) ∧ ShapeCondition G)

/-- `U_∘ = B_{ρ₁}(U)` with the closed `2ρ₁`-neighbourhood of `U` inside `D` (blueprint W4 §7, *Setup*: `0 < ρ₁ < ½ d(U, ∂D)`). -/
def IsOuterDomain (U Uo D : Set (Euc d)) : Prop :=
  ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ Uo = thickening ρ₁ U ∧ cthickening (2 * ρ₁) U ⊆ D

/-- The thickening of a preconnected set is preconnected. -/
lemma isPreconnected_thickening {U : Set (Euc d)} (hU : IsPreconnected U) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (thickening ρ U) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [isPreconnected_empty]
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
  refine ⟨U ∪ ball x ρ, union_subset (self_subset_thickening hρ U) ?_, Or.inl hx₀, Or.inr hxy, ?_⟩
  · exact ball_subset_thickening hx ρ
  · exact hU.union x hx (mem_ball_self hρ) ((convex_ball x ρ).isPreconnected)

/-- An outer domain exists. -/
theorem exists_isOuterDomain {U D : Set (Euc d)} (hD : IsOpen D) (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D) :
    ∃ Uo, IsOuterDomain U Uo D := by
  obtain ⟨ε, hε, hsub⟩ := hUb.isCompact_closure.exists_cthickening_subset_open hD hUD
  rw [cthickening_closure] at hsub
  exact ⟨_, ε / 2, by positivity, rfl, by rwa [mul_div_cancel₀ _ (two_ne_zero)]⟩

namespace IsOuterDomain

variable {U Uo D : Set (Euc d)}

lemma isOpen (h : IsOuterDomain U Uo D) : IsOpen Uo := by
  obtain ⟨ρ, -, rfl, -⟩ := h
  exact isOpen_thickening

lemma subset (h : IsOuterDomain U Uo D) : U ⊆ Uo := by
  obtain ⟨ρ, hρ, rfl, -⟩ := h
  exact self_subset_thickening hρ U

lemma isConnected (h : IsOuterDomain U Uo D) (hU : IsConnected U) : IsConnected Uo := by
  obtain ⟨ρ, hρ, rfl, -⟩ := h
  exact ⟨hU.nonempty.mono (self_subset_thickening hρ U), isPreconnected_thickening hU.isPreconnected hρ⟩

lemma isBounded (h : IsOuterDomain U Uo D) (hU : Bornology.IsBounded U) : Bornology.IsBounded Uo := by
  obtain ⟨ρ, -, rfl, -⟩ := h
  exact hU.thickening

lemma closure_subset (h : IsOuterDomain U Uo D) : closure Uo ⊆ D := by
  obtain ⟨ρ, hρ, rfl, hsub⟩ := h
  refine (closure_thickening_subset_cthickening ρ U).trans ((cthickening_mono ?_ U).trans hsub)
  linarith

end IsOuterDomain

/-- **Paper Theorem 7.1, (7.0)**: on the outer graph of `U`, for each `ε > 0` and all large `n`, every `z ∈ U` has a coupling of the walk from `z^n` and of `B` from `z` (which drives
the time change `X^z`) with `P[Δ^{n,z} > 2ε] ≤ ε`, for every start selection and every walk family. -/
def Theorem71Statement : Prop :=
  ∀ (d : ℕ) (U Uo D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (A : BrownianPath d → ℝ≥0 → ℝ≥0)
    (hH : CouplingHypotheses U D μ G A) (hUo : IsOuterDomain U Uo D)
    (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U), IsStartSelection G U s →
    ∀ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) Uo),
      (∀ᶠ n in atTop, IsParamWalk (G n) (hH.tilings.locallyFinite n) Uo μ (𝓧 n)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ U,
      ∃ Q : Measure ((𝓧 n).Ω × BrownianPath d), IsProbabilityMeasure Q ∧
        Q.fst = (𝓧 n).P (includeCells (G n) hUo.subset (s n z)) ∧ Q.snd = euclideanWienerLaw d ∧
        Q {p | ¬ DeltaBound (fun v : closedCellsMeeting (G n) Uo => (G n).pos v) U ((𝓧 n).trajectory p.1)
          (timeChangedPath D A (startAt z p.2)) ε} ≤ ENNReal.ofReal ε

end ParameterizedWalk
