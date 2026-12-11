import ConformalDimension.Brouwer.RayRetraction
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# B5–B6: Brouwer's fixed point theorem in every dimension

Packet PA-6, blueprint A §A9.2 (B5, B6), in every finite-dimensional real inner product space `E`.

* **B5** (`exists_fixedPoint_of_continuous`): a continuous `F : E → E` with values in the closed unit ball has a
  fixed point in the ball. If not, `‖F x - x‖ ≥ ε > 0` on the ball; a smooth `ε/2`-approximation `G`
  (`Continuous.exists_contDiff_approx`), shrunk by `1 + ε/2`, maps the ball into itself without fixed point,
  contradicting B4.
* **B6** (`exists_fixedPoint_of_convex_compact`, `brouwerFPT`): every continuous self-map of a nonempty compact convex
  set `s` has a fixed point. The nearest-point projection `projFun` onto `s` (port of `projFun`, `projFun_mem`,
  `projFun_inner_le`, `projFun_eq_self`, `projFun_dist_le`, `continuous_projFun` of
  `InteractingSLE/Foundations/Topology/Jordan/Brouwer.lean`, Phase 4, from the plane to `E`) is a continuous
  retraction of `E` onto `s`; with `s ⊆ B̄(0,R)`, apply B5 to `x ↦ R⁻¹ f (proj (R x))`. (This replaces the
  2D file's `ballScale` / `fixedPoint_transfer` / `brouwer_ball` detour: the rescaling is done inside the map.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace ConformalDimension.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Nearest-point projection onto a nonempty compact convex set (port of the 2D file's Phase 4) -/

section Projection

variable {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)

/-- Nearest-point projection of `u` onto the nonempty compact convex set `s`. -/
def projFun (u : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose

theorem projFun_mem (u : E) : projFun hconv hcomp hne u ∈ s :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose_spec.1

/-- The variational characterization of the projection. -/
theorem projFun_inner_le (u : E) {w : E} (hw : w ∈ s) :
    ⟪u - projFun hconv hcomp hne u, w - projFun hconv hcomp hne u⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (projFun_mem hconv hcomp hne u)).mp
    (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose_spec.2 w hw

/-- The projection fixes the points of `s`. -/
theorem projFun_eq_self {u : E} (hu : u ∈ s) : projFun hconv hcomp hne u = u := by
  have h := projFun_inner_le hconv hcomp hne u hu
  rw [real_inner_self_eq_norm_sq] at h
  have hz : u - projFun hconv hcomp hne u = 0 := by
    have hn := norm_nonneg (u - projFun hconv hcomp hne u)
    have : ‖u - projFun hconv hcomp hne u‖ = 0 := by nlinarith
    rwa [norm_eq_zero] at this
  rw [sub_eq_zero] at hz
  exact hz.symm

/-- The projection is nonexpansive. -/
theorem projFun_dist_le (u₁ u₂ : E) :
    ‖projFun hconv hcomp hne u₁ - projFun hconv hcomp hne u₂‖ ≤ ‖u₁ - u₂‖ := by
  set v₁ := projFun hconv hcomp hne u₁
  set v₂ := projFun hconv hcomp hne u₂
  have hb1 : 0 ≤ ⟪u₁ - v₁, v₁ - v₂⟫ := by
    have h := projFun_inner_le hconv hcomp hne u₁ (projFun_mem hconv hcomp hne u₂)
    rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right] at h
    linarith
  have hb2 : ⟪u₂ - v₂, v₁ - v₂⟫ ≤ 0 :=
    projFun_inner_le hconv hcomp hne u₂ (projFun_mem hconv hcomp hne u₁)
  have decomp : ⟪u₁ - u₂, v₁ - v₂⟫
      = ⟪u₁ - v₁, v₁ - v₂⟫ - ⟪u₂ - v₂, v₁ - v₂⟫ + ⟪v₁ - v₂, v₁ - v₂⟫ := by
    have hsum : u₁ - u₂ = (u₁ - v₁ - (u₂ - v₂)) + (v₁ - v₂) := by abel
    rw [← inner_sub_left, ← inner_add_left, ← hsum]
  have key : ‖v₁ - v₂‖ ^ 2 ≤ ⟪u₁ - u₂, v₁ - v₂⟫ := by
    rw [decomp, ← real_inner_self_eq_norm_sq]; linarith
  have hcs : ⟪u₁ - u₂, v₁ - v₂⟫ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (v₁ - v₂)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := by
      rw [← pow_two]; exact le_trans key hcs
    exact le_of_mul_le_mul_right hsq hpos

theorem continuous_projFun : Continuous (projFun hconv hcomp hne) :=
  (LipschitzWith.mk_one (fun u₁ u₂ => by
    rw [dist_eq_norm, dist_eq_norm]; exact projFun_dist_le hconv hcomp hne u₁ u₂)).continuous

end Projection

variable [FiniteDimensional ℝ E]

/-- **B5.** A continuous map `F : E → E` with values in the closed unit ball has a fixed point (in the ball). -/
theorem exists_fixedPoint_of_continuous {F : E → E} (hF : Continuous F) (hB : ∀ x : E, ‖F x‖ ≤ 1) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ F x = x := by
  by_contra hcon
  push Not at hcon
  -- a positive lower bound for `‖F x - x‖` on the ball
  have hφc : Continuous fun x : E => ‖F x - x‖ := (hF.sub continuous_id).norm
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hφc.continuousOn
  set ε := ‖F x₀ - x₀‖ with hε
  have hεpos : 0 < ε :=
    norm_pos_iff.2 (sub_ne_zero.2 (hcon x₀ (mem_closedBall_zero_iff.1 hx₀)))
  -- a smooth approximation, shrunk into the ball
  obtain ⟨G, hG, hGF, -⟩ := hF.exists_contDiff_approx (ε := fun _ => ε / 2) 1 continuous_const
    (fun _ => by positivity)
  set c : ℝ := (1 + ε / 2)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hc1 : c * (1 + ε / 2) = 1 := by rw [hc]; field_simp
  have hGnorm : ∀ x, ‖G x‖ < 1 + ε / 2 := fun x => by
    have h1 : ‖G x‖ ≤ ‖F x‖ + dist (G x) (F x) := by
      rw [dist_eq_norm]
      calc ‖G x‖ = ‖F x + (G x - F x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖F x‖ + ‖G x - F x‖ := norm_add_le _ _
    linarith [hB x, hGF x]
  set H : E → E := fun x => c • G x with hH
  have hHc : ContDiff ℝ 1 H := by
    have h1 : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) G := hG
    exact (by simpa using h1 : ContDiff ℝ 1 G).const_smul c
  have hHB : ∀ x : E, ‖x‖ ≤ 1 → ‖H x‖ ≤ 1 := fun x _ => by
    rw [hH, norm_smul, Real.norm_of_nonneg hcpos.le]
    calc c * ‖G x‖ ≤ c * (1 + ε / 2) := by gcongr; exact (hGnorm x).le
      _ = 1 := hc1
  obtain ⟨x, hx, hHx⟩ := exists_fixedPoint_of_contDiff hHc hHB
  have hGH : ‖G x - H x‖ ≤ ε / 2 := by
    have h1 : G x - H x = (1 - c) • G x := by rw [hH]; module
    have h1c : 0 ≤ 1 - c := by
      have : c ≤ 1 := by rw [hc]; exact inv_le_one_of_one_le₀ (by linarith)
      linarith
    rw [h1, norm_smul, Real.norm_of_nonneg h1c]
    calc (1 - c) * ‖G x‖ ≤ (1 - c) * (1 + ε / 2) := by gcongr; exact (hGnorm x).le
      _ = ε / 2 := by linear_combination -hc1
  have hlt : ‖F x - x‖ < ε := by
    calc ‖F x - x‖ = ‖(F x - G x) + (G x - H x)‖ := by rw [hHx]; abel_nf
      _ ≤ ‖F x - G x‖ + ‖G x - H x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_lt_of_le _ hGH
        rw [← dist_eq_norm, dist_comm]; exact hGF x
      _ = ε := by ring
  exact absurd (hmin (mem_closedBall_zero_iff.2 hx)) (not_le.2 hlt)


/-- **B6 (Brouwer's fixed point theorem, function form).** A map continuous on a nonempty compact convex set `s` of
a finite-dimensional real inner product space and mapping `s` into itself has a fixed point in `s`. -/
theorem exists_fixedPoint_of_convex_compact {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s)
    (hne : s.Nonempty) {f : E → E} (hf : ContinuousOn f s) (hmaps : MapsTo f s s) :
    ∃ x ∈ s, f x = x := by
  obtain ⟨R, hR, hsub⟩ := hcomp.isBounded.subset_closedBall_lt 0 0
  set P := projFun hconv hcomp hne with hP
  have hPc : Continuous P := continuous_projFun hconv hcomp hne
  have hPs : ∀ u, P u ∈ s := projFun_mem hconv hcomp hne
  set F : E → E := fun x => R⁻¹ • f (P (R • x)) with hF
  have hfP : Continuous fun x : E => f (P (R • x)) :=
    hf.comp_continuous (hPc.comp (continuous_const_smul R)) fun x => hPs _
  have hFc : Continuous F := hfP.const_smul _
  have hFB : ∀ x, ‖F x‖ ≤ 1 := fun x => by
    have h1 : ‖f (P (R • x))‖ ≤ R :=
      mem_closedBall_zero_iff.1 (hsub (hmaps (hPs (R • x))))
    rw [hF, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    calc R⁻¹ * ‖f (P (R • x))‖ ≤ R⁻¹ * R := by gcongr
      _ = 1 := inv_mul_cancel₀ hR.ne'
  obtain ⟨x, -, hx⟩ := exists_fixedPoint_of_continuous hFc hFB
  have hRx : f (P (R • x)) = R • x := by
    have h := congrArg (fun y => R • y) hx
    simpa [hF, smul_smul, mul_inv_cancel₀ hR.ne'] using h
  have hmem : R • x ∈ s := hRx ▸ hmaps (hPs (R • x))
  refine ⟨R • x, hmem, ?_⟩
  rwa [hP, projFun_eq_self hconv hcomp hne hmem] at hRx

/-- **B6 (Brouwer's fixed point theorem).** Every continuous self-map of a nonempty compact convex subset of a
finite-dimensional real inner product space has a fixed point. Same interface as the 2D
`InteractingSLE.Foundations.Jordan.Brouwer.brouwerFPT`. -/
theorem brouwerFPT : ∀ s : Set E, Convex ℝ s → IsCompact s → s.Nonempty →
    ∀ f : C(s, s), ∃ x, f x = x := by
  intro s hconv hcomp hne f
  set P := projFun hconv hcomp hne
  have hPs : ∀ u, P u ∈ s := projFun_mem hconv hcomp hne
  set f' : E → E := fun u => (f ⟨P u, hPs u⟩ : E) with hf'
  have hf'c : Continuous f' :=
    continuous_subtype_val.comp ((map_continuous f).comp
      ((continuous_projFun hconv hcomp hne).subtype_mk _))
  obtain ⟨x, hxs, hx⟩ := exists_fixedPoint_of_convex_compact hconv hcomp hne hf'c.continuousOn
    (fun u _ => (f ⟨P u, hPs u⟩).2)
  have hPx : P x = x := projFun_eq_self hconv hcomp hne hxs
  refine ⟨⟨x, hxs⟩, Subtype.ext ?_⟩
  have h1 : (⟨P x, hPs x⟩ : s) = ⟨x, hxs⟩ := Subtype.ext hPx
  rw [← h1]
  exact hx.trans hPx.symm

/-- Brouwer's fixed point theorem for the closed unit ball. -/
theorem brouwer_closedBall_one (f : C(closedBall (0 : E) 1, closedBall (0 : E) 1)) : ∃ x, f x = x :=
  brouwerFPT _ (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    ⟨0, mem_closedBall_self zero_le_one⟩ f

end ConformalDimension.Brouwer
