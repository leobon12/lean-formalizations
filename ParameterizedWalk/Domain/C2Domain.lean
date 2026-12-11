import BouRabeeGwynne.PaperObjects
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bounded domains, bounded `C²` domains and the uniform exterior ball condition

Paper §9.1 (revised version of 7 Dec 2026, PDF pp. 55–57) works with a bounded domain `U` (Prop 9.7) and with a
bounded `C²` domain (Lemma 9.2). Nothing of this kind exists in Mathlib or in the libraries we reuse, so this file
fixes the definitions (packet PW2-P1; the next packet of track T3 builds on them).

* `IsBoundedDomain U`: `U` is open, connected (in particular nonempty) and bounded.
* `IsBoundedC2Domain U`: a bounded domain with a **`C²` local defining function**: there are an open set `N ⊇ ∂U`
  and `ρ : ℝ^d → ℝ`, `C²` on `N`, with `U ∩ N = {x ∈ N : ρ x < 0}` and `∇ρ ≠ 0` on `∂U`. This is the
  defining-function form of the usual definition of a domain with `C²` boundary. It is equivalent to the local-graph
  form (near each boundary point, after a rigid motion, `U` is the region above the graph of a `C²` function): given
  `ρ`, the implicit function theorem gives the graphs; given the graphs, `γ(x') - x_d` are local defining functions
  (gradients pointing outward), glued by a partition of unity on a neighbourhood of the compact `∂U`. The equivalence
  is not formalized; only this form is used.
* `HasExteriorBalls U r` (the uniform exterior ball condition (EB) of blueprint W5 Convention 9.0(c)): every
  `p ∈ ∂U` is on the boundary of a ball `B_r(q)`, `|p - q| = r`, that does not meet `U`.
* `IsBoundedC2Domain.exists_hasExteriorBalls`: **bounded `C²` domains satisfy (EB)**. Proof: with `K = ∂U` compact,
  `|∇ρ| ≥ g₀ > 0` on `K` and `‖D²ρ‖ ≤ M` on a closed `r₁`-neighbourhood of `K` inside `N`, Taylor's formula gives
  `ρ(x) ≥ ⟪∇ρ(p), x - p⟫ - M |x - p|²` near `p ∈ K`, and on `B_r(p + r n)`, `n = ∇ρ(p)/|∇ρ(p)|`,
  `⟪n, x - p⟫ > |x - p|²/(2r)`; so `ρ > 0` there once `r ≤ min(r₁/2, g₀/(2M))`.
* `isBoundedC2Domain_ball`: balls are bounded `C²` domains (`ρ(x) = |x - q|² - R²`).
-/

open Metric Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- A **bounded domain**: a connected (hence nonempty), bounded, open subset of `ℝ^d`. -/
structure IsBoundedDomain (U : Set (Euc d)) : Prop where
  isOpen : IsOpen U
  isConnected : IsConnected U
  isBounded : Bornology.IsBounded U

/-- The **uniform exterior ball condition** with radius `r > 0` (blueprint W5 Convention 9.0(c)): every boundary
point `p` lies on the sphere of a ball `B_r(q)` (`|p - q| = r`) that does not meet `U`. -/
def HasExteriorBalls (U : Set (Euc d)) (r : ℝ) : Prop :=
  0 < r ∧ ∀ p ∈ frontier U, ∃ q : Euc d, dist p q = r ∧ Disjoint (ball q r) U

/-- A **bounded `C²` domain**: a bounded domain with a `C²` local defining function, i.e. an open set `N ⊇ ∂U` and
`ρ : ℝ^d → ℝ`, `C²` on `N`, such that `U ∩ N = {x ∈ N : ρ(x) < 0}` and `∇ρ(p) ≠ 0` (equivalently
`Dρ(p) ≠ 0`) for every `p ∈ ∂U`. -/
structure IsBoundedC2Domain (U : Set (Euc d)) : Prop where
  toIsBoundedDomain : IsBoundedDomain U
  exists_definingFunction : ∃ (N : Set (Euc d)) (ρ : Euc d → ℝ), IsOpen N ∧ frontier U ⊆ N ∧
    ContDiffOn ℝ 2 ρ N ∧ (∀ x ∈ N, x ∈ U ↔ ρ x < 0) ∧ ∀ p ∈ frontier U, fderiv ℝ ρ p ≠ 0

theorem HasExteriorBalls.pos {U : Set (Euc d)} {r : ℝ} (h : HasExteriorBalls U r) : 0 < r := h.1

/-- An open set disjoint from `U` is disjoint from its closure. -/
theorem HasExteriorBalls.disjoint_closure {U : Set (Euc d)} {q : Euc d} {r : ℝ}
    (h : Disjoint (ball q r) U) : Disjoint (ball q r) (closure U) :=
  h.closure_right isOpen_ball

/-- Points of an open set `U` disjoint from `B_r(q)` are at distance `> r` from `q`. -/
theorem lt_norm_sub_of_disjoint_ball {U : Set (Euc d)} (hU : IsOpen U) {q : Euc d} {r : ℝ} (hr : 0 < r)
    (h : Disjoint (ball q r) U) {y : Euc d} (hy : y ∈ U) : r < ‖y - q‖ := by
  have hsub : U ⊆ (ball q r)ᶜ := fun z hz hzb => Set.disjoint_left.mp h hzb hz
  have hint : U ⊆ interior (ball q r)ᶜ := interior_maximal hsub hU
  rw [interior_compl, closure_ball q hr.ne'] at hint
  have := hint hy
  rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at this
  exact this

/-- Points of `closure U` (`U` disjoint from `B_r(q)`) are at distance `≥ r` from `q`. -/
theorem le_norm_sub_of_disjoint_ball {U : Set (Euc d)} {q : Euc d} {r : ℝ}
    (h : Disjoint (ball q r) U) {y : Euc d} (hy : y ∈ closure U) : r ≤ ‖y - q‖ := by
  have h' := HasExteriorBalls.disjoint_closure h
  by_contra hlt
  rw [not_le] at hlt
  exact Set.disjoint_left.mp h' (show y ∈ ball q r by rw [mem_ball, dist_eq_norm]; exact hlt) hy

/-- Second-order Taylor lower bound: if `‖D²ρ‖ ≤ M` on `B̄_R(p)`, then
`ρ(x) ≥ ρ(p) + Dρ(p)(x - p) - M |x - p|²` on `B̄_R(p)`. -/
theorem taylor_lower_bound {ρ : Euc d → ℝ} {p : Euc d} {R M : ℝ}
    (hρ : ∀ z ∈ closedBall p R, DifferentiableAt ℝ ρ z)
    (hρ' : ∀ z ∈ closedBall p R, DifferentiableAt ℝ (fderiv ℝ ρ) z)
    (hM : ∀ z ∈ closedBall p R, ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ M) {x : Euc d} (hx : x ∈ closedBall p R) :
    ρ p + fderiv ℝ ρ p (x - p) - M * ‖x - p‖ ^ 2 ≤ ρ x := by
  set s : Set (Euc d) := closedBall p ‖x - p‖ with hs
  have hsR : s ⊆ closedBall p R := closedBall_subset_closedBall (by rwa [mem_closedBall, dist_eq_norm] at hx)
  have hsc : Convex ℝ s := convex_closedBall p _
  have hps : p ∈ s := mem_closedBall_self (norm_nonneg _)
  have hxs : x ∈ s := by rw [hs, mem_closedBall, dist_eq_norm]
  -- the first derivative moves by at most `M |z - p|`
  have hD : ∀ z ∈ s, ‖fderiv ℝ ρ z - fderiv ℝ ρ p‖ ≤ M * ‖x - p‖ := by
    intro z hz
    have h1 := hsc.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ ρ) (C := M)
      (fun w hw => hρ' w (hsR hw)) (fun w hw => hM w (hsR hw)) hps hz
    have hzp : ‖z - p‖ ≤ ‖x - p‖ := by rwa [hs, mem_closedBall, dist_eq_norm] at hz
    have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ ρ) p)).trans (hM p (hsR hps))
    exact h1.trans (mul_le_mul_of_nonneg_left hzp hM0)
  set L := fderiv ℝ ρ p
  set φ : Euc d → ℝ := fun z => ρ z - L (z - p) with hφ
  have hφd : ∀ z ∈ s, HasFDerivWithinAt φ (fderiv ℝ ρ z - L) s z := by
    intro z hz
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ z) z := (hρ z (hsR hz)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : Euc d => L (w - p)) L z := by
      have : (fun w : Euc d => L (w - p)) = fun w => L w - L p := funext fun w => map_sub L w p
      rw [this]
      exact L.hasFDerivAt.sub_const (L p)
    exact (h1.sub h2).hasFDerivWithinAt
  have hmv := hsc.norm_image_sub_le_of_norm_hasFDerivWithin_le hφd hD hps hxs
  have hφp : φ p = ρ p := by simp [hφ]
  have hφx : φ x = ρ x - L (x - p) := rfl
  rw [hφp, hφx, Real.norm_eq_abs] at hmv
  have := (abs_le.mp hmv).1
  nlinarith [norm_nonneg (x - p)]

/-- **Bounded `C²` domains satisfy the uniform exterior ball condition (EB).** -/
theorem IsBoundedC2Domain.exists_hasExteriorBalls {U : Set (Euc d)} (hU : IsBoundedC2Domain U) :
    ∃ r, HasExteriorBalls U r := by
  obtain ⟨N, ρ, hN, hKN, hρ, hUN, hgrad⟩ := hU.exists_definingFunction
  have hK : IsCompact (frontier U) :=
    hU.toIsBoundedDomain.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  rcases (frontier U).eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun p hp => ?_⟩
    rw [hKe] at hp
    exact absurd hp (notMem_empty p)
  obtain ⟨r₁, hr₁, hthick⟩ := hK.exists_cthickening_subset_open hN hKN
  have hKc : IsCompact (cthickening r₁ (frontier U)) := hK.cthickening
  have hρ1 : ContDiffOn ℝ 1 (fderiv ℝ ρ) N := hρ.fderiv_of_isOpen hN (by norm_num)
  have hD1 : ContinuousOn (fderiv ℝ ρ) N := hρ.continuousOn_fderiv_of_isOpen hN (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) N := hρ1.continuousOn_fderiv_of_isOpen hN le_rfl
  have hdiff : ∀ z ∈ N, DifferentiableAt ℝ ρ z := fun z hz =>
    (hρ.differentiableOn (by norm_num)).differentiableAt (hN.mem_nhds hz)
  have hdiff' : ∀ z ∈ N, DifferentiableAt ℝ (fderiv ℝ ρ) z := fun z hz =>
    (hρ1.differentiableOn one_ne_zero).differentiableAt (hN.mem_nhds hz)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ ρ)) (hD2.mono hthick)
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne ((hD1.mono hKN).norm)
  set g₀ := ‖fderiv ℝ ρ p₀‖ with hg₀def
  have hg₀ : 0 < g₀ := norm_pos_iff.2 (hgrad p₀ hp₀)
  set M' := max M 1 with hM'def
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r := min (r₁ / 2) (g₀ / (2 * M')) with hrdef
  have hr : 0 < r := lt_min (half_pos hr₁) (by positivity)
  have hr2 : 2 * r ≤ r₁ := by have := min_le_left (r₁ / 2) (g₀ / (2 * M')); linarith
  have hrg : 2 * r * M' ≤ g₀ := by
    have := min_le_right (r₁ / 2) (g₀ / (2 * M'))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨r, hr, fun p hp => ?_⟩
  set v := gradient ρ p with hvdef
  have hv : ‖v‖ = ‖fderiv ℝ ρ p‖ := by
    rw [hvdef, gradient]
    exact LinearIsometryEquiv.norm_map _ _
  have hvg : g₀ ≤ ‖v‖ := hv ▸ hmin hp
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hg₀ hvg
  have hLv : ∀ w : Euc d, fderiv ℝ ρ p w = ⟪v, w⟫ := fun w => by
    rw [hvdef, gradient, InnerProductSpace.toDual_symm_apply]
  set n : Euc d := ‖v‖⁻¹ • v with hndef
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  refine ⟨p + r • n, ?_, ?_⟩
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hn, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
  rw [Set.disjoint_left]
  intro x hx hxU
  rw [mem_ball, dist_eq_norm] at hx
  -- `x` is close to `p`
  have hxp : ‖x - p‖ < 2 * r := by
    have h1 : x - p = (x - (p + r • n)) + r • n := by abel
    have h2 : ‖r • n‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    calc ‖x - p‖ = ‖(x - (p + r • n)) + r • n‖ := by rw [← h1]
      _ ≤ ‖x - (p + r • n)‖ + ‖r • n‖ := norm_add_le _ _
      _ < r + r := by rw [h2]; linarith
      _ = 2 * r := by ring
  have hball : closedBall p r₁ ⊆ N :=
    (closedBall_subset_cthickening hp r₁).trans hthick
  have hxB : x ∈ closedBall p r₁ := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hxN : x ∈ N := hball hxB
  have hpN : p ∈ N := hKN hp
  -- `ρ p ≥ 0` as `p ∉ U`
  have hpU : p ∉ U := by
    rw [hU.toIsBoundedDomain.isOpen.frontier_eq] at hp
    exact hp.2
  have hρp : 0 ≤ ρ p := by
    by_contra hneg
    exact hpU ((hUN p hpN).2 (lt_of_not_ge hneg))
  -- Taylor
  have htay := taylor_lower_bound (ρ := ρ) (p := p) (R := r₁) (M := M')
    (fun z hz => hdiff z (hball hz)) (fun z hz => hdiff' z (hball hz))
    (fun z hz => (hM z ((closedBall_subset_cthickening hp r₁) hz)).trans (le_max_left _ _)) hxB
  rw [hLv] at htay
  -- the ball condition: `|x - p|² < 2 r ⟪n, x - p⟫`
  have hin : ‖x - p‖ ^ 2 < 2 * r * ⟪n, x - p⟫ := by
    have h1 : x - (p + r • n) = (x - p) - r • n := by abel
    have h2 : ‖(x - p) - r • n‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * r * ⟪n, x - p⟫ + r ^ 2 := by
      rw [@norm_sub_sq_real, inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_comm]
      ring
    have h3 : ‖(x - p) - r • n‖ ^ 2 < r ^ 2 := by
      rw [← h1]; exact pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
    linarith
  have hvn : ⟪v, x - p⟫ = ‖v‖ * ⟪n, x - p⟫ := by
    rw [hndef, inner_smul_left]
    simp only [conj_trivial]
    field_simp
  rw [hvn] at htay
  have hρx : 0 < ρ x := by
    have ha := sq_nonneg ‖x - p‖
    have h1 : ‖v‖ * ‖x - p‖ ^ 2 < 2 * r * (‖v‖ * ⟪n, x - p⟫) := by
      have := mul_lt_mul_of_pos_left hin hvpos
      linarith
    have h2 : 2 * r * M' * ‖x - p‖ ^ 2 ≤ ‖v‖ * ‖x - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hrg.trans hvg) ha
    have h3 : 0 < 2 * r * (‖v‖ * ⟪n, x - p⟫ - M' * ‖x - p‖ ^ 2) := by nlinarith
    have h4 : 0 < ‖v‖ * ⟪n, x - p⟫ - M' * ‖x - p‖ ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      nlinarith
    linarith
  exact absurd ((hUN x hxN).1 hxU) (not_lt.2 hρx.le)

/-- Balls are bounded `C²` domains: `ρ(x) = |x - q|² - R²`. -/
theorem isBoundedC2Domain_ball (q : Euc d) {R : ℝ} (hR : 0 < R) : IsBoundedC2Domain (ball q R) := by
  refine ⟨⟨isOpen_ball, (convex_ball q R).isConnected (nonempty_ball.2 hR), isBounded_ball⟩, ?_⟩
  refine ⟨univ, fun x => ‖x - q‖ ^ 2 - R ^ 2, isOpen_univ, subset_univ _, ?_, ?_, ?_⟩
  · exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn
  · intro x _
    rw [mem_ball, dist_eq_norm, sub_neg]
    exact ⟨fun h => pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num),
      fun h => lt_of_pow_lt_pow_left₀ 2 hR.le h⟩
  · intro p hp
    rw [frontier_ball q hR.ne', mem_sphere, dist_eq_norm] at hp
    have hder : HasFDerivAt (fun x : Euc d => ‖x - q‖ ^ 2 - R ^ 2)
        (2 • (innerSL ℝ (p - q)).comp (ContinuousLinearMap.id ℝ (Euc d))) p :=
      (((hasFDerivAt_id p).sub_const q).norm_sq).sub_const _
    rw [hder.fderiv]
    intro h0
    have := congrArg (fun L : Euc d →L[ℝ] ℝ => L (p - q)) h0
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      nsmul_eq_mul, Nat.cast_ofNat] at this
    rw [show (0 : Euc d →L[ℝ] ℝ) (p - q) = 0 from rfl] at this
    rw [hp] at this
    have : R ^ 2 = 0 := by linarith
    exact hR.ne' (pow_eq_zero_iff (by norm_num) |>.mp this)

end ParameterizedWalk
