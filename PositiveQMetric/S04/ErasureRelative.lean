import PositiveQMetric.S04.AlmostSuperadditive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# SV-04.6: the relative-domain form of the erasure inequality (4.8)

Lemma 4.3, paper p. 19, source text lines 1004–1036; blueprint SV-04.6's
relative-domain formulation. When the coarse density is controlled only on
the convex compact domain `U` (oscillation of `φ` at most `osc` between points
of `U` at Euclidean distance `≤ 8√d(L+1)r`), the inequality (4.8) still holds:

`a e^{-2ξ osc} / (12√d(L+1)) · D_φ(x,y;U) ≤ D_{φ+ψ}(x,y;U)`.

Proof (SIMPLER than reworking the stopping argument): replace `φ` by
`φ ∘ π_U`, where `π_U` is the nearest-point projection onto `U`. It agrees with
`φ` on `U`, so neither side of (4.8) changes, and it is `1`-Lipschitz, so the
ambient oscillation hypothesis of `S04.erase_bad_clusters_local` (on the cube
`B̄_{8(L+1)r}` around each relevant mesh center, anchor at the center) follows
from the hypothesis on `U`. The theorem `erase_bad_clusters_relative` has
literally the statement of §7's named input `S04WeightedErasureInput`
(`PositiveQMetric/S07/Inputs.lean:43`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)

namespace PositiveQMetric
namespace S04

variable {d : ℕ}

/-- Nearest-point projection onto a nonempty compact convex set. -/
def convexProj {U : Set (Space d)} (hne : U.Nonempty) (hc : IsCompact U) (hcv : Convex ℝ U)
    (u : Space d) : Space d :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv u)

theorem convexProj_mem {U : Set (Space d)} (hne : U.Nonempty) (hc : IsCompact U)
    (hcv : Convex ℝ U) (u : Space d) : convexProj hne hc hcv u ∈ U :=
  (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv u)).1

theorem convexProj_inner_le {U : Set (Space d)} (hne : U.Nonempty) (hc : IsCompact U)
    (hcv : Convex ℝ U) (u : Space d) :
    ∀ w ∈ U, inner ℝ (u - convexProj hne hc hcv u) (w - convexProj hne hc hcv u) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hcv (convexProj_mem hne hc hcv u)).1
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv u)).2

theorem convexProj_of_mem {U : Set (Space d)} (hne : U.Nonempty) (hc : IsCompact U)
    (hcv : Convex ℝ U) {u : Space d} (hu : u ∈ U) : convexProj hne hc hcv u = u := by
  have h := convexProj_inner_le hne hc hcv u u hu
  set v := convexProj hne hc hcv u
  have h' : inner ℝ (u - v) (u - v) ≤ 0 := h
  rw [real_inner_self_eq_norm_sq] at h'
  have : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

theorem convexProj_nonexpansive {U : Set (Space d)} (hne : U.Nonempty) (hc : IsCompact U)
    (hcv : Convex ℝ U) (u v : Space d) :
    ‖convexProj hne hc hcv u - convexProj hne hc hcv v‖ ≤ ‖u - v‖ := by
  set a := convexProj hne hc hcv u
  set b := convexProj hne hc hcv v
  have h1 : inner ℝ (u - a) (b - a) ≤ 0 := convexProj_inner_le hne hc hcv u b (convexProj_mem hne hc hcv v)
  have h2 : inner ℝ (v - b) (a - b) ≤ 0 := convexProj_inner_le hne hc hcv v a (convexProj_mem hne hc hcv u)
  have hkey : ‖a - b‖ ^ 2 ≤ inner ℝ (u - v) (a - b) := by
    have e1 : inner ℝ (u - a) (b - a) = -inner ℝ (u - a) (a - b) := by
      rw [← inner_neg_right, neg_sub]
    have e2 : inner ℝ (u - v) (a - b) = inner ℝ (u - a) (a - b) + inner ℝ (a - b) (a - b) + inner ℝ (b - v) (a - b) := by
      rw [← inner_add_left, ← inner_add_left]; congr 1; abel
    have e3 : inner ℝ (b - v) (a - b) = -inner ℝ (v - b) (a - b) := by
      rw [← inner_neg_left, neg_sub]
    rw [e2, real_inner_self_eq_norm_sq, e3]
    linarith
  have hcs : inner ℝ (u - v) (a - b) ≤ ‖u - v‖ * ‖a - b‖ := real_inner_le_norm _ _
  by_cases h0 : ‖a - b‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem continuous_convexProj {U : Set (Space d)} (hne : U.Nonempty) (hc : IsCompact U)
    (hcv : Convex ℝ U) : Continuous (convexProj hne hc hcv) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous
  simpa [dist_eq_norm] using convexProj_nonexpansive hne hc hcv u v

/-- SV-04.6, relative-domain form of (4.8); literally the statement of §7's
named input `S04WeightedErasureInput`. -/
theorem erase_bad_clusters_relative (hd : 3 ≤ d) :
    ∀ (ξ : ℝ), 0 < ξ → ∀ (φ ψ : Space d → ℝ), Continuous φ → Continuous ψ →
    ∀ (U : Set (Space d)), IsCompact U → Convex ℝ U →
    ∀ (r a osc : ℝ) (L : ℕ), 0 < r → 0 < a → 0 ≤ osc →
    ∀ bad : (Fin d → ℤ) → Prop, S04.BadComponentsSmall bad L →
    (∀ z, (∃ x ∈ U, ∀ i, |x i - HigherDimLFPP.DGZ.latPt r z i| ≤ r) →
      ¬ bad z → r * a ≤ HigherDimLQGMetric.DGZ.acrossDist ξ ψ
      (HigherDimLFPP.DGZ.latPt r z) (2*r) r) →
    (∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≤ 8 * Real.sqrt d * (L+1) * r →
      |φ x - φ y| ≤ osc) →
    ∀ x ∈ U, ∀ y ∈ U,
      (∃ i, 6 * ((L : ℝ)+1) * r < |x i - y i|) →
      a * Real.exp (-2*ξ*osc) / (12 * Real.sqrt d * (L+1)) *
        HigherDimLFPP.lfppDistOn ξ φ U x y ≤
          HigherDimLFPP.lfppDistOn ξ (φ + ψ) U x y := by
  intro ξ hξ φ ψ hφ hψ U hUc hUcv r a osc L hr ha hosc bad hsmall hshell hoscU x hx y hy hsep
  have hne : U.Nonempty := ⟨x, hx⟩
  let π := convexProj hne hUc hUcv
  have hπc : Continuous π := continuous_convexProj hne hUc hUcv
  let φ' : Space d → ℝ := fun z => φ (π z)
  have hφ' : Continuous φ' := hφ.comp hπc
  have hφ'U : ∀ z ∈ U, φ' z = φ z := fun z hz => by
    simp only [φ', π, convexProj_of_mem hne hUc hUcv hz]
  -- the ambient erasure theorem for `φ'`
  have he := erase_bad_clusters_local hd hUc hne hUcv
    (fun z => Real.exp (ξ * φ' z)) (fun z => Real.exp (ξ * ψ z))
    (by fun_prop) (by fun_prop) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    r a (ξ * osc) L hr ha (by positivity) bad hsmall ?shell ?osc hx hy ?sep
  case shell =>
    intro z hz hzg
    obtain ⟨p, hp, hpz⟩ := hz
    have h := hshell z ⟨p, hp, fun i => (hpz i).trans (by linarith)⟩ hzg
    exact (ENNReal.ofReal_le_ofReal h).trans (ofReal_across_le_open_shell (by omega) ξ hψ _ hr)
  case osc =>
    intro z _ u hu
    simp only [Real.log_exp]
    have hdist : ‖π u - π (latPt r z)‖ ≤ 8 * Real.sqrt d * ((L : ℝ) + 1) * r := by
      refine (convexProj_nonexpansive hne hUc hUcv u (latPt r z)).trans ?_
      have hmax : ∀ i, |u i - latPt r z i| ≤ 8 * ((L : ℝ) + 1) * r := fun i => hu i
      have := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := u) (y := latPt r z)
        (s := 8 * ((L : ℝ) + 1) * r) (by simpa using hmax)
      calc ‖u - latPt r z‖ ≤ Real.sqrt d * (8 * ((L : ℝ) + 1) * r) := this
        _ = 8 * Real.sqrt d * ((L : ℝ) + 1) * r := by ring
    have h := hoscU _ (convexProj_mem hne hUc hUcv u) _ (convexProj_mem hne hUc hUcv _)
      (by exact_mod_cast hdist)
    rw [← mul_sub, abs_mul, abs_of_pos hξ]
    exact mul_le_mul_of_nonneg_left h hξ.le
  case sep =>
    obtain ⟨i, hi⟩ := hsep
    refine lt_of_lt_of_le hi ?_
    simpa using norm_le_pi_norm (WithLp.ofLp (x - y)) i
  -- back to real distances
  have hconv : ∀ (f : Space d → ℝ), Continuous f →
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * f z)) U (x, y) =
        ENNReal.ofReal (lfppDistOn ξ f U x y) := by
    intro f hf
    have h1 := weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex ξ ⟨f, hf⟩ hUc
      hUcv x y
    simp only [ContinuousMap.coe_mk] at h1
    rw [← h1, weightedDistanceIn_eq_ofReal ξ hf (PcwJoined.of_convex hUcv hx hy)]
  have hprod : (fun z => Real.exp (ξ * φ' z) * Real.exp (ξ * ψ z)) =
      fun z => Real.exp (ξ * (φ' + ψ) z) := by
    funext z; rw [← Real.exp_add]; congr 1; simp only [Pi.add_apply]; ring
  rw [hprod, hconv φ' hφ', hconv (φ' + ψ) (hφ'.add hψ)] at he
  have hc : 0 ≤ a * Real.exp (-2 * (ξ * osc)) / (12 * Real.sqrt d * ((L : ℝ) + 1)) := by
    positivity
  rw [← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (lfppDistOn_nonneg _ _ _ _ _)] at he
  -- replace `φ'` by `φ` on `U`
  have heq1 : lfppDistOn ξ φ' U x y = lfppDistOn ξ φ U x y := by
    apply le_antisymm
    · simpa using lfppDistOn_le_mul_of_exp_le (V := U) (x := x) (y := y) hφ' hφ
        (C := 1) zero_le_one (fun z hz => by rw [hφ'U z hz, one_mul])
    · simpa using lfppDistOn_le_mul_of_exp_le (V := U) (x := x) (y := y) hφ hφ'
        (C := 1) zero_le_one (fun z hz => by rw [hφ'U z hz, one_mul])
  have heq2 : lfppDistOn ξ (φ' + ψ) U x y = lfppDistOn ξ (φ + ψ) U x y := by
    apply le_antisymm
    · simpa using lfppDistOn_le_mul_of_exp_le (V := U) (x := x) (y := y) (hφ'.add hψ)
        (hφ.add hψ) (C := 1) zero_le_one
        (fun z hz => by simp only [Pi.add_apply, hφ'U z hz, one_mul, le_refl])
    · simpa using lfppDistOn_le_mul_of_exp_le (V := U) (x := x) (y := y) (hφ.add hψ)
        (hφ'.add hψ) (C := 1) zero_le_one
        (fun z hz => by simp only [Pi.add_apply, hφ'U z hz, one_mul, le_refl])
  rw [heq1, heq2] at he
  have hexp : Real.exp (-2 * ξ * osc) = Real.exp (-2 * (ξ * osc)) := by ring_nf
  rw [hexp]
  exact_mod_cast he

end S04
end PositiveQMetric

#print axioms PositiveQMetric.S04.convexProj_nonexpansive
#print axioms PositiveQMetric.S04.erase_bad_clusters_relative
