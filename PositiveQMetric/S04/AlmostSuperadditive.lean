import PositiveQMetric.S04.PathApproximation
import PositiveQMetric.S04.BadShellComponents
import PositiveQMetric.S04.SharpBands
import PositiveQMetric.S04.SharpOscillation
import PositiveQMetric.S04.CutoffQuantiles
import PositiveQMetric.S04.ShortShiftLimits

/-!
# Sharp crossing almost superadditivity

SV-04.8, Proposition 4.4 and (4.9), paper p. 20, source text lines 1038–1083.
The deterministic estimate below applies the proved local erasure theorem to
actual weighted length distances, then restores the intermediate sharp band.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)

namespace PositiveQMetric
namespace S04

variable {d : ℕ}

/-- The unrestricted actual shell infimum dominates the real crossing variable.
The open inner cube is included in the closed inner cube from SV-04.1. -/
theorem ofReal_across_le_open_shell (hd : 0 < d) (ξ : ℝ) {φ : Space d → ℝ}
    (hφ : Continuous φ) (c : Space d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (acrossDist ξ φ c (2*r) r) ≤
      ⨅ (x ∈ obox c r) (y ∈ lsph c (2*r)),
        (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z)) univ (x,y) := by
  rw [← closed_crossing_eq_ofReal_acrossDist hd ξ hφ c hr.le (by linarith),
    closed_crossing_eq_unrestricted ξ hφ c (by linarith)]
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  have he := weightedDistanceIn_eq_euclidean_weightedDistOn ξ ⟨φ,hφ⟩ isOpen_univ x y
  simp only [ContinuousMap.coe_mk] at he
  rw [← he]
  exact weightedSetDistanceIn_le ξ φ (HigherDimLFPP.DGZ.obox_subset_cbox c r hx) hy

/-- The genuine curve/pcw equivalence specialized to a convex cube. -/
theorem euclidean_exp_distance_cbox (ξ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ)
    (c : Space d) (R : ℝ) {x y : Space d} (hx : x ∈ cbox c R) (hy : y ∈ cbox c R) :
    (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ*φ z)) (cbox c R) (x,y) =
      ENNReal.ofReal (lfppDistOn ξ φ (cbox c R) x y) := by
  have he := weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex ξ ⟨φ,hφ⟩
    (isCompact_cbox c R) (tn_convex_cbox c R) x y
  simp only [ContinuousMap.coe_mk] at he
  rw [← he, weightedDistanceIn_eq_ofReal ξ hφ
    (PcwJoined.of_convex (tn_convex_cbox c R) hx hy)]

/-- A reference crossing's endpoints have maximum-coordinate separation at least one. -/
theorem reference_crossing_separation {x y : Space d}
    (hx : x ∈ cbox 0 1) (hy : y ∈ lsph 0 2) :
    1 ≤ ‖WithLp.ofLp (x-y)‖ := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ≤ |y i| := by
    by_contra hn
    push Not at hn
    exact hy.2 (by intro i; simpa using hn i)
  have hx' : |x i| ≤ 1 := by simpa using hx i
  have ht : |y i| ≤ |x i-y i| + |x i| := by
    have := abs_sub_le (y i) (x i) 0
    simpa only [sub_zero, abs_sub_comm] using this
  have hn : |x i-y i| ≤ ‖WithLp.ofLp (x-y)‖ := by
    simpa using norm_le_pi_norm (WithLp.ofLp (x-y)) i
  linarith

/-- Deterministic SV-04.8 estimate. The shell and coarse conditions are
required only at centers relevant to the compact crossing cube. -/
theorem crossing_log_erasure (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (f g h : Space d → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (r T B : ℝ) (L : ℕ) (hr : 0 < r) (hT : 0 < T)
    (bad : Zd d → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter (cbox 0 2) r z → ¬bad z →
      r*T ≤ acrossDist ξ g (latPt r z) (2*r) r)
    (hosc : ∀ z, RelevantMeshCenter (cbox 0 2) r z →
      ∀ u ∈ cbox (latPt r z) (8*((L:ℝ)+1)*r), |ξ*f u-ξ*f (latPt r z)| ≤ 1)
    (hmid : ∀ z ∈ cbox 0 2, |h z| ≤ B)
    (hsep : 6*((L:ℝ)+1)*r < 1) :
    Real.log (acrossDist ξ (fun z => f z+h z+g z) 0 2 1) ≥
      Real.log (acrossDist ξ f 0 2 1) + Real.log T - 2 -
        Real.log (12*Real.sqrt d*((L:ℝ)+1)) - ξ*B := by
  have hfull : Continuous (fun z => f z+h z+g z) := (hf.add hh).add hg
  let F : Space d → ℝ := fun z => f z + g z
  have hF : Continuous F := hf.add hg
  let c : ℝ := T * Real.exp (-2) / (12*Real.sqrt d*((L:ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have herase : ∀ x ∈ cbox (0 : Space d) 1, ∀ y ∈ lsph 0 2,
      c * lfppDistOn ξ f (cbox 0 2) x y ≤ lfppDistOn ξ F (cbox 0 2) x y := by
    intro x hx y hy
    have hx2 : x ∈ cbox (0 : Space d) 2 := cbox_mono (by norm_num) hx
    have he := erase_bad_clusters_local hd (isCompact_cbox (0 : Space d) 2)
      ⟨0, by intro i; norm_num⟩ (tn_convex_cbox 0 2)
      (fun z => Real.exp (ξ*f z)) (fun z => Real.exp (ξ*g z))
      (by fun_prop) (by fun_prop) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
      r T 1 L hr hT (by norm_num) bad hsmall
      (fun z hz hzg => (ENNReal.ofReal_le_ofReal (hshell z hz hzg)).trans
        (ofReal_across_le_open_shell (by omega) ξ hg _ hr))
      (by intro z hz u hu; simpa only [Real.log_exp] using hosc z hz u hu)
      hx2 hy.1 (hsep.trans_le (reference_crossing_separation hx hy))
    have heq : (fun z => Real.exp (ξ*f z)*Real.exp (ξ*g z)) = fun z => Real.exp (ξ*F z) := by
      funext z
      rw [← Real.exp_add]
      dsimp [F]
      congr 1
      ring
    rw [heq, euclidean_exp_distance_cbox ξ hF 0 2 hx2 hy.1,
      euclidean_exp_distance_cbox ξ hf 0 2 hx2 hy.1] at he
    simp only [mul_one] at he
    change ENNReal.ofReal c * ENNReal.ofReal _ ≤ ENNReal.ofReal _ at he
    rw [← ENNReal.ofReal_mul hc.le] at he
    exact (ENNReal.ofReal_le_ofReal_iff (lfppDistOn_nonneg ..)).mp he
  have hrestore : ∀ x y, lfppDistOn ξ F (cbox 0 2) x y ≤
      Real.exp (ξ*B) * lfppDistOn ξ (fun z => f z+h z+g z) (cbox 0 2) x y := by
    intro x y
    apply lfppDistOn_le_mul_of_exp_le hF hfull (Real.exp_pos _).le
    intro z hz
    rw [← Real.exp_add, Real.exp_le_exp]
    have hm := (abs_le.mp (hmid z hz)).1
    dsimp [F]
    nlinarith
  have hset : c * acrossDist ξ f 0 2 1 ≤ Real.exp (ξ*B) *
      acrossDist ξ (fun z => f z+h z+g z) 0 2 1 := by
    have hA : (cbox (0 : Space d) 1).Nonempty := ⟨0,by intro i; norm_num⟩
    have hB : (lsph (0 : Space d) 2).Nonempty :=
      ⟨_, add_smul_e₁_mem_lsph (by omega) 0 (by norm_num)⟩
    have hpoint : ∀ x ∈ cbox (0 : Space d) 1, ∀ y ∈ lsph 0 2,
        ENNReal.ofReal (c*acrossDist ξ f 0 2 1) ≤
          ENNReal.ofReal (Real.exp (ξ*B)*lfppDistOn ξ (fun z => f z+h z+g z) (cbox 0 2) x y) := by
      intro x hx y hy
      have ht := weightedSetDistanceIn_le ξ f hx hy (U := cbox 0 2)
      rw [closed_crossing_eq_ofReal_acrossDist (by omega) ξ hf 0 (by norm_num) (by norm_num),
        weightedDistanceIn_eq_ofReal ξ hf (PcwJoined.of_convex (tn_convex_cbox 0 2)
          (cbox_mono (by norm_num) hx) hy.1)] at ht
      have ht' : acrossDist ξ f 0 2 1 ≤ lfppDistOn ξ f (cbox 0 2) x y :=
        (ENNReal.ofReal_le_ofReal_iff (lfppDistOn_nonneg ..)).mp ht
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ht' hc.le).trans
        ((herase x hx y hy).trans (hrestore x y)))
    have hsum := (le_iInf fun p : (cbox (0 : Space d) 1) × (lsph (0 : Space d) 2) =>
      hpoint p.1 p.1.2 p.2 p.2.2)
    rw [show (⨅ p : (cbox (0 : Space d) 1) × (lsph (0 : Space d) 2),
        ENNReal.ofReal (Real.exp (ξ*B)*lfppDistOn ξ (fun z => f z+h z+g z) (cbox 0 2) p.1 p.2)) =
        ENNReal.ofReal (Real.exp (ξ*B)) * weightedSetDistanceIn ξ (fun z => f z+h z+g z)
          (cbox 0 2) (cbox 0 1) (lsph 0 2) by
      unfold weightedSetDistanceIn
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
      apply iInf_congr
      intro p
      rw [weightedDistanceIn_eq_ofReal ξ hfull
        (PcwJoined.of_convex (tn_convex_cbox 0 2) (cbox_mono (by norm_num) p.1.2) p.2.2.1),
        ENNReal.ofReal_mul (Real.exp_pos _).le ]] at hsum
    rw [closed_crossing_eq_ofReal_acrossDist (by omega) ξ hfull 0
      (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (acrossDist_nonneg ..))).mp hsum
  have hpos := acrossDist_pos (ξ := ξ) (φ := fun z => f z+h z+g z) (c := (0 : Space d)) (by omega)
    hfull (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  have hfpos := acrossDist_pos (ξ := ξ) (c := (0 : Space d)) (by omega)
    hf (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_le_log (mul_pos hc hfpos) hset
  rw [Real.log_mul hc.ne' hfpos.ne', Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at hl
  have hcval : Real.log c = Real.log T - 2 - Real.log (12*Real.sqrt d*((L:ℝ)+1)) := by
    dsimp [c]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hT.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hcval] at hl
  linarith

end S04
end PositiveQMetric
