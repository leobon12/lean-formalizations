import ConformalDimension.Rooting.Transfer
import HigherDimLQGMetric.Field.Basic

/-!
# Cut-off insertions and rational balls (packet PC4b, item 3: deterministic preparations)

The rooted field is `R_x = h̄ + γK̄(x,·)` with `γK̄(x,·) = insF γ x` (GMCTilings: the distribution of the locally
integrable function `insFun d γ x = γ (−log|x−·| − ℓ(x) − ℓ(·) + c₀)`, `ℓ = sphPot`). Away from `x` it is the field
`h̄` plus a continuous function:

* `cutIns d γ n x y = γ (−log max(|x−y|, 1/(n+1)) − ℓ(x) − ℓ(y) + c₀)`, jointly continuous (`continuous_cutIns`), equal
  to `insFun d γ x y` when `|x − y| ≥ 1/(n+1)` (`cutIns_eq_insFun`); `cutInsCM hd γ n : C(ℝ^d, C(ℝ^d, ℝ))` is the
  continuous family `x ↦ cutIns d γ n x ·` (hence measurable in `x`);
* `restrictTo_add_insF_eq`: on an open `U` on which a continuous `ψ` equals `insFun d γ x`,
  `(g + γK̄(x,·))|_U = (g + ψ)|_U`;
* `ratBall d i j = B(q_i, 1/(j+1))` (`q` a dense sequence): every `y ≠ x` lies in some `ratBall d i j` on which
  `|x − ·| ≥ 1/(n+1)` for some `n` (`exists_ratBall`);
* `exists_lower_insFun_add`: `ξ (γK̄(x,·) + g)` is bounded below near `x` (`γ, ξ ≥ 0`, `g` continuous).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric GMCTilings.Normalizer
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The insertion `γK̄(x, y)` with `−log|x − y|` cut off at the radius `1/(n+1)`. -/
def cutIns (d : ℕ) (γ : ℝ) (n : ℕ) (x y : Rd d) : ℝ :=
  γ * (-Real.log (max ‖x - y‖ (1 / ((n : ℝ) + 1))) - sphPot d x - sphPot d y + GMCTilings.kappaSphere d)

theorem continuous_cutIns (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) :
    Continuous fun p : Rd d × Rd d => cutIns d γ n p.1 p.2 := by
  have hs := continuous_sphPot (d := d) hd
  have hpos : ∀ p : Rd d × Rd d, max ‖p.1 - p.2‖ (1 / ((n : ℝ) + 1)) ≠ 0 := fun p =>
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'
  unfold cutIns
  refine continuous_const.mul ((((Continuous.log ?_ hpos).neg.sub (hs.comp continuous_fst)).sub
    (hs.comp continuous_snd)).add continuous_const)
  exact (continuous_fst.sub continuous_snd).norm.max continuous_const

/-- The continuous family `x ↦ cutIns d γ n x ·`. -/
def cutInsCM (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) : C(Rd d, C(Rd d, ℝ)) :=
  ContinuousMap.curry ⟨fun p : Rd d × Rd d => cutIns d γ n p.1 p.2, continuous_cutIns hd γ n⟩

@[simp] theorem cutInsCM_apply (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) (x y : Rd d) :
    cutInsCM hd γ n x y = cutIns d γ n x y := rfl

theorem measurable_cutInsCM (hd : 2 ≤ d) (γ : ℝ) (n : ℕ) : Measurable (cutInsCM (d := d) hd γ n) :=
  (cutInsCM hd γ n).continuous.measurable

theorem cutIns_eq_insFun {γ : ℝ} {n : ℕ} {x y : Rd d} (h : 1 / ((n : ℝ) + 1) ≤ ‖x - y‖) :
    cutIns d γ n x y = insFun d γ x y := by
  simp only [cutIns, insFun, covKer, max_eq_left h]

/-- Away from `x`, the rooted field is the field plus a continuous function: if `ψ = insFun d γ x` on `U`, then
`(g + γK̄(x,·))|_U = (g + ψ)|_U`. -/
theorem restrictTo_add_insF_eq (hd : 2 ≤ d) (U : TopologicalSpace.Opens (Rd d)) (g : DistRd d)
    (γ : ℝ) (x : Rd d) {ψ : C(Rd d, ℝ)} (hψ : ∀ u ∈ U, ψ u = insFun d γ x u) :
    restrictTo U (g + insF γ x) = restrictTo U (addFun g ψ) := by
  ext φ
  simp only [restrictTo_apply, add_apply, addFun_apply, insF,
    GMCTilings.distOfFun_apply (locallyIntegrable_insFun hd γ x)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ U
  · simp only [hψ y hy]
  · have h0 : (testIncl U φ) y = 0 := by
      rw [testIncl_apply]
      exact image_eq_zero_of_notMem_tsupport fun h => hy (φ.tsupport_subset h)
    simp only [h0, zero_mul]

/-- The countable family of balls `B(q_i, 1/(j+1))`, `q` a dense sequence of `ℝ^d`. -/
def ratBall (d : ℕ) (i j : ℕ) : TopologicalSpace.Opens (Rd d) :=
  ⟨Metric.ball (TopologicalSpace.denseSeq (Rd d) i) (1 / ((j : ℝ) + 1)), Metric.isOpen_ball⟩

/-- Every `y ≠ x` lies in a rational ball on which `|x − ·| ≥ 1/(n+1)` for some `n`. -/
theorem exists_ratBall {x y : Rd d} (hy : y ≠ x) :
    ∃ i j n : ℕ, y ∈ ratBall d i j ∧ ∀ u ∈ ratBall d i j, 1 / ((n : ℝ) + 1) ≤ ‖x - u‖ := by
  have hδ : 0 < dist y x := dist_pos.2 hy
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < dist y x / 4)
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt y
    (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < dist y x / 2)
  refine ⟨i, j, n, ?_, fun u hu => ?_⟩
  · show y ∈ Metric.ball _ _
    rw [Metric.mem_ball]; exact hi
  · have hu' : dist u (TopologicalSpace.denseSeq (Rd d) i) < 1 / ((j : ℝ) + 1) := hu
    have h1 : dist y x ≤ dist y (TopologicalSpace.denseSeq (Rd d) i) +
        dist (TopologicalSpace.denseSeq (Rd d) i) u + dist u x := dist_triangle4 _ _ _ _
    rw [dist_comm (TopologicalSpace.denseSeq (Rd d) i) u] at h1
    rw [← dist_eq_norm, dist_comm]
    linarith

/-- `ξ (γK̄(x,·) + g)` is bounded below on `B(x, 1) ∖ {x}` (`γ, ξ ≥ 0`). -/
theorem exists_lower_insFun_add (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 ≤ γ) (hξ : 0 ≤ ξ) (x : Rd d)
    (g : C(Rd d, ℝ)) :
    ∃ c r, 0 < r ∧ ∀ y, y ≠ x → dist y x < r → c ≤ ξ * (insFun d γ x y + g y) := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
    (continuous_sphPot (d := d) hd).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn g.continuous.continuousOn
  refine ⟨ξ * (γ * (-(2 * A) - |GMCTilings.kappaSphere d|) - B), 1, one_pos, fun y _ hy => ?_⟩
  have hyb : y ∈ Metric.closedBall x 1 := Metric.mem_closedBall.2 hy.le
  have hA1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hA y hyb)
  have hA2 := abs_le.1 (by simpa [Real.norm_eq_abs] using hA x (Metric.mem_closedBall_self zero_le_one))
  have hB1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hB y hyb)
  have hκ := neg_abs_le (GMCTilings.kappaSphere d)
  have hlog : 0 ≤ -Real.log ‖x - y‖ := by
    rw [neg_nonneg]
    refine Real.log_nonpos (norm_nonneg _) ?_
    rw [← dist_eq_norm, dist_comm]; exact hy.le
  have hins : γ * (-(2 * A) - |GMCTilings.kappaSphere d|) ≤ insFun d γ x y := by
    simp only [insFun, covKer]
    exact mul_le_mul_of_nonneg_left (by linarith) hγ
  exact mul_le_mul_of_nonneg_left (by linarith) hξ

end ConformalDimension.Rooting
