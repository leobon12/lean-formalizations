import ParameterizedWalk.Coupling.PathComparison
import ParameterizedWalk.Path.InterpolationMeasurable
import ParameterizedWalk.Frozen.InterpolatedExitTime
import ParameterizedWalk.Frozen.StopTime
import ParameterizedWalk.Frozen.StoppedPath

/-!
# The pathwise form of `Δ^{n,z} ≤ ε` (Paper Theorem 7.1, (7.0), and its consequences)

Blueprint W4 §7: `Δ^{n,z}` is the sum of the supremum of `|𝐗 - X|` over the non-`∞` times before `τ^{n,z}` and of the oscillation of `X` between `τ^{n,z}` and `τ^z`.
The structure `DeltaBound` states that both terms are at most `ε` (so `Δ ≤ 2ε`), and that both exit times are finite.

* `DeltaBound.dist_stopped_le`: Paper (7.1) from (7.0), by Lemma 7.3 (the form of Theorem 1.10);
* `DeltaBound.dist_stopAt_le`: the uniform distance of the stopped continuous paths, proof of Theorem 7.D(b) (the form of Theorems 1.8, 1.9).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ} {V : Type*}

/-- `Δ^{n,z} ≤ 2ε`, in the two-term form: for the trajectory `x` with positions `pos`, and the path `X`. -/
structure DeltaBound (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V) (X : C(ℝ≥0, Euc d)) (ε : ℝ) : Prop where
  exit_ne_top : interpolatedExitTime pos U x ≠ ⊤
  target_ne_top : pathExitTime U X ≠ ⊤
  close : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ interpolatedExitTime pos U x → x s ≠ none →
    dist (interpolatedPosition pos x s) (X s) ≤ ε
  osc : ∀ s s' : ℝ≥0,
    s ∈ Icc (min (interpolatedExitTime pos U x).toNNReal (pathExitTime U X).toNNReal)
      (max (interpolatedExitTime pos U x).toNNReal (pathExitTime U X).toNNReal) →
    s' ∈ Icc (min (interpolatedExitTime pos U x).toNNReal (pathExitTime U X).toNNReal)
      (max (interpolatedExitTime pos U x).toNNReal (pathExitTime U X).toNNReal) →
    dist (X s) (X s') ≤ ε

namespace DeltaBound

variable {pos : V → Euc d} {U : Set (Euc d)} {x : ℝ≥0 → Option V} {X : C(ℝ≥0, Euc d)} {ε : ℝ}

lemma stopTime_eq (h : DeltaBound pos U x X ε) (t : ℝ≥0) :
    stopTime t (interpolatedExitTime pos U x) = min t (interpolatedExitTime pos U x).toNNReal := by
  simp only [stopTime, h.exit_ne_top, ↓reduceIte]

lemma stoppedPath_apply (h : DeltaBound pos U x X ε) (t : ℝ≥0) :
    (stoppedPath U X).path t = X (min t (pathExitTime U X).toNNReal) := by
  simp [stoppedPath, stopAt_apply, h.target_ne_top]

/-- The second term of `Δ` bounds the difference of `X` at the two stopped times (the part of Lemma 7.3 about `f`). -/
lemma dist_min_le (h : DeltaBound pos U x X ε) (t : ℝ≥0) :
    dist (X (min t (pathExitTime U X).toNNReal)) (X (min t (interpolatedExitTime pos U x).toNNReal)) ≤ ε := by
  set p := (pathExitTime U X).toNNReal
  set q := (interpolatedExitTime pos U x).toNNReal
  have hε : 0 ≤ ε := by
    have := h.osc (min q p) (min q p) ⟨le_rfl, min_le_left _ _ |>.trans (le_max_left _ _)⟩
      ⟨le_rfl, min_le_left _ _ |>.trans (le_max_left _ _)⟩
    exact dist_nonneg.trans this
  rcases le_total t (min q p) with ht | ht
  · have hp : min t p = t := min_eq_left (ht.trans (min_le_right _ _))
    have hq : min t q = t := min_eq_left (ht.trans (min_le_left _ _))
    rw [hp, hq, dist_self]
    exact hε
  · have mem : ∀ u, u = p ∨ u = q → min t u ∈ Icc (min q p) (max q p) := by
      rintro u (rfl | rfl)
      · exact ⟨le_min ht (min_le_right _ _), (min_le_right _ _).trans (le_max_right _ _)⟩
      · exact ⟨le_min ht (min_le_left _ _), (min_le_right _ _).trans (le_max_left _ _)⟩
    exact h.osc _ _ (mem p (Or.inl rfl)) (mem q (Or.inr rfl))

/-- **Paper (7.1) from (7.0)**, by Lemma 7.3: at every time `t` with `X^n_{t ∧ τ^n}` finite, `|X^n_{t ∧ τ^n} - X_{t ∧ τ}| ≤ 2ε`. -/
theorem dist_stopped_le (h : DeltaBound pos U x X ε) (t : ℝ≥0)
    (ht : x (stopTime t (interpolatedExitTime pos U x)) ≠ none) :
    dist (interpolatedPosition pos x (stopTime t (interpolatedExitTime pos U x))) ((stoppedPath U X).path t) ≤ 2 * ε := by
  rw [h.stoppedPath_apply]
  rw [h.stopTime_eq] at ht ⊢
  have h₁ := h.close (min t (interpolatedExitTime pos U x).toNNReal) (by
    have : ((interpolatedExitTime pos U x).toNNReal : ℝ≥0∞) = interpolatedExitTime pos U x :=
      ENNReal.coe_toNNReal h.exit_ne_top
    calc ((min t (interpolatedExitTime pos U x).toNNReal : ℝ≥0) : ℝ≥0∞)
        ≤ ((interpolatedExitTime pos U x).toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.2 (min_le_right _ _)
      _ = _ := this) ht
  have h₂ := h.dist_min_le t
  calc _ ≤ dist (interpolatedPosition pos x (min t (interpolatedExitTime pos U x).toNNReal))
        (X (min t (interpolatedExitTime pos U x).toNNReal)) +
        dist (X (min t (interpolatedExitTime pos U x).toNNReal)) (X (min t (pathExitTime U X).toNNReal)) :=
        dist_triangle _ _ _
    _ ≤ ε + ε := add_le_add h₁ (by rw [dist_comm]; exact h₂)
    _ = 2 * ε := by ring

/-- A continuous interpolation is close to `X` up to the exit time: the limit along non-`∞` times, in the proof of Theorem 7.D(b). -/
theorem dist_version_le (h : DeltaBound pos U x X ε) (hreg : IsRegularTrajectory x) {Y : C(ℝ≥0, Euc d)}
    (hY : InterpolatesOn pos x Y) (h0 : x 0 ≠ none) {s : ℝ≥0} (hs : s ≤ (interpolatedExitTime pos U x).toNNReal) :
    dist (Y s) (X s) ≤ ε := by
  set q := (interpolatedExitTime pos U x).toNNReal with hq
  have hqcoe : (q : ℝ≥0∞) = interpolatedExitTime pos U x := ENNReal.coe_toNNReal h.exit_ne_top
  have hatvertex : ∀ r ≤ q, x r ≠ none → dist (Y r) (X r) ≤ ε := by
    intro r hr hrx
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hrx
    have : Y r = interpolatedPosition pos x r := by
      rw [interpolatedPosition_eq_interpolation]
      exact hY.apply_eq_interpolation hreg.hold hv
    rw [this]
    exact h.close r (by rw [← hqcoe]; exact ENNReal.coe_le_coe.2 hr) hrx
  by_cases hq0 : q = 0
  · have : s = 0 := le_antisymm (hs.trans hq0.le) zero_le
    subst this
    exact hatvertex 0 zero_le h0
  -- the vertex times in `[0, q]` accumulate at each point of `[0, q]`
  have hqpos : 0 < q := pos_iff_ne_zero.2 hq0
  have hclosed : IsClosed {r : ℝ≥0 | dist (Y r) (X r) ≤ ε} :=
    isClosed_le ((Y.continuous).dist X.continuous) continuous_const
  have hsub : Ioo 0 q ⊆ closure (Ioo 0 q ∩ {r | ∃ v, x r = some v}) :=
    hreg.dense.open_subset_closure_inter isOpen_Ioo
  have hmem : s ∈ closure (Ioo 0 q ∩ {r | ∃ v, x r = some v}) := by
    have hIcc : s ∈ closure (Ioo 0 q) := by
      rw [closure_Ioo hqpos.ne]
      exact ⟨zero_le, hs⟩
    exact closure_minimal hsub isClosed_closure hIcc
  refine closure_minimal ?_ hclosed hmem
  rintro r ⟨⟨-, hrq⟩, v, hv⟩
  exact hatvertex r hrq.le (by simp [hv])

/-- **Proof of Theorem 7.D(b)**: for a continuous interpolation `Y` of a regular trajectory, the stopped paths are within `2ε` at every time. -/
theorem dist_stopAt_le (h : DeltaBound pos U x X ε) (hreg : IsRegularTrajectory x) {Y : C(ℝ≥0, Euc d)}
    (hY : InterpolatesOn pos x Y) (h0 : x 0 ≠ none) (t : ℝ≥0) :
    dist (stopAt Y (interpolatedExitTime pos U x) t) ((stoppedPath U X).path t) ≤ 2 * ε := by
  rw [h.stoppedPath_apply, stopAt_apply]
  simp only [h.exit_ne_top, ↓reduceIte]
  have h₁ := h.dist_version_le hreg hY h0 (min_le_right t _)
  have h₂ := h.dist_min_le t
  calc _ ≤ dist (Y (min t (interpolatedExitTime pos U x).toNNReal)) (X (min t (interpolatedExitTime pos U x).toNNReal)) +
        dist (X (min t (interpolatedExitTime pos U x).toNNReal)) (X (min t (pathExitTime U X).toNNReal)) :=
        dist_triangle _ _ _
    _ ≤ ε + ε := add_le_add h₁ (by rw [dist_comm]; exact h₂)
    _ = 2 * ε := by ring

end DeltaBound

end ParameterizedWalk
