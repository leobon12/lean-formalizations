import ChargeContinuity.SkelS
import ChargeContinuity.SkelD
import ChargeContinuity.P7Det
import ChargeContinuity.S1Num

/-!
# `StS2`, deterministic part

* `ldist_le`: two-sided comparison `A ≤ (1+2ε)B + η`, `B ≤ (1+2ε)A + η`, `2ε + η ≤ u` gives `|log(1+A) - log(1+B)| ≤ u`.
* `Reg.regPt`: the data `(q,δ,H,k₀)` give the data `(δ∧1, H⁺, k₀⁺)` at every `t` with `q ≤ q(t)`.
* `cost_le`: the clause `route` of `StD1` on the segment: all pairs of regular points in the ball have cost `≤ W exp(C(N+k₀⁺+H⁺) + Φ(1/(δ∧1)))`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S2
open ChargeContinuity.Skel

variable {d : ℕ}

theorem one_add_le {A B : ℝ≥0∞} {ε η u : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hu : 2 * ε + η ≤ u) (h : A ≤ ENNReal.ofReal (1 + ε + ε) * B + ENNReal.ofReal η) :
    1 + A ≤ ENNReal.ofReal (Real.exp u) * (1 + B) := by
  have h1 : 1 + ENNReal.ofReal η ≤ ENNReal.ofReal (Real.exp u) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hη]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp u])
  have h2 : ENNReal.ofReal (1 + ε + ε) ≤ ENNReal.ofReal (Real.exp u) := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp u])
  calc 1 + A ≤ 1 + (ENNReal.ofReal (1 + ε + ε) * B + ENNReal.ofReal η) := by gcongr
    _ = (1 + ENNReal.ofReal η) + ENNReal.ofReal (1 + ε + ε) * B := by ring
    _ ≤ ENNReal.ofReal (Real.exp u) + ENNReal.ofReal (Real.exp u) * B := by gcongr
    _ = _ := by ring

/-- **from the two comparisons to the logarithms** -/
theorem ldist_le {A B : ℝ≥0∞} {ε η u : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (hu : 2 * ε + η ≤ u) (h1 : A ≤ ENNReal.ofReal (1 + ε + ε) * B + ENNReal.ofReal η)
    (h2 : B ≤ ENNReal.ofReal (1 + ε + ε) * A + ENNReal.ofReal η) : ldist A B ≤ ENNReal.ofReal u :=
  iInf₂_le_of_le u ⟨by linarith, one_add_le hε hη hu h1, one_add_le hε hη hu h2⟩ le_rfl

/-- **the data at `t`** -/
theorem regPt {φ : PinDensity (Space d)} {g : Distr d} {q q' δ H k₀ : ℝ} {F : Set (Space d)} {x : Space d} (h : x ∈ Reg φ g q δ H k₀ F) (hq : q ≤ q') :
    RegPt φ g q' (min δ 1) (max H 0) (max k₀ 0) x := by
  refine RegPt.mono (δ := δ) (H := H) (k₀ := k₀) (fun k hk => (h.2 k hk).trans ?_) (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
  gcongr

/-- a tube about the ball, in `U`, on which the weight is bounded -/
theorem exists_tube {p : ℝ} {c : Space d} {R : ℝ} {w : Space d → ℝ} {Pl : Set (Space d)} (hw : IsTpl p c R w Pl) {z : Space d} {r : ℝ} (hr : Metric.closedBall z r ⊆ Pl) :
    ∃ w₀ W : ℝ, 0 < w₀ ∧ 1 ≤ W ∧ Metric.cthickening w₀ (Metric.closedBall z r) ⊆ Metric.ball c R ∧ ∀ y ∈ Metric.cthickening w₀ (Metric.closedBall z r), w y ≤ W := by
  have hK : IsCompact (Metric.closedBall z r) := isCompact_closedBall _ _
  obtain ⟨w₀, h0, h1⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball (hr.trans hw.subset)
  obtain ⟨W, hW⟩ := (hK.cthickening (r := w₀)).bddAbove_image (hw.weight.smooth.continuousOn.mono h1)
  exact ⟨w₀, max W 1, h0, le_max_right _ _, h1, fun y hy => (hW (mem_image_of_mem w hy)).trans (le_max_left _ _)⟩

/-- **`StD1`(b) on the segment** -/
theorem cost_le {M : LSCMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ w₀ W C N q δ H k₀ : ℝ} {Φ : ℝ → ℝ} {w : Space d → ℝ} {U : Set (Space d)} {z : Space d} {r : ℝ}
    (hW : 0 < W) (hU : Metric.cthickening w₀ (Metric.closedBall z r) ⊆ U) (hwW : ∀ y ∈ Metric.cthickening w₀ (Metric.closedBall z r), w y ≤ W)
    (h : LocEv M.toExtMetric φ g χ t b₁ c₁ (‖z‖ + |r| + 1) (2 * |r|) w₀ C N Φ) (hδ : 0 < δ) (hq : q ≤ chg χ t) {x y : Space d}
    (hx : x ∈ Reg φ g q δ H k₀ (Metric.closedBall z r)) (hy : y ∈ Reg φ g q δ H k₀ (Metric.closedBall z r)) :
    wdist M.toExtMetric w U x y ≤ ENNReal.ofReal (W * Real.exp (C * (N + max k₀ 0 + max H 0) + Φ (1 / min δ 1))) := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.1 hx.1)
  set σ : ℝ → Space d := fun s => AffineMap.lineMap x y s with hσ
  have h0 : σ 0 = x := AffineMap.lineMap_apply_zero x y
  have h1 : σ 1 = y := AffineMap.lineMap_apply_one x y
  have hm : MapsTo σ (Icc 0 1) (Metric.closedBall z r) := fun s hs => (convex_closedBall z r).lineMap_mem hx.1 hy.1 hs
  have hxy : ‖x - y‖ ≤ 2 * |r| := by
    rw [abs_of_nonneg hr, ← dist_eq_norm]
    linarith [dist_triangle_right x y z, Metric.mem_closedBall.1 hx.1, Metric.mem_closedBall.1 hy.1]
  have hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ 2 * |r| * |s - s'| := fun s _ s' _ => by
    rw [← dist_eq_norm, hσ, dist_lineMap_lineMap, Real.dist_eq, dist_eq_norm, mul_comm]; gcongr
  have hρ : Metric.closedBall z r ⊆ Metric.closedBall 0 (‖z‖ + |r| + 1) := fun v hv => by
    rw [mem_closedBall_zero_iff]
    have h2 := norm_le_norm_add_norm_sub z v
    have h3 := Metric.mem_closedBall'.1 hv
    rw [dist_eq_norm] at h3
    linarith [le_abs_self r]
  have key := h.route (min δ 1) (max H 0) (max k₀ 0) (lt_min hδ one_pos) (min_le_right _ _) (le_max_right _ _) σ hL (hm.mono_right hρ) (by rw [h0]; exact regPt hx hq) (by rw [h1]; exact regPt hy hq)
  rw [h0, h1, abs_of_nonneg (le_max_right H 0)] at key
  have ht : Metric.cthickening w₀ (σ '' Icc 0 1) ⊆ Metric.cthickening w₀ (Metric.closedBall z r) := Metric.cthickening_subset_of_subset _ hm.image_subset
  refine (P7.wdist_le_mul hW (ht.trans hU) (fun v hv => hwW v (ht hv)) x y).trans ?_
  rw [ENNReal.ofReal_mul hW.le]
  gcongr

end ChargeContinuity.S2
