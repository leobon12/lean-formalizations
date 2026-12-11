import ConformalDimension.Main.Prop51Input
import HigherDimLQGMetric.Weak.DetLimit
import HigherDimLQGMetric.Metric.WeylCompose
import HigherDimLQGMetric.Sharp.ScaledMetric

/-!
# Deterministic facts about monotone limits of continuous metrics (packet PB-12, part 1)

For a sequence `M : ℕ → ContMetric d` that is monotone and locally uniformly Cauchy (PC7's `IsMonoCauchy`), with limit
`limMetric M = sup_n M n`:

* `isMonoCauchy_of_tendstoUniformly`: a nondecreasing sequence converging uniformly to a continuous metric is
  `IsMonoCauchy` (the first half of PC7's `limMetric_eq_of_tendstoUniformly`, exported);
* `len_limMetric`: curve lengths of the limit are the suprema of the curve lengths (`len_{sup M_n} = sup_n len_{M_n}`);
* `internal_limMetric_eq`: if on a set `U` the curve lengths of `M n` are constant for `n ≥ N` (curves in `U`), the
  internal metric of the limit on `U` is that of `M N`;
* `isLength_limMetric`: the limit of length metrics is a length metric when it is proper (HDM's `l6c_lengthLimit`,
  with `isProperFn_of_properSpace`);
* `limMetric_le_mul`: comparisons `M n ≤ c M' n` pass to the limits;
* `properSpace_smul`: `c D` is proper when `D` is.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull (dseq)
open LQGMetric.MetricGeometry (curveLength)

variable {d : ℕ}

/-- `ofReal` commutes with bounded suprema over `ℕ`. -/
theorem ofReal_iSup_nat {x : ℕ → ℝ} (hb : BddAbove (range x)) :
    ENNReal.ofReal (⨆ n, x n) = ⨆ n, ENNReal.ofReal (x n) := by
  apply le_antisymm
  · by_cases htop : (⨆ n, ENNReal.ofReal (x n)) = ∞
    · rw [htop]; exact le_top
    refine (ENNReal.ofReal_le_iff_le_toReal htop).2 (ciSup_le fun n => ?_)
    calc x n ≤ (ENNReal.ofReal (x n)).toReal := by
          rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
      _ ≤ (⨆ n, ENNReal.ofReal (x n)).toReal := ENNReal.toReal_mono htop (le_iSup (fun n => ENNReal.ofReal (x n)) n)
  · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (le_ciSup hb n)

/-- **Monotone + uniform convergence ⇒ `IsMonoCauchy`.** -/
theorem isMonoCauchy_of_tendstoUniformly {M : ℕ → ContMetric d} (hmono : ∀ n p, (M n).1 p ≤ (M (n + 1)).1 p)
    {L : ContMetric d} (hu : TendstoUniformly (fun n p => (M n).1 p) (fun p => L.1 p) atTop) : IsMonoCauchy M := by
  have hmon : ∀ p, Monotone fun n => (M n).1 p := fun p => monotone_nat_of_le_succ fun n => hmono n p
  have hlim : ∀ p, Tendsto (fun n => (M n).1 p) atTop (𝓝 (L.1 p)) := fun p => hu.tendsto_at p
  have hle : ∀ n p, (M n).1 p ≤ L.1 p := fun n p => (hmon p).ge_of_tendsto (hlim p) n
  refine ⟨fun n i j => hmono n _, fun k m => ?_⟩
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hu _ hε)
  refine ⟨N, fun n hn i j _ _ => ?_⟩
  have h1 := hN N le_rfl (dseq d i, dseq d j)
  have h2 := hle n (dseq d i, dseq d j)
  rw [Real.dist_eq, abs_lt] at h1
  linarith [h1.1]

variable {M M' : ℕ → ContMetric d}

/-- The extended distance of the limit is the supremum of the extended distances. -/
theorem edist_pt_limMetric (h : IsMonoCauchy M) (x y : Rd d) :
    edist ((limMetric M).pt x) ((limMetric M).pt y) = ⨆ n, edist ((M n).pt x) ((M n).pt y) := by
  simp only [ContMetric.edist_pt]
  rw [limMetric_apply_of h]
  exact ofReal_iSup_nat (h.bddAbove (x, y))

/-- **Curve lengths of the limit**: `len(P; sup_n M_n) = sup_n len(P; M_n)`. -/
theorem len_limMetric (h : IsMonoCauchy M) (P : ℝ → Rd d) (a b : ℝ) :
    (limMetric M).len P a b = ⨆ n, (M n).len P a b := by
  simp only [ContMetric.len_def, ← curveLengthWith_edist, curveLengthWith, partitionSup, IccPartition.sum,
    Function.comp_apply]
  simp_rw [edist_pt_limMetric h]
  have hmono : ∀ (u v : ℝ), Monotone fun n => edist ((M n).pt (P u)) ((M n).pt (P v)) := fun u v n m hnm => by
    simp only [ContMetric.edist_pt]
    exact ENNReal.ofReal_le_ofReal (h.monotone (P u, P v) hnm)
  simp_rw [ENNReal.finsetSum_iSup_of_monotone (fun i => hmono _ _)]
  exact iSup_comm

/-- **Internal metrics of the limit**: if every curve in `U` has the same `M n`-length as its `M N`-length for
`n ≥ N`, then `(limMetric M)(·,·;U) = (M N)(·,·;U)`. -/
theorem internal_limMetric_eq (h : IsMonoCauchy M) {U : Set (Rd d)} {N : ℕ}
    (hlen : ∀ n, N ≤ n → ∀ P : ℝ → Rd d, ContinuousOn P (Icc 0 1) → MapsTo P (Icc 0 1) U →
      (M n).len P 0 1 = (M N).len P 0 1) :
    (limMetric M).internal U = (M N).internal U := by
  funext z w
  apply le_antisymm
  · refine (M N).le_internal fun P hc h0 h1 hU => ?_
    have hle := (limMetric M).internal_le_len zero_le_one hc hU
    rw [h0, h1] at hle
    refine hle.trans ?_
    rw [len_limMetric h]
    refine iSup_le fun n => ?_
    rcases le_total N n with hn | hn
    · exact (hlen n hn P hc hU).le
    · refine ContMetric.len_le_mul_of_le (C := 1) (fun x y => ?_) P 0 1 |>.trans (by rw [ENNReal.ofReal_one, one_mul])
      rw [one_mul]
      exact h.monotone (x, y) hn
  · have := ContMetric.mul_internal_le_of_le (c := 1) (D := M N) (E := limMetric M)
      (fun x y => by rw [one_mul]; exact le_limMetric_of h N (x, y)) U z w
    rwa [ENNReal.ofReal_one, one_mul] at this
where
  le_limMetric_of (h : IsMonoCauchy M) (n : ℕ) (p : Rd d × Rd d) : (M n).1 p ≤ (limMetric M).1 p := by
    rw [limMetric_apply_of h]; exact h.le_metricSup n p

/-- `M n ≤ limMetric M` pointwise (under `IsMonoCauchy`). -/
theorem le_limMetric_of (h : IsMonoCauchy M) (n : ℕ) (p : Rd d × Rd d) : (M n).1 p ≤ (limMetric M).1 p :=
  internal_limMetric_eq.le_limMetric_of h n p

/-- **Comparison of limits**: `M n ≤ c M' n` for all `n` gives `limMetric M ≤ c limMetric M'`. -/
theorem limMetric_le_mul (h : IsMonoCauchy M) (h' : IsMonoCauchy M') {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ n p, (M n).1 p ≤ c * (M' n).1 p) (p : Rd d × Rd d) :
    (limMetric M).1 p ≤ c * (limMetric M').1 p := by
  rw [limMetric_apply_of h]
  exact ciSup_le fun n => (hle n p).trans (mul_le_mul_of_nonneg_left (le_limMetric_of h' n p) hc)

/-- A proper continuous metric is proper in HDM's `IsProperFn` sense (distances from a ball to far spheres
diverge). -/
theorem isProperFn_of_properSpace (D : ContMetric d) [ProperSpace D.Space] : IsProperFn D.1 := by
  intro r hr K
  -- `D(0, ·)` is bounded on the compact ball `B̄(0, r)`
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Rd d) r).exists_bound_of_continuousOn
    (f := fun x => D.1 (0, x)) (D.continuous_apply.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨R₁, hR₁⟩ := Hull.exists_lt_metric_of_norm_ge D 0 (K + B)
  refine ⟨max R₁ (r + 1), by linarith [le_max_right R₁ (r + 1)], ?_⟩
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun u => le_iInf fun hu => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hu' : max R₁ (r + 1) ≤ ‖u - 0‖ := by
    rw [sub_zero]; rw [mem_sphere_zero_iff_norm] at hu; rw [hu]
  have h1 := hR₁ u ((le_max_left _ _).trans hu')
  have h2 := hB x hx
  rw [Real.norm_eq_abs] at h2
  have h3 := D.2.triangle 0 x u
  have h4 := (abs_le.1 h2).2
  linarith

/-- **Length of the limit**: a proper limit of a monotone locally uniformly Cauchy sequence of length metrics is a
length metric (HDM's `l6c_lengthLimit`). -/
theorem isLength_limMetric (h : IsMonoCauchy M) (hlen : ∀ n, (M n).IsLength)
    [ProperSpace (limMetric M).Space] : (limMetric M).IsLength := by
  have hlim : (limMetric M).1 = ⟨metricSup M, h.continuous_metricSup⟩ := by
    ext p; rw [limMetric_apply_of h]; rfl
  have hconv : ∀ R : ℝ, 0 < R → TendstoUniformlyOn (fun n => ⇑(M n).1) ⇑(limMetric M).1 atTop
      (Metric.closedBall (0 : Rd d) R ×ˢ Metric.closedBall (0 : Rd d) R) := by
    intro R hR
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hsub : Metric.closedBall (0 : Rd d) R ×ˢ Metric.closedBall (0 : Rd d) R ⊆
        Metric.ball (0 : Rd d) k ×ˢ Metric.ball (0 : Rd d) k :=
      prod_mono (Metric.closedBall_subset_ball hk) (Metric.closedBall_subset_ball hk)
    have := (h.tendstoUniformlyOn k).mono hsub
    rw [hlim]
    exact this
  obtain ⟨_, hL⟩ := l6c_lengthLimit d (fun n => (M n).1) (limMetric M).1 (fun n => ⟨(M n).2, hlen n⟩)
    (limMetric M).2 (isProperFn_of_properSpace (limMetric M)) hconv
  exact hL

/-- `c D` is proper when `D` is (`c > 0`). -/
theorem properSpace_smul (D : ContMetric d) [ProperSpace D.Space] {c : ℝ} (hc : 0 < c) :
    ProperSpace (D.smul c hc).Space := by
  refine Hull.properSpace_of_coercive _ fun K => ?_
  obtain ⟨R, hR⟩ := Hull.exists_lt_metric_of_norm_ge D 0 (K / c)
  refine ⟨R, fun z hz => ?_⟩
  have h1 := hR z (by rwa [sub_zero])
  rw [ContMetric.smul_apply]
  rw [div_lt_iff₀ hc] at h1
  linarith

end ConformalDimension.Radial.PB12
