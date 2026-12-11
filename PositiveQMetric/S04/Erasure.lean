import PositiveQMetric.S04.PathStops
import PositiveQMetric.Metric.Weighted
import SupercriticalConformalCovariance.Domain.Chain
import LQGMetric.Metric.Midpoint
import HigherDimLQGMetric.DGZ.TightNondegCross

/-!
# Weighted erasure of bad mesh components

SV-04.6, Lemma 4.3 and (4.8), paper pp. 19–20, source text lines 1004–1036.
The base extended metric below is the literal ambient Euclidean distance; weighted
lengths and distances are the shared `PositiveQMetric.Metric.Weighted` objects.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLQGMetric
open LQGMetric.MetricGeometry

namespace PositiveQMetric
namespace S04

variable {d : ℕ}

/-- Canonical adapter from the ambient Euclidean metric to the shared metric vocabulary. -/
def euclideanExtMetric (d : ℕ) : ExtMetric (Rd d) where
  dist p := edist p.1 p.2
  isExtMetric := ⟨edist_self, fun _ _ h => eq_of_edist_eq_zero h, edist_comm, edist_triangle⟩

/-- The canonical adapter preserves the ambient topology. -/
theorem continuous_euclidean_pt : Continuous (euclideanExtMetric d).pt := by
  exact (Isometry.continuous fun _ _ => rfl)

/-- Its inverse preserves that topology as well. -/
theorem continuous_euclidean_val : Continuous (euclideanExtMetric d).val := by
  exact (Isometry.continuous fun _ _ => rfl)

/-- The shared weighted length is literally the ambient Euclidean weighted length. -/
theorem euclidean_weightedLen (w : Rd d → ℝ) (P : ℝ → Rd d) (a b : ℝ) :
    (euclideanExtMetric d).weightedLen w P a b =
      HigherDimLQGMetric.weightedLength w P a b := rfl

/-- The same literal identification for actual constrained length distances. -/
theorem euclidean_weightedDistOn (w : Rd d → ℝ) (U : Set (Rd d)) (x y : Rd d) :
    (euclideanExtMetric d).weightedDistOn w U (x, y) = weylDistOn w U x y := by
  apply le_antisymm
  · refine le_weylDistOn fun P hc h0 h1 hU => ?_
    have h := (euclideanExtMetric d).weightedDistOn_le_weightedLen w U
      ⟨zero_le_one, continuous_euclidean_pt.comp_continuousOn hc⟩ hU
    rw [h0, h1, euclidean_weightedLen] at h
    exact h
  · unfold ExtMetric.weightedDistOn weylDistOn
    refine le_iInf fun Q => le_iInf fun hc => le_iInf fun h0 =>
      le_iInf fun h1 => le_iInf fun hU => ?_
    let P : ℝ → Rd d := (euclideanExtMetric d).val ∘ Q
    have hPc : ContinuousOn P (Icc 0 1) :=
      continuous_euclidean_val.comp_continuousOn hc
    have hPU : MapsTo P (Icc 0 1) U := by
      intro t ht
      obtain ⟨z, hz, he⟩ := hU ht
      change (euclideanExtMetric d).val (Q t) ∈ U
      rw [← he]
      exact hz
    have h0' : P 0 = x := congrArg (euclideanExtMetric d).val h0
    have h1' : P 1 = y := congrArg (euclideanExtMetric d).val h1
    exact weylDistOn_le hPc h0' h1' hPU

/-- A pointwise lower bound on the first weight gives the corresponding lower
bound on the product-weighted length. -/
theorem mul_weightedLength_le_product {X : Type*} [PseudoEMetricSpace X]
    {P : ℝ → X} {u v c : ℝ} {w v' : X → ℝ}
    (hw : ∀ t ∈ Icc u v, c ≤ w (P t))
    (hv : ∀ t ∈ Icc u v, 0 ≤ v' (P t)) :
    ENNReal.ofReal c * HigherDimLQGMetric.weightedLength v' P u v ≤
      HigherDimLQGMetric.weightedLength (fun x => w x * v' x) P u v := by
  have h := SupercriticalConformalCovariance.Domain.infAlong_mul_weightedLength_le
    (w₁ := v') (w₂ := w) hv
  exact (mul_le_mul' (ofReal_le_infAlong hw) le_rfl).trans
    (by simpa only [mul_comm] using h)

/-- Log oscillation is exactly a multiplicative comparison for a positive weight. -/
theorem weight_bounds_of_log_osc {w : Rd d → ℝ} (hw : ∀ x, 0 < w x)
    {z u : Rd d} {η : ℝ} (hosc : |Real.log (w u) - Real.log (w z)| ≤ η) :
    Real.exp (-η) * w z ≤ w u ∧ w u ≤ Real.exp η * w z := by
  have hlo : Real.log (w z) - η ≤ Real.log (w u) := by
    have := (abs_le.mp hosc).1; linarith
  have hhi : Real.log (w u) ≤ η + Real.log (w z) := by
    have := (abs_le.mp hosc).2; linarith
  constructor
  · calc Real.exp (-η) * w z = Real.exp (Real.log (w z) - η) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hw z)]; ring
      _ ≤ Real.exp (Real.log (w u)) := Real.exp_le_exp.mpr hlo
      _ = w u := Real.exp_log (hw u)
  · calc w u = Real.exp (Real.log (w u)) := (Real.exp_log (hw u)).symm
      _ ≤ Real.exp (η + Real.log (w z)) := Real.exp_le_exp.mpr hhi
      _ = Real.exp η * w z := by rw [Real.exp_add, Real.exp_log (hw z)]

/-- A straight chord in a convex domain has weighted distance at most its
Euclidean length times the maximum weight along that chord. -/
theorem weighted_chord_le {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω)
    {w : Rd d → ℝ} {x y : Rd d} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, w (segPath x y t) ≤ M) :
    (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      ENNReal.ofReal M * ENNReal.ofReal ‖x - y‖ := by
  rw [euclidean_weightedDistOn]
  have hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (segPath x y s) (segPath x y t) ≤ ‖x - y‖ * dist s t := by
    intro s _ t _
    have he : segPath x y s - segPath x y t = (s - t) • (y - x) := by
      simp only [segPath]; module
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, ← Real.dist_eq,
      norm_sub_rev, mul_comm]
  have hlen := (curveLength_le_of_dist_le_mul (norm_nonneg _) hLip).2
  exact (weylDistOn_le (continuous_segPath x y).continuousOn
    (segPath_zero x y) (segPath_one x y) (mapsTo_segPath hΩ hx hy)).trans
    ((weightedLength_le_ofReal_mul_curveLength hM).trans (mul_le_mul' le_rfl hlen))

/-- A charged chord has the coarse-weight cost used in (4.8). The charging
center may be the rounded center of either endpoint (the initial chord uses its target). -/
theorem weighted_charged_chord_le {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω)
    {w : Rd d → ℝ} (hw : ∀ x, 0 < w x) {x y : Rd d} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {r η : ℝ} {L : ℕ} (hr : 0 < r) (_hη : 0 ≤ η) (z : Fin d → ℤ)
    (hxy : ∀ j, |x j - y j| ≤ 6 * ((L : ℝ) + 1) * r)
    (hz : (∀ j, |x j - latPt r z j| ≤ r / 2) ∨
      (∀ j, |y j - latPt r z j| ≤ r / 2))
    (hosc : ∀ u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r),
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η) :
    (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      ENNReal.ofReal (6 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
        ENNReal.ofReal (w (latPt r z)) := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hbound : x ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) ∧
      y ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) := by
    rcases hz with hz | hz
    · constructor
      · intro j; have := hz j; nlinarith
      · intro j
        have htri := abs_sub_le (y j) (x j) (latPt r z j)
        have hxy' : |y j - x j| ≤ 6 * ((L : ℝ) + 1) * r := by
          simpa only [abs_sub_comm] using hxy j
        have := hz j; nlinarith
    · constructor
      · intro j
        have htri := abs_sub_le (x j) (y j) (latPt r z j)
        have := hz j; have := hxy j; nlinarith
      · intro j; have := hz j; nlinarith
  have hcost := weighted_chord_le hΩ hx hy (M := Real.exp η * w (latPt r z))
    (fun t ht => (weight_bounds_of_log_osc hw
      (hosc _ (segPath_mem_of_convex (HigherDimLQGMetric.DGZ.tn_convex_cbox _ _)
        hbound.1 hbound.2 ht))).2)
  have hnorm := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hxy
  calc (euclideanExtMetric d).weightedDistOn w Ω (x, y)
      ≤ ENNReal.ofReal (Real.exp η * w (latPt r z)) *
        ENNReal.ofReal (Real.sqrt d * (6 * ((L : ℝ) + 1) * r)) :=
      hcost.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hnorm))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hw _).le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Every completed good segment pays its fine shell lower bound multiplied
by the minimum coarse weight. Its contribution is indexed by time occurrence. -/
theorem MeshStops.good_segment_cost_of_center {P : ℝ → Rd d} {a b r A η : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) (hA : 0 < A) (_hη : 0 ≤ η)
    (hP : ContinuousOn P (Icc a b))
    {w v : Rd d → ℝ} (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    {L : ℕ} {i : ℕ} (hi : i < S.count)
    (hshell : ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r (S.center i)) r)
        (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r (S.center i)) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ u ∈ cbox (latPt r (S.center i)) (8 * ((L : ℝ) + 1) * r),
      |Real.log (w u) - Real.log (w (latPt r (S.center i)))| ≤ η) :
    ENNReal.ofReal (r * A * Real.exp (-η)) *
      ENNReal.ofReal (w (latPt r (S.center i))) ≤
        HigherDimLQGMetric.weightedLength (fun z => w z * v z) P (S.time i) (S.time (i + 1)) := by
  have hstart : P (S.time i) ∈ obox (latPt r (S.center i)) r := by
    intro j; have := S.rounding i hi.le j; linarith
  have hfinish : P (S.time (i + 1)) ∈
      HigherDimLQGMetric.DGZ.lsph (latPt r (S.center i)) (2 * r) :=
    ⟨S.confined i hi.le (right_mem_Icc.mpr (S.monotone (Nat.le_succ i))), (S.completed i hi).2⟩
  have hs := hshell.trans
    (iInf_le_of_le (P (S.time i)) (iInf_le_of_le hstart
      (iInf_le_of_le (P (S.time (i + 1))) (iInf_le_of_le hfinish le_rfl))))
  rw [euclidean_weightedDistOn] at hs
  have hcont : ContinuousOn P (Icc (S.time i) (S.time (i + 1))) :=
    hP.mono (Icc_subset_Icc (S.time_mem i (by omega)).1 (S.time_mem (i + 1) (by omega)).2)
  have hfine : ENNReal.ofReal (r * A) ≤
      HigherDimLQGMetric.weightedLength v P (S.time i) (S.time (i + 1)) :=
    hs.trans (weylDistOn_le_of_curve (S.monotone (Nat.le_succ i)) hcont
      (fun _ _ => mem_univ _))
  have hcoarse : ∀ t ∈ Icc (S.time i) (S.time (i + 1)),
      Real.exp (-η) * w (latPt r (S.center i)) ≤ w (P t) := by
    intro t ht
    apply (weight_bounds_of_log_osc hw (hosc (P t) ?_)).1
    intro j
    have h1 := S.confined i hi.le ht j
    have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have hwz := hw (latPt r (S.center i))
  calc ENNReal.ofReal (r * A * Real.exp (-η)) *
        ENNReal.ofReal (w (latPt r (S.center i)))
      = ENNReal.ofReal (Real.exp (-η) * w (latPt r (S.center i))) * ENNReal.ofReal (r * A) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (-η) * w (latPt r (S.center i))) *
        HigherDimLQGMetric.weightedLength v P (S.time i) (S.time (i + 1)) :=
      mul_le_mul' le_rfl hfine
    _ ≤ _ := mul_weightedLength_le_product hcoarse (fun t _ => (hv (P t)).le)

/-- Global-hypothesis specialization of the center-local cost estimate. -/
theorem MeshStops.good_segment_cost {P : ℝ → Rd d} {a b r A η : ℝ}
    (S : MeshStops P a b r) (hr : 0 < r) (hA : 0 < A) (_hη : 0 ≤ η)
    (hP : ContinuousOn P (Icc a b))
    {w v : Rd d → ℝ} (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    {bad : (Fin d → ℤ) → Prop} {L : ℕ}
    (hshell : ∀ z, ¬ bad z → ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r z) r) (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r z) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ z u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η)
    {i : ℕ} (hi : i < S.count) (hgood : ¬ bad (S.center i)) :
    ENNReal.ofReal (r * A * Real.exp (-η)) *
      ENNReal.ofReal (w (latPt r (S.center i))) ≤
        HigherDimLQGMetric.weightedLength (fun z => w z * v z) P (S.time i) (S.time (i + 1)) := by
  exact S.good_segment_cost_of_center hr hA _hη hP hw hv hi
    (hshell (S.center i) hgood) (hosc (S.center i))

/-- Weighted distance along the erased polygon, with each good time occurrence
charged once for its outgoing chord and at most once for the initial chord. -/
theorem ErasedMeshChain.coarse_cost_of_occurrence_osc {P : ℝ → Rd d} {a b r η : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r) (hη : 0 ≤ η)
    {L : ℕ} (hsmall : BadComponentsSmall bad L)
    {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) (hPΩ : MapsTo P (Icc a b) Ω)
    {w : Rd d → ℝ} (hw : ∀ x, 0 < w x)
    (hosc : ∀ i < C.count, ∀ u ∈ cbox (latPt r (S.center (C.index i)))
      (8 * ((L : ℝ) + 1) * r),
      |Real.log (w u) - Real.log (w (latPt r (S.center (C.index i))))| ≤ η) :
    (euclideanExtMetric d).weightedDistOn w Ω (P a, P b) ≤
      ENNReal.ofReal (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
        ∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i)))) := by
  classical
  let B : ℝ≥0∞ := ENNReal.ofReal (6 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η)
  let mass : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (w (latPt r (S.center (C.index i))))
  have hpoint : ∀ i ≤ C.count, P (S.time (C.index i)) ∈ Ω := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [C.terminal, S.terminal]
      exact hPΩ ⟨(S.time_mem (S.count + 1) le_rfl).1.trans_eq S.terminal, le_rfl⟩
    · exact hPΩ (S.time_mem _ (by have := (C.good i hi).1; omega))
  have hPa : P a ∈ Ω := hPΩ (by
    have h := S.time_mem 0 (Nat.zero_le _)
    simpa only [S.initial] using h)
  have hbounds := C.chord_bounds hr hsmall
  have hinitial : weylDistOn w Ω (P a) (P (S.time (C.index 0))) ≤ B * mass 0 := by
    rw [← euclidean_weightedDistOn]
    exact weighted_charged_chord_le hΩ hw hPa (hpoint 0 (Nat.zero_le _)) hr hη
      (S.center (C.index 0)) hbounds.1
      (Or.inr (S.rounding _ (C.good 0 C.count_pos).1.le)) (hosc 0 C.count_pos)
  have hchord : ∀ i < C.count,
      weylDistOn w Ω (P (S.time (C.index i))) (P (S.time (C.index (i + 1)))) ≤ B * mass i := by
    intro i hi
    rw [← euclidean_weightedDistOn]
    exact weighted_charged_chord_le hΩ hw (hpoint i hi.le) (hpoint (i + 1) hi) hr hη
      (S.center (C.index i)) (hbounds.2 i hi)
      (Or.inl (S.rounding _ (C.good i hi).1.le)) (hosc i hi)
  have hchain : ∀ n ≤ C.count,
      weylDistOn w Ω (P (S.time (C.index 0))) (P (S.time (C.index n))) ≤
        ∑ i ∈ Finset.range n, B * mass i := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [weylDistOn_self (hpoint 0 (Nat.zero_le _)), Finset.sum_range_zero]
    | succ n ih =>
      intro hn
      have htri := weylDistOn_triangle (w := w) (S := Ω)
        (P (S.time (C.index 0))) (P (S.time (C.index n))) (P (S.time (C.index (n + 1))))
      exact htri.trans (by
        rw [Finset.sum_range_succ]
        exact add_le_add (ih (by omega)) (hchord n hn))
  have hfirst : mass 0 ≤ ∑ i ∈ Finset.range C.count, mass i :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr C.count_pos)
  rw [euclidean_weightedDistOn]
  calc weylDistOn w Ω (P a) (P b)
      = weylDistOn w Ω (P a) (P (S.time (C.index C.count))) := by rw [C.terminal, S.terminal]
    _ ≤ weylDistOn w Ω (P a) (P (S.time (C.index 0))) +
        weylDistOn w Ω (P (S.time (C.index 0))) (P (S.time (C.index C.count))) :=
      weylDistOn_triangle _ _ _
    _ ≤ B * mass 0 + ∑ i ∈ Finset.range C.count, B * mass i :=
      add_le_add hinitial (hchain _ le_rfl)
    _ ≤ B * (∑ i ∈ Finset.range C.count, mass i) +
        B * (∑ i ∈ Finset.range C.count, mass i) := by
      rw [← Finset.mul_sum]
      exact add_le_add (mul_le_mul' le_rfl hfirst) le_rfl
    _ = _ := by
      rw [← add_mul]
      congr 1
      dsimp [B]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

/-- Global-hypothesis specialization of the finite occurrence estimate. -/
theorem ErasedMeshChain.coarse_cost {P : ℝ → Rd d} {a b r η : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r) (hη : 0 ≤ η)
    {L : ℕ} (hsmall : BadComponentsSmall bad L)
    {Ω : Set (Rd d)} (hΩ : Convex ℝ Ω) (hPΩ : MapsTo P (Icc a b) Ω)
    {w : Rd d → ℝ} (hw : ∀ x, 0 < w x)
    (hosc : ∀ z u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η) :
    (euclideanExtMetric d).weightedDistOn w Ω (P a, P b) ≤
      ENNReal.ofReal (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
        ∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i)))) := by
  exact C.coarse_cost_of_occurrence_osc hr hη hsmall hΩ hPΩ hw
    (fun i _ => hosc (S.center (C.index i)))

/-- Disjoint stopped time intervals allow the good occurrence costs to be
summed, even when their images overlap or their centers repeat. -/
theorem ErasedMeshChain.fine_cost_of_occurrence_bounds {P : ℝ → Rd d} {a b r A η : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (hP : ContinuousOn P (Icc a b))
    {w v : Rd d → ℝ} (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) {L : ℕ}
    (hshell : ∀ i < C.count, ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r (S.center (C.index i))) r)
        (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r (S.center (C.index i))) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ i < C.count, ∀ u ∈ cbox (latPt r (S.center (C.index i)))
      (8 * ((L : ℝ) + 1) * r),
      |Real.log (w u) - Real.log (w (latPt r (S.center (C.index i))))| ≤ η) :
    ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i))))) ≤
      HigherDimLQGMetric.weightedLength (fun z => w z * v z) P a b := by
  classical
  let f : ℕ → ℝ≥0∞ := fun i => HigherDimLQGMetric.weightedLength (fun z => w z * v z)
    P (S.time i) (S.time (i + 1))
  have hinj : Set.InjOn C.index (↑(Finset.range C.count) : Set ℕ) := by
    intro i hi j hj hij
    exact C.index_strict.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hsub : (Finset.range C.count).image C.index ⊆ Finset.range (S.count + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr ((C.good j (Finset.mem_range.mp hj)).1.trans (Nat.lt_succ_self _))
  calc ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i)))))
      ≤ ∑ i ∈ Finset.range C.count, f (C.index i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi =>
          S.good_segment_cost_of_center hr hA hη hP hw hv
            (C.good i (Finset.mem_range.mp hi)).1
            (hshell i (Finset.mem_range.mp hi)) (hosc i (Finset.mem_range.mp hi))
    _ = ∑ i ∈ (Finset.range C.count).image C.index, f i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (S.count + 1), f i := Finset.sum_le_sum_of_subset hsub
    _ = _ := by
      dsimp [f]
      rw [SupercriticalConformalCovariance.Domain.sum_weightedLength_eq _ _ S.monotone,
        S.initial, S.terminal]

/-- Global-hypothesis specialization of the disjoint occurrence sum. -/
theorem ErasedMeshChain.fine_cost {P : ℝ → Rd d} {a b r A η : ℝ}
    {S : MeshStops P a b r} {bad : (Fin d → ℤ) → Prop}
    (C : ErasedMeshChain S bad) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (hP : ContinuousOn P (Icc a b))
    {w v : Rd d → ℝ} (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x) {L : ℕ}
    (hshell : ∀ z, ¬ bad z → ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r z) r) (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r z) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ z u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η) :
    ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i))))) ≤
      HigherDimLQGMetric.weightedLength (fun z => w z * v z) P a b := by
  exact C.fine_cost_of_occurrence_bounds hr hA hη hP hw hv
    (fun i hi => hshell (S.center (C.index i)) (C.good i hi).2)
    (fun i _ => hosc (S.center (C.index i)))

/-- A mesh center is relevant to a constrained path when some point of the
constraint can round to it with error at most half the mesh. -/
def RelevantMeshCenter (Ω : Set (Rd d)) (r : ℝ) (z : Fin d → ℤ) : Prop :=
  ∃ p ∈ Ω, ∀ j, |p j - latPt r z j| ≤ r / 2

/-- SV-04.6, Lemma 4.3, exact inequality (4.8). All metric distances are
actual Euclidean weighted length distances, including their closed-domain constraint.
The shell lower bound is an unrestricted set distance, with outer sphere radius `2r`.
No path optimizer, spatial disjointness, or probabilistic input is assumed. -/
theorem erase_bad_clusters_local (hd : 3 ≤ d) {Ω : Set (Rd d)}
    (_hcompact : IsCompact Ω) (_hnonempty : Ω.Nonempty) (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (_hwcont : Continuous w) (_hvcont : Continuous v)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, RelevantMeshCenter Ω r z → ¬ bad z → ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r z) r) (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r z) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ z, RelevantMeshCenter Ω r z → ∀ u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η)
    {x y : Rd d} (_hx : x ∈ Ω) (_hy : y ∈ Ω)
    (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) := by
  classical
  have hcoord : ∃ j, 6 * ((L : ℝ) + 1) * r < |x j - y j| := by
    by_contra h
    push Not at h
    have hn : ‖WithLp.ofLp (x - y)‖ ≤ 6 * ((L : ℝ) + 1) * r :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h j)
    exact (not_le.mpr hsep) hn
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hL : 0 < (L : ℝ) + 1 := by positivity
  have hcoefficient :
      (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) = r * A * Real.exp (-η) := by
    have he : Real.exp (-2 * η) * Real.exp η = Real.exp (-η) := by
      rw [← Real.exp_add]
      congr 1
      ring
    field_simp
    simpa only [neg_mul] using he
  rw [euclidean_weightedDistOn (fun z => w z * v z)]
  refine le_weylDistOn fun P hP h0 h1 hPΩ => ?_
  obtain ⟨S⟩ := exists_meshStops hr zero_le_one hP
  obtain ⟨C⟩ := S.exists_erasedChain (S.exists_good hr hsmall (by simpa only [h0, h1] using hcoord))
  have hrelevant : ∀ i < C.count, RelevantMeshCenter Ω r (S.center (C.index i)) := by
    intro i hi
    exact ⟨P (S.time (C.index i)), hPΩ (S.time_mem _ (by have := (C.good i hi).1; omega)),
      S.rounding _ (C.good i hi).1.le⟩
  have hcoarse := C.coarse_cost_of_occurrence_osc hr hη hsmall hΩ hPΩ hw
    (fun i hi => hosc _ (hrelevant i hi))
  have hfine := C.fine_cost_of_occurrence_bounds hr hA hη hP hw hv
    (fun i hi => hshell _ (hrelevant i hi) (C.good i hi).2)
    (fun i hi => hosc _ (hrelevant i hi))
  rw [h0, h1] at hcoarse
  calc ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y)
      ≤ ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (ENNReal.ofReal (12 * Real.sqrt d * ((L : ℝ) + 1) * r * Real.exp η) *
          ∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i))))) :=
      mul_le_mul' le_rfl hcoarse
    _ = ENNReal.ofReal (r * A * Real.exp (-η)) *
        (∑ i ∈ Finset.range C.count, ENNReal.ofReal (w (latPt r (S.center (C.index i))))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcoefficient]
    _ ≤ _ := hfine

/-- Global shell and oscillation hypotheses imply the localized source theorem. -/
theorem erase_bad_clusters (hd : 3 ≤ d) {Ω : Set (Rd d)}
    (_hcompact : IsCompact Ω) (_hnonempty : Ω.Nonempty) (hΩ : Convex ℝ Ω)
    (w v : Rd d → ℝ) (_hwcont : Continuous w) (_hvcont : Continuous v)
    (hw : ∀ x, 0 < w x) (hv : ∀ x, 0 < v x)
    (r A η : ℝ) (L : ℕ) (hr : 0 < r) (hA : 0 < A) (hη : 0 ≤ η)
    (bad : (Fin d → ℤ) → Prop) (hsmall : BadComponentsSmall bad L)
    (hshell : ∀ z, ¬ bad z → ENNReal.ofReal (r * A) ≤
      ⨅ (x ∈ obox (latPt r z) r) (y ∈ HigherDimLQGMetric.DGZ.lsph (latPt r z) (2 * r)),
        (euclideanExtMetric d).weightedDistOn v univ (x, y))
    (hosc : ∀ z u, u ∈ cbox (latPt r z) (8 * ((L : ℝ) + 1) * r) →
      |Real.log (w u) - Real.log (w (latPt r z))| ≤ η)
    {x y : Rd d} (_hx : x ∈ Ω) (_hy : y ∈ Ω)
    (hsep : 6 * ((L : ℝ) + 1) * r < ‖WithLp.ofLp (x - y)‖) :
    ENNReal.ofReal (A * Real.exp (-2 * η) / (12 * Real.sqrt d * ((L : ℝ) + 1))) *
        (euclideanExtMetric d).weightedDistOn w Ω (x, y) ≤
      (euclideanExtMetric d).weightedDistOn (fun z => w z * v z) Ω (x, y) := by
  exact erase_bad_clusters_local hd _hcompact _hnonempty hΩ w v _hwcont _hvcont hw hv
    r A η L hr hA hη bad hsmall (fun z _ => hshell z) (fun z _ => hosc z) _hx _hy hsep

end S04
end PositiveQMetric
