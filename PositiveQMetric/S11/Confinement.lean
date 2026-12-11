import PositiveQMetric.S11.SmoothMetric
import PositiveQMetric.S11.LocalDensity

/-!
# Confinement and bounded metric balls from the large retained barriers

SV-11.12 (confinement clause) and SV-11.15 (Euclidean boundedness of metric balls), Lemma 12.5
and Proposition 12.7, paper pp. 43–44, text lines 2301–2352, using Lemma 12.2 (SV-11.4).

The retained crossing of `B_(2^(j+1))(0) \ B_(2^j)(0)` is the retained boundary coordinate
`b(B_(2^j)(0), B_(2^(j+1))(0))` of SV-11.2 (the prelimit set distance between the two cube
frontiers). A prelimit metric path starting in the inner cube and leaving the outer cube meets
both frontiers, so its length is at least the prelimit crossing (`crossing_le_pathLength`).
With SV-11.4 (`b(B_(2^j), B_(2^(j+1))) → ∞`) the generic passages
`eventual_prelimit_confinement_of_retained_crossings` and
`LSCMetric.metric_ball_euclidean_bounded_of_retained_crossings` (`Geodesics.lean`) give the
confinement hypothesis of SV-11.14 and the bounded balls of SV-11.15.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

open HigherDimLQGMetric

/-- The centred dyadic cube `B_(2^j)(0)` of Lemma 12.2, as a rational cube code. -/
def bigCube (d : ℕ) (j : ℕ) : RationalCube d := (0, ⟨(2 : ℚ) ^ j, by positivity⟩)

theorem mem_bigCube_iff {d : ℕ} (j : ℕ) (x : Space d) :
    x ∈ (bigCube d j).openSet ↔ ∀ i, |x i| < (2 : ℝ) ^ j := by
  change (∀ i, |x i - HigherDimLFPP.ratPt 0 i| < (((2 : ℚ) ^ j : ℚ) : ℝ)) ↔ _
  simp [HigherDimLFPP.ratPt]

theorem closure_bigCube_subset {d : ℕ} (j : ℕ) :
    closure (bigCube d j).openSet ⊆ (bigCube d (j + 1)).openSet := by
  intro x hx
  have h := (bigCube d j).closure_subset_closedSet hx
  rw [mem_bigCube_iff]
  intro i
  have hi : |x i - HigherDimLFPP.ratPt 0 i| ≤ (((2 : ℚ) ^ j : ℚ) : ℝ) := h i
  simp only [HigherDimLFPP.ratPt, Pi.zero_apply, Rat.cast_zero, sub_zero, Rat.cast_pow,
    Rat.cast_ofNat] at hi
  have : (2 : ℝ) ^ j < 2 ^ (j + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self j)
  exact hi.trans_lt this

/-- Every bounded set lies in the dyadic cubes eventually. -/
theorem eventually_subset_bigCube {d : ℕ} {K : Set (Space d)} (hK : Bornology.IsBounded K) :
    ∀ᶠ j in atTop, K ⊆ (bigCube d j).openSet := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h2.eventually_gt_atTop R] with j hj x hx
  rw [mem_bigCube_iff]
  intro i
  have hn := HigherDimLFPP.DGZ.abs_apply_le_norm x i
  have hx' := hR hx
  rw [mem_closedBall, dist_zero_right] at hx'
  exact hn.trans_lt (hx'.trans_lt hj)

/-- Prelimit crossing inequality: a metric path starting inside the open cube `V` and leaving
an open cube `W ⊇ closure V` is at least as long as the prelimit frontier set distance. -/
theorem crossing_le_pathLength {d : ℕ} (D : ContMetric d) {V W : RationalCube d}
    (hVW : closure V.openSet ⊆ W.openSet) {x y : Space d}
    (γ : Path ((contExtMetric D).pt x) ((contExtMetric D).pt y)) (hx : x ∈ V.openSet)
    (hout : ∃ t, (contExtMetric D).val (γ t) ∉ W.openSet) :
    (⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet, ENNReal.ofReal (D.1 (u, v))) ≤
      pathLength γ := by
  obtain ⟨t0, ht0⟩ := hout
  let E := contExtMetric D
  let c : ℝ → Space d := pathCurve E γ
  have hc : ContinuousOn c (Icc 0 (t0 : ℝ)) :=
    ((continuous_contExtMetric_val D).comp γ.continuous_extend).continuousOn
  have hc0 : c 0 ∈ V.openSet := by
    rw [show c 0 = x from pathCurve_zero E γ]; exact hx
  have hct : c t0 ∉ W.openSet := by
    have : c t0 = E.val (γ t0) := by
      simp only [c, pathCurve, Path.extend_apply γ t0.2]
    rw [this]; exact ht0
  obtain ⟨s, t, hs0, hst, htt0, hsV, htW, -⟩ := B_exists_crossing t0.2.1 hc V.isOpen W.isOpen
    hVW hc0 hct
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.trans (htt0.trans t0.2.2)⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst, htt0.trans t0.2.2⟩
  calc (⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet, ENNReal.ofReal (D.1 (u, v)))
      ≤ ENNReal.ofReal (D.1 (c s, c t)) :=
        iInf_le_of_le (c s) (iInf_le_of_le hsV (iInf_le_of_le (c t) (iInf_le_of_le htW le_rfl)))
    _ = E (c s, c t) := rfl
    _ ≤ E.len c 0 1 := dist_le_len_of_mem E c hsI htI
    _ = pathLength γ := pathCurve_len E γ

/-- SV-11.12, confinement clause, from SV-11.4: all sufficiently late prelimit paths starting
in a compact set with bounded length stay in one compact set. -/
theorem confinement_of_large_barriers {d : ℕ} (Dn : ℕ → ContMetric d)
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (hlarge : Tendsto (fun j : ℕ => b (bigCube d j) (bigCube d (j + 1))) atTop (𝓝 ∞)) :
    ∀ (K₀ : Set (Space d)), IsCompact K₀ → ∀ (L : ℝ≥0∞), L < ∞ →
      ∃ K : Set (Space d), IsCompact K ∧ ∀ᶠ n in atTop,
        ∀ (x y : Space d) (γ : Path ((contExtMetric (Dn n)).pt x) ((contExtMetric (Dn n)).pt y)),
          x ∈ K₀ → pathLength γ ≤ L → ∀ t, (contExtMetric (Dn n)).val (γ t) ∈ K :=
  eventual_prelimit_confinement_of_retained_crossings (fun n => contExtMetric (Dn n))
    (fun j => (bigCube d j).openSet) (fun j => (bigCube d (j + 1)).openSet)
    (fun j => (bigCube d (j + 1)).isCompact_closure)
    (fun K hK => eventually_subset_bigCube hK.isBounded)
    (fun n j => ⨅ u ∈ frontier (bigCube d j).openSet, ⨅ v ∈ frontier (bigCube d (j + 1)).openSet,
      ENNReal.ofReal ((Dn n).1 (u, v)))
    (fun j => b (bigCube d j) (bigCube d (j + 1)))
    (fun j => hboundary _ _) hlarge
    (fun n j x y γ hx hout => crossing_le_pathLength (Dn n) (closure_bigCube_subset j) γ hx hout)

/-- SV-11.15: metric balls of the limit are Euclidean bounded, from SV-11.4. -/
theorem bounded_balls_of_large_barriers {d : ℕ} (D : LSCMetric (Space d))
    (Dn : ℕ → ContMetric d) (hDn : ∀ n, (Dn n).IsLength)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (contExtMetric (Dn n) p : EReal)) (fun p => (D p : EReal)))
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hboundary : ∀ V W : RationalCube d,
      Tendsto (fun n => ⨅ u ∈ frontier V.openSet, ⨅ v ∈ frontier W.openSet,
        ENNReal.ofReal ((Dn n).1 (u, v))) atTop (𝓝 (b V W)))
    (hlarge : Tendsto (fun j : ℕ => b (bigCube d j) (bigCube d (j + 1))) atTop (𝓝 ∞))
    (x : Space d) (R : ℝ≥0∞) (hR : R < ∞) :
    Bornology.IsBounded {y : Space d | D (x, y) ≤ R} :=
  LSCMetric.metric_ball_euclidean_bounded_of_retained_crossings D (fun n => contExtMetric (Dn n))
    hD (fun n => contExtMetric_isLength (Dn n) (hDn n)) (fun n => contExtMetric_lt_top (Dn n))
    (fun j => (bigCube d j).openSet) (fun j => (bigCube d (j + 1)).openSet)
    (fun j => (bigCube d j).isOpen) (fun j => (bigCube d (j + 1)).isCompact_closure)
    (fun z => (eventually_subset_bigCube (Bornology.isBounded_singleton (x := z))).mono
      fun _ h => h (mem_singleton z))
    (fun n j => ⨅ u ∈ frontier (bigCube d j).openSet, ⨅ v ∈ frontier (bigCube d (j + 1)).openSet,
      ENNReal.ofReal ((Dn n).1 (u, v)))
    (fun j => b (bigCube d j) (bigCube d (j + 1)))
    (fun j => hboundary _ _) hlarge
    (fun n j x y γ hx hout => crossing_le_pathLength (Dn n) (closure_bigCube_subset j) γ hx hout)
    x R hR

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.crossing_le_pathLength
#print axioms PositiveQMetric.S11.confinement_of_large_barriers
#print axioms PositiveQMetric.S11.bounded_balls_of_large_barriers
