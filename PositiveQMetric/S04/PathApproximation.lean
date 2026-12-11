import PositiveQMetric.S04.Erasure
import PositiveQMetric.Field.Internal
import HigherDimLQGMetric.Weak.DetLFPPWeylUpper
import HigherDimLQGMetric.Metric.WeylBridge

/-!
# Actual length distances and piecewise-C1 LFPP paths

SV-04.1, paper §4.1, source text lines 857–949. The open-domain equivalence
reuses F-0's internal-distance bridge and the proved deterministic LFPP Weyl identity.
-/

noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLFPP HigherDimLQGMetric
open LQGMetric.MetricGeometry

namespace PositiveQMetric
namespace S04

variable {d : ℕ}

/-- The zero-field LFPP distance is exactly Euclidean distance. -/
theorem zero_field_lfppDist (ξ : ℝ) (x y : Rd d) :
    lfppDistOn ξ (fun _ => 0) univ x y = ‖x - y‖ := by
  apply le_antisymm
  · have h := lfppDistOn_le_of_segment (ζ := ξ) (φ := fun _ : Rd d => 0)
      continuous_const (x := x) (y := y) (V := univ) (B := 1)
      (fun _ _ => mem_univ _) (by intro t ht; simp)
    simpa only [one_mul, norm_sub_rev] using h
  · apply le_lfppDistOn (PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ y))
    intro P hP _
    have h := hP.exp_mul_norm_sub_le_lfppLength (ζ := ξ) (φ := fun _ : Rd d => 0)
      (m := 0) continuous_const (by intro t ht; simp)
    simpa only [Real.exp_zero, one_mul, norm_sub_rev] using h

/-- The zero-field LFPP metric preserves ambient extended distances exactly. -/
theorem zero_field_metric_edist (ξ : ℝ) (x y : Rd d) :
    edist ((fieldLfppMetric ξ (0 : C(Rd d, ℝ))).pt x)
      ((fieldLfppMetric ξ (0 : C(Rd d, ℝ))).pt y) = edist x y := by
  rw [fieldLfppMetric_edist]
  change fieldLfppE ξ (fun _ => 0) x y = edist x y
  rw [fieldLfppE_eq_ofReal_lfppDistOn continuous_const]
  rw [zero_field_lfppDist, edist_dist, dist_eq_norm]

/-- Base-zero metric weighted lengths are literally Euclidean weighted lengths. -/
theorem zero_field_weightedLength (ξ : ℝ) (φ : C(Rd d, ℝ))
    (P : ℝ → Rd d) (a b : ℝ) :
    HigherDimLQGMetric.weightedLength ((fieldLfppMetric ξ 0).weylWeight ξ φ)
        ((fieldLfppMetric ξ 0).pt ∘ P) a b =
      HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P a b := by
  have hcurve : ∀ u v, curveLength ((fieldLfppMetric ξ 0).pt ∘ P) u v = curveLength P u v := by
    intro u v
    simpa only [one_mul] using curveLength_comp_of_edist_eq
      (f := (fieldLfppMetric ξ 0).pt) (c := 1)
      (fun x y => by rw [zero_field_metric_edist, one_mul]) P u v
  unfold HigherDimLQGMetric.weightedLength
  apply partitionSup_congr
  intro u v _ _ _
  rw [hcurve]
  rfl

/-- The frozen Weyl path formula over the zero-field base is the actual
Euclidean weighted distance, with exactly the same constraint set. -/
theorem zero_field_weylScaleOn_eq_weighted (ξ : ℝ) (φ : C(Rd d, ℝ))
    (U : Set (Rd d)) (x y : Rd d) :
    weylScaleOn ξ φ (fieldLfppMetric ξ 0) U x y =
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z)) U (x, y) := by
  rw [weylScaleOn_eq_iInf_curve, euclidean_weightedDistOn]
  unfold weylDistOn
  apply iInf_congr
  intro P
  apply iInf_congr
  intro hc
  apply iInf_congr
  intro h0
  apply iInf_congr
  intro h1
  apply iInf_congr
  intro hU
  exact zero_field_weightedLength ξ φ P 0 1

/-- SV-04.1, open constraints: the literal piecewise-C1 infimum agrees with
the actual Euclidean weighted length metric. This also handles disconnected sets
and the empty connecting-path family with value infinity. -/
theorem weightedDistanceIn_eq_euclidean_weightedDistOn (ξ : ℝ) (φ : C(Rd d, ℝ))
    {U : Set (Rd d)} (hU : IsOpen U) (x y : Rd d) :
    weightedDistanceIn ξ φ U x y =
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z)) U (x, y) := by
  have hD : ∀ x y : Rd d, ENNReal.ofReal ((fieldLfppMetric ξ φ).1 (x, y)) =
      weylScale ξ φ (fieldLfppMetric ξ 0) x y := by
    intro x y
    rw [fieldLfppMetric_apply, ← fieldLfppE_eq_ofReal_fieldLfpp φ.continuous]
    have hzero : (⟨fun _ : Rd d => 0, continuous_const⟩ : C(Rd d, ℝ)) = 0 := by
      ext z
      rfl
    apply le_antisymm
    · have h := fieldLfppE_le_weylScale (ξ := ξ) (φ := fun _ : Rd d => 0)
        continuous_const φ x y
      rw [hzero] at h
      simpa only [zero_add] using h
    · have h := weylScale_le_fieldLfppE (ξ := ξ) (φ := fun _ : Rd d => 0)
        continuous_const φ x y
      rw [hzero] at h
      simpa only [zero_add] using h
  rw [weightedDistanceIn_eq_internal ξ φ hU,
    ← weylScaleOn_eq_internal (fieldLfppMetric ξ φ) hD hU,
    zero_field_weylScaleOn_eq_weighted]

/-- The actual global LFPP length of every continuous curve is its Euclidean
weighted length, including infinite lengths. -/
theorem fieldLfppMetric_len_eq_euclidean_weightedLength (ξ : ℝ) (φ : C(Rd d, ℝ))
    {P : ℝ → Rd d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) :
    (fieldLfppMetric ξ φ).len P a b =
      HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P a b := by
  have hglobal : ∀ x y : Rd d, ENNReal.ofReal ((fieldLfppMetric ξ φ).1 (x, y)) =
      weylDistOn (fun z => Real.exp (ξ * φ z)) univ x y := by
    intro x y
    rw [fieldLfppMetric_apply, ← fieldLfppE_eq_ofReal_fieldLfpp φ.continuous,
      ← PositiveQMetric.weightedDistanceIn_univ ξ φ.continuous,
      weightedDistanceIn_eq_euclidean_weightedDistOn ξ φ isOpen_univ,
      euclidean_weightedDistOn]
  calc (fieldLfppMetric ξ φ).len P a b =
      curveLengthWith (weylDistOn (fun z => Real.exp (ξ * φ z)) univ) P a b := by
        rw [ContMetric.len, ← curveLengthWith_edist]
        unfold curveLengthWith
        apply partitionSup_congr
        intro u v _ _ _
        exact (ContMetric.edist_pt _ _ _).trans (hglobal _ _)
    _ = _ := curveLengthWith_weylDistOn isOpen_univ
      (Real.continuous_exp.comp (continuous_const.mul φ.continuous)).continuousOn
      hP (fun _ _ => mem_univ _)

/-- Actual LFPP internal distances agree with Euclidean weighted distances
for every constraint, including closed sets. -/
theorem fieldLfppMetric_internal_eq_euclidean_weightedDistOn (ξ : ℝ) (φ : C(Rd d, ℝ))
    (U : Set (Rd d)) (x y : Rd d) :
    (fieldLfppMetric ξ φ).internal U x y =
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z)) U (x, y) := by
  rw [ContMetric.internal_eq_iInf_len, euclidean_weightedDistOn]
  unfold weylDistOn
  apply iInf_congr
  intro P
  apply iInf_congr
  intro hc
  apply iInf_congr
  intro h0
  apply iInf_congr
  intro h1
  apply iInf_congr
  intro hU
  exact fieldLfppMetric_len_eq_euclidean_weightedLength ξ φ hc

/-- Fine chord replacement in a compact convex constraint. The factor tends
to one; no rectifiability or attainment of an infimum is assumed. -/
theorem weightedDistanceIn_le_mul_curve_weightedLength (ξ : ℝ) (φ : C(Rd d, ℝ))
    {Ω : Set (Rd d)} (hcompact : IsCompact Ω) (hΩ : Convex ℝ Ω)
    {P : ℝ → Rd d} (hP : ContinuousOn P (Icc 0 1)) (hPΩ : MapsTo P (Icc 0 1) Ω)
    {ε : ℝ} (hε : 0 < ε) :
    weightedDistanceIn ξ φ Ω (P 0) (P 1) ≤ ENNReal.ofReal (Real.exp (2 * ε)) *
      HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P 0 1 := by
  have hF : Continuous (fun z => ξ * φ z) := continuous_const.mul φ.continuous
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  obtain ⟨τ, hτ, hPτ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hτ
  let t : ℕ → ℝ := fun i => i / ((N : ℝ) + 1)
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have htmono : Monotone t := by intro i j hij; dsimp [t]; gcongr
  have ht0 : t 0 = 0 := by simp [t]
  have htlast : t (N + 1) = 1 := by dsimp [t]; push_cast; exact div_self hden.ne'
  have htmem : ∀ i ≤ N + 1, t i ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by dsimp [t]; positivity, ?_⟩
    dsimp [t]
    rw [div_le_one hden]
    exact_mod_cast hi
  have hclose : ∀ i < N + 1, ∀ s ∈ Icc (t i) (t (i + 1)), dist (P s) (P (t i)) < δ / 2 := by
    intro i hi s hs
    apply hPτ s ⟨(htmem i hi.le).1.trans hs.1, hs.2.trans (htmem (i + 1) hi).2⟩
      (t i) (htmem i hi.le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hstep : t (i + 1) - t i = 1 / ((N : ℝ) + 1) := by dsimp [t]; push_cast; ring
    linarith [hs.2]
  have hpiece : ∀ i < N + 1,
      ENNReal.ofReal (lfppDistOn ξ φ Ω (P (t i)) (P (t (i + 1)))) ≤
        ENNReal.ofReal (Real.exp (2 * ε)) *
          HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P (t i) (t (i + 1)) := by
    intro i hi
    have hiΩ := hPΩ (htmem i hi.le)
    have hi1Ω := hPΩ (htmem (i + 1) hi)
    have hsegΩ := mapsTo_segPath hΩ hiΩ hi1Ω
    have hfine : ∀ s ∈ Icc (t i) (t (i + 1)),
        Real.exp (ξ * φ (P (t i)) - ε) ≤ Real.exp (ξ * φ (P s)) := by
      intro s hs
      have hsΩ := hPΩ ⟨(htmem i hi.le).1.trans hs.1, hs.2.trans (htmem (i + 1) hi).2⟩
      have h := hFδ _ hsΩ _ hiΩ ((hclose i hi s hs).trans (by linarith))
      rw [Real.dist_eq, abs_lt] at h
      apply Real.exp_le_exp.mpr
      linarith [h.1]
    have hsegfield : ∀ s ∈ Icc (0 : ℝ) 1,
        Real.exp (ξ * φ (segPath (P (t i)) (P (t (i + 1))) s)) ≤
          Real.exp (ξ * φ (P (t i)) + ε) := by
      intro s hs
      have hnorm := norm_segPath_sub (P (t i)) (P (t (i + 1))) hs
      have hdist := hclose i hi (t (i + 1)) (right_mem_Icc.mpr (htmono (Nat.le_succ i)))
      rw [dist_eq_norm] at hdist
      have h := hFδ _ (hsegΩ hs) _ hiΩ
        (show dist (segPath (P (t i)) (P (t (i + 1))) s) (P (t i)) < δ from by
          rw [dist_eq_norm]; linarith)
      rw [Real.dist_eq, abs_lt] at h
      apply Real.exp_le_exp.mpr
      linarith [h.2]
    have hupper := lfppDistOn_le_of_segment φ.continuous hsegΩ hsegfield
    have hlower := ofReal_mul_curveLength_le_weightedLength
      (P := P) (w := fun z => Real.exp (ξ * φ z))
      (htmono (Nat.le_succ i)) hfine
    have hnormlower : ENNReal.ofReal (Real.exp (ξ * φ (P (t i)) - ε)) *
        ENNReal.ofReal ‖P (t (i + 1)) - P (t i)‖ ≤
        HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P (t i) (t (i + 1)) := by
      refine (mul_le_mul' le_rfl ?_).trans hlower
      have h := edist_le_curveLength P (htmono (Nat.le_succ i))
      simpa only [edist_dist, dist_eq_norm, norm_sub_rev] using h
    have he : Real.exp (ξ * φ (P (t i)) + ε) =
        Real.exp (2 * ε) * Real.exp (ξ * φ (P (t i)) - ε) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc ENNReal.ofReal (lfppDistOn ξ φ Ω (P (t i)) (P (t (i + 1))))
        ≤ ENNReal.ofReal (Real.exp (ξ * φ (P (t i)) + ε) *
          ‖P (t (i + 1)) - P (t i)‖) := ENNReal.ofReal_le_ofReal hupper
      _ = ENNReal.ofReal (Real.exp (2 * ε)) *
          (ENNReal.ofReal (Real.exp (ξ * φ (P (t i)) - ε)) *
            ENNReal.ofReal ‖P (t (i + 1)) - P (t i)‖) := by
        rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ _ := mul_le_mul' le_rfl hnormlower
  have hchain := lfppDistOn_le_sum (ζ := ξ) φ.continuous (fun i => P (t i)) (fun _ => Ω)
    (fun _ => Subset.refl Ω) (N + 1)
    (fun i hi => PcwJoined.of_convex hΩ (hPΩ (htmem i hi.le)) (hPΩ (htmem (i + 1) hi)))
  rw [ht0, htlast] at hchain
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous
    (PcwJoined.of_convex hΩ (hPΩ (left_mem_Icc.mpr zero_le_one)) (hPΩ (right_mem_Icc.mpr zero_le_one)))]
  calc ENNReal.ofReal (lfppDistOn ξ φ Ω (P 0) (P 1))
      ≤ ENNReal.ofReal (∑ i ∈ Finset.range (N + 1), lfppDistOn ξ φ Ω (P (t i)) (P (t (i + 1)))) :=
        ENNReal.ofReal_le_ofReal hchain
    _ = ∑ i ∈ Finset.range (N + 1),
        ENNReal.ofReal (lfppDistOn ξ φ Ω (P (t i)) (P (t (i + 1)))) :=
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => lfppDistOn_nonneg _ _ _ _ _)
    _ ≤ ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (Real.exp (2 * ε)) *
        HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P (t i) (t (i + 1)) :=
      Finset.sum_le_sum fun i hi => hpiece i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [← Finset.mul_sum, SupercriticalConformalCovariance.Domain.sum_weightedLength_eq _ _ htmono,
        ht0, htlast]

/-- SV-04.1, compact convex constraints: Euclidean weighted length distance
agrees with the literal piecewise-C1 integral infimum, including closed cubes. -/
theorem weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex
    (ξ : ℝ) (φ : C(Rd d, ℝ)) {Ω : Set (Rd d)}
    (hcompact : IsCompact Ω) (hΩ : Convex ℝ Ω) (x y : Rd d) :
    weightedDistanceIn ξ φ Ω x y =
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z)) Ω (x, y) := by
  apply le_antisymm
  · rw [euclidean_weightedDistOn]
    refine le_weylDistOn fun P hP h0 h1 hPΩ => ?_
    let L := HigherDimLQGMetric.weightedLength (fun z => Real.exp (ξ * φ z)) P 0 1
    have hbound : ∀ ε : ℝ, 0 < ε → weightedDistanceIn ξ φ Ω x y ≤
        ENNReal.ofReal (Real.exp (2 * ε)) * L := by
      intro ε hε
      have h := weightedDistanceIn_le_mul_curve_weightedLength ξ φ hcompact hΩ hP hPΩ hε
      simpa only [h0, h1] using h
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε)) * L)
        (𝓝[>] 0) (𝓝 L) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) :=
          ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  · rw [← fieldLfppMetric_internal_eq_euclidean_weightedDistOn]
    exact fieldLfppMetric_internal_le_weightedDistanceIn ξ φ Ω x y

/-- The positive-density form of SV-04.1 for an arbitrary open domain. -/
theorem density_weightedDistOn_eq_pcw_open (w : Rd d → ℝ) (hw : Continuous w)
    (hpos : ∀ z, 0 < w z) {U : Set (Rd d)} (hU : IsOpen U) (x y : Rd d) :
    (euclideanExtMetric d).weightedDistOn w U (x, y) =
      weightedDistanceIn 1 (fun z => Real.log (w z)) U x y := by
  let φ : C(Rd d, ℝ) := ⟨fun z => Real.log (w z), hw.log (fun z => (hpos z).ne')⟩
  have he : (fun z => Real.exp (1 * φ z)) = w := by
    funext z
    exact (congrArg Real.exp (one_mul (Real.log (w z)))).trans (Real.exp_log (hpos z))
  have h := weightedDistanceIn_eq_euclidean_weightedDistOn 1 φ hU x y
  rw [he] at h
  exact h.symm

/-- The positive-density form for compact convex sets, hence closed convex cubes. -/
theorem density_weightedDistOn_eq_pcw_compact_convex (w : Rd d → ℝ) (hw : Continuous w)
    (hpos : ∀ z, 0 < w z) {Ω : Set (Rd d)} (hcompact : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (x y : Rd d) :
    (euclideanExtMetric d).weightedDistOn w Ω (x, y) =
      weightedDistanceIn 1 (fun z => Real.log (w z)) Ω x y := by
  let φ : C(Rd d, ℝ) := ⟨fun z => Real.log (w z), hw.log (fun z => (hpos z).ne')⟩
  have he : (fun z => Real.exp (1 * φ z)) = w := by
    funext z
    exact (congrArg Real.exp (one_mul (Real.log (w z)))).trans (Real.exp_log (hpos z))
  have h := weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex 1 φ hcompact hΩ x y
  rw [he] at h
  exact h.symm

/-- Contracting a closed-cube competitor into its interior changes its cost
by an arbitrarily small multiplicative factor, with vanishing endpoint links. -/
theorem lfppDistOn_openCube_le_exp_mul_closedCube_add (ξ : ℝ) (φ : C(Rd d, ℝ))
    (c : Rd d) {R : ℝ} (hR : 0 < R) {x y : Rd d}
    (hx : x ∈ HigherDimLFPP.DGZ.obox c R) (hy : y ∈ HigherDimLFPP.DGZ.obox c R)
    {ε : ℝ} (hε : 0 < ε) :
    lfppDistOn ξ φ (HigherDimLFPP.DGZ.obox c R) x y ≤
      Real.exp ε * lfppDistOn ξ φ (HigherDimLFPP.DGZ.cbox c R) x y + ε := by
  let Ω := HigherDimLFPP.DGZ.cbox c R
  let U := HigherDimLFPP.DGZ.obox c R
  have hΩc : IsCompact Ω := HigherDimLQGMetric.DGZ.isCompact_cbox c R
  have hΩv : Convex ℝ Ω := HigherDimLQGMetric.DGZ.tn_convex_cbox c R
  have hUv : Convex ℝ U := HigherDimLFPP.DGZ.convex_obox c R
  have hUΩ : U ⊆ Ω := HigherDimLFPP.DGZ.obox_subset_cbox c R
  have hxΩ := hUΩ hx
  have hyΩ := hUΩ hy
  have hF : Continuous (fun z => ξ * φ z) := continuous_const.mul φ.continuous
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hΩc.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  obtain ⟨M, hM⟩ := hΩc.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hF).continuousOn
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCbound : ∀ z ∈ Ω, Real.exp (ξ * φ z) ≤ C := by
    intro z hz
    exact (Real.le_norm_self _).trans ((hM z hz).trans (le_max_left _ _))
  let B : ℝ := Real.sqrt d * R
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hR.le
  have hnorm : ∀ z ∈ Ω, ‖z - c‖ ≤ B := by
    intro z hz
    exact HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le hz
  let κ : ℝ := min (1 / 2) (min (δ / (B + 1)) (ε / (C * (‖x - c‖ + ‖y - c‖ + 1))))
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min
    (div_pos hδ (by positivity)) (div_pos hε (mul_pos hC (by positivity))))
  have hκhalf : κ ≤ 1 / 2 := min_le_left _ _
  have hκδ : κ * (B + 1) ≤ δ := by
    apply (le_div_iff₀ (by positivity)).mp
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hκε : κ * (C * (‖x - c‖ + ‖y - c‖ + 1)) ≤ ε := by
    apply (le_div_iff₀ (mul_pos hC (by positivity))).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  let s := 1 - κ
  have hs : 0 < s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  let T : Rd d → Rd d := fun z => κ • c + s • z
  have hTcont : Continuous T := by dsimp [T]; fun_prop
  have hTdist : ∀ z, ‖T z - z‖ = κ * ‖z - c‖ := by
    intro z
    have he : T z - z = (-κ) • (z - c) := by dsimp [T, s]; module
    rw [he, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ]
  have hTU : MapsTo T Ω U := by
    intro z hz j
    have he : T z j - c j = s * (z j - c j) := by
      simp only [T, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [s]
      ring
    change |T z j - c j| < R
    rw [he, abs_mul, abs_of_pos hs]
    have hj := hz j
    exact (mul_le_mul_of_nonneg_left hj hs.le).trans_lt (by dsimp [s]; nlinarith)
  have hTimage : T '' Ω ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact hTU hz
  have hfield : ∀ z ∈ Ω, Real.exp (ξ * φ (T z)) ≤ Real.exp ε * Real.exp (ξ * φ z) := by
    intro z hz
    have hd : dist (T z) z < δ := by
      rw [dist_eq_norm, hTdist]
      have hn := hnorm z hz
      have hprod := mul_le_mul_of_nonneg_left hn hκ.le
      nlinarith
    have h := hFδ _ (hUΩ (hTU hz)) _ hz hd
    rw [Real.dist_eq, abs_lt] at h
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h.2])
  have hcompare : lfppDistOn ξ (fun z => φ (T z)) Ω x y ≤
      Real.exp ε * lfppDistOn ξ φ Ω x y :=
    lfppDistOn_le_mul_of_exp_le (φ.continuous.comp hTcont) φ.continuous
      (Real.exp_pos ε).le hfield
  have hsim : lfppDistOn ξ φ (T '' Ω) (T x) (T y) =
      s * lfppDistOn ξ (fun z => φ (T z)) Ω x y := by
    simpa [T] using
      lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Rd d)) (κ • c) hs ξ φ Ω x y
  have hjoinImage : PcwJoined (T '' Ω) (T x) (T y) :=
    PcwJoined.of_convex (hΩv.affinity (κ • c) s) ⟨x, hxΩ, rfl⟩ ⟨y, hyΩ, rfl⟩
  have hcentral : lfppDistOn ξ φ U (T x) (T y) ≤ Real.exp ε * lfppDistOn ξ φ Ω x y := by
    calc lfppDistOn ξ φ U (T x) (T y) ≤ lfppDistOn ξ φ (T '' Ω) (T x) (T y) :=
        lfppDistOn_mono hTimage hjoinImage
      _ = s * lfppDistOn ξ (fun z => φ (T z)) Ω x y := hsim
      _ ≤ s * (Real.exp ε * lfppDistOn ξ φ Ω x y) := mul_le_mul_of_nonneg_left hcompare hs.le
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (lfppDistOn_nonneg _ _ _ _ _)) hs1
  have hxT : lfppDistOn ξ φ U x (T x) ≤ C * κ * ‖x - c‖ := by
    have h := lfppDistOn_le_of_segment φ.continuous (mapsTo_segPath hUv hx (hTU hxΩ))
      (fun t ht => hCbound _ (hUΩ (mapsTo_segPath hUv hx (hTU hxΩ) ht)))
    simpa only [hTdist, mul_assoc] using h
  have hyT : lfppDistOn ξ φ U (T y) y ≤ C * κ * ‖y - c‖ := by
    have h := lfppDistOn_le_of_segment φ.continuous (mapsTo_segPath hUv (hTU hyΩ) hy)
      (fun t ht => hCbound _ (hUΩ (mapsTo_segPath hUv (hTU hyΩ) hy ht)))
    rw [norm_sub_rev, hTdist] at h
    simpa only [mul_assoc] using h
  have htri1 := lfppDistOn_triangle (ζ := ξ) φ.continuous
    (PcwJoined.of_convex hUv hx (hTU hxΩ)) (PcwJoined.of_convex hUv (hTU hxΩ) hy)
  have htri2 := lfppDistOn_triangle (ζ := ξ) φ.continuous
    (PcwJoined.of_convex hUv (hTU hxΩ) (hTU hyΩ)) (PcwJoined.of_convex hUv (hTU hyΩ) hy)
  change lfppDistOn ξ φ U x y ≤ _
  calc lfppDistOn ξ φ U x y ≤ lfppDistOn ξ φ U x (T x) + lfppDistOn ξ φ U (T x) y := htri1
    _ ≤ lfppDistOn ξ φ U x (T x) +
        (lfppDistOn ξ φ U (T x) (T y) + lfppDistOn ξ φ U (T y) y) := add_le_add le_rfl htri2
    _ ≤ C * κ * ‖x - c‖ + (Real.exp ε * lfppDistOn ξ φ Ω x y + C * κ * ‖y - c‖) :=
      add_le_add hxT (add_le_add hcentral hyT)
    _ ≤ _ := by nlinarith [mul_nonneg hC.le hκ.le]

/-- Interior endpoints have the same LFPP distance in an open cube and its
closure. The similarity factor in contracted path lengths is retained explicitly. -/
theorem lfppDistOn_openCube_eq_closedCube (ξ : ℝ) (φ : C(Rd d, ℝ))
    (c : Rd d) {R : ℝ} (hR : 0 < R) {x y : Rd d}
    (hx : x ∈ HigherDimLFPP.DGZ.obox c R) (hy : y ∈ HigherDimLFPP.DGZ.obox c R) :
    lfppDistOn ξ φ (HigherDimLFPP.DGZ.obox c R) x y =
      lfppDistOn ξ φ (HigherDimLFPP.DGZ.cbox c R) x y := by
  apply le_antisymm
  · let D := lfppDistOn ξ φ (HigherDimLFPP.DGZ.cbox c R) x y
    have hlim : Tendsto (fun ε : ℝ => Real.exp ε * D + ε) (𝓝[>] 0) (𝓝 D) := by
      have hc : Continuous (fun ε : ℝ => Real.exp ε * D + ε) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε =>
      lfppDistOn_openCube_le_exp_mul_closedCube_add ξ φ c hR hx hy hε)
  · exact lfppDistOn_mono (HigherDimLFPP.DGZ.obox_subset_cbox c R)
      (PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox c R) hx hy)

/-- SV-04.1's open/closed cube equality for the literal extended path infimum. -/
theorem weightedDistanceIn_openCube_eq_closedCube (ξ : ℝ) (φ : C(Rd d, ℝ))
    (c : Rd d) {R : ℝ} (hR : 0 < R) {x y : Rd d}
    (hx : x ∈ HigherDimLFPP.DGZ.obox c R) (hy : y ∈ HigherDimLFPP.DGZ.obox c R) :
    weightedDistanceIn ξ φ (HigherDimLFPP.DGZ.obox c R) x y =
      weightedDistanceIn ξ φ (HigherDimLFPP.DGZ.cbox c R) x y := by
  rw [weightedDistanceIn_eq_ofReal ξ φ.continuous
      (PcwJoined.of_convex (HigherDimLFPP.DGZ.convex_obox c R) hx hy),
    weightedDistanceIn_eq_ofReal ξ φ.continuous
      (PcwJoined.of_convex (HigherDimLQGMetric.DGZ.tn_convex_cbox c R)
        (HigherDimLFPP.DGZ.obox_subset_cbox c R hx) (HigherDimLFPP.DGZ.obox_subset_cbox c R hy)),
    lfppDistOn_openCube_eq_closedCube ξ φ c hR hx hy]

/-- SV-04.1's equality for the actual Euclidean weighted length distances. -/
theorem euclidean_weightedDistOn_openCube_eq_closedCube (ξ : ℝ) (φ : C(Rd d, ℝ))
    (c : Rd d) {R : ℝ} (hR : 0 < R) {x y : Rd d}
    (hx : x ∈ HigherDimLFPP.DGZ.obox c R) (hy : y ∈ HigherDimLFPP.DGZ.obox c R) :
    (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z))
        (HigherDimLFPP.DGZ.obox c R) (x, y) =
      (euclideanExtMetric d).weightedDistOn (fun z => Real.exp (ξ * φ z))
        (HigherDimLFPP.DGZ.cbox c R) (x, y) := by
  rw [← weightedDistanceIn_eq_euclidean_weightedDistOn ξ φ (HigherDimLFPP.DGZ.isOpen_obox c R),
    ← weightedDistanceIn_eq_euclidean_weightedDistOn_of_compact_convex ξ φ
      (HigherDimLQGMetric.DGZ.isCompact_cbox c R) (HigherDimLQGMetric.DGZ.tn_convex_cbox c R),
    weightedDistanceIn_openCube_eq_closedCube ξ φ c hR hx hy]

/-- The same open/closed equality for any positive continuous density. -/
theorem density_weightedDistOn_openCube_eq_closedCube (w : Rd d → ℝ) (hw : Continuous w)
    (hpos : ∀ z, 0 < w z) (c : Rd d) {R : ℝ} (hR : 0 < R) {x y : Rd d}
    (hx : x ∈ HigherDimLFPP.DGZ.obox c R) (hy : y ∈ HigherDimLFPP.DGZ.obox c R) :
    (euclideanExtMetric d).weightedDistOn w (HigherDimLFPP.DGZ.obox c R) (x, y) =
      (euclideanExtMetric d).weightedDistOn w (HigherDimLFPP.DGZ.cbox c R) (x, y) := by
  let φ : C(Rd d, ℝ) := ⟨fun z => Real.log (w z), hw.log (fun z => (hpos z).ne')⟩
  have he : (fun z => Real.exp (1 * φ z)) = w := by
    funext z
    exact (congrArg Real.exp (one_mul (Real.log (w z)))).trans (Real.exp_log (hpos z))
  have h := euclidean_weightedDistOn_openCube_eq_closedCube 1 φ c hR hx hy
  rwa [he] at h

end S04
end PositiveQMetric
