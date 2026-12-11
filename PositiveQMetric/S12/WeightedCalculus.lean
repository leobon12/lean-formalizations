import PositiveQMetric.S12.WeightedTopology

/-!
# SV-12.9–SV-12.10: arclength, composition and singular points

Lemma 12.15, display (12.9), paper pp. 47–48, text lines 2550–2574.
This is a dimension-independent adapter to the proved generic arclength
parametrization and chain rule. All distances use the shared `ExtMetric.weighted`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.ExtMetric
open LQGMetric.MetricGeometry HigherDimLQGMetric
variable {α : Type*}

/-- The weighted arclength integral of an arbitrary finite metric-continuous
curve, in its original metric arclength parameter. -/
theorem weightedLen_eq_arclengthIntegral (D : ExtMetric α) (w : α → ℝ)
    (hw : Continuous (w ∘ D.val)) {P : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn (D.pt ∘ P) (Icc a b)) (hfin : D.len P a b ≠ ⊤) :
    D.weightedLen w P a b =
      ∫⁻ t in Icc 0 (D.len P a b).toReal,
        ENNReal.ofReal (w (D.val (lengthParam (D.pt ∘ P) a b t))) := by
  obtain ⟨hu, hc, -, -, -⟩ := lengthParam_props hab hP hfin (mapsTo_univ _ _)
  exact (weightedLength_eq_lengthParam hab hP hfin).trans
    (weightedLength_of_hasUnitSpeedOn ENNReal.toReal_nonneg hu
      (hw.comp_continuousOn hc))

/-- Positive continuous weights compose along every continuous curve,
including curves of infinite length. -/
theorem weightedLen_chain (D : ExtMetric α) (hD : D.IsLength)
    (v w : α → ℝ) (hv : Continuous (v ∘ D.val)) (hw : Continuous (w ∘ D.val))
    (hvpos : ∀ x, 0 < v x) (hwpos : ∀ x, 0 < w x)
    {P : ℝ → α} (hP : ContinuousOn (D.pt ∘ P) (Icc 0 1)) :
    (D.weighted w hw hwpos).weightedLen v P 0 1 =
      D.weightedLen (fun x => v x * w x) P 0 1 := by
  let W := D.weighted w hw hwpos
  have hvW : Continuous (v ∘ W.val) := hv.comp (D.continuous_from_weighted w hw hwpos)
  have hWP : ContinuousOn (W.pt ∘ P) (Icc 0 1) :=
    (D.continuous_to_weighted hD w hw hwpos).comp_continuousOn hP
  let Q : ℝ → D.Space := D.pt ∘ P
  by_cases hL : curveLength Q 0 1 = ⊤
  · obtain ⟨m, M, hm, hb⟩ := exists_bounds_along (U := univ)
      (hv.mul hw).continuousOn (fun x _ => mul_pos (hvpos _) (hwpos _))
      zero_le_one hP (mapsTo_univ _ _)
    have hright : D.weightedLen (fun x => v x * w x) P 0 1 = ⊤ :=
      weightedLength_eq_top hm zero_le_one (fun t ht => (hb t ht).1) hL
    have hWtop : W.len P 0 1 = ⊤ := by
      rw [D.len_weighted w hw hwpos hP]
      obtain ⟨m', M', hm', hb'⟩ := exists_bounds_along (U := univ)
        hw.continuousOn (fun x _ => hwpos _) zero_le_one hP (mapsTo_univ _ _)
      exact weightedLength_eq_top hm' zero_le_one (fun t ht => (hb' t ht).1) hL
    obtain ⟨m', M', hm', hb'⟩ := exists_bounds_along (U := univ)
      hvW.continuousOn (fun x _ => hvpos _) zero_le_one hWP (mapsTo_univ _ _)
    exact (weightedLength_eq_top hm' zero_le_one
      (fun t ht => (hb' t ht).1) hWtop).trans hright.symm
  let ℓ := (curveLength Q 0 1).toReal
  let Pn := lengthParam Q 0 1
  let R : ℝ → α := D.val ∘ Pn
  obtain ⟨hu, hc, -, -, -⟩ := lengthParam_props zero_le_one hP hL (mapsTo_univ _ _)
  have hRD : ContinuousOn (D.pt ∘ R) (Icc 0 ℓ) := hc
  have hRW : ContinuousOn (W.pt ∘ R) (Icc 0 ℓ) :=
    (D.continuous_to_weighted hD w hw hwpos).comp_continuousOn hRD
  have hℓ : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hright : D.weightedLen (fun x => v x * w x) P 0 1 =
      ∫⁻ t in Icc 0 ℓ, ENNReal.ofReal (v (R t) * w (R t)) :=
    D.weightedLen_eq_arclengthIntegral (fun x => v x * w x) (hv.mul hw)
      zero_le_one hP hL
  let σ := variationOnFromTo Q (Icc 0 1) 0
  have hbv : BoundedVariationOn Q (Icc 0 1) := hL
  have hσm : MonotoneOn σ (Icc 0 1) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩
  have hσc : ContinuousOn σ (Icc 0 1) := continuousOn_variationOnFromTo zero_le_one hP hL
  have hσ0 : σ 0 = 0 := variationOnFromTo.self _ _ _
  have hσ1 : σ 1 = ℓ := by
    change variationOnFromTo Q (Icc 0 1) 0 1 = ℓ
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
    rfl
  have hleft : W.weightedLen v P 0 1 = W.weightedLen v R 0 ℓ := by
    have hcomp := weightedLength_comp_monotoneOn (w := v ∘ W.val) (P := W.pt ∘ R)
      zero_le_one hσc hσm
    rw [hσ0, hσ1] at hcomp
    change weightedLength (v ∘ W.val) (W.pt ∘ P) 0 1 =
      weightedLength (v ∘ W.val) (W.pt ∘ R) 0 ℓ
    rw [← hcomp]
    apply weightedLength_congr
    intro t ht
    show W.pt (P t) = W.pt (D.val (Pn (σ t)))
    rw [show Pn = lengthParam Q 0 1 from rfl, lengthParam_variationOnFromTo hL ht]
    rfl
  have hlen : ∀ u t, 0 ≤ u → u ≤ t → t ≤ ℓ →
      curveLength (W.pt ∘ R) u t =
        ∫⁻ τ in Icc u t, ENNReal.ofReal (w (R τ)) := by
    intro u t hu0 hut htℓ
    rw [show curveLength (W.pt ∘ R) u t = W.len R u t from rfl,
      D.len_weighted w hw hwpos (hRD.mono (Icc_subset_Icc hu0 htℓ))]
    exact weightedLength_of_hasUnitSpeedOn hut (hasUnitSpeedOn_mono_Icc hu hu0 htℓ)
      ((hw.comp_continuousOn hc).mono (Icc_subset_Icc hu0 htℓ))
  have hfin : curveLength (W.pt ∘ R) 0 ℓ ≠ ⊤ := by
    rw [show curveLength (W.pt ∘ R) 0 ℓ = W.len R 0 ℓ from rfl,
      D.len_weighted w hw hwpos hRD]
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hw.comp_continuousOn hc)).bddAbove
    change weightedLength (w ∘ D.val) (D.pt ∘ R) 0 ℓ ≠ ⊤
    apply weightedLength_ne_top (w := w ∘ D.val) (P := D.pt ∘ R)
      (M := M) (fun s hs => hM ⟨s, hs, rfl⟩)
    change curveLength Pn 0 ℓ ≠ ⊤
    rw [show Pn = lengthParam Q 0 1 from rfl,
      curveLength_lengthParam zero_le_one hP hL]
    exact hL
  rw [hleft, weightedLen, weightedLength_eq_lintegral_of_curveLength hℓ hlen hfin
    (hvW.comp_continuousOn hRW), hright]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  exact (ENNReal.ofReal_mul (hvpos (R t)).le).symm

/-- Composition of actual constrained weighted distances. The path classes are
identified by the proved metric-topology bridge, before the infima are compared. -/
theorem weightedDistOn_comp (D : ExtMetric α) (hD : D.IsLength)
    (v w : α → ℝ) (hv : Continuous (v ∘ D.val)) (hw : Continuous (w ∘ D.val))
    (hvpos : ∀ x, 0 < v x) (hwpos : ∀ x, 0 < w x) (U : Set α) (x y : α) :
    (D.weighted w hw hwpos).weightedDistOn v U (x, y) =
      D.weightedDistOn (fun z => v z * w z) U (x, y) := by
  let W := D.weighted w hw hwpos
  apply le_antisymm
  · change W.weightedDistOn v U (x, y) ≤ weylDistOn _ _ _ _
    apply le_weylDistOn
    intro P hc h0 h1 hU
    let R : ℝ → α := D.val ∘ P
    have hcD : ContinuousOn (D.pt ∘ R) (Icc 0 1) := hc
    have hcW : ContinuousOn (W.pt ∘ R) (Icc 0 1) :=
      (D.continuous_to_weighted hD w hw hwpos).comp_continuousOn hcD
    have hR : MapsTo R (Icc 0 1) U := by
      intro t ht
      obtain ⟨z, hz, heq⟩ := hU ht
      change D.val (P t) ∈ U
      rw [← heq]
      exact hz
    have he0 : R 0 = x := h0
    have he1 : R 1 = y := h1
    calc W.weightedDistOn v U (x, y) = W.weightedDistOn v U (R 0, R 1) := by rw [he0, he1]
      _ ≤ W.weightedLen v R 0 1 := W.weightedDistOn_le_weightedLen v U
        ⟨zero_le_one, hcW⟩ hR
      _ = D.weightedLen (fun z => v z * w z) R 0 1 :=
        D.weightedLen_chain hD v w hv hw hvpos hwpos hcD
  · change D.weightedDistOn (fun z => v z * w z) U (x, y) ≤ weylDistOn _ _ _ _
    apply le_weylDistOn
    intro P hc h0 h1 hU
    let R : ℝ → α := W.val ∘ P
    have hcW : ContinuousOn (W.pt ∘ R) (Icc 0 1) := hc
    have hcD : ContinuousOn (D.pt ∘ R) (Icc 0 1) :=
      (D.continuous_from_weighted w hw hwpos).comp_continuousOn hcW
    have hR : MapsTo R (Icc 0 1) U := by
      intro t ht
      obtain ⟨z, hz, heq⟩ := hU ht
      change W.val (P t) ∈ U
      rw [← heq]
      exact hz
    have he0 : R 0 = x := h0
    have he1 : R 1 = y := h1
    calc D.weightedDistOn (fun z => v z * w z) U (x, y) =
        D.weightedDistOn (fun z => v z * w z) U (R 0, R 1) := by rw [he0, he1]
      _ ≤ D.weightedLen (fun z => v z * w z) R 0 1 :=
        D.weightedDistOn_le_weightedLen _ U ⟨zero_le_one, hcD⟩ hR
      _ = W.weightedLen v R 0 1 :=
        (D.weightedLen_chain hD v w hv hw hvpos hwpos hcD).symm

/-- Lemma 12.15: `v · (w · D) = (v w) · D`. -/
theorem weightedMetric_comp (D : ExtMetric α) (hD : LengthMetricInput D)
    (v w : α → ℝ) (hv : Continuous (v ∘ D.val)) (hw : Continuous (w ∘ D.val))
    (hvpos : ∀ x, 0 < v x) (hwpos : ∀ x, 0 < w x) :
    (D.weighted w hw hwpos).weighted v
        (hv.comp (D.continuous_from_weighted w hw hwpos)) hvpos =
      D.weighted (fun z => v z * w z) (hv.mul hw) (fun z => mul_pos (hvpos z) (hwpos z)) := by
  ext ⟨x, y⟩
  exact D.weightedDistOn_comp hD v w hv hw hvpos hwpos univ x y

/-- Lemma 12.15: the set of singular points is unchanged. Nonsingularity
requires a distinct endpoint; the shared result preserves that requirement. -/
theorem sv12_nonsingular_weighted_iff (D : ExtMetric α) (hD : LengthMetricInput D)
    (w : α → ℝ) (hw : Continuous (w ∘ D.val)) (hwpos : ∀ x, 0 < w x) (x : α) :
    (D.weighted w hw hwpos).Nonsingular x ↔ D.Nonsingular x :=
  D.nonsingular_weighted_iff hD w hw hwpos x

end PositiveQMetric.ExtMetric

namespace PositiveQMetric
open LQGMetric.MetricGeometry
variable {α : Type*} [MetricSpace α] [ProperSpace α]

/-- Lemma 12.15 in the ambient vocabulary: every positive ambient-continuous
weight gives a separating extended length metric, with its actual metric topology. -/
theorem sv12_weighted_isLength (D : LSCMetric α)
    (hb : MetricBallsBoundedInput D.toExtMetric) (w : α → ℝ)
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hpos).IsLength :=
  D.toExtMetric.weighted_isLength w (hw.comp (sv12_continuous_val D hb)) hpos

/-- Display (12.9) for a finite weighted-rectifiable path. Both the original
metric admissibility and finite original length are conclusions. -/
theorem sv12_weighted_metricLength_eq_arclength (D : LSCMetric α)
    (hb : MetricBallsBoundedInput D.toExtMetric) (w : α → ℝ)
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) {P : ℝ → α} {a b : ℝ}
    (hab : a ≤ b)
    (hP : ContinuousOn ((D.toExtMetric.weighted w
      (hw.comp (sv12_continuous_val D hb)) hpos).pt ∘ P) (Icc a b))
    (hfin : (D.toExtMetric.weighted w
      (hw.comp (sv12_continuous_val D hb)) hpos).len P a b < ⊤) :
    ContinuousOn (D.toExtMetric.pt ∘ P) (Icc a b) ∧
      D.toExtMetric.len P a b < ⊤ ∧
      (D.toExtMetric.weighted w
        (hw.comp (sv12_continuous_val D hb)) hpos).len P a b =
        ∫⁻ t in Icc 0 (D.toExtMetric.len P a b).toReal,
          ENNReal.ofReal (w (D.toExtMetric.val
            (lengthParam (D.toExtMetric.pt ∘ P) a b t))) := by
  obtain ⟨hc, hDfin, heq⟩ := D.toExtMetric.weighted_metricLength_eq w
    (hw.comp (sv12_continuous_val D hb)) hpos hab hP hfin
  exact ⟨hc, hDfin, heq.trans (D.toExtMetric.weightedLen_eq_arclengthIntegral w
    (hw.comp (sv12_continuous_val D hb)) hab hc (ne_top_of_lt hDfin))⟩

/-- Lemma 12.15 composition for positive Euclidean-continuous weights. -/
theorem sv12_weighted_comp (D : LSCMetric α) (hD : LengthMetricInput D.toExtMetric)
    (hb : MetricBallsBoundedInput D.toExtMetric) (v w : α → ℝ)
    (hv : Continuous v) (hw : Continuous w)
    (hvpos : ∀ x, 0 < v x) (hwpos : ∀ x, 0 < w x) :
    (D.toExtMetric.weighted w (hw.comp (sv12_continuous_val D hb)) hwpos).weighted v
        ((hv.comp (sv12_continuous_val D hb)).comp
          (D.toExtMetric.continuous_from_weighted w
            (hw.comp (sv12_continuous_val D hb)) hwpos)) hvpos =
      D.toExtMetric.weighted (fun z => v z * w z)
        ((hv.mul hw).comp (sv12_continuous_val D hb))
        (fun z => mul_pos (hvpos z) (hwpos z)) :=
  D.toExtMetric.weightedMetric_comp hD v w
    (hv.comp (sv12_continuous_val D hb)) (hw.comp (sv12_continuous_val D hb)) hvpos hwpos

end PositiveQMetric
