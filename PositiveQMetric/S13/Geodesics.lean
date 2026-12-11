import PositiveQMetric.S13.BoundedBalls
import PositiveQMetric.Appendix.A12Compact
import LQGMetric.Metric.Geodesic

/-!
# Geodesics by compact ambient path extraction

Blueprint SV-13.10, paper Lemma 13.1, text lines 2808–2812. The compact
product of all maps from the unit interval into a compact ambient set is used
as in A.2. Closed speed inequalities provide a minimizing path. This is the
same compact extraction argument with pointwise compactness; no compactness
of metric balls in the metric topology is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S13
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Compact ambient extraction yields a path with the exact endpoint speed. -/
theorem exists_minimizing_speed_path (D : LSCMetric X) (hL : D.toExtMetric.IsLength)
    (hballs : ∀ x (B : ℝ≥0∞), B < ⊤ → Bornology.IsBounded {y | D (x, y) ≤ B})
    {x y : X} (hfin : D (x, y) < ⊤) :
    ∃ P : unitInterval → X, P 0 = x ∧ P 1 = y ∧
      ∀ s t, D (P s, P t) ≤ D (x, y) * edist s t := by
  let K : Set X := closure {w | D (x, w) ≤ D (x, y) + 1}
  have hK : IsCompact K :=
    (hballs x (D (x, y) + 1) (ENNReal.add_lt_top.mpr ⟨hfin, by simp⟩)).isCompact_closure
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδpos : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδle : ∀ n, δ n ≤ 1 := fun n => by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  let c : ℕ → ℝ≥0∞ := fun n => D (x, y) + ENNReal.ofReal (δ n)
  let A : ℕ → Set (unitInterval → K) := fun n =>
    {P | (P 0 : X) = x ∧ (P 1 : X) = y ∧
      ∀ s t, D (P s, P t) ≤ c n * edist s t}
  have hclosed : ∀ n, IsClosed (A n) := by
    intro n
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter ?_)
    change IsClosed {P : unitInterval → K | ∀ s t, D (P s, P t) ≤ c n * edist s t}
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
    exact (D.lowerSemicontinuous.comp
      (show Continuous (fun P : unitInterval → K => ((P s : X), (P t : X))) by
        fun_prop)).isClosed_preimage _
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    have hless : D (x, y) < c n := ENNReal.lt_add_right hfin.ne
      (ENNReal.ofReal_pos.mpr (hδpos n)).ne'
    obtain ⟨P, hP, h0, h1, hlen⟩ := exists_curve_len_lt D.toExtMetric hL hless
    obtain ⟨γ, hγlen, htrace⟩ := exists_path_of_curve hP.1 hP.2
    have hcfin : c n < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩
    have hγfin : pathLength γ ≠ ⊤ := by rw [hγlen]; exact (hlen.trans hcfin).ne
    obtain ⟨ζ, hζlen, hζtrace, hζlip⟩ := exists_lipschitz_path γ hγfin
    have hζK : ∀ t, D.toExtMetric.val (ζ t) ∈ K := by
      intro t
      obtain ⟨s, hs, hst⟩ := htrace (hζtrace (mem_range_self t))
      apply subset_closure
      change D (x, D.toExtMetric.val (ζ t)) ≤ D (x, y) + 1
      have hbound : D (P 0, P s) ≤ D.toExtMetric.len P 0 1 :=
        eVariationOn.edist_le (D.toExtMetric.pt ∘ P) (left_mem_Icc.mpr hP.1) hs
      rw [h0] at hbound
      have hpoint : P s = D.toExtMetric.val (ζ t) := congrArg D.toExtMetric.val hst
      rw [← hpoint]
      have hc1 : c n ≤ D (x, y) + 1 :=
        add_le_add le_rfl (ENNReal.ofReal_le_one.mpr (hδle n))
      exact hbound.trans (hlen.le.trans hc1)
    refine ⟨fun t => ⟨D.toExtMetric.val (ζ t), hζK t⟩, ?_, ?_, ?_⟩
    · exact (congrArg D.toExtMetric.val ζ.source).trans h0
    · exact (congrArg D.toExtMetric.val ζ.target).trans h1
    · intro s t
      have h := hζlip s t
      rw [ENNReal.coe_toNNReal hγfin, hγlen] at h
      exact h.trans (mul_le_mul' hlen.le le_rfl)
  have hdec : ∀ n, A (n + 1) ⊆ A n := by
    intro n P hP
    refine ⟨hP.1, hP.2.1, fun s t => (hP.2.2 s t).trans ?_⟩
    apply mul_le_mul' _ le_rfl
    apply add_le_add le_rfl
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hdec hne (hclosed 0).isCompact hclosed
  have hPn : ∀ n, P ∈ A n := mem_iInter.mp hP
  refine ⟨fun t => P t, (hPn 0).1, (hPn 0).2.1, fun s t => ?_⟩
  have hlim : Tendsto (fun n => c n * edist s t) atTop (𝓝 (D (x, y) * edist s t)) := by
    have hδ : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
      simpa [δ] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc : Tendsto c atTop (𝓝 (D (x, y))) := by
      simpa [c] using tendsto_const_nhds.add hδ
    exact ENNReal.Tendsto.mul_const hc (Or.inr (by simp))
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => (hPn n).2.2 s t)

/-- SV-13.10: every finite-distance pair has an ambient-continuous unit-speed
geodesic on its exact distance interval. This includes distance zero. -/
theorem exists_unit_geodesic (D : LSCMetric X) (hL : D.toExtMetric.IsLength)
    (hballs : ∀ x (B : ℝ≥0∞), B < ⊤ → Bornology.IsBounded {y | D (x, y) ≤ B})
    {x y : X} (hfin : D (x, y) < ⊤) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (D (x, y)).toReal = y ∧
      ContinuousOn γ (Icc 0 (D (x, y)).toReal) ∧
      ∀ s ∈ Icc 0 (D (x, y)).toReal, ∀ t ∈ Icc 0 (D (x, y)).toReal,
        D (γ s, γ t) = ENNReal.ofReal |s - t| := by
  obtain ⟨P, h0, h1, hspeed⟩ := exists_minimizing_speed_path D hL hballs hfin
  have hlip : LipschitzWith (D (x, y)).toNNReal (D.toExtMetric.pt ∘ P) := by
    intro s t
    change D (P s, P t) ≤ _
    rw [ENNReal.coe_toNNReal hfin.ne]
    exact hspeed s t
  let ζ : Path (D.toExtMetric.pt x) (D.toExtMetric.pt y) :=
    ⟨⟨D.toExtMetric.pt ∘ P, hlip.continuous⟩, congrArg D.toExtMetric.pt h0,
      congrArg D.toExtMetric.pt h1⟩
  have hζlen : pathLength ζ = D (x, y) := by
    apply le_antisymm _ (edist_le_pathLength ζ)
    have h := hlip.lipschitzOnWith.comp_eVariationOn_le
      (g := (projIcc 0 1 zero_le_one : ℝ → unitInterval))
      (s := Icc (0 : ℝ) 1) (fun _ _ => mem_univ _)
    have hext : ζ.extend = (D.toExtMetric.pt ∘ P) ∘ projIcc 0 1 zero_le_one := rfl
    change eVariationOn ζ.extend (Icc 0 1) ≤ D (x, y)
    rw [hext]
    refine h.trans ?_
    have hproj : eVariationOn (projIcc 0 1 zero_le_one : ℝ → unitInterval) (Icc 0 1) ≤ 1 := by
      have hpr := (LipschitzWith.projIcc zero_le_one).lipschitzOnWith.comp_eVariationOn_le
        (g := id) (s := Icc (0 : ℝ) 1) (fun _ _ => mem_univ _)
      simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one,
        ENNReal.coe_one, one_mul] using hpr
    simpa only [mul_one, ENNReal.coe_toNNReal hfin.ne] using mul_le_mul' le_rfl hproj
  have hc : ContinuousOn ζ.extend (Icc 0 1) := ζ.continuous_extend.continuousOn
  have hlen : curveLength ζ.extend 0 1 ≠ ⊤ := by change pathLength ζ ≠ ⊤; rw [hζlen]; exact hfin.ne
  have hT : (curveLength ζ.extend 0 1).toReal = (D (x, y)).toReal := congrArg ENNReal.toReal hζlen
  let R : ℝ → D.toExtMetric.Space := lengthParam ζ.extend 0 1
  have hunit : HasUnitSpeedOn R (Icc 0 (D (x, y)).toReal) := by
    simpa only [R, hT] using hasUnitSpeedOn_lengthParam zero_le_one hc hlen
  have hRlip : LipschitzOnWith 1 R (Icc 0 (D (x, y)).toReal) := by
    simpa only [R, hT] using lipschitzOnWith_lengthParam zero_le_one hc hlen
  have hR0 : R 0 = D.toExtMetric.pt x := by
    have h := lengthParam_variationOnFromTo hlen (left_mem_Icc.mpr (zero_le_one' ℝ))
    rw [variationOnFromTo.self] at h
    exact h.trans ζ.extend_zero
  have hR1 : R (D (x, y)).toReal = D.toExtMetric.pt y := by
    have h := lengthParam_variationOnFromTo hlen (right_mem_Icc.mpr (zero_le_one' ℝ))
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] at h
    change lengthParam ζ.extend 0 1 (curveLength ζ.extend 0 1).toReal = ζ.extend 1 at h
    rw [hT] at h
    exact h.trans ζ.extend_one
  have hT0 : 0 ≤ (D (x, y)).toReal := ENNReal.toReal_nonneg
  have hgeo : IsGeodesicCurve R 0 (D (x, y)).toReal := by
    refine ⟨hT0, hRlip.continuousOn, ?_⟩
    have h := hunit (left_mem_Icc.mpr hT0) (right_mem_Icc.mpr hT0)
    rw [inter_self, NNReal.coe_one, one_mul, sub_zero] at h
    rw [hR0, hR1]
    change eVariationOn R (Icc 0 (D (x, y)).toReal) = D (x, y)
    simpa only [ENNReal.ofReal_toReal hfin.ne] using h
  have hval : Continuous D.toExtMetric.val := D.continuous_val_of_bounded_balls fun z => by
    convert hballs z 1 (by simp) using 1
    ext w
    exact congrArg (fun a : ℝ≥0∞ => a ≤ 1) (D.toExtMetric.comm w z) |> eq_iff_iff.mp
  refine ⟨D.toExtMetric.val ∘ R, congrArg D.toExtMetric.val hR0,
    congrArg D.toExtMetric.val hR1, hval.comp_continuousOn hRlip.continuousOn, ?_⟩
  intro s hs t ht
  change edist (R s) (R t) = ENNReal.ofReal |s - t|
  rcases le_total s t with hst | hts
  · simpa only [Function.comp_apply, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using
      hgeo.edist_eq_of_hasUnitSpeedOn hunit hs ht hst
  · have h := hgeo.edist_eq_of_hasUnitSpeedOn hunit ht hs hts
    simpa only [Function.comp_apply, abs_of_nonneg (sub_nonneg.mpr hts), edist_comm] using h

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.exists_minimizing_speed_path
#print axioms PositiveQMetric.S13.exists_unit_geodesic
