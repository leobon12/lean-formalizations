import PositiveQMetric.S11.CompactSeparation
import PositiveQMetric.Appendix.A9
import PositiveQMetric.Appendix.A9Limits
import SLUMetricAPI
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import LQGMetric.Metric.CurveNatural

/-!
# Compact curve extraction and varying-distance length bounds

SV-11.12, Lemma 12.5, paper p. 43, text lines 2301–2314.
The fixed-compact extraction uses the lower epigraph inequality and compact
separation. The varying-distance partition argument is reused from A.9.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal

namespace PositiveQMetric

variable {X : Type*} [MetricSpace X]

set_option maxHeartbeats 400000 in
/-- Compact separation passes uniformly to sufficiently late prelimit metrics.
This uses no global boundedness or properness assumption. -/
theorem eventually_prelimit_compact_pair_separation
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    {K : Set X} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y ∈ K,
      a ≤ dist x y → ENNReal.ofReal b ≤ Dn n (x, y) := by
  classical
  obtain ⟨b, hb, hbar⟩ := D.compact_pair_separation hK ha
  refine ⟨b / 2, half_pos hb, ?_⟩
  by_contra hnot
  have hbad := Filter.not_eventually.mp hnot
  simp only [not_forall, not_le] at hbad
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop hbad
  choose x hx y hy hxy hsmall using hφbad
  let S : Set (X × X) := (K ×ˢ K) ∩ {p | a ≤ dist p.1 p.2}
  have hS : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  obtain ⟨p, hp, ψ, hψ, hpψ⟩ := hS.tendsto_subseq
    (fun n => show (x n, y n) ∈ S from ⟨⟨hx n, hy n⟩, hxy n⟩)
  have hlow := Appendix.epigraph_distance_lower
    (D := fun x y => D (x, y)) (Dn := fun n x y => Dn (φ (ψ n)) (x, y))
    (hD.comp_strictMono (hφ.comp hψ))
    (continuous_fst.tendsto p |>.comp hpψ)
    (continuous_snd.tendsto p |>.comp hpψ)
  have hupp : liminf (fun n => Dn (φ (ψ n)) (x (ψ n), y (ψ n))) atTop ≤
      ENNReal.ofReal (b / 2) :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hsmall (ψ n)).le)
  have hle := (hbar p.1 hp.1.1 p.2 hp.1.2 hp.2).trans (hlow.trans hupp)
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hb).mpr (half_lt_self hb))) hle

/-- A common metric-speed bound gives ambient equicontinuity for curves in
one ambient compact set, under epigraph convergence of the distances. -/
theorem equicontinuous_prelimit_compact_curves
    {S : Type*} [MetricSpace S]
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    {K : Set X} (hK : IsCompact K) (P : ℕ → C(S, X)) (M : ℝ≥0)
    (hPK : ∀ n s, P n s ∈ K)
    (hM : ∀ n s t, Dn n (P n s, P n t) ≤ ENNReal.ofReal (M * dist s t)) :
    Equicontinuous (fun n s => P n s) := by
  intro s
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨b, hb, hevent⟩ := eventually_prelimit_compact_pair_separation D Dn hD hK hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have hfinite : Equicontinuous (fun n : Fin N => (P n : S → X)) :=
    equicontinuous_finite.mpr fun n => (P n).continuous
  obtain ⟨δ, hδ, hδcontrol⟩ := Metric.equicontinuousAt_iff.mp (hfinite s) ε hε
  refine ⟨min δ (b / (M + 1)), lt_min hδ (div_pos hb (by positivity)), ?_⟩
  intro t ht n
  by_cases hn : n < N
  · exact hδcontrol t (ht.trans_le (min_le_left _ _)) ⟨n, hn⟩
  · have hspeed : Dn n (P n s, P n t) < ENNReal.ofReal b := by
      apply (hM n s t).trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff hb).mpr
      have htime : dist s t < b / (M + 1) := by
        simpa only [dist_comm] using ht.trans_le (min_le_right _ _)
      have hprod : (M + 1) * dist s t < b := by
        exact (lt_div_iff₀' (by positivity : (0 : ℝ) < M + 1)).mp htime
      nlinarith [M.property, dist_nonneg (x := s) (y := t)]
    exact lt_of_not_ge fun hfar =>
      (not_lt_of_ge (hN n (Nat.le_of_not_gt hn) _ (hPK n s) _ (hPK n t) hfar)) hspeed

/-- Fixed-compact bounded-speed extraction, the compactness conclusion of
SV-11.12. The domain may be any compact metric space, hence any compact interval.
All lower limits refer to the extracted subsequence. -/
theorem compact_prelimit_path_subsequence
    {S : Type*} [MetricSpace S] [CompactSpace S]
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    {K : Set X} (hK : IsCompact K) (P : ℕ → C(S, X)) (M : ℝ≥0)
    (hPK : ∀ n s, P n s ∈ K)
    (hM : ∀ n s t, Dn n (P n s, P n t) ≤ ENNReal.ofReal (M * dist s t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : C(S, X),
      TendstoUniformly (fun n s => P (φ n) s) Q atTop ∧
      (∀ s, Q s ∈ K) ∧
      ∀ s t, D (Q s, Q t) ≤
          liminf (fun n => Dn (φ n) (P (φ n) s, P (φ n) t)) atTop ∧
        liminf (fun n => Dn (φ n) (P (φ n) s, P (φ n) t)) atTop ≤
          ENNReal.ofReal (M * dist s t) := by
  classical
  let e := ContinuousMap.isometryEquivBoundedOfCompact S X
  let B : ℕ → S →ᵇ X := fun n => e (P n)
  let A : Set (S →ᵇ X) := range B
  have hequi := equicontinuous_prelimit_compact_curves D Dn hD hK P M hPK hM
  have hA : Equicontinuous ((↑) : A → S → X) := by
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := Metric.equicontinuousAt_iff.mp (hequi s) ε hε
    refine ⟨δ, hδ, fun t ht f => ?_⟩
    obtain ⟨n, hn⟩ := f.property
    rw [← hn]
    exact hcontrol t ht n
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K hK A (by
      rintro f t ⟨n, rfl⟩
      exact hPK n t) hA
  obtain ⟨q, _, φ, hφ, hq⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  let Q : C(S, X) := e.symm q
  have hQ : Tendsto (fun n => P (φ n)) atTop (𝓝 Q) := by
    have hh := e.toHomeomorph.symm.continuous.continuousAt.tendsto.comp hq
    change Tendsto (fun n => e.symm (e (P (φ n)))) atTop (𝓝 (e.symm q)) at hh
    simpa only [IsometryEquiv.symm_apply_apply] using hh
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.mp hQ
  refine ⟨φ, hφ, Q, hunif, ?_, ?_⟩
  · intro s
    exact hK.isClosed.mem_of_tendsto (hunif.tendsto_at s)
      (Eventually.of_forall fun n => hPK (φ n) s)
  · intro s t
    refine ⟨?_, liminf_le_of_frequently_le' (Frequently.of_forall fun n => hM (φ n) s t)⟩
    exact Appendix.epigraph_distance_lower
      (D := fun x y => D (x, y)) (Dn := fun n x y => Dn (φ n) (x, y))
      (hD.comp_strictMono hφ) (hunif.tendsto_at s) (hunif.tendsto_at t)

/-- SV-11.12's length inequality needs only pointwise ambient convergence;
there is no speed or compact-range hypothesis in this partition argument. -/
theorem length_le_liminf_of_epigraph
    (D : ExtMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    {P : ℝ → X} {Pn : ℕ → ℝ → X} {a b : ℝ}
    (hP : ∀ t ∈ Icc a b, Tendsto (fun n => Pn n t) atTop (𝓝 (P t))) :
    D.len P a b ≤ liminf (fun n => (Dn n).len (Pn n) a b) atTop := by
  have hl := Appendix.curveLength_le_liminf_of_epigraph
    (D := fun x y => D (x, y)) (Dn := fun n x y => Dn n (x, y)) hD hP
  have hlen (E : ExtMetric X) (R : ℝ → X) :
      HigherDimLQGMetric.curveLengthWith (fun x y => E (x, y)) R a b =
        E.len R a b :=
    HigherDimLQGMetric.curveLengthWith_edist (E.pt ∘ R) a b
  simpa only [hlen] using hl

/-- The full prelimit exit barrier in SV-11.11. The whole path may leave the
compact starting set. A first displacement hit lies in its compact thickening,
where the preceding uniform separation theorem applies. -/
theorem eventual_prelimit_exit_barrier [ProperSpace X]
    (D : LSCMetric X) (Dn : ℕ → ExtMetric X)
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    {K : Set X} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      ∀ (P : ℝ → X) (s t : ℝ), s ≤ t → ContinuousOn P (Icc s t) →
        P s ∈ K → (∃ u ∈ Icc s t, a ≤ dist (P s) (P u)) →
          ENNReal.ofReal b ≤ (Dn n).len P s t := by
  obtain ⟨b, hb, hevent⟩ := eventually_prelimit_compact_pair_separation
    D Dn hD (hK.cthickening (r := a)) ha
  refine ⟨b, hb, hevent.mono fun n hn P s t hst hP hs hmove => ?_⟩
  obtain ⟨u, hu, hdist⟩ := hmove
  have hcont : ContinuousOn (fun v => dist (P s) (P v)) (Icc s u) :=
    (continuous_const.dist continuous_id).comp_continuousOn
      (hP.mono (Icc_subset_Icc le_rfl hu.2))
  obtain ⟨v, hv, hveq⟩ := intermediate_value_Icc hu.1 hcont
    (show a ∈ Icc (dist (P s) (P s)) (dist (P s) (P u)) by
      exact ⟨by simpa only [dist_self] using ha.le, hdist⟩)
  have hsH : P s ∈ Metric.cthickening a K := Metric.self_subset_cthickening K hs
  have hvH : P v ∈ Metric.cthickening a K :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ hs (by
      simpa only [dist_comm] using hveq.le)
  have hbound := hn _ hsH _ hvH hveq.ge
  have hlen : Dn n (P s, P v) ≤ (Dn n).len P s t :=
    eVariationOn.edist_le ((Dn n).pt ∘ P) ⟨le_rfl, hst⟩ ⟨hv.1, hv.2.trans hu.2⟩
  exact hbound.trans hlen

namespace LSCMetric

/-- SV-11.17's ambient continuity consequence, using the bounded-ball part of
SV-11.15. Finiteness of the path length is unnecessary for this continuity bridge. -/
theorem finite_path_euclidean_continuous [ProperSpace X] (D : LSCMetric X)
    (hbounded : ∀ x : X, Bornology.IsBounded {y : X | D (y, x) ≤ 1})
    {P : ℝ → X} {a b : ℝ} (hP : D.toExtMetric.IsCurve P a b) :
    ContinuousOn P (Icc a b) :=
  (D.continuous_val_of_bounded_balls hbounded).continuousOn.comp hP.2
    (fun _ _ => mem_univ _)

/-- A finite metric-continuous path has continuous real arclength function.
This is the finite-variation part of SV-11.17. -/
theorem finite_path_arclength_continuous (D : LSCMetric X)
    {P : ℝ → X} {a b : ℝ} (hP : D.toExtMetric.IsCurve P a b)
    (hfin : D.toExtMetric.len P a b < ∞) :
    ContinuousOn (fun t => (D.toExtMetric.len P a t).toReal) (Icc a b) := by
  let R : ℝ → D.toExtMetric.Space := D.toExtMetric.pt ∘ P
  have hvar : BoundedVariationOn R (Icc a b) := ne_of_lt hfin
  have hcont : ContinuousOn (variationOnFromTo R (Icc a b) a) (Icc a b) :=
    fun t ht => (hvar.continuousWithinAt_variationOnFromTo_iff
      (left_mem_Icc.mpr hP.1) ht).mpr (hP.2 t ht)
  apply hcont.congr
  intro t ht
  rw [variationOnFromTo.eq_of_le _ _ ht.1]
  have hinter : Icc a b ∩ Icc a t = Icc a t :=
    inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)
  rw [hinter]
  rfl

/-- Every value of a nonconstant finite-length path is nonsingular (SV-11.17).
No ambient continuity or boundedness is needed for this assertion. -/
theorem nonsingular_of_mem_nonconstant_finite_path (D : LSCMetric X)
    {P : ℝ → X} {a b : ℝ} (hfin : D.toExtMetric.len P a b < ∞)
    (hneq : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, P s ≠ P t)
    {u : ℝ} (hu : u ∈ Icc a b) : D.toExtMetric.Nonsingular (P u) := by
  obtain ⟨s, hs, t, ht, hst⟩ := hneq
  have hbound (v : ℝ) (hv : v ∈ Icc a b) :
      D (P u, P v) < ∞ :=
    (eVariationOn.edist_le (D.toExtMetric.pt ∘ P) hu hv).trans_lt hfin
  by_cases hus : P u = P s
  · exact ⟨P t, fun h => hst (hus.symm.trans h.symm), hbound t ht⟩
  · exact ⟨P s, Ne.symm hus, hbound s hs⟩

/-- SV-11.17: a positive uniform time grid is a strict finite partition with
small ambient subimages and small metric subpath lengths. -/
theorem finite_path_small_partition [ProperSpace X] (D : LSCMetric X)
    (hbounded : ∀ x : X, Bornology.IsBounded {y : X | D (y, x) ≤ 1})
    {P : ℝ → X} (hP : D.toExtMetric.IsCurve P 0 1)
    (hfin : D.toExtMetric.len P 0 1 < ∞) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ℕ, i < m →
      D.toExtMetric.len P ((i : ℝ) / m) ((i + 1 : ℝ) / m) < ENNReal.ofReal b ∧
      ∀ s ∈ Icc ((i : ℝ) / m) ((i + 1 : ℝ) / m),
        ∀ t ∈ Icc ((i : ℝ) / m) ((i + 1 : ℝ) / m), dist (P s) (P t) < a := by
  have hPc := D.finite_path_euclidean_continuous hbounded hP
  have hLc := D.finite_path_arclength_continuous hP hfin
  obtain ⟨δa, hδa, hCa⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hPc) a ha
  obtain ⟨δb, hδb, hCb⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hLc) b hb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδa hδb)
  let m : ℕ := n + 1
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos n
  have hmesh : (1 : ℝ) / m < min δa δb := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using hn
  refine ⟨m, Nat.succ_pos n, fun i hi => ?_⟩
  let u : ℝ := i / m
  let v : ℝ := (i + 1) / m
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hm.le
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hm.le
  have hv1 : v ≤ 1 := by
    apply (div_le_iff₀ hm).mpr
    have hii : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hi
    simpa only [one_mul] using hii
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, huv.trans hv1⟩
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans huv, hv1⟩
  have htime : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, dist s t ≤ 1 / (m : ℝ) := by
    intro s hs t ht
    rw [Real.dist_eq]
    apply abs_le.mpr
    have hwidth : v - u = 1 / (m : ℝ) := by dsimp [u, v]; ring
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hlength : D.toExtMetric.len P u v < ENNReal.ofReal b := by
    have hsub : D.toExtMetric.len P u v < ∞ :=
      (LQGMetric.MetricGeometry.curveLength_mono
        (D.toExtMetric.pt ∘ P) hu0 hv1).trans_lt hfin
    have hleft : D.toExtMetric.len P 0 u < ∞ :=
      (LQGMetric.MetricGeometry.curveLength_mono
        (D.toExtMetric.pt ∘ P) le_rfl huI.2).trans_lt hfin
    have hadd := congrArg ENNReal.toReal (D.toExtMetric.len_add P hu0 huv)
    rw [ENNReal.toReal_add (ne_of_lt hleft) (ne_of_lt hsub)] at hadd
    have hsmall := hCb u huI v hvI
      ((htime u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩).trans_lt
        (hmesh.trans_le (min_le_right _ _)))
    rw [Real.dist_eq] at hsmall
    apply (ENNReal.toReal_lt_toReal (ne_of_lt hsub) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hb.le]
    have habs := le_abs_self ((D.toExtMetric.len P 0 v).toReal -
      (D.toExtMetric.len P 0 u).toReal)
    rw [abs_sub_comm] at hsmall
    linarith
  refine ⟨hlength, fun s hs t ht => ?_⟩
  exact hCa s ⟨hu0.trans hs.1, hs.2.trans hv1⟩
    t ⟨hu0.trans ht.1, ht.2.trans hv1⟩
    ((htime s hs t ht).trans_lt (hmesh.trans_le (min_le_left _ _)))

end LSCMetric
end PositiveQMetric
