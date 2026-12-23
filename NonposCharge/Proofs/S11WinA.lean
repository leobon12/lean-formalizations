import NonposCharge.Proofs.S10SysF
import NonposCharge.Proofs.S10LocI
import NonposCharge.Proofs.S09LocP
import NonposCharge.Defs.S11
import PositiveQMetric.S17.B2_22_WeightedCompact

/-!
# Lemma 11.3 (`lem:windows`), part 1: `e^{ξg} · D` is a measurable function of `g` and `D`

For a compact set `A` weighted distances in `F ⊂ A` are weighted distances for the internal metric `D(·,·;A)` (`weighted_internal`). So they are jointly lsc for a fixed weight, and the metric for a variable weight is a
supremum of lsc functions (`lsc_tilt`). `aemeasurable_tilt`: if `g` and `D` are almost everywhere measurable and `D` is almost surely locally regular, then `e^{ξg} · D` is almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Win
open NonposCharge.Proofs.Sys

variable {d : ℕ}

/-! ### Weighted distances in the internal metric -/

theorem weightedLen_internal (D : ExtMetric (Space d)) (w : Space d → ℝ) {A : Set (Space d)} {Q : ℝ → A} {a b : ℝ}
    (hQ : ContinuousOn (fun t => D.pt (Q t)) (Icc a b)) :
    (D.internalMetric A).weightedLen (w ∘ Subtype.val) Q a b = D.weightedLen w (fun t => (Q t : Space d)) a b := by
  refine partitionSup_congr fun u v hu _ hv => ?_
  have h := D.len_internalMetric A Q u v (hQ.mono (Icc_subset_Icc hu hv))
  change infAlong _ _ u v * (D.internalMetric A).len Q u v = infAlong _ _ u v * D.len (fun t => (Q t : Space d)) u v
  rw [h]; rfl

theorem weighted_internal (D : ExtMetric (Space d)) {w : Space d → ℝ} (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {A F : Set (Space d)}
    (hF : F ⊆ A) (x y : A) :
    (D.internalMetric A).weightedDistOn (w ∘ Subtype.val) (Subtype.val ⁻¹' F) (x, y) = D.weightedDistOn w F (x, y) := by
  apply le_antisymm
  · rw [D.weightedDistOn_eq_iInf_unitSpeed w F hw.continuousOn fun z _ => hpos z]
    refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc => le_iInf fun hu => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hS => ?_
    have hSF : ∀ t ∈ Icc 0 L, D.val (P t) ∈ F := fun t ht => by
      obtain ⟨z, hz, he⟩ := hS t ht
      rw [← he]; exact hz
    classical
    let Q : ℝ → A := fun t => if h : D.val (P t) ∈ A then ⟨_, h⟩ else x
    have hQ : ∀ t ∈ Icc 0 L, (Q t : Space d) = D.val (P t) := fun t ht => by
      simp only [Q, dite_eq_left (hF (hSF t ht))]
    have hQe : EqOn (fun t => D.pt (Q t)) P (Icc 0 L) := fun t ht => congrArg D.pt (hQ t ht)
    have hQc : ContinuousOn (fun t => D.pt (Q t)) (Icc 0 L) := hc.congr hQe
    have key : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → D.internal A (Q s, Q t) ≤ edist s t := fun s hs t ht hst => by
      have hsub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs.1 ht.2
      have h2 : intDist D A (Q s) (Q t) ≤ D.len (fun t => (Q t : Space d)) s t :=
        intDist_le_len (P := fun t => (Q t : Space d)) ⟨hst, hQc.mono hsub⟩ fun r _ => (Q r).2
      refine h2.trans (le_of_eq ?_)
      change curveLength (fun t => D.pt (Q t)) s t = _
      rw [curveLength_congr (hQe.mono hsub), curveLength_of_hasUnitSpeedOn hu hs ht, edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    have hlip : LipschitzOnWith 1 ((D.internalMetric A).pt ∘ Q) (Icc 0 L) := fun s hs t ht => by
      rw [ENNReal.coe_one, one_mul]
      change D.internal A (Q s, Q t) ≤ _
      rcases le_total s t with h | h
      · exact key s hs t ht h
      · rw [D.internal_comm, edist_comm]; exact key t ht s hs h
    have hx : Q 0 = x := Subtype.ext ((hQ 0 (left_mem_Icc.2 hL)).trans (by rw [h0]; rfl))
    have hy : Q L = y := Subtype.ext ((hQ L (right_mem_Icc.2 hL)).trans (by rw [h1]; rfl))
    have h3 := (D.internalMetric A).weightedDistOn_le_weightedLen (w ∘ Subtype.val) (Subtype.val ⁻¹' F) (P := Q) ⟨hL, hlip.continuousOn⟩
      fun t ht => by change (Q t : Space d) ∈ F; rw [hQ t ht]; exact hSF t ht
    rw [hx, hy] at h3
    refine h3.trans (le_of_eq ?_)
    rw [weightedLen_internal D w hQc]
    refine (HigherDimLQGMetric.weightedLength_congr (w := w ∘ D.val) hQe).trans ?_
    exact D.weightedLen_eq_lintegral_of_unitSpeed w (P := D.val ∘ P) hL hu (hw.comp_continuousOn hc)
  · refine le_weylDistOn fun Q hc h0 h1 hS => ?_
    let R : ℝ → A := (D.internalMetric A).val ∘ Q
    have h1' : Continuous fun z : (D.internalMetric A).Space => D.pt ((D.internalMetric A).val z : Space d) := by
      refine LipschitzWith.continuous (K := 1) fun u v => ?_
      rw [ENNReal.coe_one, one_mul]
      exact D.le_internal A ((D.internalMetric A).val u, (D.internalMetric A).val v)
    have hRc : ContinuousOn (fun t => D.pt (R t)) (Icc 0 1) := h1'.comp_continuousOn hc
    have h2 := D.weightedDistOn_le_weightedLen w F (P := fun t => (R t : Space d)) ⟨zero_le_one, hRc⟩ fun t ht => by
      obtain ⟨z, hz, he⟩ := hS ht
      change ((D.internalMetric A).val (Q t) : Space d) ∈ F
      rw [← he]; exact hz
    have e0 : R 0 = x := congrArg (D.internalMetric A).val h0
    have e1 : R 1 = y := congrArg (D.internalMetric A).val h1
    rw [← weightedLen_internal D w hRc] at h2
    simp only [e0, e1] at h2
    exact h2

/-! ### Joint lower semicontinuity -/

theorem lsc_mul {T : Type*} [TopologicalSpace T] {c : T → ℝ} {h : T → ℝ≥0∞} (hc : Continuous c) (hpos : ∀ t, 0 < c t) (hh : LowerSemicontinuous h) :
    LowerSemicontinuous fun t => ENNReal.ofReal (c t) * h t := by
  have h0 : ∀ t, ENNReal.ofReal (c t) ≠ 0 := fun t => (ENNReal.ofReal_pos.2 (hpos t)).ne'
  have key : ∀ (a : ℝ≥0∞) t, a < ENNReal.ofReal (c t) * h t ↔ ENNReal.ofReal (c t)⁻¹ * a < h t := fun a t => by
    rw [ENNReal.ofReal_inv_of_pos (hpos t), mul_comm _ a, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (h0 t)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  intro t a ha
  rcases eq_or_ne a ∞ with rfl | hat
  · exact absurd ha not_top_lt
  obtain ⟨r, h1, h2⟩ := exists_between ((key a t).1 ha)
  have h3 : Continuous fun t => ENNReal.ofReal (c t)⁻¹ * a :=
    ENNReal.continuous_mul_const hat |>.comp (ENNReal.continuous_ofReal.comp (hc.inv₀ fun t => (hpos t).ne'))
  filter_upwards [hh t r h2, h3.tendsto t (Iio_mem_nhds h1)] with s h4 h5
  exact (key a s).2 (lt_trans h5 h4)

variable {T : Type*} [TopologicalSpace T] {D : T → ExtMetric (Space d)}

/-- A fixed weight. -/
theorem lsc_tilt_fixed (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famO univ (D t)) (ξ : ℝ) (q : C(Space d, ℝ))
    {A F : Set (Space d)} (hA : IsCompact A) (hAc : IsConnected A) (hFc : IsClosed F) (hF : F ⊆ A) :
    LowerSemicontinuous fun p : T × (A × A) => intDist (tiltMet ξ q (D p.1)) F p.2.1 p.2.2 := by
  have hq := continuous_expf ξ q.continuous
  have hq0 : ∀ x, 0 < Real.exp (ξ * q x) := fun _ => Real.exp_pos _
  have h1 : LowerSemicontinuous fun p : T × (A × A) => ((D p.1).internalMetric A) p.2 := by
    have h2 : LowerSemicontinuous fun p : T × (A × A) => outD (famO univ (D p.1)) A p.2.1 p.2.2 :=
      lsc_outD (hDc.comp continuous_fst) (fun _ _ => isOpen_const) (by fun_prop) (by fun_prop)
    convert h2 using 2 with p
    exact (outD_famO isOpen_univ (hD p.1) hA hAc (subset_univ _) _ _).symm
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hK : IsCompact (Subtype.val ⁻¹' F : Set A) := (hFc.preimage continuous_subtype_val).isCompact
  have h3 := S17.lowerSemicontinuous_weightedDistOn_of_isCompact (fun t => (D t).internalMetric A) h1
    (w := (fun x => Real.exp (ξ * q x)) ∘ Subtype.val) (hq.comp continuous_subtype_val) (fun x => hq0 _) hK
  have hKc : IsClosed {p : T × (A × A) | (p.2.1 : Space d) ∈ F ∧ (p.2.2 : Space d) ∈ F} :=
    (hFc.preimage (by fun_prop)).inter (hFc.preimage (by fun_prop))
  classical
  convert lsc_ite hKc h3 using 2 with p
  have hw := hq.comp (hD p.1).continuous_val
  split_ifs with h
  · rw [weighted_internal _ hw hq0 hF, tiltMet, weylMet_eq hw hq0]
    exact (D p.1).internal_weighted _ hw hq0 F ⟨_, h.1⟩ ⟨_, h.2⟩
  · by_contra h2
    exact h (mem_of_intDist_lt (lt_top_iff_ne_top.2 h2))

theorem tilt_compare {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {ξ : ℝ} (hξ : 0 ≤ ξ) (g q : C(Space d, ℝ)) {F : Set (Space d)} {m : ℝ}
    (hm : ∀ x ∈ F, |g x - q x| ≤ m) (x y : Space d) :
    ENNReal.ofReal (Real.exp (-(ξ * m))) * intDist (tiltMet ξ q E) F x y ≤ intDist (tiltMet ξ g E) F x y := by
  have h1 : tiltMet ξ g E = weylMet (tiltMet ξ q E) fun x => Real.exp (ξ * (g x - q x)) := by
    refine Eq.trans ?_ (weyl_add hE ξ q.continuous (g.continuous.sub q.continuous)).symm
    rw [tiltMet]
    congr 1; funext z; congr 2
    change g z = q z + (g z - q z)
    ring
  rw [h1]
  refine mul_le_intDist_weylMet (weylMet_isLocallyRegular hE (continuous_expf ξ q.continuous) fun _ => Real.exp_pos _)
    (continuous_expf ξ (g.continuous.sub q.continuous)) (fun _ => Real.exp_pos _) (fun z hz => Real.exp_le_exp.2 ?_) x y
  change -(ξ * m) ≤ ξ * (g z - q z)
  nlinarith [(abs_le.1 (hm z hz)).1]

/-- A variable weight. -/
theorem lsc_tilt (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famO univ (D t)) {ξ : ℝ} (hξ : 0 ≤ ξ) {g : T → C(Space d, ℝ)}
    (hg : Continuous g) {A F : Set (Space d)} (hA : IsCompact A) (hAc : IsConnected A) (hFc : IsClosed F) (hF : F ⊆ A) :
    LowerSemicontinuous fun p : T × (A × A) => intDist (tiltMet ξ (g p.1) (D p.1)) F p.2.1 p.2.2 := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hg' : Continuous fun t => (g t).restrict A := (ContinuousMap.continuous_restrict A).comp hg
  have h1 : ∀ q : C(Space d, ℝ), LowerSemicontinuous fun p : T × (A × A) =>
      ENNReal.ofReal (Real.exp (-(ξ * ‖(g p.1).restrict A - q.restrict A‖))) * intDist (tiltMet ξ q (D p.1)) F p.2.1 p.2.2 := fun q =>
    lsc_mul (Real.continuous_exp.comp (continuous_const.mul ((hg'.comp continuous_fst).sub continuous_const).norm).neg) (fun _ => Real.exp_pos _)
      (lsc_tilt_fixed hD hDc ξ q hA hAc hFc hF)
  convert lowerSemicontinuous_iSup h1 using 2 with p
  apply le_antisymm
  · refine le_iSup_of_le (g p.1) ?_
    rw [sub_self, norm_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · refine iSup_le fun q => tilt_compare (hD p.1) hξ _ _ (fun x hx => ?_) _ _
    exact ((g p.1).restrict A - q.restrict A).norm_coe_le_norm ⟨x, hF hx⟩

/-! ### Measurability -/

theorem exists_cbox_sup (F : Polycube d) : ∃ R : ℝ, 0 ≤ R ∧ (F : Set (Space d)) ⊆ cbox 0 R := by
  obtain ⟨R, hR⟩ := F.isCompact.isBounded.exists_norm_le
  refine ⟨max R 0, le_max_right _ _, fun x hx i => ?_⟩
  rw [PiLp.zero_apply, sub_zero]
  exact (PiLp.norm_apply_le x i).trans ((hR x hx).trans (le_max_left _ _))

/-- A function with a locally regular metric. -/
abbrev PairT (d : ℕ) := {s : C(Space d, ℝ) × ExtMetric (Space d) // IsLocallyRegular s.2}

abbrev DatT (d : ℕ) := C(Space d, ℝ) × Fam (univ : Set (Space d))

def datT (s : PairT d) : DatT d := (s.1.1, famO univ s.1.2)

instance : BorelSpace (DatT d) := inferInstance

/-- The family of `e^{ξg} · D` is a Borel function of `g` and the family of `D`, on the set of locally regular metrics. -/
theorem measurable_tilt_datT {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Measurable[MeasurableSpace.comap datT inferInstance] fun s : PairT d => (tiltMet ξ s.1.1 s.1.2).fam := by
  let tS : TopologicalSpace (PairT d) := TopologicalSpace.induced datT inferInstance
  let mS : MeasurableSpace (PairT d) := MeasurableSpace.comap datT inferInstance
  have hBS : BorelSpace (PairT d) := ⟨by
    change MeasurableSpace.comap datT _ = _
    rw [BorelSpace.measurable_eq (α := DatT d), borel_comap]⟩
  have hc : Continuous (datT : PairT d → DatT d) := continuous_induced_dom
  refine measurable_pi_iff.2 fun F => S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨R, hR, hFR⟩ := exists_cbox_sup F
  have hc1 : Continuous fun s : PairT d => s.1.1 := by
    have h := Continuous.comp (continuous_fst (X := C(Space d, ℝ)) (Y := Fam (univ : Set (Space d)))) hc
    exact h
  have hc2 : Continuous fun s : PairT d => famO univ s.1.2 := by
    have h := Continuous.comp (continuous_snd (X := C(Space d, ℝ)) (Y := Fam (univ : Set (Space d)))) hc
    exact h
  have h1 := lsc_tilt (D := fun s : PairT d => s.1.2) (fun s => s.2) hc2 hξ (g := fun s : PairT d => s.1.1) hc1
    (isCompact_cbox 0 R) (isConnected_cbox 0 hR) F.1.isClosed hFR
  have h2 : LowerSemicontinuous fun q : PairT d × K => (tiltMet ξ q.1.1.1 q.1.1.2).fam F q.2 := by
    have h3 := h1.comp (g := fun q : PairT d × K => (q.1, ((⟨(q.2 : F.1 × F.1).1, hFR (q.2 : F.1 × F.1).1.2⟩ : cbox (0 : Space d) R),
      (⟨(q.2 : F.1 × F.1).2, hFR (q.2 : F.1 × F.1).2.2⟩ : cbox (0 : Space d) R)))) (by fun_prop)
    convert h3 using 2 with q
    exact (weylMet_isLocallyRegular q.1.2 (continuous_expf ξ q.1.1.1.continuous) fun _ => Real.exp_pos _).fam_apply F _
  have h4 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h2).measurable
  simp only [iInf_subtype']
  exact h4

theorem aemeasurable_tilt {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {ξ : ℝ} (hξ : 0 ≤ ξ) {g : Y → C(Space d, ℝ)} {D : Y → ExtMetric (Space d)}
    (hg : AEMeasurable g μ) (hD : AEMeasurable D μ) (hr : ∀ᵐ y ∂μ, IsLocallyRegular (D y)) : AEMeasurable (fun y => tiltMet ξ (g y) (D y)) μ := by
  classical
  have h0 : AEMeasurable (fun y => ((g y, famO univ (D y)) : DatT d)) μ := hg.prodMk ((measurable_famO univ).comp_aemeasurable hD)
  have h1 : ∀ᵐ y ∂μ, IsLocallyRegular (D y) ∧ (g y, famO univ (D y)) = h0.mk _ y := hr.and h0.ae_eq_mk
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hB' : ∀ y, y ∉ B → IsLocallyRegular (D y) ∧ (g y, famO univ (D y)) = h0.mk _ y := fun y hy => not_not.1 fun h => hy (hB h)
  let s₀ : PairT d := ⟨(0, pathMet 1 0), pathMet_isLocallyRegular 1 0⟩
  let s : Y → PairT d := fun y => if h : y ∈ B then s₀ else ⟨(g y, D y), (hB' y h).1⟩
  have hs : Measurable[_, MeasurableSpace.comap datT inferInstance] s := by
    refine measurable_comap_iff.2 ?_
    have h2 : datT ∘ s = fun y => if y ∈ B then datT s₀ else h0.mk _ y := by
      funext y
      by_cases hy : y ∈ B
      · simp only [Function.comp_apply, s, dite_eq_left hy, ite_eq_left hy]
      · simp only [Function.comp_apply, s, dite_eq_right hy, ite_eq_right hy]
        exact (hB' y hy).2
    rw [h2]
    exact Measurable.ite hBm measurable_const h0.measurable_mk
  refine S10Loc.aemeasurable_of_fam ⟨_, (measurable_tilt_datT hξ).comp hs, ?_⟩
    (hr.mono fun y hy => weylMet_isLocallyRegular hy (continuous_expf ξ (g y).continuous) fun _ => Real.exp_pos _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with y hy
  simp only [Function.comp_apply, s, dite_eq_right hy]

end NonposCharge.Proofs.Win
