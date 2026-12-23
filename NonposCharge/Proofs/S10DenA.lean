import NonposCharge.Proofs.S10SysF
import PositiveQMetric.S17.B2_22_WeightedCompact

/-!
# Lemma 10.10 (`lem:labeldensity`), part 1: internal metrics of `e^{ξg} · D` in `𝐀` are Borel functions of `g|_𝐀` and the family of `D`

`weighted_internal`: weighted distances in `F ⊂ 𝐀` can be computed in the internal metric `D(·,·;𝐀)`. For a fixed weight they are jointly lsc by the library, and
`e^{ξg} · D ≥ e^{-ξ‖g-q‖} (e^{ξq} · D)` with equality for `q = g` writes the metric for a variable weight as a supremum of lsc functions (`lsc_weyl`). `exists_borel`: the resulting Borel sets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Den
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

/-- `e^{ξg}` for a continuous function `g`. -/
def wg (ξ : ℝ) (g : C(Space d, ℝ)) (x : Space d) : ℝ := Real.exp (ξ * g x)

theorem wg_cont (ξ : ℝ) (g : C(Space d, ℝ)) : Continuous (wg ξ g) := continuous_expf ξ g.continuous

theorem wg_pos (ξ : ℝ) (g : C(Space d, ℝ)) (x : Space d) : 0 < wg ξ g x := Real.exp_pos _

variable {T : Type*} [TopologicalSpace T] {D : T → ExtMetric (Space d)}

/-- A fixed weight. -/
theorem lsc_weyl_fixed (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famU (D t)) (ξ : ℝ) (q : C(Space d, ℝ))
    {F : Set (Space d)} (hFc : IsClosed F) (hF : F ⊆ annA) :
    LowerSemicontinuous fun p : T × (TA d × TA d) => intDist (weylMet (D p.1) (wg ξ q)) F p.2.1 p.2.2 := by
  have h1 : LowerSemicontinuous fun p : T × (TA d × TA d) => ((D p.1).internalMetric annA) p.2 := by
    have h2 : LowerSemicontinuous fun p : T × (TA d × TA d) => outD (famU (D p.1)) annA p.2.1 p.2.2 :=
      lsc_outD (hDc.comp continuous_fst) (fun _ _ => isOpen_const) (by fun_prop) (by fun_prop)
    convert h2 using 2 with p
    exact (outD_famU (hD p.1) Cor.isCompact_annA (isConnected_annA hd) annA_sub_annU _ _).symm
  have hK : IsCompact (Subtype.val ⁻¹' F : Set (TA d)) := (hFc.preimage continuous_subtype_val).isCompact
  have h3 := S17.lowerSemicontinuous_weightedDistOn_of_isCompact (fun t => (D t).internalMetric (annA : Set (Space d))) h1
    (w := wg ξ q ∘ Subtype.val) ((wg_cont ξ q).comp continuous_subtype_val) (fun x => wg_pos ξ q _) hK
  have hKc : IsClosed {p : T × (TA d × TA d) | (p.2.1 : Space d) ∈ F ∧ (p.2.2 : Space d) ∈ F} :=
    (hFc.preimage (by fun_prop)).inter (hFc.preimage (by fun_prop))
  classical
  convert lsc_ite hKc h3 using 2 with p
  have hw := (wg_cont ξ q).comp (hD p.1).continuous_val
  split_ifs with h
  · rw [weighted_internal _ hw (wg_pos ξ q) hF, weylMet_eq hw (wg_pos ξ q)]
    exact (D p.1).internal_weighted _ hw (wg_pos ξ q) F ⟨_, h.1⟩ ⟨_, h.2⟩
  · by_contra h2
    exact h (mem_of_intDist_lt (lt_top_iff_ne_top.2 h2))

theorem weyl_compare {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {ξ : ℝ} (hξ : 0 ≤ ξ) (g q : C(Space d, ℝ)) {F : Set (Space d)} {m : ℝ}
    (hm : ∀ x ∈ F, |g x - q x| ≤ m) (x y : Space d) :
    ENNReal.ofReal (Real.exp (-(ξ * m))) * intDist (weylMet E (wg ξ q)) F x y ≤ intDist (weylMet E (wg ξ g)) F x y := by
  have h1 : weylMet E (wg ξ g) = weylMet (weylMet E (wg ξ q)) fun x => Real.exp (ξ * (g x - q x)) := by
    have h := weyl_add hE ξ q.continuous (g.continuous.sub q.continuous)
    refine Eq.trans ?_ h.symm
    congr 1; funext z
    change Real.exp (ξ * g z) = _
    congr 2
    change g z = q z + (g z - q z)
    ring
  rw [h1]
  refine mul_le_intDist_weylMet (weylMet_isLocallyRegular hE (wg_cont ξ q) (wg_pos ξ q)) (continuous_expf ξ (g.continuous.sub q.continuous))
    (fun _ => Real.exp_pos _) (fun z hz => Real.exp_le_exp.2 ?_) x y
  change -(ξ * m) ≤ ξ * (g z - q z)
  nlinarith [(abs_le.1 (hm z hz)).1]

/-- A variable weight. -/
theorem lsc_weyl (hd : 2 ≤ d) (hD : ∀ t, IsLocallyRegular (D t)) (hDc : Continuous fun t => famU (D t)) {ξ : ℝ} (hξ : 0 ≤ ξ) {g : T → C(Space d, ℝ)}
    (hg : Continuous fun t => (g t).restrict (annA : Set (Space d))) {F : Set (Space d)} (hFc : IsClosed F) (hF : F ⊆ annA) :
    LowerSemicontinuous fun p : T × (TA d × TA d) => intDist (weylMet (D p.1) (wg ξ (g p.1))) F p.2.1 p.2.2 := by
  have h1 : ∀ q : C(Space d, ℝ), LowerSemicontinuous fun p : T × (TA d × TA d) =>
      ENNReal.ofReal (Real.exp (-(ξ * ‖(g p.1).restrict annA - q.restrict (annA : Set (Space d))‖))) * intDist (weylMet (D p.1) (wg ξ q)) F p.2.1 p.2.2 := fun q =>
    lsc_mul (Real.continuous_exp.comp (continuous_const.mul ((hg.comp continuous_fst).sub continuous_const).norm).neg) (fun _ => Real.exp_pos _)
      (lsc_weyl_fixed hd hD hDc ξ q hFc hF)
  convert lowerSemicontinuous_iSup h1 using 2 with p
  apply le_antisymm
  · refine le_iSup_of_le (g p.1) ?_
    rw [sub_self, norm_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · refine iSup_le fun q => weyl_compare (hD p.1) hξ _ _ (fun x hx => ?_) _ _
    exact ((g p.1).restrict annA - q.restrict (annA : Set (Space d))).norm_coe_le_norm ⟨x, hF hx⟩

/-! ### Borel sets -/

/-- The polycubes in `𝐀`. -/
abbrev AIdx (d : ℕ) := {F : Polycube d // (F : Set (Space d)) ⊆ annA}

abbrev FamA (d : ℕ) := ∀ F : AIdx d, LSCOn F.1.1 × LSCOn F.1.1

/-- The data `(g|_𝐀, (D(·,·;F))_F, (E(·,·;F))_F)`. -/
abbrev DatW (d : ℕ) := CA d × FamU d × FamU d

/-- Pairs of locally regular metrics with a function. -/
abbrev PairW (d : ℕ) := {s : C(Space d, ℝ) × ExtMetric (Space d) × ExtMetric (Space d) // IsLocallyRegular s.2.1 ∧ IsLocallyRegular s.2.2}

def datW (s : PairW d) : DatW d := (s.1.1.restrict annA, famU s.1.2.1, famU s.1.2.2)

/-- A Borel condition on the internal metrics of `e^{ξg} · D` and `e^{ξg} · E` in `𝐀` is a Borel condition on `(g|_𝐀, D, E)`. -/
theorem exists_borel (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) {B : Set (FamA d)} (hB : MeasurableSet B) : ∃ B' : Set (DatW d), MeasurableSet B' ∧
    ∀ (g : C(Space d, ℝ)) (D E : ExtMetric (Space d)), IsLocallyRegular D → IsLocallyRegular E →
      (annPair (weylMet D (wg ξ g)) (weylMet E (wg ξ g)) ∈ B ↔ (g.restrict annA, famU D, famU E) ∈ B') := by
  let tS : TopologicalSpace (PairW d) := TopologicalSpace.induced datW inferInstance
  let mS : MeasurableSpace (PairW d) := MeasurableSpace.comap datW inferInstance
  have hBS : BorelSpace (PairW d) := ⟨by
    change MeasurableSpace.comap datW _ = _
    rw [BorelSpace.measurable_eq (α := DatW d), borel_comap]⟩
  have hc : Continuous (datW : PairW d → DatW d) := continuous_induced_dom
  have hone : ∀ (D : PairW d → ExtMetric (Space d)), (∀ s, IsLocallyRegular (D s)) → Continuous (fun s => famU (D s)) → ∀ F : AIdx d,
      Measurable fun s : PairW d => (weylMet (D s) (wg ξ s.1.1)).fam F.1 := by
    intro D hD hDc F
    refine S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have h1 := lsc_weyl hd hD hDc hξ (g := fun s : PairW d => s.1.1) (continuous_fst.comp hc) F.1.1.isClosed F.2
    have h2 : LowerSemicontinuous fun q : PairW d × K => (weylMet (D q.1) (wg ξ q.1.1.1)).fam F.1 q.2 := by
      have h3 := h1.comp (g := fun q : PairW d × K => (q.1, ((⟨(q.2 : F.1.1 × F.1.1).1, F.2 (q.2 : F.1.1 × F.1.1).1.2⟩ : TA d), (⟨(q.2 : F.1.1 × F.1.1).2, F.2 (q.2 : F.1.1 × F.1.1).2.2⟩ : TA d))))
        (by fun_prop)
      convert h3 using 2 with q
      exact (weylMet_isLocallyRegular (hD q.1) (wg_cont ξ _) (wg_pos ξ _)).fam_apply F.1 _
    have h4 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h2).measurable
    simp only [iInf_subtype']
    exact h4
  have hX : Measurable fun s : PairW d => annPair (weylMet s.1.2.1 (wg ξ s.1.1)) (weylMet s.1.2.2 (wg ξ s.1.1)) :=
    measurable_pi_iff.2 fun F => (hone (fun s => s.1.2.1) (fun s => s.2.1) ((continuous_fst.comp continuous_snd).comp hc) F).prodMk
      (hone (fun s => s.1.2.2) (fun s => s.2.2) ((continuous_snd.comp continuous_snd).comp hc) F)
  obtain ⟨B', hB', he⟩ := hX hB
  refine ⟨B', hB', fun g D E hD hE => ?_⟩
  exact (Set.ext_iff.1 he ⟨(g, D, E), hD, hE⟩).symm

end NonposCharge.Proofs.Den
