import PositiveQMetric.S20.S20ChainSample
import PositiveQMetric.S20.S20ChainAS
import PositiveQMetric.S20.S20Block
import PositiveQMetric.S20.B2_Composed
import PositiveQMetric.S20.B_24
import PositiveQMetric.S20.S20Scaling
import PositiveQMetric.S20.S20InvMom
import PositiveQMetric.S20.S20GeoOcc
import PositiveQMetric.S13.Cubical
import PositiveQMetric.S18.AssemblyMeasurable
import PositiveQMetric.S17.B2_22
import PositiveQMetric.Interfaces.I15Inputs
import HigherDimLQGMetric.Field.StandardBorel


/-!
# S20-Chain: §20's Proposition 13.42 at labels for field 3's pair

Proposition 13.42 (paper pp. 92–94, text lines 4859–4956) in its actual form, for field 3's pair:
the canonical strong rule `Ecan` and a strong competitor `Dcomp` on the pinned law, unit `s21Unit`.
The chain `s20_ae_protected_trees` (Proposition 13.40) → `exists_fixed_depth_contractR`
(SV-20.16–.20, through `s20ch_sample_contract`) → `finite_pure_discount_family_of_construction`
(SV-20.22–.24) → `finite_family_at_center_scale` (SV-20.24's last sentence) is instantiated and
every hypothesis is discharged by a proved theorem except two named open inputs:

* `S20AnnularBlockInput` (SV-20.8–.9's block inequality for the local detours), discharged in
  `s20_prop1342_atLabels_template` from S20-Block's corrected form under field 3's
  strict-discrepancy template premise, leaving `S20NormalizedLocalDetourTemplateInput p`;
* `ThinShellSpanCapInputR` (Lemma 13.37 (2), SV-19.19, at unit scale, for paths starting and
  ending outside `W`).

The deterministic chain is the `R` copy (`S20ChainBracket.lean`): the original
`S20FixedData`/`S20BracketData`/`S20LocalQuantiles`/`ThinShellSpanCapInput` carry a span cap
over all paths, which is false (`S20ChainSpanCap.lean`: `s20ch_fixedData_false`,
`s20ch_thinShellSpanCapInput_false`), so `exists_fixed_depth_contract` is vacuous.

The gain is fixed before the prescribed inactive budget `ε` (as Theorem 13.46 needs:
"small inactive cost `ε₀ < C g/16`"); the finite family then depends on `ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-! ### Measurability of compact face distances (SV-12.4 with A.2, for Borel rules) -/

/-- A compact face-to-face distance is a Borel function of the metric in A.4's epigraph
topology (it is lower semicontinuous there). -/
theorem s20ch_measurable_compactInf {d : ℕ} {K₁ K₂ : Set (Space d)} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) :
    Measurable (fun D : LSCMetric (Space d) => ⨅ (x ∈ K₁) (y ∈ K₂), D.toExtMetric (x, y)) := by
  have hc : Continuous (LSCMetric.toEpigraph (α := Space d)) :=
    LSCMetric.isEmbedding_toEpigraph.continuous
  have h := (S13.lowerSemicontinuous_compact_boundary_inf (X := Space d) h₁ h₂).comp hc
  have heq : (fun D : LSCMetric (Space d) => ⨅ (x ∈ K₁) (y ∈ K₂), D.toExtMetric (x, y)) =
      (fun F : Appendix.EpigraphFun (Space d × Space d) => ⨅ (x ∈ K₁) (y ∈ K₂), F (x, y)) ∘
        LSCMetric.toEpigraph := rfl
  rw [heq]
  exact h.measurable

/-- `CompactDistanceMeasurableInput` for a Borel rule, on any law of the field. -/
theorem s20ch_compactDistanceMeasurable {p : Parameters} {D : Rule p} (hB : BorelRule D)
    (law : Measure (Distribution p.d)) :
    CompactDistanceMeasurableInput law (fun g => (D g).toExtMetric) :=
  fun _ _ h₁ h₂ => ((s20ch_measurable_compactInf h₁ h₂).comp (s18_measurable_rule hB)).aemeasurable

/-! ### The label's affine map and exact covariance -/

/-- The label's affine homeomorphism `x ↦ z + r x`. -/
def s20chAff {d : ℕ} {r : ℝ} (hr : 0 < r) (z : Space d) : Space d ≃ₜ Space d :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z)

theorem s20chAff_apply {d : ℕ} {r : ℝ} (hr : 0 < r) (z x : Space d) :
    s20chAff hr z x = z + r • x := rfl

theorem s20ch_unit_pos (p : Parameters) {r : ℝ} (hr : 0 < r) (z : Space p.d)
    (g : Distribution p.d) : 0 < s21Unit p r z g :=
  mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hr.ne') _) (Real.exp_pos _)

/-- **Exact covariance at a label (Definition 1.1 with Weyl scaling).** Almost surely the actual
metric of a strong rule is the metric of the normalized field `s20scNorm r z g`
(`h(r·+z) − h_r(z)`, law-preserving, Lemma 2.1) transported by `x ↦ z + r x` and multiplied by
the unit `s21Unit p r z g`. -/
theorem s20ch_ae_transport (p : Parameters) {E : Rule p} (hE : Strong p E) {r : ℝ}
    (hr : 0 < r) (z : Space p.d) :
    ∀ᵐ g ∂(normLGFLaw p.d), (E g).toExtMetric =
      S20.transportMetric (E (s20scNorm r z g)).toExtMetric (s20chAff hr z).toEquiv
        (s21Unit p r z g) (s20ch_unit_pos p hr z g) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have hsim := S13.ae_strong_similarity p E hE.2.1 (Q p) (normLGFLaw p.d) id hnorm ⟨r, hr⟩ z
    (hE.2.2 (normLGFLaw p.d) id hplus ⟨r, hr⟩ z)
  filter_upwards [hsim] with g hg
  ext ⟨x', y'⟩
  have h := hg ((s20chAff hr z).symm x') ((s20chAff hr z).symm y')
  have hx : z + r • (s20chAff hr z).symm x' = x' := (s20chAff hr z).apply_symm_apply x'
  have hy : z + r • (s20chAff hr z).symm y' = y' := (s20chAff hr z).apply_symm_apply y'
  change (E (id g)) (z + r • (s20chAff hr z).symm x', z + r • (s20chAff hr z).symm y') = _ at h
  rw [hx, hy] at h
  rw [S20.transportMetric_apply]
  have hu : s21Unit p r z g = r ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg g r z) := by
    simp only [s21Unit, abs_of_pos hr]
  rw [hu]
  exact h

/-! ### The confined baseline crossings -/

/-- The confined baseline crossings of Proposition 13.42 as curve codes: curves in the plateau
`{17/10 ≤ r ≤ 23/10}` from its inner face to its outer face. -/
def s20chCodes (d : ℕ) : Set C(unitInterval, Space d) :=
  {γ | (∀ t, γ t ∈ s20chKpl d) ∧ γ 0 ∈ s20chIn d 4 ∧ γ 1 ∈ s20chOut d 4}

theorem s20ch_measurableSet_codes {d : ℕ} : MeasurableSet (s20chCodes d) := by
  have hpl : IsClosed (s20chKpl d) := s20ch_isCompact_Kpl.isClosed
  have hin : IsClosed (s20chIn d 4) := (s20ch_in_compact 4).isClosed
  have hout : IsClosed (s20chOut d 4) := (s20ch_out_compact 4).isClosed
  have h : s20chCodes d =
      (⋂ t : unitInterval, (fun γ : C(unitInterval, Space d) => γ t) ⁻¹' s20chKpl d) ∩
        ((fun γ : C(unitInterval, Space d) => γ 0) ⁻¹' s20chIn d 4 ∩
          (fun γ : C(unitInterval, Space d) => γ 1) ⁻¹' s20chOut d 4) := by
    ext γ
    simp [s20chCodes]
  rw [h]
  exact ((isClosed_iInter fun t => hpl.preimage (continuous_eval_const t)).inter
    ((hin.preimage (continuous_eval_const _)).inter
      (hout.preimage (continuous_eval_const _)))).measurableSet

theorem s20ch_codedCrossing_mem {d : ℕ} {P : ℝ → Space d}
    (hP : S20.CodedCrossing (s20chCodes d) P) :
    (∀ t ∈ Icc (0 : ℝ) 1, P t ∈ s20chKpl d) ∧ P 0 ∈ s20chIn d 4 ∧ P 1 ∈ s20chOut d 4 := by
  obtain ⟨γ, ⟨hpl, hin, hout⟩, hEq⟩ := hP
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [hEq ht, IccExtend_of_mem _ _ ht]
    exact hpl _
  · rw [hEq (left_mem_Icc.mpr zero_le_one), IccExtend_left]
    exact hin
  · rw [hEq (right_mem_Icc.mpr zero_le_one), IccExtend_right]
    exact hout

/-! ### Proposition 13.42, normalized form -/

/-- **Proposition 13.42 in the normalized frame for field 3's pair** (SV-20.22–.24 composed with
the construction of SV-20.10–.21). For every level `pr < 1` there is a gain `g > 0`, fixed before
the inactive budget, such that for every prescribed `ε > 0` a finite deterministic family of
pure profiles (supports in `{3/2 < r < 29/10}`) with a common threshold `b > 0` works on a
null-measurable event of probability `> pr`: some member gives the insertion gain `g` on the
confined baseline crossings and the local chronological contract in `U = {1 < r < 15/4}`,
`W = {r < 4}` with ratio `c₁` and budget `ε`. -/
theorem s20_prop1342_normalized (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric))
    {c₀ K : ℝ} (hK : 0 ≤ K)
    (hblock : S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) c₀ K (fun g r z => s21Unit p r z g))
    {shells ends : Set (Space p.d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {csh εsh : ℝ} (hcsh0 : 0 < csh) (hεsh : 0 < εsh)
    (hspan : ThinShellSpanCapInputR (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) shells ends csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁)
    {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ) (Ev : Set (Distribution p.d)),
        0 < b ∧ NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
        ∀ g ∈ Ev, ∃ f ∈ profiles, S20.ProfileWorks (fun g => (Ecan g).toExtMetric)
          (fun g => (Dcomp g).toExtMetric) p.ξ.1 (s20chU p.d) (s20W p.d)
          (S20.CodedCrossing (s20chCodes p.d)) f gain c₁ b ε g := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := normLGFLaw p.d with hμ
  have hQ : 0 < Q p := hE.1
  have H := t18pdbc_xferA p hQ
  obtain ⟨Cc, hCc, hcmpae⟩ := hcmp
  -- the real level `p₀` with `pr < p₀ < 1`
  have hprtop : pr ≠ ⊤ := ne_top_of_lt hpr
  have hprr : pr.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hprtop ENNReal.one_ne_top).mpr hpr
    simpa using this
  set p₀ : ℝ := (pr.toReal + 1) / 2 with hp₀
  have hp₀0 : 0 ≤ p₀ := by positivity
  have hp₀1 : p₀ < 1 := by rw [hp₀]; linarith
  have hprp₀ : pr < ENNReal.ofReal p₀ := by
    rw [← ENNReal.ofReal_toReal hprtop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by rw [hp₀]; positivity)).mpr (by rw [hp₀]; linarith)
  -- SV-20.15: the deterministic baseline and the quantile event
  obtain ⟨w₀, G, hw₀, hG, hGU, hw₀b, hpl, hout⟩ :=
    s20_exists_baseline_weight (s20ch_isCompact_Kpl (d := p.d)) s20ch_isOpen_Uann
      s20ch_Kpl_sub_Uann (a₀ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨lower, A, ev, hlow, -, -, hpev, hq⟩ :=
    exists_baseline_and_local_quantilesR (ℙ := μ) (fun g => (Ecan g).toExtMetric) Dcomp
      (s20ch_compactDistanceMeasurable hD.2.1.borel μ) hcsh0 hεsh hspan (s20chIn p.d)
      (s20chOut p.d) s20ch_in_compact s20ch_out_compact s20ch_inout_disjoint hp₀0 hp₀1
  -- Proposition 13.40 and the other almost-sure sample inputs
  have htree := s20_ae_protected_trees p.dimension hK hblock
    (s20InverseCrossingMomentInput_holds p hE) (s20GeodesicOccupationInput_holds p hQ hcan hE.2.1)
    (s20ch_ae_sample H hcan hE.2.1)
  set good : Set (Distribution p.d) := {g | S20chTreeProp (Ecan g).toExtMetric
      (Dcomp g).toExtMetric c₀ ∧
    (∀ x y, (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal Cc * (Dcomp g).toExtMetric (x, y)) ∧
    LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric ∧
    BoundedPathGermAccessInput (Ecan g).toExtMetric} with hgooddef
  have hgood : ∀ᵐ g ∂μ, g ∈ good := by
    filter_upwards [htree, hcmpae, s20ch_ae_intrinsicDensity H hcan, s20ch_ae_germ H hcan]
      with g h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  set construction : Set (Distribution p.d) := ev ∩ good with hcdef
  have hcons : ENNReal.ofReal p₀ < μ construction := by
    rw [hcdef, measure_inter_conull (ae_iff.mp hgood)]
    exact hpev
  have hcne : construction.Nonempty :=
    nonempty_of_measure_ne_zero (ne_bot_of_gt hcons)
  -- the gain, fixed before the budget
  refine ⟨(1 - 1 / 2) * lower 4 / 2, by have := hlow 4; positivity, fun ε hε => ?_⟩
  -- SV-20.16–.20 on each sample of the construction event
  have hsample : ∀ g ∈ construction, ∃ (f : S20.PureProfile (s20chO p.d)) (b : ℝ), 0 < b ∧
      (∀ x, S20.discount p.ξ.1 f.1 x ≤ w₀ x) ∧
      S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
        (S20.discount p.ξ.1 f.1) f.1 (s20chU p.d) (s20W p.d) cA b (ε / 2) := by
    rintro g ⟨hgev, htr, hcm, hden, hger⟩
    exact s20ch_sample_contract p.dimension (Ecan g) (Dcomp g) (Real.toNNReal Cc)
      (fun x y => hcm x y) hden hger htr hsh hends (a₀ := 1 / 2) (by norm_num) hw₀ hG hGU hw₀b
      hout hlow (hq g hgev) p.ξ.2 hcA hcsh hc₀ hε
  obtain ⟨g₀, hg₀⟩ := hcne
  have hsel : ∀ g, ∃ f : S20.PureProfile (s20chO p.d), g ∈ construction →
      (∃ b : ℝ, 0 < b ∧ S20.LocalChronologicalContract (Ecan g).toExtMetric
        (Dcomp g).toExtMetric (S20.discount p.ξ.1 f.1) f.1 (s20chU p.d) (s20W p.d) cA b
        (ε / 2)) ∧ ∀ x, S20.discount p.ξ.1 f.1 x ≤ w₀ x := by
    intro g
    by_cases hg : g ∈ construction
    · obtain ⟨f, b, hb, hdisc, hcon⟩ := hsample g hg
      exact ⟨f, fun _ => ⟨⟨b, hb, hcon⟩, hdisc⟩⟩
    · exact ⟨(hsample g₀ hg₀).choose, fun h => absurd h hg⟩
  choose constructed hconstructed using hsel
  have hcontract : S20.FixedDepthChronologicalInput (fun g => (Ecan (id g)).toExtMetric)
      (fun g => (Dcomp (id g)).toExtMetric) p.ξ.1 (s20chU p.d) (s20W p.d) construction
      constructed cA ε := fun g hg => (hconstructed g hg).1
  -- the baseline plateau input, discharged on the construction event
  have hbase : S20.BaselinePlateauInput (fun g => (Dcomp (id g)).toExtMetric) p.ξ.1
      (S20.CodedCrossing (s20chCodes p.d)) construction constructed (lower 4) (1 / 2) := by
    intro g hg P hP
    obtain ⟨hplP, hin, hout'⟩ := s20ch_codedCrossing_mem hP
    refine ⟨((hq g hg.1).crossing 4 _ hin _ hout').trans
      ((Dcomp g).toExtMetric.le_len P zero_le_one), fun t ht => ?_⟩
    exact ((hconstructed g hg).2 _).trans (le_of_eq (hpl _ (hplP t ht)))
  -- SV-20.22–.24
  have hEm := s18_measurable_rule hE.2.1.borel
  have hDm := s18_measurable_rule hD.2.1.borel
  have hIE : ∀ f : S20.PureProfile (s20chO p.d),
      S17.WeightedInternalEvaluationInput Ecan (S20.discount p.ξ.1 f.1) (s20W p.d) :=
    fun f => S17.weightedInternalEvaluationInput_exp Ecan hEm p.ξ.1 f.2.1.1.continuous
      s20ch_isOpen_W s20ch_isCompact_closure_W
  obtain ⟨profiles, gn, b, Ev, hgn, -, hb, hEv, hpEv, hworks⟩ :=
    S20.finite_pure_discount_family_of_construction (S := Distribution p.d) μ Ecan Dcomp hEm hDm
      id aemeasurable_id ⟨Cc, hCc, hcmpae⟩ p.ξ.2 s20ch_isOpen_U s20ch_isOpen_W
      s20ch_U_sub_W s20ch_isCompact_closure_W s20ch_measurableSet_codes hIE construction
      constructed (lower 4) (1 / 2) cA c₁ ε (hlow 4) (by norm_num) (by norm_num) hcA hcc hε
      (ENNReal.ofReal p₀) hcons hbase hcontract
  refine ⟨profiles, b, Ev, hb, hEv, hprp₀.trans hpEv, fun g hg => ?_⟩
  rw [← hgn]
  exact hworks g hg

end PositiveQMetric

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open Assembly HigherDimLQGMetric Interfaces

/-- **Proposition 13.42 at labels, for field 3's pair** (§20's chain instantiated). For the
canonical strong rule `Ecan`, a strong competitor `Dcomp` with an almost sure upper comparison,
the pinned law `normLGFLaw p.d` and the local unit `s21Unit`: there is an insertion gain
`gain > 0` such that for every prescribed inactive budget `ε > 0` there are a finite
deterministic family of pure profiles on `s20chO` and a threshold `b > 0` with the following
property at **every** label `(z, r)`, `r > 0`. On a completed-local event of probability
`> pr`, some profile of the family, moved to the label by `x ↦ z + r x`, has the insertion gain
`s_r(z)·gain` on the moved plateau crossings and satisfies the local chronological contract
at ratio `c₁` with weight `exp(-ξ f) ∘ A⁻¹`, threshold `s_r(z)·b` and budget `s_r(z)·ε`, in the
moved regions `A '' U`, `A '' W` (the conclusion of `S20.finite_family_at_center_scale`).

Remaining named inputs: `S20AnnularBlockInput` (the annular block, Proposition 13.40's
detour premise at `c₀ < c_A`) and `ThinShellSpanCapInputR` (Lemma 13.37 (2) for paths
starting and ending outside `W`; the printed-form `ThinShellSpanCapInput` is false,
`s20ch_thinShellSpanCapInput_false`). -/
theorem s20_prop1342_atLabels (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp)
    (hcmp : S21UpperComparisonInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric))
    {c₀ K : ℝ} (hK : 0 ≤ K)
    (hblock : S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) c₀ K (fun g r z => s21Unit p r z g))
    {shells ends : Set (Space p.d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {csh εsh : ℝ} (hcsh0 : 0 < csh) (hεsh : 0 < εsh)
    (hspan : ThinShellSpanCapInputR (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) shells ends csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁)
    {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff hr z).toEquiv.symm ∘ P'))
                (s21Unit p r z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
                (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
                (s21Unit p r z g * b) (s21Unit p r z g * ε) := by
  obtain ⟨gain, hgain, hall⟩ := s20_prop1342_normalized p hcan hE hD hcmp hK hblock hsh hends
    hcsh0 hεsh hspan hcA hcsh hc₀ hcc hpr
  refine ⟨gain, hgain, fun ε hε => ?_⟩
  obtain ⟨profiles, b, Ev, hb, hEv, hpEv, hworks⟩ := hall ε hε
  refine ⟨profiles, b, hb, fun z r hr => ?_⟩
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  exact S20.finite_family_at_center_scale (s20scNorm r z)
    ⟨s20sc_measurable_norm r z, s20sc_map_norm hd2 hr z⟩ (s20chAff hr z)
    (fun g => s21Unit p r z g) (s20ch_unit_pos p hr z)
    (fun g => (Ecan g).toExtMetric) (fun g => (Dcomp g).toExtMetric)
    (fun g => (Ecan g).toExtMetric) (fun g => (Dcomp g).toExtMetric)
    (by
      filter_upwards [s20ch_ae_transport p hE hr z, s20ch_ae_transport p hD hr z] with g h1 h2
      exact ⟨h1, h2⟩)
    hEv hpEv hworks

/-- `s20_prop1342_atLabels` with the comparison taken from field 3's premise, the optimal
constant `I15OptimalConstant p Ecan Dcomp C` (its almost sure upper comparison). -/
theorem s20_prop1342_atLabels_of_optimal (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hC : I15OptimalConstant p Ecan Dcomp C)
    {c₀ K : ℝ} (hK : 0 ≤ K)
    (hblock : S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) c₀ K (fun g r z => s21Unit p r z g))
    {shells ends : Set (Space p.d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {csh εsh : ℝ} (hcsh0 : 0 < csh) (hεsh : 0 < εsh)
    (hspan : ThinShellSpanCapInputR (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) shells ends csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁)
    {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff hr z).toEquiv.symm ∘ P'))
                (s21Unit p r z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
                (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
                (s21Unit p r z g * b) (s21Unit p r z g * ε) :=
  s20_prop1342_atLabels p hcan hE hD ⟨C, hC.1, hC.2.1⟩ hK hblock hsh hends hcsh0 hεsh hspan
    hcA hcsh hc₀ hcc hpr

/-- **Proposition 13.42 at labels for field 3's pair, with the annular block discharged.** The
annular block input comes from S20-Block's corrected (template) form of Lemma 13.39
(`s20AnnularBlockInput_holds_template`): under field 3's strict-discrepancy template premise
(`0 < P(i15S21Template …)`) and any mark ratio `c₀` above the template ratio. Remaining named
inputs: `S20NormalizedLocalDetourTemplateInput p` and `ThinShellSpanCapInputR`. -/
theorem s20_prop1342_atLabels_template (p : Parameters)
    (hN : S20NormalizedLocalDetourTemplateInput p) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hNorm : Normalized Ecan)
    (hD : Strong p Dcomp) {C : ℝ} (hC : I15OptimalConstant p Ecan Dcomp C) (τ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ))
    {c₀ : ℝ} (hτc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀)
    {shells ends : Set (Space p.d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {csh εsh : ℝ} (hcsh0 : 0 < csh) (hεsh : 0 < εsh)
    (hspan : ThinShellSpanCapInputR (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) shells ends csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁)
    {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff hr z).toEquiv.symm ∘ P'))
                (s21Unit p r z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff hr z).symm) (f.1 ∘ (s20chAff hr z).symm)
                (s20chAff hr z '' s20chU p.d) (s20chAff hr z '' s20W p.d) c₁
                (s21Unit p r z g * b) (s21Unit p r z g * ε) := by
  obtain ⟨K, hK, hblock⟩ := s20AnnularBlockInput_holds_template p hN Ecan hcan hE hNorm Dcomp hD
    hC τ hτ hτc₀
  exact s20_prop1342_atLabels_of_optimal p hcan hE hD hC hK hblock hsh hends hcsh0 hεsh hspan
    hcA hcsh hc₀ hcc hpr

end PositiveQMetric

#print axioms PositiveQMetric.s20_prop1342_normalized
#print axioms PositiveQMetric.s20_prop1342_atLabels
#print axioms PositiveQMetric.s20_prop1342_atLabels_of_optimal
#print axioms PositiveQMetric.s20_prop1342_atLabels_template
