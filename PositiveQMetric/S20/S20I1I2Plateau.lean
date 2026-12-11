import PositiveQMetric.S20.S20SpanCapR

/-!
# S20-I1I2 (I1): §20's Proposition 13.42 at labels with the plateau lower bound of its profiles

R7-F3Final's interface finding I1: `s20_prop1342_atLabels` (`S20/S20Chain.lean:294`) does not export
a lower bound of its profiles on the baseline plateau `s20chKpl = {17/10 ≤ ‖·‖_∞ ≤ 23/10}`, which
`T21R5ProfileShape.lower` (and so `t21r5r4f_construction_of_family`) needs.

The bound is true for §20's construction (paper, Proposition 13.42's proof, text 4870–4873 and
4945–4949): the constructed discount lies below the baseline weight `w₀`, which equals `a₀ = 1/2`
on the plateau (`s20_exists_baseline_weight`); the countable catalog approximates each constructed
profile from below with relative weight error `κ` chosen so that `κ a₀ ≤ (1 + a₀)/2 = 3/4`
(`exists_profile_relative_reserve`). Hence every catalog member that is used has discount `≤ 3/4`
on the plateau, i.e. `f ≥ log(4/3)/ξ` there. The finite family of SV-20.24 is drawn from this
sub-catalog.

Contents (all new; copies are marked with their originals):
* `s20i1_le_of_discount_le`: `exp(-ξ u) ≤ k` gives `-log k / ξ ≤ u`.
* `s20i1_countable_pure_profiles_plateau` (copy of `S20.countable_pure_profiles`, `S20/B_23.lean:316`,
  restricting the catalog to members with discount `≤ (1+a₀)/2` on a given set `Kpl`).
* `s20i1_finite_family_sub` (copy of `S20.finite_pure_discount_family`, `S20/B_24.lean:200`, exporting
  that the finite family is drawn from the catalog).
* `s20_prop1342_normalized_plateau` (copy of `s20_prop1342_normalized`, `S20/S20Chain.lean:157`).
* **`s20_prop1342_atLabels_plateau`**, `_of_optimal_plateau`, `_template_plateau`,
  `_template_spanCapR_plateau`: the label forms with the plateau bound
  `∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, log(4/3)/ξ ≤ f x`, and `s20i1_plateau_cubical` turning it
  into the consumer's form (`cubicalRadius` bounds, `t21r5r4f_construction_of_family`'s `hlow`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-! ### The scalar step -/

/-- `exp(-ξ u) ≤ k` with `k > 0`, `ξ > 0` gives `-log k / ξ ≤ u`. -/
theorem s20i1_le_of_discount_le {ξ u k : ℝ} (hξ : 0 < ξ) (_hk : 0 < k)
    (h : S20.discount ξ (fun _ : Unit => u) () ≤ k) : -Real.log k / ξ ≤ u := by
  have h' : Real.exp (-ξ * u) ≤ k := h
  have hlog : -ξ * u ≤ Real.log k := by
    have := Real.log_le_log (Real.exp_pos _) h'
    rwa [Real.log_exp] at this
  rw [div_le_iff₀ hξ]
  linarith

/-- The plateau constant `log(4/3)/ξ` is positive. -/
theorem s20i1_c₀_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < Real.log (4 / 3) / ξ :=
  div_pos (Real.log_pos (by norm_num)) hξ

/-- Discount at most `3/4` at a point gives the value at least `log(4/3)/ξ` there. -/
theorem s20i1_lower_of_discount {X : Type*} {ξ : ℝ} (hξ : 0 < ξ) {f : X → ℝ} {x : X}
    (h : S20.discount ξ f x ≤ 3 / 4) : Real.log (4 / 3) / ξ ≤ f x := by
  have h1 := s20i1_le_of_discount_le (u := f x) hξ (by norm_num : (0 : ℝ) < 3 / 4) h
  have h2 : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
  rwa [h2] at h1

/-! ### SV-20.23 with the plateau retained -/

/-- **SV-20.23's catalog restricted to plateau-reserving members** (copy of
`S20.countable_pure_profiles`, `S20/B_23.lean:316`; the only change: the catalog is cut down to the
members whose discount is at most `(1+a₀)/2` on `Kpl`, which contains every approximant used, given
the plateau bound `hplat` of the constructed profiles). -/
theorem s20i1_countable_pure_profiles_plateau {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (E D : Ω → ExtMetric (Space d)) (ξ : ℝ) (hξ : 0 < ξ)
    (U W : Set (Space d)) (crossing : (ℝ → Space d) → Prop) (Kpl : Set (Space d))
    (construction : Set Ω) (constructed : Ω → S20.PureProfile O)
    (a a₀ cA c₁ ε : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (hcA : 0 < cA) (hcc : cA < c₁) (hε : 0 < ε)
    (hbaseline : S20.BaselinePlateauInput D ξ crossing construction constructed a a₀)
    (hplat : ∀ ω ∈ construction, ∀ x ∈ Kpl, S20.discount ξ (constructed ω).1 x ≤ a₀)
    (hcontract : S20.FixedDepthChronologicalInput E D ξ U W construction constructed cA ε) :
    ∃ F : Set (S20.PureProfile O), F.Countable ∧
      (∀ f ∈ F, ∀ x ∈ Kpl, S20.discount ξ f.1 x ≤ (1 + a₀) / 2) ∧
      ∀ ω ∈ construction, ∃ f ∈ F, ∃ b : ℝ, 0 < b ∧
        S20.ProfileWorks E D ξ U W crossing f ((1 - a₀) * a / 2) c₁ b ε ω := by
  obtain ⟨κ, hκ, hcκ, haκ⟩ := S20.exists_profile_relative_reserve hcA hcc ha₀ ha₁
  obtain ⟨F, hFc, happrox⟩ := S20.exists_countable_pure_profiles O
  refine ⟨{f | f ∈ F ∧ ∀ x ∈ Kpl, S20.discount ξ f.1 x ≤ (1 + a₀) / 2},
    hFc.mono fun f hf => hf.1, fun f hf => hf.2, ?_⟩
  intro ω hω
  obtain ⟨b, hb, hold⟩ := hcontract ω hω
  obtain ⟨g, hg, hpoint, hsupp⟩ := happrox (constructed ω) (Real.log κ / ξ)
    (div_pos (Real.log_pos hκ) hξ)
  have hweights := S20.discount_approx_bounds hξ hκ
    (fun x => (hpoint x).2.1) (fun x => (hpoint x).2.2)
  have hsupport : {x | 0 < g.1 x} ⊆ {x | 0 < (constructed ω).1 x} := by
    intro x hx
    exact hsupp (subset_tsupport g.1 (ne_of_gt hx))
  refine ⟨g, ⟨hg, fun x hx => ?_⟩, b, hb, ?_, ?_⟩
  · exact ((hweights x).2.trans (mul_le_mul_of_nonneg_left (hplat ω hω x hx)
      (zero_lt_one.trans hκ).le)).trans haκ
  · apply S20.insertion_gain_of_plateau (D ω) (S20.discount ξ g.1) crossing ha ha₀ ha₁
    · intro P hP
      exact (hbaseline ω hω P hP).1
    · intro P hP t ht
      exact ((hweights (P t)).2.trans
        (mul_le_mul_of_nonneg_left ((hbaseline ω hω P hP).2 t ht)
          (zero_lt_one.trans hκ).le)).trans haκ
  · exact S20.local_contract_stable_from_below (zero_lt_one.trans hκ) hold
      (fun x _ => (hweights x).1) (fun x _ => (hweights x).2)
      hsupport hcκ.le (half_le_self hε.le)

/-! ### SV-20.24 with the family drawn from the catalog -/

/-- **SV-20.24's finite family, drawn from the catalog** (copy of `S20.finite_pure_discount_family`,
`S20/B_24.lean:200`; changes: the catalog is passed explicitly, without the support clause, and the
conclusion adds `∀ f ∈ profiles, f ∈ F`). -/
theorem s20i1_finite_family_sub {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {O : Set (Space d)} (law : Measure Ω) (E D : Ω → ExtMetric (Space d))
    (ξ : ℝ) (U W : Set (Space d)) (crossing : (ℝ → Space d) → Prop)
    (construction : Set Ω) (gain c ε : ℝ)
    (p : ℝ≥0∞) (hp : p < law construction)
    (hmeas : S20.ProfileSuccessMeasurableInput (O := O) law E D ξ U W crossing)
    (F : Set (S20.PureProfile O)) (hFc : F.Countable)
    (hF : ∀ ω ∈ construction, ∃ f ∈ F, ∃ b : ℝ, 0 < b ∧
      S20.ProfileWorks E D ξ U W crossing f gain c b ε ω) :
    ∃ (profiles : Finset (S20.PureProfile O)) (b : ℝ) (A : Set Ω),
      (∀ f ∈ profiles, f ∈ F) ∧ 0 < b ∧ NullMeasurableSet A law ∧ p < law A ∧
      ∀ ω ∈ A, ∃ f ∈ profiles, S20.ProfileWorks E D ξ U W crossing f gain c b ε ω := by
  classical
  have : _root_.Countable ↥F := hFc.to_subtype
  let I := ↥F × {q : ℚ // 0 < q}
  let works : I → Set Ω := fun i =>
    {ω | S20.ProfileWorks E D ξ U W crossing i.1.1 gain c (i.2.1 : ℝ) ε ω}
  have hcover : construction ⊆ ⋃ i : I, works i := by
    intro ω hω
    obtain ⟨f, hf, b, hb, hwork⟩ := hF ω hω
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
    exact mem_iUnion.mpr ⟨(⟨f, hf⟩, ⟨q, by exact_mod_cast hq⟩),
      hwork.mono_threshold hqb.le⟩
  have hpcover : p < law (⋃ i : I, works i) := hp.trans_le (measure_mono hcover)
  obtain ⟨S, hS⟩ := S20.finite_subfamily_of_measure_iUnion_gt law works hpcover
  obtain ⟨b, hb, hble⟩ := S20.finite_common_positive S (fun i => (i.2.1 : ℝ))
    (fun i _ => by exact_mod_cast i.2.2)
  let A : Set Ω := {ω | ∃ i ∈ S, ω ∈ works i}
  have hA : NullMeasurableSet A law := by
    have heq : A = ⋃ i ∈ S, works i := by
      ext ω
      simp only [A, mem_iUnion, mem_ofPred_eq, exists_prop]
    rw [heq]
    exact NullMeasurableSet.iUnion (fun i =>
      NullMeasurableSet.iUnion (fun _ => hmeas _ _ _ _ _))
  refine ⟨S.image (fun i => i.1.1), b, A, ?_, hb, hA, hS, ?_⟩
  · intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact i.1.2
  rintro ω ⟨i, hi, hω⟩
  exact ⟨i.1.1, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
    hω.mono_threshold (hble i hi)⟩

/-! ### Proposition 13.42, normalized form, with the plateau bound -/

/-- **Proposition 13.42 in the normalized frame with the plateau bound** (copy of
`s20_prop1342_normalized`, `S20/S20Chain.lean:157`; changes: the gain is written `gain₀`, the
SV-20.22–.24 step is `s20i1_countable_pure_profiles_plateau` + `s20i1_finite_family_sub` in place of
`S20.finite_pure_discount_family_of_construction` (whose proof it unfolds), and the conclusion adds
`∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, log(4/3)/ξ ≤ f x`). -/
theorem s20_prop1342_normalized_plateau (p : Parameters) {Ecan Dcomp : Rule p}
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
        0 < b ∧ (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, Real.log (4 / 3) / p.ξ.1 ≤ f.1 x) ∧
        NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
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
  have hlow4 := hlow 4
  refine ⟨(1 - 1 / 2) * lower 4 / 2, by positivity, fun ε hε => ?_⟩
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
  -- the plateau bound of the constructed discounts (new)
  have hplat : ∀ g ∈ construction, ∀ x ∈ s20chKpl p.d,
      S20.discount p.ξ.1 (constructed g).1 x ≤ 1 / 2 := fun g hg x hx =>
    ((hconstructed g hg).2 x).trans (le_of_eq (hpl x hx))
  -- SV-20.22: measurability of the success events
  have hEm := s18_measurable_rule hE.2.1.borel
  have hDm := s18_measurable_rule hD.2.1.borel
  have hIE : ∀ f : S20.PureProfile (s20chO p.d),
      S17.WeightedInternalEvaluationInput Ecan (S20.discount p.ξ.1 f.1) (s20W p.d) :=
    fun f => S17.weightedInternalEvaluationInput_exp Ecan hEm p.ξ.1 f.2.1.1.continuous
      s20ch_isOpen_W s20ch_isCompact_closure_W
  obtain ⟨Cm, -, hae⟩ := S20.comparisonEvent_ae_of_upperComparison Ecan Dcomp
    (id : Distribution p.d → Distribution p.d) ⟨Cc, hCc, hcmpae⟩
  have hmeas := S20.profileSuccessMeasurableInput_of_local (O := s20chO p.d) μ Ecan Dcomp hEm hDm
    id aemeasurable_id Cm hae p.ξ.2.le s20ch_isOpen_U s20ch_isOpen_W s20ch_U_sub_W
    s20ch_isCompact_closure_W s20ch_measurableSet_codes hIE
  -- SV-20.23: the plateau-reserving catalog
  obtain ⟨F, hFc, hFpl, hFcov⟩ := s20i1_countable_pure_profiles_plateau
    (fun g => (Ecan (id g)).toExtMetric) (fun g => (Dcomp (id g)).toExtMetric) p.ξ.1 p.ξ.2
    (s20chU p.d) (s20W p.d) (S20.CodedCrossing (s20chCodes p.d)) (s20chKpl p.d) construction
    constructed (lower 4) (1 / 2) cA c₁ ε (hlow 4) (by norm_num) (by norm_num) hcA hcc hε
    hbase hplat hcontract
  -- SV-20.24: the finite family drawn from the catalog
  obtain ⟨profiles, b, Ev, hsub, hb, hEv, hpEv, hworks⟩ :=
    s20i1_finite_family_sub μ (fun g => (Ecan (id g)).toExtMetric)
      (fun g => (Dcomp (id g)).toExtMetric) p.ξ.1 (s20chU p.d) (s20W p.d)
      (S20.CodedCrossing (s20chCodes p.d)) construction ((1 - 1 / 2) * lower 4 / 2) c₁ ε
      (ENNReal.ofReal p₀) hcons hmeas F hFc hFcov
  refine ⟨profiles, b, Ev, hb, fun f hf x hx => ?_, hEv, hprp₀.trans hpEv, hworks⟩
  have h34 : S20.discount p.ξ.1 f.1 x ≤ 3 / 4 := by
    have := hFpl f (hsub f hf) x hx
    linarith
  exact s20i1_lower_of_discount p.ξ.2 h34

end PositiveQMetric

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-- The plateau bound in the consumer's form (`t21r5r4f_construction_of_family`'s `hlow`, with
`ρ₁' = 17/10`, `ρ₂' = 23/10`, `c₀ = log(4/3)/ξ`): `cubicalRadius` is `s20Rad`. -/
theorem s20i1_plateau_cubical {d : ℕ} {profiles : Finset (S20.PureProfile (s20chO d))} {c : ℝ}
    (h : ∀ f ∈ profiles, ∀ x ∈ s20chKpl d, c ≤ f.1 x) :
    ∀ f ∈ profiles, ∀ y, 17 / 10 ≤ cubicalRadius y → cubicalRadius y ≤ 23 / 10 → c ≤ f.1 y :=
  fun f hf y h1 h2 => h f hf y ⟨h1, h2⟩

/-- **Proposition 13.42 at labels with the plateau bound (I1)**: `s20_prop1342_atLabels`
(`S20/S20Chain.lean:294`, same hypotheses) with the additional conclusion that every profile of
the finite family is at least `log(4/3)/ξ > 0` on the baseline plateau
`s20chKpl = {17/10 ≤ ‖·‖_∞ ≤ 23/10}`. The plateau constant is fixed before the budget `ε`. -/
theorem s20_prop1342_atLabels_plateau (p : Parameters) {Ecan Dcomp : Rule p}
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
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, Real.log (4 / 3) / p.ξ.1 ≤ f.1 x) ∧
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
  obtain ⟨gain, hgain, hall⟩ := s20_prop1342_normalized_plateau p hcan hE hD hcmp hK hblock hsh
    hends hcsh0 hεsh hspan hcA hcsh hc₀ hcc hpr
  refine ⟨gain, hgain, fun ε hε => ?_⟩
  obtain ⟨profiles, b, Ev, hb, hplat, hEv, hpEv, hworks⟩ := hall ε hε
  refine ⟨profiles, b, hb, hplat, fun z r hr => ?_⟩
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

/-- `s20_prop1342_atLabels_plateau` with the comparison taken from the optimal constant
(copy of `s20_prop1342_atLabels_of_optimal`, `S20/S20Chain.lean:341`). -/
theorem s20_prop1342_atLabels_of_optimal_plateau (p : Parameters) {Ecan Dcomp : Rule p}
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
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, Real.log (4 / 3) / p.ξ.1 ≤ f.1 x) ∧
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
  s20_prop1342_atLabels_plateau p hcan hE hD ⟨C, hC.1, hC.2.1⟩ hK hblock hsh hends hcsh0 hεsh
    hspan hcA hcsh hc₀ hcc hpr

/-- `s20_prop1342_atLabels_plateau` with the annular block discharged (copy of
`s20_prop1342_atLabels_template`, `S20/S20Chain.lean:377`). Remaining named inputs (as there):
`S20NormalizedLocalDetourTemplateInput p` and `ThinShellSpanCapInputR`. -/
theorem s20_prop1342_atLabels_template_plateau (p : Parameters)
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
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, Real.log (4 / 3) / p.ξ.1 ≤ f.1 x) ∧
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
  exact s20_prop1342_atLabels_of_optimal_plateau p hcan hE hD hC hK hblock hsh hends hcsh0 hεsh
    hspan hcA hcsh hc₀ hcc hpr

/-- **I1 in its final form**: `s20_prop1342_atLabels_template_spanCapR`
(`S20/S20SpanCapR.lean:397`, same hypotheses, only named input
`S20NormalizedLocalDetourTemplateInput p`) with the plateau bound `log(4/3)/ξ` of the profiles. -/
theorem s20_prop1342_atLabels_template_spanCapR_plateau (p : Parameters)
    (hN : S20NormalizedLocalDetourTemplateInput p) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hNorm : Normalized Ecan)
    (hD : Strong p Dcomp) {C : ℝ} (hC : Interfaces.I15OptimalConstant p Ecan Dcomp C) (τ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ))
    {c₀ : ℝ} (hτc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hc₀ : c₀ < cA) (hcc : cA < c₁)
    {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, Real.log (4 / 3) / p.ξ.1 ≤ f.1 x) ∧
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
  obtain ⟨εsh, hεsh, hspan⟩ := thinShellSpanCapInputR_holds_of_optimal p hcan hE hC hcA
  exact s20_prop1342_atLabels_template_plateau p hN hcan hE hNorm hD hC τ hτ hτc₀
    (s20scrShells_sub_shells p.d) (s20scrShells_sub_ends p.d) hcA hεsh hspan hcA le_rfl hc₀ hcc
    hpr

end PositiveQMetric

#print axioms PositiveQMetric.s20i1_le_of_discount_le
#print axioms PositiveQMetric.s20i1_lower_of_discount
#print axioms PositiveQMetric.s20i1_countable_pure_profiles_plateau
#print axioms PositiveQMetric.s20i1_finite_family_sub
#print axioms PositiveQMetric.s20_prop1342_normalized_plateau
#print axioms PositiveQMetric.s20i1_plateau_cubical
#print axioms PositiveQMetric.s20_prop1342_atLabels_plateau
#print axioms PositiveQMetric.s20_prop1342_atLabels_of_optimal_plateau
#print axioms PositiveQMetric.s20_prop1342_atLabels_template_plateau
#print axioms PositiveQMetric.s20_prop1342_atLabels_template_spanCapR_plateau
