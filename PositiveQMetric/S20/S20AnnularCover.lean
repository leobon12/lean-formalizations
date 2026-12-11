import PositiveQMetric.S20.S20AnnularSample

/-!
# S20-Annular (4/4): §20's countable catalog with the annular reads — `S20AnnularCoverInput`

S20-I1I2's named input `S20AnnularCoverInput p Ecan Dcomp c₁` (`S20I1I2AnnularMeas.lean`) is
SV-20.23 for S20-I1I2's annular contract: for every level `pr < 1`, a gain and a plateau constant
fixed before the budget, and for every budget a countable catalog of pure profiles on `s20chO`
whose annular working events (`S20I2WorksA`: insertion gain on the coded crossings, the contract's
shortcut and restoration read in `Wi = s20i2Wi = {1/2 < ‖·‖_∞ < 4}`) at positive rational
thresholds cover probability `> pr`.

It is proved here by re-running §20's chain with the annulus as the reading region:

* the deterministic chain `S20AnnularBracket.lean` (copy of `S20ChainBracket.lean`), the span cap
  `S20AnnularSpanCap.lean` (copies of `S20ChainSpanCap.lean`, `S20SpanCapR.lean`) and one sample
  `S20AnnularSample.lean` (copy of `s20ch_sample_contract`);
* here: `s20a_contractA_stable_from_below` (copy of `S20.local_contract_stable_from_below`,
  `B_23.lean:198`, for `S20I2ContractA`; the weight bound is needed on the read region `Wi`),
  `s20a_worksA_mono_threshold` (copy of `S20.ProfileWorks.mono_threshold`, `B_24.lean:47`),
  `s20a_countable_pure_profiles_plateau` (copy of `s20i1_countable_pure_profiles_plateau`,
  `S20I1I2Plateau.lean:91`), and
  **`s20AnnularCoverInput_holds`** (copy of the construction-event half of
  `s20_prop1342_normalized_plateau`, `S20I1I2Plateau.lean:166`, with the annular span cap and the
  annular per-sample contract; the measurability step SV-20.22 and the finite family SV-20.24 are
  not needed: the cover is a measure-monotonicity statement, and the measurability of the annular
  events is S20-I1I2's `s20i2_worksA_nullMeasurable`);
* `s20AnnularCoverInput_holds_of_optimal`, `_template` and **`_template_spanCapRA`** (the last
  with the annular span cap discharged by `thinShellSpanCapInputRA_holds_of_optimal`; its only
  remaining premise beyond field 3's own is `S20NormalizedLocalDetourTemplateInput p`, Lemma 13.39
  in local form, exactly as for `s20_prop1342_atLabels_template_spanCapR`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-! ### The annular contract under the catalog's approximation -/

/-- **Reserve transfer for the annular contract** (copy of `S20.local_contract_stable_from_below`,
`S20/B_23.lean:198`; the only change: the contract is `S20I2ContractA` and the upper weight bound
`hhi` is asked on the read region `Wi`, where the shortcut is now measured). -/
theorem s20a_contractA_stable_from_below {X : Type*} [TopologicalSpace X]
    {E D : ExtMetric X} {w v f f' : X → ℝ} {U W Wi : Set X}
    {c c' b ε ε' κ : ℝ} (hκ : 0 < κ)
    (h : S20I2ContractA E D w f U W Wi c b ε)
    (hlo : ∀ x ∈ U, w x ≤ v x) (hhi : ∀ x ∈ Wi, v x ≤ κ * w x)
    (hsupp : {x | 0 < f' x} ⊆ {x | 0 < f x})
    (hcc : κ * c ≤ c') (hε : ε ≤ ε') :
    S20I2ContractA E D v f' U W Wi c' b ε' := by
  intro P μ hc hμ h0 h1 hvis
  have hadm : S20.ChronologicalAdmissible D w U P μ := by
    refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, ?_⟩
    intro a t ha hat ht hPU
    have hlen : D.weightedLen w P a t ≤ D.weightedLen v P a t := by
      unfold ExtMetric.weightedLen
      exact HigherDimLQGMetric.weightedLength_mono_weight
        (fun s hs => hlo (P s) (hPU hs))
    exact hlen.trans (hμ.2.2.2 a t ha hat ht hPU)
  have hvis' : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s) := by
    obtain ⟨s, hs, hfs⟩ := hvis
    exact ⟨s, hs, hsupp hfs⟩
  rcases h P μ hc hadm h0 h1 hvis' with ha | hi
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, hcharge⟩ := ha
    refine ⟨a, t, ha, hat, ht, haU, htU, hmass, ?_, hcharge⟩
    calc E.weightedDistOn v Wi (P a, P t)
        ≤ E.weightedDistOn (fun x => κ * w x) Wi (P a, P t) :=
          E.weightedDistOn_mono_weight Wi hhi _
      _ = ENNReal.ofReal κ * E.weightedDistOn w Wi (P a, P t) :=
          S20.weightedDistOn_mul_weight E w Wi _ _ hκ
      _ < ENNReal.ofReal κ * (ENNReal.ofReal c * μ (Icc a t)) :=
          (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hκ).ne'
            ENNReal.ofReal_ne_top).mpr hcost
      _ = ENNReal.ofReal (κ * c) * μ (Icc a t) := by
          rw [ENNReal.ofReal_mul hκ.le, mul_assoc]
      _ ≤ ENNReal.ofReal c' * μ (Icc a t) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcc) le_rfl
  · right
    obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hbracket, hcost⟩ := hi
    exact ⟨a, t, ha, hat, ht, haU, htU, haW, htW,
      fun s hs hfs => hbracket s hs (hsupp hfs),
      hcost.trans_le (ENNReal.ofReal_le_ofReal hε)⟩

/-- Lowering the threshold keeps the annular working event (copy of
`S20.ProfileWorks.mono_threshold`, `S20/B_24.lean:47`, with `S20.LocalActiveWithOwnCharge.mono_threshold`
unfolded for `S20I2ActiveA`). -/
theorem s20a_worksA_mono_threshold {d : ℕ} {O : Set (Space d)} {E D : ExtMetric (Space d)}
    {ξ : ℝ} {U W Wi : Set (Space d)} {crossing : (ℝ → Space d) → Prop} {f : S20.PureProfile O}
    {g c b b' ε : ℝ} (h : S20I2WorksA E D ξ U W Wi crossing f g c b ε) (hb : b' ≤ b) :
    S20I2WorksA E D ξ U W Wi crossing f g c b' ε := by
  refine ⟨h.1, ?_⟩
  intro P μ hc hμ h0 h1 hvis
  refine (h.2 P μ hc hμ h0 h1 hvis).imp (fun ha => ?_) id
  obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, u, v, hau, huv, hvt, hW, hcharge⟩ := ha
  exact ⟨a, t, ha, hat, ht, haU, htU, (ENNReal.ofReal_le_ofReal hb).trans_lt hmass, hcost, u, v,
    hau, huv, hvt, hW, (ENNReal.ofReal_le_ofReal hb).trans_lt hcharge⟩

/-! ### SV-20.23 with the annular reads and the plateau retained -/

/-- **SV-20.23's plateau-reserving catalog for the annular contract** (copy of
`s20i1_countable_pure_profiles_plateau`, `S20/S20I1I2Plateau.lean:91`; changes: the per-sample
contract `hcontract` is the annular one, `S20I2ContractA … U W Wi cA b (ε/2)` (the unfolded
`S20.FixedDepthChronologicalInput` with the annular contract), and the output is `S20I2WorksA`;
the reserve transfer is `s20a_contractA_stable_from_below`). -/
theorem s20a_countable_pure_profiles_plateau {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (E D : Ω → ExtMetric (Space d)) (ξ : ℝ) (hξ : 0 < ξ)
    (U W Wi : Set (Space d)) (crossing : (ℝ → Space d) → Prop) (Kpl : Set (Space d))
    (construction : Set Ω) (constructed : Ω → S20.PureProfile O)
    (a a₀ cA c₁ ε : ℝ) (ha : 0 < a) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (hcA : 0 < cA) (hcc : cA < c₁) (hε : 0 < ε)
    (hbaseline : S20.BaselinePlateauInput D ξ crossing construction constructed a a₀)
    (hplat : ∀ ω ∈ construction, ∀ x ∈ Kpl, S20.discount ξ (constructed ω).1 x ≤ a₀)
    (hcontract : ∀ ω ∈ construction, ∃ b : ℝ, 0 < b ∧
      S20I2ContractA (E ω) (D ω) (S20.discount ξ (constructed ω).1) (constructed ω).1 U W Wi
        cA b (ε / 2)) :
    ∃ F : Set (S20.PureProfile O), F.Countable ∧
      (∀ f ∈ F, ∀ x ∈ Kpl, S20.discount ξ f.1 x ≤ (1 + a₀) / 2) ∧
      ∀ ω ∈ construction, ∃ f ∈ F, ∃ b : ℝ, 0 < b ∧
        S20I2WorksA (E ω) (D ω) ξ U W Wi crossing f ((1 - a₀) * a / 2) c₁ b ε := by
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
  · exact s20a_contractA_stable_from_below (zero_lt_one.trans hκ) hold
      (fun x _ => (hweights x).1) (fun x _ => (hweights x).2)
      hsupport hcκ.le (half_le_self hε.le)

/-! ### The named input of S20-I1I2, proved -/

/-- **S20-Annular: `S20AnnularCoverInput` holds** under the hypotheses of
`s20_prop1342_normalized_plateau` / `s20_prop1342_atLabels_plateau` (`S20/S20I1I2Plateau.lean`),
with the span cap in its annular form `ThinShellSpanCapInputRA … (s20W) (s20i2Wi)` (discharged
for field 3's pair by `thinShellSpanCapInputRA_holds`). Copy of the construction-event half of
`s20_prop1342_normalized_plateau`: SV-20.15 (`exists_baseline_and_local_quantilesRA`), Proposition
13.40 and the a.s. sample inputs (unchanged), the per-sample annular contract
(`s20cha_sample_contract`), the plateau-reserving annular catalog
(`s20a_countable_pure_profiles_plateau`); the gain `(1 − 1/2)·lower 4 / 2` and the plateau constant
`log(4/3)/ξ` are fixed before the budget, and the construction event (probability `> (pr+1)/2`)
lies in the union of the catalog's annular working events at rational thresholds. -/
theorem s20AnnularCoverInput_holds (p : Parameters) {Ecan Dcomp : Rule p}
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
    (hspan : ThinShellSpanCapInputRA (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20i2Wi p.d) shells ends
      csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁) :
    S20AnnularCoverInput p Ecan Dcomp c₁ := by
  classical
  intro pr hpr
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
  -- SV-20.15: the deterministic baseline and the quantile event (annular span cap)
  obtain ⟨w₀, G, hw₀, hG, hGU, hw₀b, hpl, hout⟩ :=
    s20_exists_baseline_weight (s20ch_isCompact_Kpl (d := p.d)) s20ch_isOpen_Uann
      s20ch_Kpl_sub_Uann (a₀ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨lower, A, ev, hlow, -, -, hpev, hq⟩ :=
    exists_baseline_and_local_quantilesRA (ℙ := μ) (fun g => (Ecan g).toExtMetric) Dcomp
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
  -- the gain and the plateau constant, fixed before the budget
  have hlow4 := hlow 4
  refine ⟨(1 - 1 / 2) * lower 4 / 2, Real.log (4 / 3) / p.ξ.1, by positivity,
    s20i1_c₀_pos p.ξ.2, fun ε hε => ?_⟩
  -- SV-20.16–.20 on each sample of the construction event, with the annular reads
  have hsample : ∀ g ∈ construction, ∃ (f : S20.PureProfile (s20chO p.d)) (b : ℝ), 0 < b ∧
      (∀ x, S20.discount p.ξ.1 f.1 x ≤ w₀ x) ∧
      S20I2ContractA (Ecan g).toExtMetric (Dcomp g).toExtMetric
        (S20.discount p.ξ.1 f.1) f.1 (s20chU p.d) (s20W p.d) (s20i2Wi p.d) cA b (ε / 2) := by
    rintro g ⟨hgev, htr, hcm, hden, hger⟩
    exact s20cha_sample_contract p.dimension (Ecan g) (Dcomp g) (Real.toNNReal Cc)
      (fun x y => hcm x y) hden hger htr hsh hends (a₀ := 1 / 2) (by norm_num) hw₀ hG hGU hw₀b
      hout hlow (hq g hgev) p.ξ.2 hcA hcsh hc₀ hε
  obtain ⟨g₀, hg₀⟩ := hcne
  have hsel : ∀ g, ∃ f : S20.PureProfile (s20chO p.d), g ∈ construction →
      (∃ b : ℝ, 0 < b ∧ S20I2ContractA (Ecan g).toExtMetric
        (Dcomp g).toExtMetric (S20.discount p.ξ.1 f.1) f.1 (s20chU p.d) (s20W p.d)
        (s20i2Wi p.d) cA b (ε / 2)) ∧ ∀ x, S20.discount p.ξ.1 f.1 x ≤ w₀ x := by
    intro g
    by_cases hg : g ∈ construction
    · obtain ⟨f, b, hb, hdisc, hcon⟩ := hsample g hg
      exact ⟨f, fun _ => ⟨⟨b, hb, hcon⟩, hdisc⟩⟩
    · exact ⟨(hsample g₀ hg₀).choose, fun h => absurd h hg⟩
  choose constructed hconstructed using hsel
  -- the baseline plateau input, discharged on the construction event
  have hbase : S20.BaselinePlateauInput (fun g => (Dcomp (id g)).toExtMetric) p.ξ.1
      (S20.CodedCrossing (s20chCodes p.d)) construction constructed (lower 4) (1 / 2) := by
    intro g hg P hP
    obtain ⟨hplP, hin, hout'⟩ := s20ch_codedCrossing_mem hP
    refine ⟨((hq g hg.1).crossing 4 _ hin _ hout').trans
      ((Dcomp g).toExtMetric.le_len P zero_le_one), fun t ht => ?_⟩
    exact ((hconstructed g hg).2 _).trans (le_of_eq (hpl _ (hplP t ht)))
  -- the plateau bound of the constructed discounts
  have hplat : ∀ g ∈ construction, ∀ x ∈ s20chKpl p.d,
      S20.discount p.ξ.1 (constructed g).1 x ≤ 1 / 2 := fun g hg x hx =>
    ((hconstructed g hg).2 x).trans (le_of_eq (hpl x hx))
  -- SV-20.23: the plateau-reserving annular catalog
  obtain ⟨F, hFc, hFpl, hFcov⟩ := s20a_countable_pure_profiles_plateau
    (fun g => (Ecan (id g)).toExtMetric) (fun g => (Dcomp (id g)).toExtMetric) p.ξ.1 p.ξ.2
    (s20chU p.d) (s20W p.d) (s20i2Wi p.d) (S20.CodedCrossing (s20chCodes p.d)) (s20chKpl p.d)
    construction constructed (lower 4) (1 / 2) cA c₁ ε (hlow 4) (by norm_num) (by norm_num) hcA
    hcc hε hbase hplat (fun g hg => (hconstructed g hg).1)
  refine ⟨F, hFc, fun f hf x hx => ?_, hprp₀.trans (hcons.trans_le (measure_mono ?_))⟩
  · have h34 : S20.discount p.ξ.1 f.1 x ≤ 3 / 4 := by
      have := hFpl f hf x hx
      linarith
    exact s20i1_lower_of_discount p.ξ.2 h34
  · intro g hg
    obtain ⟨f, hf, b, hb, hwork⟩ := hFcov g hg
    obtain ⟨q, hq0, hqb⟩ := exists_rat_btwn hb
    simp only [mem_iUnion]
    exact ⟨f, hf, ⟨q, by exact_mod_cast hq0⟩, s20a_worksA_mono_threshold hwork hqb.le⟩

/-- `s20AnnularCoverInput_holds` with the comparison taken from the optimal constant (as
`s20_prop1342_atLabels_of_optimal_plateau`). -/
theorem s20AnnularCoverInput_holds_of_optimal (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hC : I15OptimalConstant p Ecan Dcomp C)
    {c₀ K : ℝ} (hK : 0 ≤ K)
    (hblock : S20AnnularBlockInput (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) c₀ K (fun g r z => s21Unit p r z g))
    {shells ends : Set (Space p.d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {csh εsh : ℝ} (hcsh0 : 0 < csh) (hεsh : 0 < εsh)
    (hspan : ThinShellSpanCapInputRA (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20i2Wi p.d) shells ends
      csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁) :
    S20AnnularCoverInput p Ecan Dcomp c₁ :=
  s20AnnularCoverInput_holds p hcan hE hD ⟨C, hC.1, hC.2.1⟩ hK hblock hsh hends hcsh0 hεsh hspan
    hcA hcsh hc₀ hcc

/-- `s20AnnularCoverInput_holds` with the annular block discharged (as
`s20_prop1342_atLabels_template_plateau`; remaining named inputs as there:
`S20NormalizedLocalDetourTemplateInput p` and the annular span cap). -/
theorem s20AnnularCoverInput_holds_template (p : Parameters)
    (hN : S20NormalizedLocalDetourTemplateInput p) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hNorm : Normalized Ecan)
    (hD : Strong p Dcomp) {C : ℝ} (hC : I15OptimalConstant p Ecan Dcomp C) (τ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ))
    {c₀ : ℝ} (hτc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀)
    {shells ends : Set (Space p.d)}
    (hsh : shells ⊆ {x | 29 / 10 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    (hends : ends ⊆ {x | 16 / 5 ≤ s20Rad x ∧ s20Rad x < 15 / 4})
    {csh εsh : ℝ} (hcsh0 : 0 < csh) (hεsh : 0 < εsh)
    (hspan : ThinShellSpanCapInputRA (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (fun g => (Dcomp g).toExtMetric) (s20chColl p.d) (s20W p.d) (s20i2Wi p.d) shells ends
      csh εsh)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hcsh : csh ≤ cA) (hc₀ : c₀ < cA) (hcc : cA < c₁) :
    S20AnnularCoverInput p Ecan Dcomp c₁ := by
  obtain ⟨K, hK, hblock⟩ := s20AnnularBlockInput_holds_template p hN Ecan hcan hE hNorm Dcomp hD
    hC τ hτ hτc₀
  exact s20AnnularCoverInput_holds_of_optimal p hcan hE hD hC hK hblock hsh hends hcsh0 hεsh hspan
    hcA hcsh hc₀ hcc

/-- **`S20AnnularCoverInput` for field 3's pair, final form**: the annular span cap discharged
(`thinShellSpanCapInputRA_holds_of_optimal` at `csh = cA`, `shells = ends = s20scrShells`). The
hypotheses are exactly those of `s20_prop1342_atLabels_template_spanCapR` (and of field 3's export
`S20Prop1342LocalExport`): field 3's premises and Lemma 13.39 in local form,
`S20NormalizedLocalDetourTemplateInput p`. -/
theorem s20AnnularCoverInput_holds_template_spanCapRA (p : Parameters)
    (hN : S20NormalizedLocalDetourTemplateInput p) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hNorm : Normalized Ecan)
    (hD : Strong p Dcomp) {C : ℝ} (hC : I15OptimalConstant p Ecan Dcomp C) (τ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ))
    {c₀ : ℝ} (hτc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀)
    {cA c₁ : ℝ} (hcA : 0 < cA) (hc₀ : c₀ < cA) (hcc : cA < c₁) :
    S20AnnularCoverInput p Ecan Dcomp c₁ := by
  obtain ⟨εsh, hεsh, hspan⟩ := thinShellSpanCapInputRA_holds_of_optimal p hcan hE hC hcA
  exact s20AnnularCoverInput_holds_template p hN hcan hE hNorm hD hC τ hτ hτc₀
    (s20scrShells_sub_shells p.d) (s20scrShells_sub_ends p.d) hcA hεsh hspan hcA le_rfl hc₀ hcc

end PositiveQMetric

#print axioms PositiveQMetric.s20a_contractA_stable_from_below
#print axioms PositiveQMetric.s20a_worksA_mono_threshold
#print axioms PositiveQMetric.s20a_countable_pure_profiles_plateau
#print axioms PositiveQMetric.s20AnnularCoverInput_holds
#print axioms PositiveQMetric.s20AnnularCoverInput_holds_of_optimal
#print axioms PositiveQMetric.s20AnnularCoverInput_holds_template
#print axioms PositiveQMetric.s20AnnularCoverInput_holds_template_spanCapRA
