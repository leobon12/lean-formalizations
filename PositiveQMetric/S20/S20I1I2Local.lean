import PositiveQMetric.S20.S20I1I2Plateau
import PositiveQMetric.S20.S20L1339AMarks
import PositiveQMetric.S21.T21R5W2Cert

/-!
# S20-I1I2 (I2): locality of Proposition 13.42's construction event at a label

R7-F3Final's interface finding I2: `s20_prop1342_atLabels` exports its event `Ev` only as
`NullMeasurableSet Ev` with `pr < P(Ev)`; the tail of field 3 needs it local on
`t21r5w2VB p.d 5 z 64^j` modulo constants with a marginal (`T21R5W2LocalClause p 5`, T3c).

**Why §20's present chain cannot export it.** The event that `s20_prop1342_atLabels` builds is
`⋃_{(f,q) ∈ S} {g | ProfileWorks f … q ε g}` (`S20.finite_pure_discount_family`, `S20/B_24.lean`).
`ProfileWorks` contains `LocalChronologicalContract`, whose two alternatives read
`E.weightedDistOn w W` and `E.internal W` with `W = s20W = {‖·‖_∞ < 4}`, the whole working ball,
hole included; and the quantile event `ev` of `exists_baseline_and_local_quantilesR` carries the span
cap of `ThinShellSpanCapInputR`, whose premise also reads `E.internal (s20W d)`. Upper bounds on the
internal metric of the ball depend on the field inside the hole `{‖·‖_∞ ≤ 1/2}`, which is outside
`t21r5w2VB 5 0 1 = {1/2 < ‖·‖_∞ < 5} ∪ {|‖·‖ − 1| < 1/2048}`. The paper's construction (text
4870–4955: thin shells `(7/2, 15/4)`, attachment band `(13/5, 14/5)`, tree in `(3/2, 29/10)`, buffer
`U = (1, 15/4)`, exit barriers) only ever uses routes in the annulus, so the same construction run
with the internal metrics of an annulus in place of `E.internal W` gives annular success events,
which imply the ball contract (`internal W ≤ internal W'` for `W' ⊆ W`). This file works from
`S20LocalCatalogInput` (SV-20.23's countable catalog with local success events); the next two files
reduce it: `S20I1I2Annular` proves the locality of annular success events (fibre criterion), and
`S20I1I2AnnularMeas` their measurability (SV-20.22 with annular reads), so the final statements
`s20_prop1342_atLabels_local` / `s20_prop1342_atLabels_localClause` (in `S20I1I2AnnularMeas`)
take only the probability clause, `S20AnnularCoverInput`.

**What this file proves from it** (no other hypothesis besides strongness of the two rules):
* `s20i2_normalized_local`: SV-20.24 in local form — a finite family with a common threshold and
  plateau bound whose success event at `(0, 1)` is local on `t21r5w2VB p.d 5 0 1`;
* `s20i2_affine_image_V0`, `s20i2_norm_preimage_local`: locality is transported to the label
  `(z, r)` by the normalizing map `s20scNorm r z` (`s20l_rescaled_local`), onto
  `t21r5w2VB p.d 5 z r`;
* `s20_prop1342_atLabels_local_ofCatalog`: Proposition 13.42 at every label with the plateau
  bound and a local event (T3c's sense);
* `s20_prop1342_atLabels_localClause_ofCatalog`: the consumer's form — `T21R5W2LocalClause p 5`
  for the label events at `(z, 64^j)` with marginal `1 − pr`, and the per-label works clause
  verbatim `T21R5S20Works` (`S21/T21R5R4FProbes.lean:184`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric Interfaces

/-! ### The local notion and the normalized label domain -/

/-- The normalized label domain `t21r5w2VB d 5 0 1`: the open cubical shell `1/2 < ‖·‖_∞ < 5`
together with the thin Euclidean shell `|‖·‖ − 1| < 1/2048` about the unit averaging sphere. -/
def s20i2V0 (d : ℕ) : Set (Space d) := (t21r5w2VB d 5 0 1 : Set (Space d))

/-- **Local on `V` modulo constants** for the pinned law, in T3c's sense (`T21R5W2LocalClause`):
the event is a.e. equal to an event measurable for the mean-zero pairings of the field supported
in `V` (`restrictionSigma id V`). -/
def S20I2LocalOn (d : ℕ) (V : Set (Space d)) (A : Set (Distribution d)) : Prop :=
  ∃ L : Set (Distribution d),
    MeasurableSet[restrictionSigma (id : Distribution d → Distribution d) V] L ∧
    A =ᵐ[normLGFLaw d] L

/-- A local event is null-measurable. -/
theorem S20I2LocalOn.nullMeasurableSet {d : ℕ} {V : Set (Space d)} {A : Set (Distribution d)}
    (h : S20I2LocalOn d V A) : NullMeasurableSet A (normLGFLaw d) := by
  obtain ⟨L, hL, hAL⟩ := h
  exact (restrictionSigma_le_ambient measurable_id V L hL).nullMeasurableSet.congr hAL.symm

/-- Locality grows with the domain. -/
theorem S20I2LocalOn.mono {d : ℕ} {V V' : Set (Space d)} (hVV' : V ⊆ V')
    {A : Set (Distribution d)} (h : S20I2LocalOn d V A) : S20I2LocalOn d V' A := by
  obtain ⟨L, hL, hAL⟩ := h
  exact ⟨L, restrictionSigma_mono id hVV' L hL, hAL⟩

/-- The cubical radius is positively homogeneous. -/
theorem s20i2_cubicalRadius_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (x : Space d) :
    cubicalRadius (r • x) = r * cubicalRadius x := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (r • x) i) = r • (fun i : Fin d => x i) := by
    funext i
    simp
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

/-- The label map `x ↦ r x + z` carries the normalized domain onto (into) the label domain. -/
theorem s20i2_affine_image_V0 {d : ℕ} {r : ℝ} (hr : 0 < r) (z : Space d) :
    affinePt r z '' s20i2V0 d ⊆ (t21r5w2VB d 5 z r : Set (Space d)) := by
  rintro y ⟨x, hx, rfl⟩
  have hsub : affinePt r z x - z = r • x := by
    rw [affinePt_apply]
    abel
  rcases hx with ⟨h1, h2⟩ | h3
  · left
    change r / 2 < cubicalRadius (affinePt r z x - z) ∧ cubicalRadius (affinePt r z x - z) < 5 * r
    change 1 / 2 < cubicalRadius (x - 0) at h1
    change cubicalRadius (x - 0) < 5 * 1 at h2
    rw [sub_zero] at h1 h2
    rw [hsub, s20i2_cubicalRadius_smul hr]
    constructor <;> nlinarith
  · right
    change |‖x - 0‖ - 1| < 1 / 2048 at h3
    change |‖affinePt r z x - z‖ - r| < r / 2048
    rw [sub_zero] at h3
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      show r * ‖x‖ - r = r * (‖x‖ - 1) by ring, abs_mul, abs_of_pos hr]
    nlinarith

/-- **Transport of locality to the label.** If `A` is local on the normalized domain, its preimage
under the normalizing map `s20scNorm r z` (`h ↦ h(r·+z) − h_r(z)`) is local on
`t21r5w2VB d 5 z r` (Lemma A.8's affine transport `s20l_rescaled_local`; the a.e. equality is
pulled back by the measure-preserving map). -/
theorem s20i2_norm_preimage_local {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (z : Space d)
    {A : Set (Distribution d)} (hA : S20I2LocalOn d (s20i2V0 d) A) :
    S20I2LocalOn d (t21r5w2VB d 5 z r) (s20scNorm r z ⁻¹' A) := by
  obtain ⟨L, hL, hAL⟩ := hA
  have hmp : MeasurePreserving (s20scNorm r z) (normLGFLaw d) (normLGFLaw d) :=
    ⟨s20sc_measurable_norm r z, s20sc_map_norm hd hr z⟩
  refine ⟨s20scNorm r z ⁻¹' L, ?_, hmp.quasiMeasurePreserving.preimage_ae_eq hAL⟩
  exact restrictionSigma_mono id (s20i2_affine_image_V0 hr z) _
    (s20l_rescaled_local hr z (fun g => -sphereAvg g r z) hL)

/-! ### The named input: SV-20.15–SV-20.23 in local form -/

/-- **Named input (SV-20.15–SV-20.23 with annular success events; Proposition 13.42's proof, text
4870–4955, "allows arbitrary changes outside the determining annulus", "the construction is
measurable from local data", "a countable deterministic family covers the high-probability
construction event").** For the pair `(Ecan, Dcomp)` on the pinned law, with active ratio `c₁`:
for every level `pr < 1` there are an insertion gain `gain > 0` and a plateau constant `c₀ > 0`,
both fixed before the inactive budget, such that for every `ε > 0` there are a countable catalog
`F` of pure profiles on `s20chO`, each at least `c₀` on the baseline plateau `s20chKpl`, and for
every member `f ∈ F` and rational threshold `q > 0` an event `Loc f q` that is

* local on the normalized label domain `t21r5w2VB p.d 5 0 1` modulo constants
  (`S20I2LocalOn`), and
* a success event: on it `f` works in the normalized frame (`S20.ProfileWorks`: insertion gain
  `gain` on the confined plateau crossings, and the local chronological contract in
  `U = {1 < ‖·‖_∞ < 15/4}`, `W = {‖·‖_∞ < 4}` with ratio `c₁`, threshold `q` and budget `ε`),

and the events `Loc f q` cover probability `> pr`.

This is `CountablePureProfilesInput` (`S20/B_Inputs.lean:185`) with the cover by success events
made local. §20's present chain proves every clause except locality
(`s20_prop1342_normalized_plateau`'s proof: catalog `s20i1_countable_pure_profiles_plateau`,
`c₀ = log(4/3)/ξ`, `Loc f q := {g | ProfileWorks f … q ε g}`), but those events read
`E.internal (s20W)` on the whole ball (see the module docstring). -/
def S20LocalCatalogInput (p : Parameters) (Ecan Dcomp : Rule p) (c₁ : ℝ) : Prop :=
  ∀ pr : ℝ≥0∞, pr < 1 → ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (F : Set (S20.PureProfile (s20chO p.d)))
      (Loc : S20.PureProfile (s20chO p.d) → {q : ℚ // 0 < q} → Set (Distribution p.d)),
      F.Countable ∧
      (∀ f ∈ F, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
      (∀ f ∈ F, ∀ q, S20I2LocalOn p.d (s20i2V0 p.d) (Loc f q)) ∧
      (∀ f ∈ F, ∀ q, ∀ g ∈ Loc f q, S20.ProfileWorks (fun g => (Ecan g).toExtMetric)
        (fun g => (Dcomp g).toExtMetric) p.ξ.1 (s20chU p.d) (s20W p.d)
        (S20.CodedCrossing (s20chCodes p.d)) f gain c₁ ((q.1 : ℚ) : ℝ) ε g) ∧
      pr < normLGFLaw p.d (⋃ f ∈ F, ⋃ q, Loc f q)

/-! ### SV-20.24 in local form -/

/-- **SV-20.24 in local form, normalized frame.** From the local catalog: a finite family with a
common positive threshold and the plateau bound whose success event (a finite union of local
events) is local on `t21r5w2VB p.d 5 0 1` and has probability `> pr`. -/
theorem s20i2_normalized_local (p : Parameters) {Ecan Dcomp : Rule p} {c₁ : ℝ}
    (H : S20LocalCatalogInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ) (Ev : Set (Distribution p.d)),
        0 < b ∧ (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
        S20I2LocalOn p.d (s20i2V0 p.d) Ev ∧ NullMeasurableSet Ev (normLGFLaw p.d) ∧
        pr < normLGFLaw p.d Ev ∧
        ∀ g ∈ Ev, ∃ f ∈ profiles, S20.ProfileWorks (fun g => (Ecan g).toExtMetric)
          (fun g => (Dcomp g).toExtMetric) p.ξ.1 (s20chU p.d) (s20W p.d)
          (S20.CodedCrossing (s20chCodes p.d)) f gain c₁ b ε g := by
  classical
  obtain ⟨gain, c₀, hgain, hc₀, hall⟩ := H pr hpr
  refine ⟨gain, c₀, hgain, hc₀, fun ε hε => ?_⟩
  obtain ⟨F, Loc, hFc, hFpl, hloc, hworks, hcov⟩ := hall ε hε
  have : _root_.Countable ↥F := hFc.to_subtype
  let A : ↥F × {q : ℚ // 0 < q} → Set (Distribution p.d) := fun i => Loc i.1.1 i.2
  have hUnion : (⋃ f ∈ F, ⋃ q, Loc f q) = ⋃ i, A i := by
    ext g
    simp only [mem_iUnion, A]
    constructor
    · rintro ⟨f, hf, q, hg⟩
      exact ⟨⟨⟨f, hf⟩, q⟩, hg⟩
    · rintro ⟨⟨⟨f, hf⟩, q⟩, hg⟩
      exact ⟨f, hf, q, hg⟩
  rw [hUnion] at hcov
  obtain ⟨S, hS⟩ := S20.finite_subfamily_of_measure_iUnion_gt (normLGFLaw p.d) A hcov
  obtain ⟨b, hb, hble⟩ := S20.finite_common_positive S (fun i => ((i.2.1 : ℚ) : ℝ))
    (fun i _ => by exact_mod_cast i.2.2)
  have hEvEq : {g | ∃ i ∈ S, g ∈ A i} = ⋃ i ∈ (S : Set (↥F × {q : ℚ // 0 < q})), A i := by
    ext g
    simp
  choose L hLm hLeq using fun i : ↥F × {q : ℚ // 0 < q} => hloc i.1.1 i.1.2 i.2
  have hloc' : S20I2LocalOn p.d (s20i2V0 p.d) {g | ∃ i ∈ S, g ∈ A i} := by
    refine ⟨⋃ i ∈ (S : Set (↥F × {q : ℚ // 0 < q})), L i, ?_, ?_⟩
    · exact @MeasurableSet.biUnion _ _
        (restrictionSigma (id : Distribution p.d → Distribution p.d) (s20i2V0 p.d)) _ _
        S.countable_toSet fun i _ => hLm i
    · rw [hEvEq]
      exact ae_eq_set_biUnion S.countable_toSet fun i _ => hLeq i
  refine ⟨S.image (fun i => i.1.1), b, {g | ∃ i ∈ S, g ∈ A i}, hb, ?_, hloc',
    hloc'.nullMeasurableSet, hS, ?_⟩
  · intro f hf x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact hFpl i.1.1 i.1.2 x hx
  · rintro g ⟨i, hi, hg⟩
    exact ⟨i.1.1, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      (hworks i.1.1 i.1.2 i.2 g hg).mono_threshold (hble i hi)⟩

/-! ### Proposition 13.42 at labels with a local event (I2) -/

/-- **Proposition 13.42 at labels with the plateau bound and a local construction event (I1 + I2)**,
from the one named input `S20LocalCatalogInput`. For every level `pr < 1` there are an insertion
gain and a plateau constant, both before the inactive budget; for every budget `ε > 0` a finite
deterministic family of pure profiles on `s20chO`, each `≥ c₀` on the plateau, and a threshold
`b > 0`; and at every label `(z, r)` an event of probability `> pr`, **local on
`t21r5w2VB p.d 5 z r` modulo constants** (T3c's sense), on which some member, moved to the label,
has the insertion gain `s_r(z)·gain` and the local chronological contract with threshold
`s_r(z)·b` and budget `s_r(z)·ε` (the conclusion of `s20_prop1342_atLabels`, verbatim). -/
theorem s20_prop1342_atLabels_local_ofCatalog (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {c₁ : ℝ}
    (H : S20LocalCatalogInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ x ∈ s20chKpl p.d, c₀ ≤ f.1 x) ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          NullMeasurableSet Ev (normLGFLaw p.d) ∧ pr < normLGFLaw p.d Ev ∧
          S20I2LocalOn p.d (t21r5w2VB p.d 5 z r) Ev ∧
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
  obtain ⟨gain, c₀, hgain, hc₀, hall⟩ := s20i2_normalized_local p H hpr
  refine ⟨gain, c₀, hgain, hc₀, fun ε hε => ?_⟩
  obtain ⟨profiles, b, Ev₀, hb, hplat, hloc, hEv₀, hpEv₀, hworks⟩ := hall ε hε
  refine ⟨profiles, b, hb, hplat, fun z r hr => ?_⟩
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have hmp : MeasurePreserving (s20scNorm r z) (normLGFLaw p.d) (normLGFLaw p.d) :=
    ⟨s20sc_measurable_norm r z, s20sc_map_norm hd2 hr z⟩
  -- the transported event (as in `S20.finite_family_at_center_scale`, `S20/B_24.lean:547`)
  let Ev : Set (Distribution p.d) := {g | g ∈ s20scNorm r z ⁻¹' Ev₀ ∧
    (Ecan g).toExtMetric = S20.transportMetric (Ecan (s20scNorm r z g)).toExtMetric
      (s20chAff hr z).toEquiv (s21Unit p r z g) (s20ch_unit_pos p hr z g) ∧
    (Dcomp g).toExtMetric = S20.transportMetric (Dcomp (s20scNorm r z g)).toExtMetric
      (s20chAff hr z).toEquiv (s21Unit p r z g) (s20ch_unit_pos p hr z g)}
  have hae : Ev =ᵐ[normLGFLaw p.d] s20scNorm r z ⁻¹' Ev₀ := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [s20ch_ae_transport p hE hr z, s20ch_ae_transport p hD hr z] with g h1 h2
    exact ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩
  obtain ⟨hpre, hlaw⟩ := S20.exact_law_working_probability (s20scNorm r z) hmp hEv₀
  obtain ⟨L, hL, hLeq⟩ := s20i2_norm_preimage_local hd2 hr z hloc
  refine ⟨Ev, hpre.congr hae.symm, ?_, ⟨L, hL, hae.trans hLeq⟩, ?_⟩
  · rw [measure_congr hae, hlaw]
    exact hpEv₀
  · rintro g ⟨hg, hE', hD'⟩
    obtain ⟨f, hf, hgainN, hcon⟩ := hworks _ hg
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hD']
      exact S20.insertionGain_transport _ (s20chAff hr z).toEquiv (s20ch_unit_pos p hr z g) hgainN
    · rw [hE', hD']
      exact S20.localContract_transport _ _ (s20chAff hr z) (s20ch_unit_pos p hr z g) hcon

/-- `64^j > 0` (the consumer's `t21r5r4f_pos64`, restated to avoid importing the R4F chain). -/
theorem s20i2_pos64 (j : ℤ) : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j

/-- **The consumer's form (field 3's tail, R7-F3Final §5 I2).** From `S20LocalCatalogInput`: the
gain and plateau constant before the budget; for every budget a finite family with threshold `b`,
the plateau bound in `cubicalRadius` form (`t21r5r4f_construction_of_family`'s `hlow` at
`ρ₁' = 17/10`, `ρ₂' = 23/10`); and label events `Ev z j` at `(z, 64^j)` forming one
`T21R5W2LocalClause p 5` with marginal `1 − pr` (locality on `t21r5w2VB p.d 5 z 64^j` at every site,
grid sites included), on which some member works at the label (`T21R5S20Works`'s body verbatim,
with `s20i2_pos64 j` in place of `t21r5r4f_pos64 j`). -/
theorem s20_prop1342_atLabels_localClause_ofCatalog (p : Parameters) {Ecan Dcomp : Rule p}
    (hE : Strong p Ecan) (hD : Strong p Dcomp) {c₁ : ℝ}
    (H : S20LocalCatalogInput p Ecan Dcomp c₁) {pr : ℝ≥0∞} (hpr : pr < 1) :
    ∃ gain c₀ : ℝ, 0 < gain ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b : ℝ), 0 < b ∧
        (∀ f ∈ profiles, ∀ y, 17 / 10 ≤ cubicalRadius y → cubicalRadius y ≤ 23 / 10 →
          c₀ ≤ f.1 y) ∧
        ∃ Ev : Space p.d → ℤ → Set (Distribution p.d),
          T21R5W2LocalClause p 5 (fun g z j => g ∈ Ev z j) (1 - pr.toReal) ∧
          ∀ (z : Space p.d) (j : ℤ), ∀ g ∈ Ev z j, ∃ f ∈ profiles,
            S20.InsertionGain (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff (s20i2_pos64 j) z).toEquiv.symm)
                (fun P' => S20.CodedCrossing (s20chCodes p.d)
                  ((s20chAff (s20i2_pos64 j) z).toEquiv.symm ∘ P'))
                (s21Unit p ((64 : ℝ) ^ j) z g * gain) ∧
              S20.LocalChronologicalContract (Ecan g).toExtMetric (Dcomp g).toExtMetric
                (S20.discount p.ξ.1 f.1 ∘ (s20chAff (s20i2_pos64 j) z).symm)
                (f.1 ∘ (s20chAff (s20i2_pos64 j) z).symm)
                (s20chAff (s20i2_pos64 j) z '' s20chU p.d)
                (s20chAff (s20i2_pos64 j) z '' s20W p.d) c₁
                (s21Unit p ((64 : ℝ) ^ j) z g * b) (s21Unit p ((64 : ℝ) ^ j) z g * ε) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨gain, c₀, hgain, hc₀, hall⟩ := s20_prop1342_atLabels_local_ofCatalog p hE hD H hpr
  refine ⟨gain, c₀, hgain, hc₀, fun ε hε => ?_⟩
  obtain ⟨profiles, b, hb, hplat, hlab⟩ := hall ε hε
  choose Ev hnull hprob' hloc hworks using fun (z : Space p.d) (j : ℤ) =>
    hlab z ((64 : ℝ) ^ j) (s20i2_pos64 j)
  have hprtop : pr ≠ ⊤ := ne_top_of_lt hpr
  have hprr : pr.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hprtop ENNReal.one_ne_top).mpr hpr
    simpa using this
  refine ⟨profiles, b, hb, s20i1_plateau_cubical hplat, Ev, ⟨by linarith, ?_, ?_⟩, hworks⟩
  · intro j z _
    obtain ⟨L, hL, hLeq⟩ := hloc z j
    refine ⟨Lᶜ, ?_, hLeq.compl⟩
    exact @MeasurableSet.compl _ _
      (restrictionSigma (id : Distribution p.d → Distribution p.d)
        (t21r5w2VB p.d 5 z ((64 : ℝ) ^ j) : Set (Space p.d))) hL
  · intro j z _
    change normLGFLaw p.d (Ev z j)ᶜ ≤ ENNReal.ofReal (1 - pr.toReal)
    rw [prob_compl_eq_one_sub₀ (hnull z j)]
    calc 1 - normLGFLaw p.d (Ev z j) ≤ 1 - pr := tsub_le_tsub_left (hprob' z j).le 1
      _ = ENNReal.ofReal (1 - pr.toReal) := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hprtop]

end PositiveQMetric

#print axioms PositiveQMetric.S20I2LocalOn.nullMeasurableSet
#print axioms PositiveQMetric.S20I2LocalOn.mono
#print axioms PositiveQMetric.s20i2_cubicalRadius_smul
#print axioms PositiveQMetric.s20i2_affine_image_V0
#print axioms PositiveQMetric.s20i2_norm_preimage_local
#print axioms PositiveQMetric.s20i2_normalized_local
#print axioms PositiveQMetric.s20_prop1342_atLabels_local_ofCatalog
#print axioms PositiveQMetric.s20_prop1342_atLabels_localClause_ofCatalog
