import PositiveQMetric.S18.ForwardAssembly
import PositiveQMetric.Prelim.E24I11Density

/-!
# E-24: IF-11's canonical rigidity with Lemma 2.9's label input in dense form

Finding F1 of E-24's continuation 3: `S18LocalLabelConcentrationInput` (all level sets `J`)
is stronger than Lemma 2.9 and its only consumer, `capped_density_of_buffered`, uses it on
level sets of density `> 1/4`. This file threads the dense form
(`E24DenseLabelConcentrationInput`) through the whole chain:

* `e24_s18_forward_scalar_unique_dense`: S18's forward assembly with the dense input;
* `E24I11PairInputsDense`, `e24_i11_pair_scalar_dense`: IF-11's base pair inputs and
  Proposition 13.31 for a canonical pair, dense form;
* `E24I11Close4PairInputsDense`, `E24I11Close4InputsDense`: IF-11's round-4 bundle
  (`I11Close4PairInputs`) with the two label conjuncts in dense form;
* `e24_i11_pairInputsDense_of_close4`: the composite of IF-11's conversions
  (Close4 → Close3Split → Close3 → Close2 → Close → base), calling the same discharge lemmas;
* **`e24_i11_holds_close4_dense`**: `CanonicalRigidityStatement` from the dense bundle, with
  the same global hypotheses as `i11_holds_close4`;
* `e24_i11_close4PairInputsDense_of_named`: the dense bundle's density and label conjuncts
  from E-24's named locality inputs and SV-14.14's event bound (`e24_i11_pair_lemma29_inputs`),
  for every span/scene input at small enough parameters.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- `s18_forward_scalar_unique` (S18/ForwardAssembly.lean) with Lemma 2.9's label input in
its **dense** form (`E24DenseLabelConcentrationInput`, finding F1 of E-24's continuation 3);
the proof is the original with `capped_density_of_buffered` replaced by
`e24_capped_density_of_dense`. Proposition 13.31 (scalar identity on all pairs and under
every continuous perturbation), assembled from SV-18.2/.5/.6/.13 and the backward
prover's SV-18.24/.25. Conditional on the other-part inputs and on the SV-18.23
suppression `hsuppression`. -/
theorem e24_s18_forward_scalar_unique_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d)) (ξ : ℝ)
    (hs0 : ∀ r z ω, 0 ≤ s r z ω) (hspos : ∀ R z ω, 0 < R → 0 < s R z ω)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hgeoD : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (D ω))
    (hgeoE : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (E ω))
    (htransDE : S18BufferedTranslationInput P D E s)
    (htransED : S18BufferedTranslationInput P E D s)
    {aUp AUp pUp aRev ARev pRev : ℝ}
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hlabelUp : E24DenseLabelConcentrationInput P D E s (optUpper P D E) aUp AUp pUp)
    (hspanUp : S18SpanEnvelopeInput P D s AUp)
    (hlabelRev : E24DenseLabelConcentrationInput P E D s (optUpper P E D) aRev ARev pRev)
    (hspanRev : S18SpanEnvelopeInput P E s ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput P E s)
    (hoccRev : S18ParentOccupationInput P E s)
    (hsuppression : ∀ b₂ : ℝ, (optUpper P D E)⁻¹ < b₂ →
      ((optUpper P E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((optUpper P E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput P D E (fun R ω => s R 0 ω) (optUpper P D E)
        AUp pUp ARev pRev b₂)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨hC'pos, hbounds, hupDE, hupED⟩ := optimal_bounds_input hc₀ hlow hup hnd
  have hCpos : 0 < optUpper P D E :=
    lt_of_lt_of_le (inv_pos.mpr hC'pos) hbounds.2.1
  have hoptUp := optimal_buffered_witness P D E s hspos hgeoD htransDE
  have hoptRev : S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ := by
    rw [inv_inv]; exact optimal_buffered_witness P E D s hspos hgeoE htransED
  have hdenUp := e24_capped_density_of_dense P D E s hCpos haUp (lt_of_lt_of_le haUp haAUp)
    haAUp hs0 hupDE hlabelUp hspanUp
  have hdenRev : S18UniformCappedDensityInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ aRev ARev pRev := by
    rw [inv_inv]
    exact e24_capped_density_of_dense P E D s hC'pos haRev (lt_of_lt_of_le haRev haARev)
      haARev hs0 hupED hlabelRev hspanRev
  have hbufRev : S18CappedToBufferedInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ ARev pRev :=
    capped_to_buffered P E D s (lt_of_lt_of_le haRev haARev) hpRev hcrossRev hoccRev
  exact s18_scalar_unique_of_density_and_suppression P D E (fun R ω => s R 0 ω) Df Ef ξ
    hbounds haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev hdenUp hdenRev hbufRev
    hsuppression hDweyl hEweyl

open Assembly Interfaces

/-- IF-11's label input (`I11LabelConcentrationInput`) in dense form. -/
def E24I11DenseLabelInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (C₀ aH AH pStar : ℝ) :
    Prop :=
  E24DenseLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
    C₀ aH AH pStar

/-- `I11PairInputs` (IF-11's base per-pair inputs) with the two label conjuncts in dense
form. -/
def E24I11PairInputsDense (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ (∀ r, 0 < r → 0 < c r) ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    -- SV-14.19 (Corollary 13.9): SV-14.18 in both orders and Corollary 12.12
    I11ProfileDenseInput p D E cD cE ∧ I11ProfileDenseInput p E D cE cD ∧
    I11PointFinitenessInput p D ∧ I11PointFinitenessInput p E ∧
    -- SV-18.2: Proposition 12.7 geodesics and the joint translation law
    I11UnitSpeedGeodesicInput p D ∧ I11UnitSpeedGeodesicInput p E ∧
    I11BufferedTranslationInput p D E c ∧ I11BufferedTranslationInput p E D c ∧
    -- SV-18.5, both orders: Lemma 2.9 labels and Lemma 13.14 spans
    E24I11DenseLabelInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    E24I11DenseLabelInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    -- SV-18.6, reverse order: crossing quantile and occupation
    I11MiddleCrossingQuantileInput p E c ∧ I11ParentOccupationInput p E c ∧
    -- SV-18.23: its SV-18.3–SV-18.22 predecessors
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev

/-- `i11_pair_scalar` (Proposition 13.31, canonical part, for one canonical `PreStrong` pair)
from the dense base inputs. -/
theorem e24_i11_pair_scalar_dense (p : Parameters) {D E : Rule p} (hD : PreStrong p D)
    (hE : PreStrong p E) (hin : E24I11PairInputsDense p D E) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂i11Law p,
      (∀ x y, E h (x, y) = ENNReal.ofReal a * D h (x, y)) ∧
      ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d),
        E (HigherDimLQGMetric.addFun h f) (x, y) =
          ENNReal.ofReal a * D (HigherDimLQGMetric.addFun h f) (x, y) := by
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hcpos, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED, hfinD, hfinE,
    hgeoD, hgeoE, htransDE, htransED, hlabelUp, hspanUp, hlabelRev, hspanRev,
    hcrossRev, hoccRev, hpred⟩ := hin
  obtain ⟨C₀, hC₀, hlow, hup, hnd⟩ := i11_comparison hcD hcE hdenseDE hdenseED hfinD hfinE
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hspos : ∀ R z h, 0 < R → 0 < i11RawUnit p c R z h := fun R z h hR =>
    mul_pos (hcpos R hR) (Real.exp_pos _)
  have hsupp : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ →
      ((i11Upper p E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((i11Upper p E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput (i11Law p) (i11Metric D) (i11Metric E)
        (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp ARev pRev b₂ := by
    intro b₂ h1 h2 h3
    rw [inv_inv] at h2 h3
    obtain ⟨ι, β, L, hP⟩ := hpred b₂ h1 h2 h3
    exact s18_fixed_threshold_suppression_of_predecessors (i11_two_le_dim p) (i11Law p) id
      (i11_isNormalizedLGF_id p) ι β L (i11Metric D) (i11Metric E) _ hpUp hP
  exact e24_s18_forward_scalar_unique_dense (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
    _ _ p.ξ.1 hs0 hspos (inv_pos.mpr hC₀) hlow hup hnd hgeoD hgeoE htransDE htransED
    haUp haAUp hpUp haRev haARev hpRev hlabelUp hspanUp hlabelRev hspanRev
    hcrossRev hoccRev hsupp (i11_weyl hD) (i11_weyl hE)

/-- `I11Close4PairInputs` (IF-11's round-4 bundle) with the two label conjuncts in dense
form. Every other conjunct is unchanged. -/
def E24I11Close4PairInputsDense (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ I11RescalingProfile p E c ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    I11DensityInput p D E cD cE ∧ I11DensityInput p E D cE cD ∧
    E24I11DenseLabelInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    E24I11DenseLabelInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    I11SceneInputs p D E c AUp pUp ARev pRev

/-- The remaining per-pair inputs, for every pair of canonical `PreStrong` rules. -/
def E24I11Close4InputsDense (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    E24I11Close4PairInputsDense p D E

/-- **The composite of IF-11's conversions** Close4 → Close3Split → Close3 → Close2 → Close →
base, for the dense bundle. Each step calls the lemma IF-11's own conversion calls. -/
theorem e24_i11_pairInputsDense_of_close4 (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) (hU : I11UniformOccupationInput p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (hin : E24I11Close4PairInputsDense p D E) : E24I11PairInputsDense p D E := by
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdDE, hdED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, ⟨X, htransport⟩⟩ := hin
  have hdenseDE := i11_profileDense_of_split H hD hDpre hE hEpre
    (i11_denseSplit_of_density H est hD hE hdDE)
  have hdenseED := i11_profileDense_of_split H hE hEpre hD hDpre
    (i11_denseSplit_of_density H est hE hD hdED)
  have hC := i11_upper_pos H hD hE hcD hcE hdenseDE hdenseED
  obtain ⟨htransDE, htransED⟩ := tl_i11BufferedTranslationInput_both p hD hE c
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, fun r hr => (hprof r hr).1,
    hcD, hcE, haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED,
    i11_pointFiniteness_of_xfer H hD, i11_pointFiniteness_of_xfer H hE,
    i11_unitSpeedGeodesic_of_xfer H hD hDpre, i11_unitSpeedGeodesic_of_xfer H hE hEpre,
    htransDE, htransED, hlabelUp, hspanUp, hlabelRev, hspanRev,
    i11_middleCrossing_of_profile H hprof, i11_parentOccupation_of_profile hU hprof,
    i11_suppressionPredecessors_of_scenes_sw p D E c hc0 hC (haUp.trans_le haAUp) X htransport⟩

/-- **Assembly row I11 from the dense round-4 bundle.** Same global hypotheses as
`i11_holds_close4`; the per-pair inputs are `E24I11Close4InputsDense` (Lemma 2.9's labels in
dense form). The interface statement is unchanged. -/
theorem e24_i11_holds_close4_dense (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) (hU : I11UniformOccupationInput p)
    (hrest : E24I11Close4InputsDense p) : CanonicalRigidityStatement p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨a, ha, hae⟩ := e24_i11_pair_scalar_dense p hDpre hEpre
    (e24_i11_pairInputsDense_of_close4 p H est hU hD hDpre hE hEpre
      (hrest D E hD hDpre hE hEpre))
  exact ⟨a, ha, hae.mono fun _ hh => hh.1⟩

/-- **The dense bundle's per-pair inputs from E-24's named inputs.** The two
`I11DensityInput`s and the two dense label inputs come from `e24_i11_pair_lemma29_inputs`
(SV-14.14's event bound on rational annuli and the locality of the local tests). What is left
per pair is exactly IF-11's span and scene conjuncts, at any parameters with `aUp, aRev ≤ aH₀`
and `pUp, pRev ≤ p₀`. -/
theorem e24_i11_close4PairInputsDense_of_named (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r)
    (hprof : I11RescalingProfile p E c) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r)
    (hfullDE : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (D h)) (fun h => S14.LSCMetric.toFin (E h))
      (fun r => cE r / cD r))
    (hfullED : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (E h)) (fun h => S14.LSCMetric.toFin (D h))
      (fun r => cD r / cE r))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hmixDE : E24MixedSuccessLocalTestInput p D E a b)
    (hmixED : E24MixedSuccessLocalTestInput p E D a b)
    {a' b' : ℝ} (ha' : 0 < a') (hab' : a' < b')
    (hlabDE : E24CappedLabelLocalityInput p D E c a' b')
    (hlabED : E24CappedLabelLocalityInput p E D c a' b') :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aUp AUp pUp aRev ARev pRev : ℝ,
      0 < aUp → aUp ≤ aH₀ → aUp ≤ AUp → 0 < pUp → pUp ≤ pS₀ →
      0 < aRev → aRev ≤ aH₀ → aRev ≤ ARev → 0 < pRev → pRev ≤ pS₀ →
      I11SpanEnvelopeInput p D c AUp → I11SpanEnvelopeInput p E c ARev →
      I11SceneInputs p D E c AUp pUp ARev pRev →
      E24I11Close4PairInputsDense p D E := by
  obtain ⟨hdDE, hdED, aH₀, pS₀, haH₀, hpS₀, hlab⟩ := e24_i11_pair_lemma29_inputs p H est hD hDpre
    hE hEpre hc0 hprof hcD hcE hfullDE hfullED ha hab hmixDE hmixED ha' hab' hlabDE hlabED
  refine ⟨aH₀, pS₀, haH₀, hpS₀, fun aUp AUp pUp aRev ARev pRev haUp haUp₀ haAUp hpUp hpUp₀
    haRev haRev₀ haARev hpRev hpRev₀ hspanUp hspanRev hscene => ?_⟩
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hprof, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdDE, hdED,
    (hlab aUp pUp (i11Upper p D E) AUp haUp haUp₀ hpUp₀).1, hspanUp,
    (hlab aRev pRev (i11Upper p E D) ARev haRev haRev₀ hpRev₀).2, hspanRev, hscene⟩

end PositiveQMetric
