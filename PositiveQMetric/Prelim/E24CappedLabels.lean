import PositiveQMetric.S18.AssemblyCappedTranslation
import PositiveQMetric.Interfaces.I11Close4
import PositiveQMetric.Prelim.E24DenseLabels
import PositiveQMetric.Prelim.E24DenseLabelsS18

/-!
# E-24: Lemma 2.9's label input for Lemma 13.29's capped-witness labels, canonical pairs

The local labels of Lemma 13.29 (`LocalLabel`: no capped witness at threshold `c` and the
middle-shell lower crossing `≥ aH s_r(z)` at a site `z` within `r/2`) for a pair of canonical
rules `(A, B)` at the pinned law, with the raw unit `s_r(z) = c_r e^{ξ h_r(z)}`.

Route (§13 consequence 4, paper text lines 2773–2778: "After field determination it applies
to arbitrary normalized local tests by the Gaussian annular block inequality"): the rules are
functions of the field, so the label events are normalized local tests of the field. With
`e24_dense_label_concentration` (Lemma 2.3 + residue colours + grid union bound) the label
input holds once

* each label failure event is a.e. measurable for the field restricted to an annulus modulo
  constants (named inputs `E24CappedEventLocalInput`, `E24CrossingEventLocalInput`; producers:
  §12's local intrinsic rule / Proposition 13.10 with Appendix A.2/A.8, as in
  `S15.normalized_local_code`);
* the marginal failure is small at every centre: capped events by TRANS-1's translation law
  (`s18_cappedEvent_translate_eq`), crossing events by the translation proved here
  (`e24_crossingEvent_translate_eq`) and SV-13.3's radius-uniform quantile (IF-11 round 3).

No white-noise coupling is used: INDEP-1's finding F9 (one canonical metric on the coupling)
does not arise. The result is the **dense** form `E24DenseLabelConcentrationInput` (level sets
of density `> 1/4` in the window), which is what the consumer uses
(`e24_capped_density_of_dense`); see the report for why the all-`J` form is too strong.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- The lower middle-crossing failure event of `A` at centre `w`, radius `R`, threshold `m`
times the raw unit `c_R e^{ξ h_R(w)}`. -/
def e24CrossingEvent (p : Parameters) (A : Rule p) (c : ℝ → ℝ) (w : Space p.d) (R m : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ MiddleShellLowerCrossing (i11Metric A h) w R (m * i11RawUnit p c R w h)}

/-- **One translation step for crossing events** (canonical rule, `R > 0`). -/
theorem e24_crossingEvent_le (p : Parameters) {A : Rule p} (hA : Canonical p A) (c : ℝ → ℝ)
    {w w' v : Space p.d} (hw : w' + v = w) {R : ℝ} (hR : 0 < R) (m : ℝ) :
    i11Law p (e24CrossingEvent p A c w R m) ≤ i11Law p (e24CrossingEvent p A c w' R m) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ e24CrossingEvent p A c w R m →
      h ∈ tlShift v ⁻¹' e24CrossingEvent p A c w' R m := by
    filter_upwards [tl_canonical_shift p hA v, tl_ae_sphereAvg_shift p v w hR] with h hAh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c R w h = l * i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    simp only [e24CrossingEvent, mem_preimage, mem_ofPred_eq] at hW ⊢
    intro hcross
    apply hW
    intro x y hx hy
    have hx' : cubicalRadius ((x - v) - w') = R := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hx
    have hy' : cubicalRadius ((y - v) - w') = 2 * R := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hy
    have h1 := hcross (x - v) (y - v) hx' hy'
    have hAxy := hAh (x - v) (y - v)
    rw [sub_add_cancel, sub_add_cancel] at hAxy
    change ENNReal.ofReal (m * i11RawUnit p c R w h) ≤ A h (x, y)
    rw [hAxy, hunit, show m * (l * i11RawUnit p c R w' (tlShift v h)) =
      l * (m * i11RawUnit p c R w' (tlShift v h)) by ring, ENNReal.ofReal_mul hl0.le]
    gcongr
    exact h1
  calc i11Law p (e24CrossingEvent p A c w R m)
      ≤ i11Law p (tlShift v ⁻¹' e24CrossingEvent p A c w' R m) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (e24CrossingEvent p A c w' R m) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (e24CrossingEvent p A c w' R m) := by rw [tl_map_shift p v]

/-- **The translation law for crossing events at every centre.** -/
theorem e24_crossingEvent_translate_eq (p : Parameters) {A : Rule p} (hA : Canonical p A)
    (c : ℝ → ℝ) (z : Space p.d) {R : ℝ} (hR : 0 < R) (m : ℝ) :
    i11Law p (e24CrossingEvent p A c z R m) = i11Law p (e24CrossingEvent p A c 0 R m) :=
  le_antisymm (e24_crossingEvent_le p hA c (zero_add z) hR m)
    (e24_crossingEvent_le p hA c (add_neg_cancel z) hR m)

/-- A smaller crossing threshold gives a smaller failure event (nonnegative profile). -/
theorem e24_crossingEvent_mono (p : Parameters) (A : Rule p) {c : ℝ → ℝ}
    (hc : ∀ r, 0 ≤ c r) (w : Space p.d) (R : ℝ) {m m' : ℝ} (hmm : m ≤ m') :
    e24CrossingEvent p A c w R m ⊆ e24CrossingEvent p A c w R m' := by
  intro h hh hcross
  apply hh
  intro x y hx hy
  have hu : 0 ≤ i11RawUnit p c R w h :=
    mul_nonneg (hc R) (Real.exp_pos _).le
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmm hu)).trans (hcross x y hx hy)

/-- **SV-13.3's quantile transfers along an upper comparison `A' ≤ K A`**: a lower crossing
quantile for `A'` gives one for `A` (threshold divided by `K`). -/
theorem e24_middleCrossing_of_upper {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A A' : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ}
    {K : ℝ} (hK : 0 < K) (hup : ∀ᵐ ω ∂P, ∀ x y, A' ω (x, y) ≤ ENNReal.ofReal K * A ω (x, y))
    (hq : S18MiddleCrossingQuantileInput P A' s) : S18MiddleCrossingQuantileInput P A s := by
  intro q hq0
  obtain ⟨a, ha, hR⟩ := hq q hq0
  refine ⟨a / K, by positivity, fun R hR' => ?_⟩
  refine (measure_mono_ae ?_).trans (hR R hR')
  filter_upwards [hup] with ω hω hbad hcross
  apply hbad
  intro x y hx hy
  have h1 := (hcross x y hx hy).trans (hω x y)
  have hK0 : ENNReal.ofReal K ≠ 0 := by simpa using hK
  rw [← ENNReal.mul_le_mul_iff_right hK0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hK.le]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  field_simp

/-- **Named input (locality of the capped-witness event).** For every threshold `cc`, cap
`AH`, centre `z` and level `j`, the capped-witness event of `(A,B)` at `(z, 64^j)` in the raw
unit is a.e. equal to an event measurable for the field restricted to
`ann z (a 64^j) (b 64^j)` modulo constants. Producer: Proposition 13.10 / §12's local intrinsic
rule (as in `S15.normalized_local_code`) with Appendix A.2/A.8 measurability ("the 'no
capped witness' event is the complement of a Borel curve-code projection, so belongs to the
completed local field sigma algebra", SV-18.5) and the Weyl invariance under constants. -/
def E24CappedEventLocalInput (p : Parameters) (A B : Rule p) (c : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ (cc AH : ℝ) (z : Space p.d) (j : ℤ), ∃ F : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
    s18CappedEvent p A B c z ((64 : ℝ) ^ j) cc AH =ᵐ[i11Law p] F

/-- **Named input (locality of the lower-crossing event).** Same form for the middle-shell
lower crossing failure of `A` at `(z, 64^j)` with threshold `m` times the raw unit. Producer:
as above (the crossing of a closed shell by a length metric equals its internal crossing,
Lemma 13.1's locality). -/
def E24CrossingEventLocalInput (p : Parameters) (A : Rule p) (c : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ (m : ℝ) (z : Space p.d) (j : ℤ), ∃ F : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
    e24CrossingEvent p A c z ((64 : ℝ) ^ j) m =ᵐ[i11Law p] F

/-- The two locality inputs together, for the ordered pair `(A, B)`. -/
def E24CappedLabelLocalityInput (p : Parameters) (A B : Rule p) (c : ℝ → ℝ) (a b : ℝ) : Prop :=
  E24CappedEventLocalInput p A B c a b ∧ E24CrossingEventLocalInput p A c a b

/-- **Lemma 2.9's label input (dense form) for one ordered canonical pair.** Given the
locality of the label events and SV-13.3's quantile for `A` in the unit `c`, there are
`aH₀, p₀ > 0` such that the input holds for every crossing constant `aH ∈ (0, aH₀]`, every
`p* ≤ p₀`, every comparison constant `C₀` and every cap `AH`. -/
theorem e24_denseLabels_of_locality (p : Parameters) {A B : Rule p} (hA : Canonical p A)
    (hB : Canonical p B) {c : ℝ → ℝ} (hc : ∀ r, 0 ≤ c r) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hloc : E24CappedLabelLocalityInput p A B c a b)
    (hcross : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric A) (i11RawUnit p c)) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric A) (i11Metric B) (i11RawUnit p c)
        C₀ aH AH pStar := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨q₀, hq₀, -, Cc, -, hconc⟩ := e24_dense_label_concentration hd ha hab
  obtain ⟨aH₀, haH₀, hcr⟩ := hcross (4 * q₀) (by positivity)
  refine ⟨aH₀, q₀ / 2, haH₀, by positivity, fun aH pStar C₀ AH _ haHle hpS => ?_⟩
  intro cc _ _
  refine ⟨Cc, 1, one_pos, fun R hR ε hε hε64 J hJW hJcard hJbad => ?_⟩
  let bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    s18CappedEvent p A B c z ((64 : ℝ) ^ j) cc AH ∪ e24CrossingEvent p A c z ((64 : ℝ) ^ j) aH
  have hlocbad : ∀ z j, ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j))] F ∧
      bad z j =ᵐ[i11Law p] F := by
    intro z j
    obtain ⟨F₁, hF₁, he₁⟩ := hloc.1 cc AH z j
    obtain ⟨F₂, hF₂, he₂⟩ := hloc.2 aH z j
    exact ⟨F₁ ∪ F₂, hF₁.union hF₂, he₁.union he₂⟩
  have hmarg : ∀ z, ∀ j ∈ J, i11Law p (bad z j) ≤ ENNReal.ofReal q₀ := by
    intro z j hj
    have h64 : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have hcap : i11Law p (s18CappedEvent p A B c 0 ((64 : ℝ) ^ j) cc AH) ≤
        ENNReal.ofReal (q₀ / 2) :=
      (hJbad j hj).le.trans (ENNReal.ofReal_le_ofReal hpS)
    have hcr0 : i11Law p (e24CrossingEvent p A c 0 ((64 : ℝ) ^ j) aH) ≤
        ENNReal.ofReal (q₀ / 2) := by
      refine (measure_mono (e24_crossingEvent_mono p A hc 0 _ haHle)).trans ?_
      refine (hcr _ h64).trans (le_of_eq ?_)
      congr 1
      ring
    calc i11Law p (bad z j)
        ≤ i11Law p (s18CappedEvent p A B c z ((64 : ℝ) ^ j) cc AH) +
            i11Law p (e24CrossingEvent p A c z ((64 : ℝ) ^ j) aH) := measure_union_le _ _
      _ = i11Law p (s18CappedEvent p A B c 0 ((64 : ℝ) ^ j) cc AH) +
            i11Law p (e24CrossingEvent p A c 0 ((64 : ℝ) ^ j) aH) := by
          rw [s18_cappedEvent_translate_eq p hA hB c z h64 cc AH,
            e24_crossingEvent_translate_eq p hA c z h64 aH]
      _ ≤ ENNReal.ofReal (q₀ / 2) + ENNReal.ofReal (q₀ / 2) := add_le_add hcap hcr0
      _ = ENNReal.ofReal q₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hmain := hconc (i11Law p) id (i11_isNormalizedLGF_id p).1 bad hlocbad R hR ε hε hε64
    J hJW hJcard hmarg
  refine (measure_mono ?_).trans (hmain.trans (le_of_eq ?_))
  · intro h hh hall
    apply hh
    intro x hx
    refine (hall x hx).trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_ ?_))
    · intro j hj
      obtain ⟨hjJ, z, hz, hzb⟩ := hj
      refine ⟨hjJ, z, hz, ?_, ?_⟩
      · exact fun hw => hzb (Or.inl hw)
      · by_contra hnc
        exact hzb (Or.inr hnc)
    · exact ((HigherDimLQGMetric.s4c_scaleWin_finite hε hR).subset hJW).subset fun j hj => hj.1
  · congr 1
    ring_nf

/-- **Both orders of the I11 bundle's label input, in dense form.** For a canonical
`PreStrong` pair with the bundle's own data (common profile `c` a rescaling profile of `E`,
the two `I11DensityInput`s that give Corollary 13.9's comparison), the dense label input
holds in both orders for all sufficiently small `aH` and `p*`, every comparison constant and
every cap, given the locality inputs. SV-13.3's quantile: for `E` from IF-11 round 3
(`i11_middleCrossing_of_profile`); for `D` by transfer along Corollary 13.9's upper
comparison `E ≤ C D` (`e24_middleCrossing_of_upper`). -/
theorem e24_i11_denseLabels_both (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D)
    (hE : Canonical p E) (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r)
    (hprof : I11RescalingProfile p E c) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hcE : ∀ r, 0 < r → 0 < cE r) (hdDE : I11DensityInput p D E cD cE)
    (hdED : I11DensityInput p E D cE cD) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hlocDE : E24CappedLabelLocalityInput p D E c a b)
    (hlocED : E24CappedLabelLocalityInput p E D c a b) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
        C₀ aH AH pStar ∧
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric E) (i11Metric D) (i11RawUnit p c)
        C₀ aH AH pStar := by
  have hcrossE : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric E) (i11RawUnit p c) :=
    i11_middleCrossing_of_profile H hprof
  have hDE := i11_profileDense_of_split H hD hDpre hE hEpre (i11_denseSplit_of_density H est hD hE hdDE)
  have hED := i11_profileDense_of_split H hE hEpre hD hDpre (i11_denseSplit_of_density H est hE hD hdED)
  obtain ⟨C, hC, -, hup, -⟩ := i11_comparison hcD hcE hDE hED
    (i11_pointFiniteness_of_xfer H hD) (i11_pointFiniteness_of_xfer H hE)
  have hcrossD : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric D) (i11RawUnit p c) :=
    e24_middleCrossing_of_upper hC hup.2 hcrossE
  obtain ⟨a₁, p₁, ha₁, hp₁, h₁⟩ := e24_denseLabels_of_locality p hD hE hc0 ha hab hlocDE hcrossD
  obtain ⟨a₂, p₂, ha₂, hp₂, h₂⟩ := e24_denseLabels_of_locality p hE hD hc0 ha hab hlocED hcrossE
  refine ⟨min a₁ a₂, min p₁ p₂, lt_min ha₁ ha₂, lt_min hp₁ hp₂,
    fun aH pStar C₀ AH haH haHle hpS => ⟨?_, ?_⟩⟩
  · exact h₁ aH pStar C₀ AH haH (haHle.trans (min_le_left _ _)) (hpS.trans (min_le_left _ _))
  · exact h₂ aH pStar C₀ AH haH (haHle.trans (min_le_right _ _)) (hpS.trans (min_le_right _ _))

end PositiveQMetric
