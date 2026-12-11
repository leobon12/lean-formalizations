import PositiveQMetric.Prelim.E24DenseEvery
import PositiveQMetric.Prelim.E24MixedDensity
import PositiveQMetric.Prelim.E24CappedLabels
import PositiveQMetric.S14.BridgedRational

/-!
# E-24: Lemma 2.9's mixed-success density for a pair of rules (Lemma 2.3 route)

`I11DensityInput p D E cD cE` (IF-11, `Interfaces/I11Close4.lean`) is S14's
`AnnularMixedDensityInput` at the pinned law for the pair `(D, E)`, the last premise of
`i11_profileDense_of_split`. For rules (functions of the field) the mixed-success event of
an annulus is a normalized local test: it is invariant under adding a constant to the field
(both metrics scale by the same factor) and is determined inside the working annulus. By
§13 consequence 4 ("after field determination … by the Gaussian annular block inequality")
the every-point density follows from Lemma 2.3 (`e24_everyPoint_density_of_local`) and the
marginal bound of SV-14.14 on rational centres and dyadic radii (PR-SV-14's
`FullMixedEventBoundOn S14.RatDyadic`). No white-noise coupling is used, so INDEP-1's
finding F9 (the coupling carries one canonical metric) does not arise, and no coarse-field
input is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Named input (locality of mixed success).** For all coefficients `ε, A`, centre `z` and
level `m`, the failure of mixed success (seed range `3`) of the pair at `(z, 2^{-m})` is a.e.
equal to an event measurable for the field restricted to the Euclidean annulus
`ann z (a 2^{-m}) (b 2^{-m})` modulo constants. Producer: SV-14.15–16 locality of the success
event (`constrained_code_determinedBy_localBlock`, `allArm_success_local_version`: arms in the
test band, connectors in the working annulus `{r/2 < ρ < 3r}`), §12's local intrinsic rule /
Proposition 13.10 for each rule (as in `S15.normalized_local_code`), and Weyl invariance under
constants. -/
def E24MixedSuccessLocalInput (p : Parameters) (D E : Rule p) (a b : ℝ) : Prop :=
  ∀ (ε A : ℝ) (z : Fin p.d → ℝ) (m : ℕ), ∃ F : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.ann (WithLp.toLp 2 z) (a * (2⁻¹ : ℝ) ^ m) (b * (2⁻¹ : ℝ) ^ m))] F ∧
    {h | ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z ((2⁻¹ : ℝ) ^ m)} =ᵐ[i11Law p] F

/-- **`I11DensityInput` for one ordered pair**, from SV-14.14's event bound on rational
centres and dyadic radii and the locality of mixed success. -/
theorem e24_i11DensityInput_of_local (p : Parameters) {D E : Rule p} {cD cE : ℝ → ℝ}
    (hfull : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (D h)) (fun h => S14.LSCMetric.toFin (E h))
      (fun r => cE r / cD r))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hloc : E24MixedSuccessLocalInput p D E a b) :
    I11DensityInput p D E cD cE := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨L, hL, hdens⟩ := e24_everyPoint_density_of_local hd ha hab
  refine ⟨L, 1 / 2, hL, by norm_num, by norm_num, fun ε hε q hq => ?_⟩
  obtain ⟨p₀, hp₀, -, hdq⟩ := hdens q hq
  obtain ⟨K, hK, hev⟩ := hfull ε p₀ hε hp₀
  refine ⟨K, 3, hK, by norm_num, ?_⟩
  let bad : (Fin p.d → ℝ) → ℕ → Set (Distribution p.d) := fun z m =>
    {h | ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric ε (K * S14.dyadicProfileRatio cD cE m) 3 z
      ((2⁻¹ : ℝ) ^ m)}
  have hmarg : ∀ (z : Fin p.d → ℝ) (m : ℕ), (∀ i, ∃ r : ℚ, z i = (r : ℝ)) →
      i11Law p (bad z m) ≤ ENNReal.ofReal p₀ := by
    intro z m hz
    obtain ⟨event, hev1, hev2⟩ := hev z ((2⁻¹ : ℝ) ^ m) ⟨hz, m, by rw [one_div]⟩
      (by positivity)
    refine (measure_mono ?_).trans hev1
    intro h hh hmem
    apply hh
    have hs := hev2 h hmem
    have e := e24_profileRatio_dyadic cD cE m
    simp only at e hs
    rwa [e] at hs
  have hae := hdq (i11Law p) id (i11_isNormalizedLGF_id p).1 bad
    (fun z m => hloc ε _ z m) hmarg
  filter_upwards [hae] with h hh
  intro R
  filter_upwards [hh R] with s hs x hx
  obtain ⟨z, -, hz, hcount⟩ := hs x hx
  refine ⟨z, hz, hcount.trans (Nat.cast_le.2 (Finset.card_le_card ?_))⟩
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  simpa [bad] using hi

/-- Mixed success is monotone in both coefficients (through `ofReal`). -/
theorem e24_mixedSuccess_mono {d : ℕ} {D E : ExtMetric (Fin d → ℝ)} {ε ε' A A' C : ℝ}
    {z : Fin d → ℝ} {r : ℝ} (h : S14.MixedSuccess D E ε A C z r)
    (hε : ENNReal.ofReal ε ≤ ENNReal.ofReal ε') (hA : ENNReal.ofReal A ≤ ENNReal.ofReal A') :
    S14.MixedSuccess D E ε' A' C z r := by
  refine ⟨fun AD AE => ?_, fun AD => ?_⟩
  · obtain ⟨u, hu, v, hv, hc⟩ := h.1 AD AE
    exact ⟨u, hu, v, hv, hc.mono_cost (add_le_add (mul_le_mul' hε le_rfl) (mul_le_mul' hA le_rfl))⟩
  · obtain ⟨q, hq, hqz, u, hu, hc⟩ := h.2 AD
    exact ⟨q, hq, hqz, u, hu, hc.mono_cost (mul_le_mul' hA le_rfl)⟩

theorem e24_ofReal_half_le (x : ℝ) : ENNReal.ofReal (x / 2) ≤ ENNReal.ofReal x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_of_nonpos (by linarith)]
  · exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Named input, sandwich form (locality of a mixed-success test).** For all coefficients,
centre and level there is a local test `F`, measurable for the field restricted to
`ann z (a 2^{-m}) (b 2^{-m})` modulo constants, sandwiched between the literal failure events
at `(ε, A)` and at `(ε/2, A/2)`. This is the paper's device (Proposition 13.8's proof, text lines
3189–3212: intrinsic tests "with slightly smaller constants imply actual paths"). It is weaker
than `E24MixedSuccessLocalInput`, whose literal event need not be measurable (INDEP-1's
finding F1). -/
def E24MixedSuccessLocalTestInput (p : Parameters) (D E : Rule p) (a b : ℝ) : Prop :=
  ∀ (ε A : ℝ) (z : Fin p.d → ℝ) (m : ℕ), ∃ F : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (HigherDimLQGMetric.ann (WithLp.toLp 2 z) (a * (2⁻¹ : ℝ) ^ m) (b * (2⁻¹ : ℝ) ^ m))] F ∧
    (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z ((2⁻¹ : ℝ) ^ m) → h ∈ F) ∧
    (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (A / 2) 3 z ((2⁻¹ : ℝ) ^ m))

/-- The exact locality input implies the sandwich form. -/
theorem e24_mixedSuccessLocalTest_of_local {p : Parameters} {D E : Rule p} {a b : ℝ}
    (h : E24MixedSuccessLocalInput p D E a b) : E24MixedSuccessLocalTestInput p D E a b := by
  intro ε A z m
  obtain ⟨F, hF, he⟩ := h ε A z m
  refine ⟨F, hF, ?_, ?_⟩
  · filter_upwards [he] with g hg hns
    have : g ∈ {h | ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z ((2⁻¹ : ℝ) ^ m)} := hns
    rwa [show (g ∈ {h | ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z ((2⁻¹ : ℝ) ^ m)}) = (g ∈ F) from hg] at this
  · filter_upwards [he] with g hg hgF hms
    have hmem : g ∈ F := hgF
    rw [← show (g ∈ {h | ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
      (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z ((2⁻¹ : ℝ) ^ m)}) = (g ∈ F) from hg] at hmem
    exact hmem (e24_mixedSuccess_mono hms (e24_ofReal_half_le ε) (e24_ofReal_half_le A))

/-- **`I11DensityInput` for one ordered pair from the sandwich-form locality.** -/
theorem e24_i11DensityInput_of_localTest (p : Parameters) {D E : Rule p} {cD cE : ℝ → ℝ}
    (hfull : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (D h)) (fun h => S14.LSCMetric.toFin (E h))
      (fun r => cE r / cD r))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (htest : E24MixedSuccessLocalTestInput p D E a b) :
    I11DensityInput p D E cD cE := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨L, hL, hdens⟩ := e24_everyPoint_density_of_local hd ha hab
  refine ⟨L, 1 / 2, hL, by norm_num, by norm_num, fun ε hε q hq => ?_⟩
  obtain ⟨p₀, hp₀, -, hdq⟩ := hdens q hq
  obtain ⟨K', hK', hev⟩ := hfull (ε / 2) p₀ (by positivity) hp₀
  refine ⟨2 * K', 3, by positivity, by norm_num, ?_⟩
  have hex : ∀ (z : Fin p.d → ℝ) (m : ℕ), ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (HigherDimLQGMetric.ann (WithLp.toLp 2 z) (a * (2⁻¹ : ℝ) ^ m) (b * (2⁻¹ : ℝ) ^ m))] F ∧
      (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε (2 * K' * S14.dyadicProfileRatio cD cE m) 3 z
        ((2⁻¹ : ℝ) ^ m) → h ∈ F) ∧
      (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (K' * S14.dyadicProfileRatio cD cE m) 3 z
        ((2⁻¹ : ℝ) ^ m)) := by
    intro z m
    obtain ⟨F, hF, h1, h2⟩ := htest ε (2 * K' * S14.dyadicProfileRatio cD cE m) z m
    refine ⟨F, hF, h1, ?_⟩
    have e : 2 * K' * S14.dyadicProfileRatio cD cE m / 2 = K' * S14.dyadicProfileRatio cD cE m := by
      ring
    rw [e] at h2
    exact h2
  choose F hFm hF1 hF2 using hex
  have hmarg : ∀ (z : Fin p.d → ℝ) (m : ℕ), (∀ i, ∃ r : ℚ, z i = (r : ℝ)) →
      i11Law p (F z m) ≤ ENNReal.ofReal p₀ := by
    intro z m hz
    obtain ⟨event, hev1, hev2⟩ := hev z ((2⁻¹ : ℝ) ^ m) ⟨hz, m, by rw [one_div]⟩ (by positivity)
    refine (measure_mono_ae ?_).trans hev1
    filter_upwards [hF2 z m] with h hh hmem hevent
    apply hh hmem
    have hs := hev2 h hevent
    have e := e24_profileRatio_dyadic cD cE m
    simp only at e hs
    rwa [e] at hs
  have hae := hdq (i11Law p) id (i11_isNormalizedLGF_id p).1 F
    (fun z m => ⟨F z m, hFm z m, Filter.EventuallyEq.rfl⟩) hmarg
  have hall : ∀ᵐ h ∂i11Law p, ∀ (zq : Fin p.d → ℚ) (m : ℕ),
      ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε (2 * K' * S14.dyadicProfileRatio cD cE m) 3
        (fun i => (zq i : ℝ)) ((2⁻¹ : ℝ) ^ m) → h ∈ F (fun i => (zq i : ℝ)) m :=
    ae_all_iff.2 fun zq => ae_all_iff.2 fun m => hF1 _ m
  filter_upwards [hae, hall] with h hh hh'
  intro R
  filter_upwards [hh R] with s hs x hx
  obtain ⟨z, hzq, hz, hcount⟩ := hs x hx
  choose zq hzq' using hzq
  have hzeq : z = fun i => (zq i : ℝ) := funext hzq'
  refine ⟨z, hz, hcount.trans (Nat.cast_le.2 (Finset.card_le_card ?_))⟩
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hns
  apply hi
  have := hh' zq (s + L * i.val)
  rw [← hzeq] at this
  exact this hns

/-- **Both orders of `I11DensityInput`** for a pair of rules. -/
theorem e24_i11DensityInput_both (p : Parameters) {D E : Rule p} {cD cE : ℝ → ℝ}
    (hfullDE : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (D h)) (fun h => S14.LSCMetric.toFin (E h))
      (fun r => cE r / cD r))
    (hfullED : S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
      (fun h => S14.LSCMetric.toFin (E h)) (fun h => S14.LSCMetric.toFin (D h))
      (fun r => cD r / cE r))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hlocDE : E24MixedSuccessLocalTestInput p D E a b)
    (hlocED : E24MixedSuccessLocalTestInput p E D a b) :
    I11DensityInput p D E cD cE ∧ I11DensityInput p E D cE cD :=
  ⟨e24_i11DensityInput_of_localTest p hfullDE ha hab hlocDE,
    e24_i11DensityInput_of_localTest p hfullED ha hab hlocED⟩

/-- **IF-11's Lemma 2.9 premises for one canonical pair, both orders, in one statement.**
From SV-14.14's event bound on rational annuli (both orders), the locality of mixed success
and of the capped-witness/lower-crossing events (both orders), the bundle's profile data and
XFER-1's bundle: the two `I11DensityInput`s, and the dense label input of Lemma 13.29 in both
orders for every `aH ≤ aH₀`, `p* ≤ p₀`, comparison constant and cap. -/
theorem e24_i11_pair_lemma29_inputs (p : Parameters) (H : XferS11Inputs p)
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
    I11DensityInput p D E cD cE ∧ I11DensityInput p E D cE cD ∧
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar C₀ AH : ℝ, 0 < aH → aH ≤ aH₀ →
      pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c)
        C₀ aH AH pStar ∧
      E24DenseLabelConcentrationInput (i11Law p) (i11Metric E) (i11Metric D) (i11RawUnit p c)
        C₀ aH AH pStar := by
  obtain ⟨hdDE, hdED⟩ := e24_i11DensityInput_both p hfullDE hfullED ha hab hmixDE hmixED
  exact ⟨hdDE, hdED, e24_i11_denseLabels_both p H est hD hDpre hE hEpre hc0 hprof hcD hcE
    hdDE hdED ha' hab' hlabDE hlabED⟩

end PositiveQMetric
