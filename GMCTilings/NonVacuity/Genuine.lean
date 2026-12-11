import GMCTilings.NonVacuity.Theorem11Hyps
import GMCTilings.Normalizer.Discharge
import GMCTilings.Clock.Revuz
import GMCTilings.Clock.Anchors
import GMCTilings.Skorokhod.Transfer

/-!
# Non-vacuity, part 3: the objects of the conclusion are genuine, not junk (worker GST-NV)

Under `Theorem11Hyps` (hence for the witnesses of `Theorem11Hyps.lean`):
* the normalizer `Z` is a genuine positive finite number, and the step time `c ε^ϑ = (2/Z) ε^ϑ` is positive for `ε > 0`
  (a junk `Z = ⊤` would give `Z.toReal = 0` and a frozen walk);
* the intensity `ε⁻¹ M_h` is σ-finite for every field, so `pppLaw` of it is the Poisson law, not the junk value `0`;
* almost surely, for each `ε > 0`: the nuclei are good, the walk law exists (`exists_isWalkLaw_proof`) and is unique, `walkTrajLaw` is
  that law (not the junk value `0`), `interpWalkLaw` is its push-forward by the measurable `interpPath` (not a Dirac junk value), and
  `π(o)/ν_h(P̄_o) ∈ (0,∞)`, so `ν_h ≠ 0`; the same holds simultaneously for all `ε = 1/(n+1)`, and some `ω` realizes it;
* almost surely, `M_h` and `ν_h` are the GMC limits, the LBM path map is a.e. measurable (so `lbmLaw ν_h` is a genuine push-forward),
  and the clock is continuous, strictly increasing, starts at `0` and tends to `∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.NV

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ} {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
  {pts : ℝ → Ω → Config (Euc d)}

/-! ### The normalizer and the step time -/

/-- Clause (a) holds for the witnesses: `0 < Z < ∞` (`Normalizer.normalizer_pos_finite'`). -/
theorem Theorem11Hyps.normalizer_pos_finite (H : Theorem11Hyps d γ Ω P h pts) :
    0 < normalizer d γ (P.map h) ∧ normalizer d γ (P.map h) < ⊤ := by
  have := H.prob
  exact Normalizer.normalizer_pos_finite' H.inRange H.cone

/-- `Z.toReal` is a positive real (not the junk `0` of `⊤.toReal`). -/
theorem Theorem11Hyps.normalizer_toReal_pos (H : Theorem11Hyps d γ Ω P h pts) :
    0 < (normalizer d γ (P.map h)).toReal :=
  ENNReal.toReal_pos H.normalizer_pos_finite.1.ne' H.normalizer_pos_finite.2.ne

/-- The step time `c_{d,γ} ε^ϑ` is positive for `ε > 0`. -/
theorem Theorem11Hyps.stepTime_pos (H : Theorem11Hyps d γ Ω P h pts) {ε : ℝ} (hε : 0 < ε) :
    0 < stepTime d γ (normalizer d γ (P.map h)) ε := by
  unfold stepTime
  rw [Real.toNNReal_pos]
  exact mul_pos (div_pos two_pos H.normalizer_toReal_pos) (Real.rpow_pos_of_pos hε _)

/-! ### The intensity and the Poisson law -/

/-- `ε⁻¹ M_f` is σ-finite for every field `f`. -/
theorem sigmaFinite_poissonIntensity (γ ε : ℝ) (f : DistRd d) : SigmaFinite (poissonIntensity γ ε f) := by
  have := Spec.sigmaFinite_gmc γ f
  unfold poissonIntensity
  rw [← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  exact SMul.sigmaFinite (μ := (gmc γ f : Measure (Euc d))) _

/-- `pppLaw (ε⁻¹ M_f)` is the Poisson law of intensity `ε⁻¹ M_f` (not the junk value `0`), for every field `f`. -/
theorem isPoissonLaw_pppLaw_poissonIntensity (γ ε : ℝ) (f : DistRd d) :
    IsPoissonLaw (poissonIntensity γ ε f) (pppLaw (poissonIntensity γ ε f)) := by
  have := sigmaFinite_poissonIntensity γ ε f
  exact Poisson.isPoissonLaw_pppLaw _

/-- The constant `ε⁻¹` of the intensity is a genuine positive finite number for `ε > 0`. -/
theorem ofReal_inv_pos_ne_top {ε : ℝ} (hε : 0 < ε) : ENNReal.ofReal ε⁻¹ ≠ 0 ∧ ENNReal.ofReal ε⁻¹ ≠ ⊤ :=
  ⟨by simpa using hε, ENNReal.ofReal_ne_top⟩

/-! ### The walk objects -/

/-- The walk objects on a nuclei set `S` are genuine, for the speed measure `ν`: `S` is countable and nonempty, the root is a nucleus,
a walk law from the root exists and is unique, `walkTrajLaw S` is it (a probability measure, not the junk `0`), `interpWalkLaw S t₀` is
its push-forward under `interpPath t₀` (`stepWalkLaw S t₀` under `stepPath t₀`; both maps are measurable, so these are genuine
push-forwards), and `π(o)/ν(P̄_o) ∈ (0,∞)`, so `ν ≠ 0`. -/
def GoodWalk (ν : Measure (Euc d)) (S : Set (Euc d)) : Prop :=
  S.Countable ∧ S.Nonempty ∧ rootNucleus S ∈ S ∧
    (∃ L, IsWalkLaw S (rootNucleus S) L) ∧
    (∀ L, IsWalkLaw S (rootNucleus S) L → walkTrajLaw S = L ∧
      ∀ t₀ : ℝ≥0, interpWalkLaw S t₀ = L.map (interpPath t₀) ∧ stepWalkLaw S t₀ = L.map (stepPath t₀)) ∧
    IsProbabilityMeasure (walkTrajLaw S) ∧
    rootRatio ν S ≠ 0 ∧ rootRatio ν S ≠ ⊤ ∧ ν ≠ 0

/-- `GoodWalk` from the conclusions of anchor A (`ae_good_nuclei`), with `exists_isWalkLaw_proof` and the uniqueness anchor E1. -/
theorem goodWalk_of {ν : Measure (Euc d)} {S : Set (Euc d)} (hc : S.Countable) (hne : S.Nonempty)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) (hroot : ∃! o, o ∈ S ∧ (0 : Euc d) ∈ voronoiCell S o)
    (hW : IsWalkLaw S (rootNucleus S) (walkTrajLaw S)) (hr0 : rootRatio ν S ≠ 0) (hrT : rootRatio ν S ≠ ⊤) :
    GoodWalk ν S := by
  have hex : ∃ o ∈ S, (0 : Euc d) ∈ voronoiCell S o := by
    obtain ⟨o, ⟨ho, h0⟩, -⟩ := hroot
    exact ⟨o, ho, h0⟩
  have hmem : rootNucleus S ∈ S := by
    simp only [rootNucleus, hex, ↓reduceDIte]
    exact hex.choose_spec.1
  have huniq : ∀ L, IsWalkLaw S (rootNucleus S) L → walkTrajLaw S = L := fun L hL =>
    IsWalkLaw.unique_of_countable_proof hc hmem hπ hW hL
  refine ⟨hc, hne, hmem, exists_isWalkLaw_proof hc hmem hπ, fun L hL => ⟨huniq L hL, fun t₀ => ?_⟩, hW.prob, hr0, hrT, ?_⟩
  · rw [interpWalkLaw, stepWalkLaw, huniq L hL]
    exact ⟨rfl, rfl⟩
  · rintro rfl
    apply hrT
    rw [rootRatio, Measure.coe_zero, Pi.zero_apply]
    exact ENNReal.div_zero (hπ _ hmem).1

/-- For each `ε > 0`, almost surely the walk objects of `pts ε` are genuine. -/
theorem Theorem11Hyps.ae_goodWalk (H : Theorem11Hyps d γ Ω P h pts) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, GoodWalk (gmc (alpha d γ) (h ω)) (nuclei (pts ε ω)) := by
  have := H.prob
  filter_upwards [ae_good_nuclei_proof H.inRange H.cone hε (H.cox ε hε)] with ω hω
  obtain ⟨hc, hne, -, -, hπ, hroot, hW, hr0, hrT⟩ := hω
  exact goodWalk_of hc hne hπ hroot hW hr0 hrT

/-- Almost surely the walk objects are genuine simultaneously along `ε = 1/(n+1)`. -/
theorem Theorem11Hyps.ae_goodWalk_all (H : Theorem11Hyps d γ Ω P h pts) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, GoodWalk (gmc (alpha d γ) (h ω)) (nuclei (pts (1 / (n + 1)) ω)) :=
  ae_all_iff.2 fun n => H.ae_goodWalk (by positivity)

/-! ### The field, the GMC and the LBM -/

/-- Almost surely: `M_h` and `ν_h` are the GMC limits (not junk), the LBM path map is a.e. measurable (so `lbmLaw ν_h` is a genuine
push-forward, not a Dirac junk value), and the clock is a.s. continuous, strictly increasing, from `0` and unbounded. -/
def GoodField (d : ℕ) (γ : ℝ) (f : DistRd d) : Prop :=
  IsGMCLimit γ f (gmc γ f) ∧ IsGMCLimit (alpha d γ) f (gmc (alpha d γ) f) ∧
    AEMeasurable (lbmPath (gmc (alpha d γ) f)) (euclideanWienerLaw d) ∧
    ∀ᵐ w ∂euclideanWienerLaw d, clock (gmc (alpha d γ) f) w 0 = 0 ∧ Continuous (clock (gmc (alpha d γ) f) w) ∧
      StrictMono (clock (gmc (alpha d γ) f) w) ∧ Tendsto (clock (gmc (alpha d γ) f) w) atTop atTop

theorem Theorem11Hyps.ae_goodField (H : Theorem11Hyps d γ Ω P h pts) : ∀ᵐ ω ∂P, GoodField d γ (h ω) := by
  have := H.prob
  filter_upwards [ae_isGMCLimit_cone_proof H.inRange H.cone, ae_lintegral_clock_proof H.inRange H.cone,
    lbmClock_spec_proof H.inRange H.cone] with ω h1 h2 h3
  exact ⟨h1.1, h1.2, h2.1, h3⟩

/-- Some sample point realizes all of the above at once. -/
theorem Theorem11Hyps.exists_good (H : Theorem11Hyps d γ Ω P h pts) :
    ∃ ω, GoodField d γ (h ω) ∧ ∀ n : ℕ, GoodWalk (gmc (alpha d γ) (h ω)) (nuclei (pts (1 / (n + 1)) ω)) := by
  have := H.prob
  exact (H.ae_goodField.and H.ae_goodWalk_all).exists

/-! ### The packaged witness -/

/-- **Non-vacuity with genuine objects, `d = 3`, `γ = 1/12`**: a witness of the full hypothesis set of `Theorem11Statement` for which
`0 < Z < ∞`, the step times are positive, and some `ω` has a genuine LBM law and genuine walk laws along `ε = 1/(n+1)`. -/
theorem theorem11_hypotheses_satisfiable_genuine :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → DistRd 3) (pts : ℝ → Ω → Config (Euc 3)),
      Theorem11Hyps 3 (1 / 12) Ω P h pts ∧
      (0 < normalizer 3 (1 / 12) (P.map h) ∧ normalizer 3 (1 / 12) (P.map h) < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → 0 < stepTime 3 (1 / 12) (normalizer 3 (1 / 12) (P.map h)) ε) ∧
      ∃ ω, GoodField 3 (1 / 12) (h ω) ∧
        ∀ n : ℕ, GoodWalk (gmc (alpha 3 (1 / 12)) (h ω)) (nuclei (pts (1 / (n + 1)) ω)) := by
  obtain ⟨Ω, _, P, h, pts, H⟩ := theorem11_hypotheses_satisfiable
  exact ⟨Ω, _, P, h, pts, H, H.normalizer_pos_finite, fun _ hε => H.stepTime_pos hε, H.exists_good⟩

end GMCTilings.NV
