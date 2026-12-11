import LBMHigherDim.ConeLBM.Version
import LBMHigherDim.ConeLBM.Anchors
import LBMHigherDim.ConeLBM.TwoSided

/-!
# Proposition L6.8 (`coneClock`) from two named inputs (blueprint L6, Prop L6.8, Lemma L6.8a; L5 Def L5.20, Lemma L5.20a)

The two remaining propositions, each stated on the canonical cone `(DistRd d, coneLaw d β κ)` (so universe-free):

* `ConeGMCInput d α β κ` (block CONE: Lemma L5.19, Definition L5.20, Lemma L5.20a; the support facts from Proposition L1.19 /
  Theorem L1B.5(c) through Lemma L6.6(c)): a Borel map `m` that is a version of the `α`-GMC of the canonical cone on
  `ℝ^d ∖ {0}` (Definition L0.5), without atom at `0`, a.s. finite on the compact subsets of `ℝ^d ∖ {0}` and charging every
  nonempty open subset of it.
* `ConeKatoInput`, `ConeIncreaseInput`, `ConeDivergeInput` (Proposition L6.8 (a), (c), (d) Step 1; with Lemma L6.8a (d)):
  for every Borel version `m` (`IsConeVersion`), a.s. `m(h⋆) ∈ 𝒦_pb`, the clock leaves `0` at once from a.e. start, and it
  diverges from `0`; together `m(h⋆) ∈ 𝒢_cl` (`ConeClockGoodInput`, `coneClockGoodInput_of`).

Proved here: the transfer to every cone and every measurable version (`map_eq_coneLaw`, `isGMCOf_comp_of_map_eq`,
`ae_eq_of_isGMCOf`), and the deterministic consequences (`coneClockBody_of_mem_coneGoodSet`), giving `coneClock'` with
exactly the frozen statement of `coneClock` (checked by `example` below).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- **Named input (block CONE)**: Lemma L5.19, Definition L5.20, Lemma L5.20a. A Borel version `m` of the `α`-GMC of the
canonical `β`-cone on `ℝ^d ∖ {0}`, with `m g {0} = 0`, a.s. finite on the compact subsets of `ℝ^d ∖ {0}` (Radon off `0`) and
positive on its nonempty open subsets (full support: `µ⋆ = e^{αf}|·|^{−αβ} µ_h` off `0`, Lemma L6.6(c), and `µ_h` has full
support, Proposition L1.19). -/
def ConeGMCInput (d : ℕ) (α β κ : ℝ) : Prop :=
  ∃ m : DistRd d → Measure (Rd d), Measurable m ∧ (∀ g, m g {0} = 0) ∧ IsGMCOf (coneLaw d β κ) α id {0}ᶜ m ∧
    ∀ᵐ g ∂(coneLaw d β κ), (∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → m g K < ⊤) ∧
      ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < m g O

/-- The hypotheses on a candidate canonical version `m` of the cone's GMC (Borel, no atom at `0`, Definition L0.5 on
`ℝ^d ∖ {0}` under `coneLaw d β κ`). -/
def IsConeVersion (d : ℕ) (α β κ : ℝ) (m : DistRd d → Measure (Rd d)) : Prop :=
  Measurable m ∧ (∀ g, m g {0} = 0) ∧ IsGMCOf (coneLaw d β κ) α id {0}ᶜ m

/-- **Named input (Proposition L6.8 (a))**: the cone measure is a.s. in `𝒦_pb` (Radon, local power ball bound with an exponent
`> d − 2` at every centre, `0` included). -/
def ConeKatoInput (d : ℕ) (α β κ : ℝ) : Prop :=
  ∀ m, IsConeVersion d α β κ m → ∀ᵐ g ∂(coneLaw d β κ), IsKatoPB (m g)

/-- **Named input (Proposition L6.8 (c), in the form used by Lemma L6.8a)**: a.s., for a.e. start the clock of the cone measure
is positive at every positive time. -/
def ConeIncreaseInput (d : ℕ) (α β κ : ℝ) : Prop :=
  ∀ m, IsConeVersion d α β κ m → ∀ᵐ g ∂(coneLaw d β κ),
    ∀ᵐ y ∂(GMCTilings.refLaw d), ∀ᵐ b ∂(bm y), ∀ n : ℕ, pcafClock (m g) b (1 / ((n : ℝ≥0) + 1)) ≠ 0

/-- **Named input (Proposition L6.8 (d), Step 1)**: a.s. the clock of the cone measure diverges from the start `0`. -/
def ConeDivergeInput (d : ℕ) (α β κ : ℝ) : Prop :=
  ∀ m, IsConeVersion d α β κ m → ∀ᵐ g ∂(coneLaw d β κ), ∀ᵐ b ∂(bm 0), Tendsto (pcafClock (m g) b) atTop (𝓝 ⊤)

/-- Proposition L6.8 (a), (c), (d) and Lemma L6.8a (d), combined: for every Borel version `m`, a.s. `m(h⋆) ∈ 𝒢_cl`. -/
def ConeClockGoodInput (d : ℕ) (α β κ : ℝ) : Prop :=
  ∀ m, IsConeVersion d α β κ m → ∀ᵐ g ∂(coneLaw d β κ), m g ∈ coneGoodSet d

theorem coneClockGoodInput_of {d : ℕ} {α β κ : ℝ} (hK : ConeKatoInput d α β κ) (hI : ConeIncreaseInput d α β κ)
    (hD : ConeDivergeInput d α β κ) : ConeClockGoodInput d α β κ := by
  intro m hm
  filter_upwards [hK m hm, hI m hm, hD m hm] with g h1 h2 h3
  exact ⟨h1, hm.2.1 g, h2, h3⟩

/-- The named inputs of `coneClock`, for every even `d`, subcritical `γ` and `β < Q`. -/
structure ConeClockInputs : Prop where
  gmc : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
    ConeGMCInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)
  kato : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
    ConeKatoInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)
  increase : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
    ConeIncreaseInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)
  diverge : ∀ (d : ℕ) (γ β : ℝ), Even d → Subcritical d γ → β < GMCTilings.coupling d γ →
    ConeDivergeInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β)

variable {d : ℕ}

/-- **Proposition L6.8 from the two inputs, for a fixed `(d, α, β, κ)`**: a measurable version of the cone's GMC exists, and
every measurable version without atom at `0` a.s. satisfies `ConeClockBody`. -/
theorem coneClock_of_input (hd2 : 2 ≤ d) {α β κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {hs : Ω → DistRd d} (hcone : GMCTilings.IsAlphaQuantumCone d β κ hs P)
    (hgmc : ConeGMCInput d α β κ) (hclk : ConeClockGoodInput d α β κ) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P α hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P α hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      ∀ᵐ ω ∂P, ConeClockBody (M ω) := by
  have hlaw := map_eq_coneLaw (by omega) hcone
  have hmeas := hcone.measurable
  obtain ⟨m, hm, hm0, hmG, hmsupp⟩ := hgmc
  have hG' : IsGMCOf P α hs {0}ᶜ fun ω => m (hs ω) := isGMCOf_comp_of_map_eq hmeas.aemeasurable hlaw hmG
  refine ⟨⟨fun ω => m (hs ω), hm.comp hmeas, hG', fun ω => hm0 _⟩, fun M _ hMG hM0 => ?_⟩
  have hsupp : ∀ᵐ ω ∂P, (∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → m (hs ω) K < ⊤) ∧
      ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < m (hs ω) O :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hlaw]; exact hmsupp)
  have heq := ae_eq_of_isGMCOf hMG hG' (ae_of_all _ hM0) (ae_of_all _ fun ω => hm0 _) (hsupp.mono fun _ h => h.1)
    (hsupp.mono fun _ h => h.2)
  have hgood : ∀ᵐ ω ∂P, m (hs ω) ∈ coneGoodSet d :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hlaw]; exact hclk m ⟨hm, hm0, hmG⟩)
  filter_upwards [heq, hgood] with ω e g
  rw [e]
  exact coneClockBody_of_mem_coneGoodSet hd2 g

/-- Under the inputs, every measurable version of the cone's GMC without atom at `0` is a.s. in `𝒢_cl` (hence satisfies
Hypothesis L2A.1, `isTCMeasure_of_mem_coneGoodSet`). -/
theorem ae_mem_coneGoodSet_of_input (hd2 : 2 ≤ d) {α β κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {hs : Ω → DistRd d} (hcone : GMCTilings.IsAlphaQuantumCone d β κ hs P)
    (hgmc : ConeGMCInput d α β κ) (hclk : ConeClockGoodInput d α β κ) {M : Ω → Measure (Rd d)}
    (hMG : IsGMCOf P α hs {0}ᶜ M) (hM0 : ∀ ω, M ω {0} = 0) : ∀ᵐ ω ∂P, M ω ∈ coneGoodSet d := by
  have hlaw := map_eq_coneLaw (by omega) hcone
  have hmeas := hcone.measurable
  obtain ⟨m, hm, hm0, hmG, hmsupp⟩ := hgmc
  have hG' : IsGMCOf P α hs {0}ᶜ fun ω => m (hs ω) := isGMCOf_comp_of_map_eq hmeas.aemeasurable hlaw hmG
  have hsupp : ∀ᵐ ω ∂P, (∀ K : Set (Rd d), IsCompact K → K ⊆ {0}ᶜ → m (hs ω) K < ⊤) ∧
      ∀ O : Set (Rd d), IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < m (hs ω) O :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hlaw]; exact hmsupp)
  have heq := ae_eq_of_isGMCOf hMG hG' (ae_of_all _ hM0) (ae_of_all _ fun ω => hm0 _) (hsupp.mono fun _ h => h.1)
    (hsupp.mono fun _ h => h.2)
  have hgood : ∀ᵐ ω ∂P, m (hs ω) ∈ coneGoodSet d :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hlaw]; exact hclk m ⟨hm, hm0, hmG⟩)
  filter_upwards [heq, hgood] with ω e g
  rw [e]; exact g

/-- **Theorem E, the clock clause and the measurability clause** (blueprint L6, Theorem E; B–G Lemma 6.8 for `β = α`), from
the same inputs: a measurable version exists, and for every measurable version `M`, a.s. `M ∈ 𝒦_pb` with a clock that is
finite, continuous, strictly increasing and divergent from every start, and `(h⋆, 𝒳)` is a.e. measurable under
`P ⊗ (P₀ ⊗ P₀)`. -/
theorem theoremE_clock_of_input (hd2 : 2 ≤ d) {α β κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {hs : Ω → DistRd d} (hcone : GMCTilings.IsAlphaQuantumCone d β κ hs P)
    (hgmc : ConeGMCInput d α β κ) (hclk : ConeClockGoodInput d α β κ) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P α hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P α hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
      (∀ᵐ ω ∂P, IsKatoPB (M ω) ∧ ∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧
        (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧ Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤)) ∧
      AEMeasurable (fun q : Ω × BrownianPath d × BrownianPath d => (hs q.1, twoSidedLBM (M q.1) q.2))
        (P.prod ((euclideanWienerLaw d).prod (euclideanWienerLaw d))) := by
  refine ⟨(coneClock_of_input hd2 hcone hgmc hclk).1, fun M hM hMG hM0 => ⟨?_, ?_⟩⟩
  · filter_upwards [(coneClock_of_input hd2 hcone hgmc hclk).2 M hM hMG hM0] with ω hω
    refine ⟨hω.1, fun x => ?_⟩
    filter_upwards [hω.2.2.2.2.1 x] with b hb
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩
  · have hTC : ∀ᵐ ω ∂P, IsTCMeasure (M ω) := by
      filter_upwards [ae_mem_coneGoodSet_of_input hd2 hcone hgmc hclk hMG hM0] with ω hω
      exact isTCMeasure_of_mem_coneGoodSet hd2 hω
    exact aemeasurable_twoSidedLBM_family hd2 hM hTC hcone.measurable

/-- **Proposition L6.8** (`coneClock`), with exactly the frozen statement, from the named inputs `ConeClockInputs`. -/
theorem coneClock' (hin : ConeClockInputs) (hd : Even d) {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ}
    (hβ : β < GMCTilings.coupling d γ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hs : Ω → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P) :
    (∃ M : Ω → Measure (Rd d), Measurable M ∧ IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M ∧ ∀ ω, M ω {0} = 0) ∧
    ∀ M : Ω → Measure (Rd d), Measurable M → IsGMCOf P (GMCTilings.alpha d γ) hs {0}ᶜ M → (∀ ω, M ω {0} = 0) →
    ∀ᵐ ω ∂P, IsKatoPB (M ω) ∧
      (∀ R : ℝ, 0 < R → (∃ C : ℝ≥0, ∀ x, greenPot R (M ω) x ≤ C) ∧ Continuous fun x => (greenPot R (M ω) x).toReal) ∧
      IsStrictPCAF (pcafClock (M ω)) ∧ HasRevuzFormula (pcafClock (M ω)) (M ω) ∧
      (∀ x, ∀ᵐ b ∂(bm x), pcafClock (M ω) b 0 = 0 ∧ (∀ t, pcafClock (M ω) b t ≠ ⊤) ∧
        Continuous (pcafClock (M ω) b) ∧ StrictMono (pcafClock (M ω) b) ∧
        Tendsto (pcafClock (M ω) b) atTop (𝓝 ⊤) ∧
        ∀ t, (GMCTilings.lbmPath (M ω) b).path t = b (invClock (pcafClock (M ω)) b t).toNNReal) ∧
      ∀ R : ℝ, 0 < R → ∀ x ∈ Metric.ball (0 : Euc d) R,
        ∫⁻ b, pcafClock (M ω) b (exitBall R b).toNNReal ∂(bm x) = greenPot R (M ω) x :=
  coneClock_of_input hγ.two_le hcone (hin.gmc d γ β hd hγ hβ)
    (coneClockGoodInput_of (hin.kato d γ β hd hγ hβ) (hin.increase d γ β hd hγ hβ) (hin.diverge d γ β hd hγ hβ))

-- (LBM-FROZEN2, switch to the frozen layer: an `example`, an `example`, an `example` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
