import PositiveQMetric.S18.Assembly2
import PositiveQMetric.S18.AssemblyScenes
import PositiveQMetric.S18.AssemblyI11

/-!
# Proposition 13.31 with the per-realization data supplied as scenes

`S18SceneData` is `S18AssemblyData` (AssemblyData) with its two per-realization
hypotheses replaced by the SV-18.15–.21 scenes of AssemblyScenes:

* `hsurvScene` — on the near-maximal event **outside the common failure** (so the
  SV-18.15 cover may fail on a budgeted event), the heavy-bin labels and an
  `S18SurvivorScene` (Proposition 13.19's insertion routes in S16's conclusion
  shape, restoration, selector, near-maximality);
* `hgeomScene` — a.s., an `S18LedgerScene` for every output family (common path,
  visited windows, Proposition 13.19's active shortcuts and hybrid restorations).

`S18SceneData.predecessors` builds PR-SV-18-B's bundle through
`s18_suppressionPredecessors_assembled_off`, with `hsurv` from
`S18SurvivorScene.survivors` (`cCount = (2^{k+1}k!)⁻¹`) and `hgeom` from
`S18LedgerScene.ledger`; `s18_prop_13_31_of_scenes` is Proposition 13.31 and
`i11_suppressionPredecessors_of_scenes` IF-11's input from it.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Classical in
/-- The `b₂`-independent data of SV-18.23's predecessors with the
per-realization SV-18.15–.21 data given as **scenes** (`S18SurvivorScene` on the
near-maximal event outside the common failure, `S18LedgerScene` a.s. for every
output family): the fields of `S18AssemblyData` with `hsurv`, `hgeom`, `cCount`
replaced. -/
structure S18SceneData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Distribution d) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    (C AUp pUp : ℝ) where
  /-- SV-18.3 menu index types and label type. -/
  G₁ : Type
  G₂ : Type
  Lab : Type
  [decLab : DecidableEq Lab]
  W₁ : ℝ → Finset G₁
  W₂ : ℝ → Finset G₂
  pt₁ : ℝ → G₁ → Space d
  pt₂ : ℝ → G₂ → Space d
  U₁ : ℝ → Set (Space d)
  U₂ : ℝ → Set (Space d)
  hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space d) R
  hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space d) R
  Cm : ℝ
  K₀ : ℝ
  δ₀ : ℝ
  B₀ : ℝ
  hCm : 0 ≤ Cm
  hδ₀ : 0 < δ₀
  hB₀ : 0 ≤ B₀
  hW₁ : ∀ δ ∈ Ioo 0 δ₀, ((W₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)
  hW₂ : ∀ δ ∈ Ioo 0 δ₀, ((W₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)
  /-- SV-18.14 accuracy and access cost. -/
  δacc : ℝ → ℝ
  η : ℝ → ℝ
  hη : ∀ ε, 0 ≤ η ε
  εMax₀ : ℝ
  hεMax₀ : 0 < εMax₀
  hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < δacc ε ∧ δacc ε ≤ C * AUp ∧ 4 * C * η ε ≤ δacc ε / 2
  /-- SV-18.3/.14/.15 common failures with fixed budgets (XR-F10). -/
  κF : Type
  Fk : Finset κF
  badk : κF → ℝ → ℝ → Set Ω
  ζ : κF → ℝ
  hbadk : ∀ i ∈ Fk, ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → P.real (badk i ε R) ≤ ζ i
  hζ : ∑ i ∈ Fk, ζ i ≤ pUp / 8
  hgood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ ⋃ i ∈ Fk, badk i ε R →
    (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
    (∀ x, cubicalRadius (x - 0) = R → (D ω).Nonsingular x →
      ∃ q ∈ W₁ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
        (D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)) ∧
    (∀ x, cubicalRadius (x - 0) = 2 * R → (D ω).Nonsingular x →
      ∃ q ∈ W₂ (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
        (D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω))
  /-- SV-18.15 bins and grids. -/
  nc : ℕ
  J : ℕ
  θ₀ : ℝ
  hθ₀ : 0 ≤ θ₀
  grid : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → Finset Lab
  H : ℝ
  hH : 1 ≤ H
  hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
    ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (d : ℝ))
  /-- SV-18.19 completed output events (13.26/A.2/A.9). -/
  A : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → Set (Distribution d)
  hA : ∀ ε R e b m Z, NullMeasurableSet (A ε R e b m Z) (P.map h)
  /-- SV-18.22 summed profiles. -/
  F : ℝ → ℝ → G₁ × G₂ → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space d, ℝ)
  M : ℝ
  hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M
  hinv : ∀ ε R e b m Z, ∀ᵐ ω ∂P, ∀ c : ℝ,
    addConst (addFun (h ω) (F ε R e b m Z)) c ∈ A ε R e b m Z ↔
      addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z
  /-- Counting constants. -/
  Gprof : Set ℤ
  σ : ℤ
  r : ℕ
  k : ℕ
  hk : 1 ≤ k
  θ : ℝ
  v₀ : ℝ
  α : ℝ
  κ : ℝ
  hθ : θ < 3 / 4
  hv₀ : 0 < v₀
  hv₀1 : v₀ ≤ 1
  hα0 : 0 < α
  hα1 : α < 1
  hκ : 0 ≤ κ
  hγ : 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)
  hdecay : 0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1)
  hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m
  /-- SV-18.15–.18: on the near-maximal event outside the common failure, a menu
  pair, a bin, the heavy-bin labels `S0` with the unit bound, and a survivor scene
  whose output event is `A`. -/
  hsurvScene : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
    ∀ ω ∈ menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1)))
        (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ δacc η ε R, ω ∉ ⋃ i ∈ Fk, badk i ε R →
      ∃ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
        Nonempty (S18SurvivorScene (D ω) (E ω) (cappedConstraint (0 : Space d) R) S0 k r
          (assemblyQ b) (fun Z => h ω ∈ A ε R e b Z.card Z))
  /-- SV-18.20–.21 ledgers at the shifted fields. -/
  H₀ : ℝ
  Cl : ℝ
  c₁ : ℝ
  bl : ℝ
  Arest : ℝ
  hCc : c₁ < Cl
  hbl : 0 < bl
  /-- SV-18.20–.21: a.s., a ledger scene for every output family. -/
  hgeomScene : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
    ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
    ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      Nonempty (S18LedgerScene (D ω) (E ω) (cappedConstraint (0 : Space d) R)
        (((grid ε R e b).powersetCard m).filter (fun Z =>
          addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z))
        (assemblyQ b) (ε ^ (B₀ + 1)) k m κ Cl c₁ bl Arest H₀)

attribute [instance] S18SceneData.decLab

theorem cCount_pos (k : ℕ) : 0 < ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ := by
  have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  positivity

/-- The scene data and the trial-radius transport at `b₂` give PR-SV-18-B's
predecessor bundle at `b₂`. -/
theorem S18SceneData.predecessors {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}
    (hh : IsNormalizedLGF h P) (hhm : Measurable h) {D E : Ω → ExtMetric (Space d)}
    {s : ℝ → Ω → ℝ} (hs : ∀ R ω, 0 ≤ s R ω) {C AUp pUp : ℝ} (hC : 0 < C) (hAUp : 0 < AUp)
    (X : S18SceneData P h D E s C AUp pUp) {ARev pRev b₂ : ℝ}
    (htransport : ∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    S18SuppressionPredecessors (X.G₁ × X.G₂) (ℕ × Fin X.nc × Fin X.J × ℕ) (Finset X.Lab)
      P h D E s C AUp pUp ARev pRev b₂ := by
  classical
  refine s18_suppressionPredecessors_assembled_off (H₀ := X.H₀) (Cl := X.Cl) (c₁ := X.c₁)
    (bl := X.bl) (Arest := X.Arest) hd P h hh hhm D E s hs hC hAUp X.W₁ X.W₂
    X.pt₁ X.pt₂ X.U₁ X.U₂ X.hU₁ X.hU₂ X.hCm X.hδ₀ X.hB₀ X.hW₁ X.hW₂ X.δacc X.η X.hη X.hεMax₀
    X.hδacc X.Fk X.badk X.ζ X.hbadk X.hζ X.hgood X.nc X.J X.hθ₀ X.grid X.hH X.hgrid X.A X.hA
    X.F X.hF X.hinv X.hk X.hθ X.hv₀ X.hv₀1 (cCount_pos X.k) X.hα0 X.hα1 X.hκ X.hγ X.hdecay
    X.hrk htransport ?_ X.hCc X.hbl ?_
  · intro ε hε R hR hdens ω hω hωU
    obtain ⟨e, he, b, hb, S0, hS0, hunit, ⟨sc⟩⟩ := X.hsurvScene ε hε R hR hdens ω hω hωU
    obtain ⟨I, out, hI, hout, hr, hA', hpos, hcard⟩ := sc.survivors
    exact ⟨e, he, b, hb, S0, I, out, hS0, hI, hout, hr, hA', hunit, hpos, hcard⟩
  · intro ε hε R hR hdens e he b hb m hm
    filter_upwards [X.hgeomScene ε hε R hR hdens e he b hb m hm] with ω hω
    obtain ⟨sc⟩ := hω
    exact sc.ledger

open HigherDimLQGMetric in
/-- **Proposition 13.31 with the per-realization data supplied** (scalar
uniqueness with the same-event Weyl extension): PR-SV-18-B's
`s18_prop_13_31_of_section_inputs` with its bundle at every inner threshold from
`S18SceneData.predecessors`. -/
theorem s18_prop_13_31_of_scenes {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (hhm : Measurable h)
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d)) (ξ : ℝ)
    {c₀ C₀ aUp AUp pUp aRev ARev pRev : ℝ}
    (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hoptUp : S18OptimalBufferedWitnessInput P D E (fun R ω => s R 0 ω) (optUpper P D E))
    (hoptRev : S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω)
      (optLower P D E)⁻¹)
    (hlabelUp : S18LocalLabelConcentrationInput P D E s (optUpper P D E) aUp AUp pUp)
    (hspanUp : S18SpanEnvelopeInput P D s AUp)
    (hlabelRev : S18LocalLabelConcentrationInput P E D s (optLower P D E)⁻¹ aRev ARev pRev)
    (hspanRev : S18SpanEnvelopeInput P E s ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput P E s)
    (hoccRev : S18ParentOccupationInput P E s)
    (X : S18SceneData P h D E (fun R ω => s R 0 ω) (optUpper P D E) AUp pUp)
    (htransport : ∀ b₂ : ℝ, (optUpper P D E)⁻¹ < b₂ → (optLower P D E)⁻¹ / 2 ≤ b₂ →
      b₂ < (optLower P D E)⁻¹ →
      ∀ j ∈ S18CappedGoodLevels P E D (fun R ω => s R 0 ω) ARev pRev b₂, j + X.σ ∈ X.Gprof)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨hcpos, hcC, -, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup hnd
  have hCpos : 0 < optUpper P D E := hcpos.trans_le hcC
  exact s18_prop_13_31_of_section_inputs hd P h hh (X.G₁ × X.G₂) (ℕ × Fin X.nc × Fin X.J × ℕ)
    (Finset X.Lab) D E s Df Ef ξ hc₀ hlow hup hnd hs haUp haAUp hpUp haRev haARev hpRev
    hoptUp hoptRev hlabelUp hspanUp hlabelRev hspanRev hcrossRev hoccRev
    (fun b₂ h1 h2 h3 => X.predecessors hd hh hhm (fun R ω => hs R 0 ω) hCpos
      (haUp.trans_le haAUp) (htransport b₂ h1 h2 h3))
    hDweyl hEweyl

open Assembly Interfaces in
/-- IF-11's `I11SuppressionPredecessorsInput` from the scene data of a canonical
pair. -/
theorem i11_suppressionPredecessors_of_scenes (p : Parameters) (D E : Rule p)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {AUp pUp ARev pRev : ℝ}
    (hC : 0 < i11Upper p D E) (hAUp : 0 < AUp)
    (X : S18SceneData (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp)
    (htransport : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ →
      b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev := by
  intro b₂ h1 h2 h3
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hC hAUp (htransport b₂ h1 h2 h3)⟩

end PositiveQMetric

#print axioms PositiveQMetric.S18SceneData.predecessors
#print axioms PositiveQMetric.s18_prop_13_31_of_scenes
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_scenes
