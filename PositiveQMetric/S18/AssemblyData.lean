import PositiveQMetric.S18.Assembly
import PositiveQMetric.S18.AssemblyTrial
import PositiveQMetric.S18.B_Assembly
import PositiveQMetric.S18.CountAssembly
import PositiveQMetric.S18.GaussianCount

/-!
# Proposition 13.31 assembled from the SV-18 data

Proposition 13.31, paper text lines 4392–4512. `S18AssemblyData` packages the
data of `s18_suppressionPredecessors_assembled` (Assembly.lean) that does not
depend on the inner reverse threshold `b₂`: the SV-18.3 menus and collars, the
transfer accuracies, the fixed-budget common failures, bins and label grids,
the completed output events with their profiles, the counting constants and the
per-realization survivor and ledger structure (SV-18.15–.21). The only
`b₂`-dependent field of PR-SV-18-B's bundle is the transport
`G_cap(b₂) + σ ⊆ Gprof`, closed at the trial radius by `capped_levels_transport`
(AssemblyTrial, XR-F04).

* `S18AssemblyData.predecessors`: the data and the transport at `b₂` give
  PR-SV-18-B's `S18SuppressionPredecessors` at `b₂`;
* `s18_prop_13_31_assembled`: Proposition 13.31 (scalar identity with the
  same-event Weyl extension) from PR-SV-18-B's `s18_prop_13_31_of_section_inputs`,
  its `hpred` supplied by the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Classical in
/-- The `b₂`-independent data of SV-18.23's predecessors (fields as in the
hypotheses of `s18_suppressionPredecessors_assembled`). `Gprof` and `σ` are the
profile levels and the microscopic index shift. -/
structure S18AssemblyData {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
  cCount : ℝ
  α : ℝ
  κ : ℝ
  hθ : θ < 3 / 4
  hv₀ : 0 < v₀
  hv₀1 : v₀ ≤ 1
  hcCount : 0 < cCount
  hα0 : 0 < α
  hα1 : α < 1
  hκ : 0 ≤ κ
  hγ : 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)
  hdecay : 0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1)
  hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m
  /-- SV-18.15–.18 survivor structure on the near-maximal event. -/
  hsurv : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
    ∀ ω ∈ menuNearMaxEvent D E s C AUp (fun ε => W₁ (ε ^ (B₀ + 1)))
        (fun ε => W₂ (ε ^ (B₀ + 1))) pt₁ pt₂ δacc η ε R,
      ∃ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
      ∃ (S0 : Finset Lab) (I : Finset (Finset Lab)) (out : Finset Lab → Finset Lab),
        S0 ⊆ grid ε R e b ∧ I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧
        (∀ t ∈ I, r ≤ (out t).card) ∧
        (∀ t ∈ I, h ω ∈ A ε R e b (out t).card (out t)) ∧
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧ 0 < S0.card ∧
        cCount * (S0.card : ℝ) ^ k ≤ I.card
  /-- SV-18.20–.21 ledgers at the shifted fields. -/
  H₀ : ℝ
  Cl : ℝ
  c₁ : ℝ
  bl : ℝ
  Arest : ℝ
  hCc : c₁ < Cl
  hbl : 0 < bl
  hgeom : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
    ∀ e ∈ W₁ (ε ^ (B₀ + 1)) ×ˢ W₂ (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε,
    ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
      ∃ (visited : Finset Lab) (activeOf : Finset Lab → Finset Lab) (S : ℝ), 0 < S ∧
        (visited.card : ℝ) ≤ H₀ / assemblyQ b ∧
        ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z =>
            addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z),
          Z ⊆ visited ∧ activeOf Z ⊆ Z ∧ ⌈κ * (m : ℝ)⌉₊ ≤ (activeOf Z).card ∧
          (Cl - c₁) * bl * (((((grid ε R e b).powersetCard m).filter (fun Z =>
              addFun (h ω) (F ε R e b m Z) ∈ A ε R e b m Z)).biUnion activeOf \
                Z).card : ℝ) * assemblyQ b * S ≤
            2 * Arest * k * assemblyQ b * S + ε ^ (B₀ + 1) * S

attribute [instance] S18AssemblyData.decLab

/-- The assembly data and the trial-radius transport at the inner threshold
`b₂` give PR-SV-18-B's predecessor bundle at `b₂`. -/
theorem S18AssemblyData.predecessors {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d}
    (hh : IsNormalizedLGF h P) (hhm : Measurable h) {D E : Ω → ExtMetric (Space d)}
    {s : ℝ → Ω → ℝ} (hs : ∀ R ω, 0 ≤ s R ω) {C AUp pUp : ℝ} (hC : 0 < C) (hAUp : 0 < AUp)
    (X : S18AssemblyData P h D E s C AUp pUp) {ARev pRev b₂ : ℝ}
    (htransport : ∀ j ∈ S18CappedGoodLevels P E D s ARev pRev b₂, j + X.σ ∈ X.Gprof) :
    S18SuppressionPredecessors (X.G₁ × X.G₂) (ℕ × Fin X.nc × Fin X.J × ℕ) (Finset X.Lab)
      P h D E s C AUp pUp ARev pRev b₂ :=
  s18_suppressionPredecessors_assembled hd P h hh hhm D E s hs hC hAUp X.W₁ X.W₂ X.pt₁ X.pt₂
    X.U₁ X.U₂ X.hU₁ X.hU₂ X.hCm X.hδ₀ X.hB₀ X.hW₁ X.hW₂ X.δacc X.η X.hη X.hεMax₀ X.hδacc
    X.Fk X.badk X.ζ X.hbadk X.hζ X.hgood X.nc X.J X.hθ₀ X.grid X.hH X.hgrid X.A X.hA X.F
    X.hF X.hinv X.hk X.hθ X.hv₀ X.hv₀1 X.hcCount X.hα0 X.hα1 X.hκ X.hγ X.hdecay X.hrk
    htransport X.hsurv X.hCc X.hbl X.hgeom

open HigherDimLQGMetric in
/-- **Proposition 13.31, assembled** (scalar uniqueness with the same-event Weyl
extension). PR-SV-18-B's `s18_prop_13_31_of_section_inputs` with its predecessor
bundle supplied, at every inner threshold, by `S18AssemblyData.predecessors`:
the `b₂`-independent data `X` at `C = C(D,E)` (the literal optimal upper
constant) and the trial-radius transport at each `b₂`
(`capped_levels_transport`). -/
theorem s18_prop_13_31_assembled {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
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
    -- the SV-18.3–.22 assembly data and the trial-radius transport at each threshold
    (X : S18AssemblyData P h D E (fun R ω => s R 0 ω) (optUpper P D E) AUp pUp)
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

/-- SV-18.16 fills the counting clause of `S18AssemblyData.hsurv`: on a working
label set `S0` of size `≥ max(2k, 2Xk(k-1)+1)` with at most `X` forbidden
partners per label, the allowed `k`-inputs (`allowedInputs`) number at least
`(2^{k+1} k!)⁻¹ |S0|^k`, so outputs on the allowed inputs give the survivor
structure with `cCount = (2^{k+1} k!)⁻¹`. -/
theorem survivor_structure_of_allowed {α : Type*} [DecidableEq α] (S0 : Finset α)
    (k r X : ℕ) (Fpair : α → Finset α) (hF : ∀ i ∈ S0, (Fpair i).card ≤ X)
    (hNk : 2 * k ≤ S0.card) (hN : 2 * X * (k * (k - 1)) + 1 ≤ S0.card)
    (Good : ℕ → Finset α → Prop) (out : Finset α → Finset α)
    (hout : ∀ t ∈ allowedInputs S0 k Fpair, out t ⊆ t ∧ r ≤ (out t).card ∧
      Good (out t).card (out t)) :
    0 < S0.card ∧ ∃ I : Finset (Finset α), I ⊆ S0.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧
      (∀ t ∈ I, r ≤ (out t).card) ∧ (∀ t ∈ I, Good (out t).card (out t)) ∧
      ((2 : ℝ) ^ (k + 1) * (k.factorial : ℝ))⁻¹ * (S0.card : ℝ) ^ k ≤ I.card := by
  refine ⟨by omega, allowedInputs S0 k Fpair, Finset.filter_subset _ _,
    fun t ht => (hout t ht).1, fun t ht => (hout t ht).2.1, fun t ht => (hout t ht).2.2, ?_⟩
  have hhalf : (S0.card.choose k : ℝ) ≤ 2 * ((allowedInputs S0 k Fpair).card : ℝ) := by
    exact_mod_cast card_allowed_inputs_ge_half S0 k Fpair X hF hN
  exact half_subsets_card_lower_bound hNk hhalf

/-- The numerical constants of `S18AssemblyData` exist (SV-18.22 order of
choices): for an active fraction `0 < κ ≤ 1` and unit exponent `θ₀ > 0`, a
Hölder exponent `α` with `γ = ακθ₀ − 2d(1−α) > 0`, then any minimal output size
`r > 2K₀(B₀+1)/γ` and any input size `k ≥ r` satisfy `hγ`, `hdecay`, `hrk`, `hk`. -/
theorem exists_assembly_constants (d : ℕ) {κ θ₀ K₀ B₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hθ₀ : 0 < θ₀) :
    ∃ (α : ℝ) (r : ℕ), 0 < α ∧ α < 1 ∧ 0 ≤ α * κ * θ₀ - 2 * (d : ℝ) * (1 - α) ∧
      0 < (α * κ * θ₀ - 2 * (d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1) ∧
      ∀ k : ℕ, r ≤ k → 1 ≤ k ∧ ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m := by
  obtain ⟨α, hα0, hα1, hγ⟩ := exists_holder_exponent (d := (d : ℝ)) (Nat.cast_nonneg d) hκ0 hθ₀
  set γ := α * κ * θ₀ - 2 * (d : ℝ) * (1 - α) with hγdef
  refine ⟨α, ⌈2 * K₀ * (B₀ + 1) / γ⌉₊ + 1, hα0, hα1, hγ.le, ?_, ?_⟩
  · have h1 : 2 * K₀ * (B₀ + 1) / γ < ((⌈2 * K₀ * (B₀ + 1) / γ⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (2 * K₀ * (B₀ + 1) / γ)]
    have h2 := (div_lt_iff₀ hγ).mp h1
    linarith
  · intro k hk
    refine ⟨by omega, fun m _ => Nat.ceil_le.mpr ?_⟩
    calc κ * (m : ℝ) ≤ 1 * (m : ℝ) := by gcongr
      _ = m := one_mul _

open Classical in
/-- SV-18.22's Cameron–Martin bound `hF` for the summed profiles (PR-SV-18-B2's
`s18b2_profile_sum_cmBounded`, from the finitely many smooth compactly supported
profile shapes): with `F(Z) = Σ_{i∈Z} bump(prof(lev i), ρ i, z i)` for `|Z| ≤ k`
and `F(Z) = 0` otherwise, every `F(Z)` is CM-bounded by `k M₀`. -/
theorem assembly_profile_cmBounded {d : ℕ} (hd : 1 ≤ d) {Jp : ℕ}
    (prof : ℕ → C(Space d, ℝ))
    (hprof : ∀ j < Jp, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prof j) ∧
      HasCompactSupport (prof j)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {L : Type*} (k : ℕ) (lev : L → ℕ) (ρ : L → ℝ) (z : L → Space d),
      (∀ i, lev i < Jp) → (∀ i, 0 < ρ i) → ∀ Z : Finset L,
        IsCMBounded (⇑(if Z.card ≤ k then ∑ i ∈ Z, bumpAt (prof (lev i)) (ρ i) (z i) else 0))
          ((k : ℝ) * M₀) := by
  obtain ⟨M₀, hM₀, hcm⟩ := s18b2_profile_sum_cmBounded hd prof hprof
  refine ⟨M₀, hM₀, fun k lev ρ z hlev hρ Z => ?_⟩
  split_ifs with hZ
  · exact hcm Z lev ρ z k (fun i _ => hlev i) (fun i _ => hρ i) hZ
  · intro φ
    simp only [ContinuousMap.coe_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
      abs_zero]
    exact mul_nonneg (by positivity) (logNorm_nonneg _)

end PositiveQMetric

#print axioms PositiveQMetric.S18AssemblyData.predecessors
#print axioms PositiveQMetric.s18_prop_13_31_assembled
#print axioms PositiveQMetric.survivor_structure_of_allowed
#print axioms PositiveQMetric.exists_assembly_constants
#print axioms PositiveQMetric.assembly_profile_cmBounded
