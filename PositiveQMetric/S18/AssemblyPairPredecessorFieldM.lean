import PositiveQMetric.S18.AssemblyPairPredecessorFieldD
import PositiveQMetric.S18.AssemblyRecordMenus

/-!
# The plan-of-record field with SV-18.3's menus from §10's input

`S18PairPredecessorDataN` contains SV-18.3's menus at the two collars: finite index sets
`Wm₁, Wm₂` with polynomial cardinality and access failure `≤ pUp/24`. Those come from §10's
uniform attachment input (`S18UniformCoreAttachmentInput`) at each collar through
`s18_recordMenus_of_uniformCore`. Here §10's input is a separate hypothesis:
* `S18CollarMenuInput p D c pt₁ pt₂ U₁ U₂`: §10's input at the collars `ρ = R` and `ρ = 2R`
  (with bounded normalized coordinates), for given menu points `pt` and access regions `U`;
* `S18MenuOutput`: what the bridge produces (cardinality and access bounds);
* `S18PairPredecessorDataR`: SV-18's own per-pair data given the menus (`S18PairPredecessorDataN`
  minus the menus and their bounds); `S18PairPredecessorDataR.toN` adds them back;
* `s18_asm5PairPredecessorField_of_menus`: the field from bounded balls, Corollary 13.9, §10's
  input (for menu points and regions chosen per rule and profile) and SV-18's data for every
  menu output.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **§10's uniform attachment input at the two collars** `ρ = R` and `ρ = 2R` for the rule `D`
in the raw unit of `c`, with menu points `pt₁, pt₂`, access regions `U₁, U₂` and normalized
coordinates bounded by some `B`. -/
def S18CollarMenuInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d)) : Prop :=
  ∃ (nrm₁ nrm₂ : ℝ → Space p.d → Space p.d) (B : ℝ), 0 ≤ B ∧
    (∀ R ω x, (cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₁ R x) ≤ B) ∧
    (∀ R ω x, (cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) →
      cubicalRadius (nrm₂ R x) ≤ B) ∧
    S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₁
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = R ∧ (i11Metric D ω).Nonsingular x) nrm₁ pt₁ ∧
    S18UniformCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₂
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧ (i11Metric D ω).Nonsingular x) nrm₂ pt₂

/-- **SV-18.3's menus as the bridge outputs them**: cardinality `≤ Cm δ^{-K₀}` and access failure
`≤ pUp/24` at both collars for every mesh `δ < δ₀`. -/
def S18MenuOutput (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (pUp : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ) : Prop :=
    (0 ≤ Cm) ∧
    (0 < δ₀) ∧
    (∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
    (∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) ∧
    (∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x → ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R), (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24) ∧
    (∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x → ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R), (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)

open Classical in
/-- **SV-18's per-pair data given the menus** (`S18PairPredecessorDataN` minus the menus and
their bounds). -/
inductive S18PairPredecessorDataR (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (Gprof : Set ℤ)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      (badL : ℝ → ℝ → Set (Distribution p.d))
      (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ badL ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWS p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f (grid ε R e b) (((grid ε R e b).powersetCard m).filter fun Z => addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))) (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
      (htransport : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D → ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D) (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof)
      : S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀

open Classical in
/-- Adding the menus back gives `S18PairPredecessorDataN`. -/
theorem S18PairPredecessorDataR.toN {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {AUp pUp ARev pRev : ℝ} {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ : ℝ}
    (X : S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀)
    (hM : S18MenuOutput p D c pUp pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀) :
    S18PairPredecessorDataN p D E c AUp pUp ARev pRev := by
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, Gprof, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, badL, hbadL, hlabCR, hlabLCV, htransport⟩ := X
  exact S18PairPredecessorDataN.intro C hCdef pt₁ pt₂ hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ Cm K₀ δ₀ B₀ hCm hδ₀ hB₀ hWm₁ hWm₂ hacc₁ hacc₂ Lab nc J θ₀ H hθ₀ hH grid f hf U hUo hUb F M hF Gprof σ r k hk θ v₀ α κ hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb c₁ bl Arest H₀ hc₁ hCc hbl hArest εMax₀ hεMax₀ hεsmall hgrid hxy badL hbadL hlabCR hlabLCV htransport

/-- **The plan-of-record field from bounded balls, Corollary 13.9, §10's attachment input and
SV-18's data for every menu output.** The menu points and access regions are chosen per rule and
profile (`pt₁ D c`, …); §10's input is asked for them; SV-18's data are asked for every finite menu
family with the bridge's bounds. -/
theorem s18_asm5PairPredecessorField_of_menus (p : Parameters)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S18CollarMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutput p D c pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          S18PairPredecessorDataR p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀) :
    S01.ASM5PairPredecessorField p := by
  refine s18_asm5PairPredecessorField_of_cor139 p hB hcor
    (fun D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀ => ?_)
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ := hmenu D E hD hDpre hE hEpre c hc hprof
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ :=
    s18_recordMenus_of_uniformCore p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  have hM : S18MenuOutput p D c pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ :=
    ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩
  exact ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, (X Wm₁ Wm₂ Cm K₀ δ₀ hM).toN hM⟩

end PositiveQMetric

#print axioms PositiveQMetric.S18PairPredecessorDataR.toN
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_menus
