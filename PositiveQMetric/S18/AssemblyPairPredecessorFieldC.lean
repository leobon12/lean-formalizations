import PositiveQMetric.S18.AssemblyPairPredecessorField
import PositiveQMetric.S18.AssemblyCor139
import PositiveQMetric.Prelim.E24I11Density
import PositiveQMetric.Bridges.IndepPairMixedLocality

/-!
# The plan-of-record field `pairPredecessors` with Corollary 13.9 derived

`S18PairPredecessorData` (`AssemblyPairPredecessorField.lean`) carries Corollary 13.9 for the pair
(`LowerConst`, `UpperConst`, non-degeneracy). In the plan of record (ruling Q27) Corollary 13.9
follows from other fields: the mixed-success density of Lemma 2.9 in both orders
(`e24_i11DensityInput_both`) from field 4 (`pairMixedBound`, SV-14.14's event bound) and field 5
(`pairMixedLocality`, proved from the transfer bundle by INDEP-1,
`Bridges.asm5_pairMixedLocality_of_xfer`), then IF-11's comparison (`s18_cor139_of_density`).

* `S18PairPredecessorDataN`: the per-pair data without Corollary 13.9 (its constants occur in no
  other field); `S18PairPredecessorDataN.toData` adds it back.
* `s18_asm5PairPredecessorField_of_mixed`: `S01.ASM5PairPredecessorField p` from
  `XferS11Inputs p`, `UniformEstimates p`, field 4 and the reduced per-pair data.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **SV-18's per-pair data without Corollary 13.9** (`S18PairPredecessorData` minus `c₀`, `C₀`,
`hc₀`, `hlow`, `hup₀`, `hnd`). -/
inductive S18PairPredecessorDataN (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (pt₁ : ℝ → (Fin p.d → ℚ) → Space p.d)
      (pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (U₁ : ℝ → Set (Space p.d))
      (U₂ : ℝ → Set (Space p.d))
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (Wm₁ : ℝ → Finset (Fin p.d → ℚ))
      (Wm₂ : ℝ → Finset (Fin p.d → ℚ))
      (Cm : ℝ)
      (K₀ : ℝ)
      (δ₀ : ℝ)
      (B₀ : ℝ)
      (hCm : 0 ≤ Cm)
      (hδ₀ : 0 < δ₀)
      (hB₀ : 0 ≤ B₀)
      (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
      (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
      (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x → ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R), (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
      (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x → ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R), (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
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
      : S18PairPredecessorDataN p D E c AUp pUp ARev pRev

open Classical in
/-- Adding Corollary 13.9 back gives the full per-pair data. -/
theorem S18PairPredecessorDataN.toData {p : Parameters} {D E : Rule p} {c : ℝ → ℝ}
    {AUp pUp ARev pRev : ℝ} (X : S18PairPredecessorDataN p D E c AUp pUp ARev pRev) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤) :
    S18PairPredecessorData p D E c AUp pUp ARev pRev := by
  obtain ⟨C, hCdef, pt₁, pt₂, hpt₁, hpt₂, U₁, U₂, hU₁, hU₂, Wm₁, Wm₂, Cm, K₀, δ₀, B₀, hCm, hδ₀, hB₀, hWm₁, hWm₂, hacc₁, hacc₂, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, Gprof, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, badL, hbadL, hlabCR, hlabLCV, htransport⟩ := X
  exact S18PairPredecessorData.intro C hCdef c₀ C₀ hc₀ hlow hup₀ hnd pt₁ pt₂ hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ Cm K₀ δ₀ B₀ hCm hδ₀ hB₀ hWm₁ hWm₂ hacc₁ hacc₂ Lab nc J θ₀ H hθ₀ hH grid f hf U hUo hUb F M hF Gprof σ r k hk θ v₀ α κ hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb c₁ bl Arest H₀ hc₁ hCc hbl hArest εMax₀ hεMax₀ hεsmall hgrid hxy badL hbadL hlabCR hlabLCV htransport

/-- **The plan-of-record field `ASM5PairPredecessorField`** (ruling Q27) from XFER-1's bundle,
I06, field 4 of `Theorem12OpenInputs5` (`pairMixedBound`) and SV-18's per-pair data without
Corollary 13.9: the density in both orders from field 4 and INDEP-1's field 5, then IF-11's
comparison. -/
theorem s18_asm5PairPredecessorField_of_mixed (p : Parameters) (H : XferS11Inputs p)
    (est : UniformEstimates p) (hmix : S01.ASM5PairMixedBoundInput p)
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ S18PairPredecessorDataN p D E c AUp pUp ARev pRev) :
    S01.ASM5PairPredecessorField p := by
  refine s18_asm5PairPredecessorField_of_xfer p H
    (fun D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀ => ?_)
  obtain ⟨cD, cE, hcD, hcE, hfullDE, hfullED⟩ := hmix D E hD hDpre hE hEpre
  obtain ⟨a, b, ha, hab, hmixDE, hmixED⟩ :=
    Bridges.asm5_pairMixedLocality_of_xfer p H D E hD hDpre hE hEpre
  obtain ⟨hdDE, hdED⟩ := e24_i11DensityInput_both p hfullDE hfullED ha hab hmixDE hmixED
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ :=
    s18_cor139_of_density p H est hD hDpre hE hEpre hcD hcE hdDE hdED
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  exact ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X.toData hc₀ hlow hup₀ hnd⟩

end PositiveQMetric

#print axioms PositiveQMetric.S18PairPredecessorDataN.toData
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_mixed
