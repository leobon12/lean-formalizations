import PositiveQMetric.S18.T18PDbField

/-!
# T18-PDb: part (b) discharged inside `S18PairPredecessorDataR`

`t18pdb_dataR` builds `S18PairPredecessorDataR` from all of its fields except `badL`/`hbadL`,
with `badL ε R := t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R`:
SV-18.15's working-cover failure (probability `≤ pUp/48` by `t18pdb_hbadL_union`, from Lemma 2.9
for the working events in dense form and Lemma 13.14 in PR-SV-15's capped form) together with any
further failure events `Ex` that `hlabCR` needs, of probability `≤ pUp/48` (take `Ex = ∅` if
none). The only new constraint on the record's constants is `εMax₀ ≤ t18pdbEps0 …`; `hlabCR` is
asked for fields outside this `badL`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-- The cutoff `ε₀` of `t18pdb_hbadL_union` (a choice). -/
def t18pdbEps0 (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {AUp pUp : ℝ} (hpUp : 0 < pUp)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  Classical.choose (t18pdb_hbadL_union p D c Work G hpUp hwork hspan Lcap hρ)

theorem t18pdbEps0_pos (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {AUp pUp : ℝ} (hpUp : 0 < pUp)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < t18pdbEps0 p D c Work G hpUp hwork hspan Lcap hρ :=
  (Classical.choose_spec (t18pdb_hbadL_union p D c Work G hpUp hwork hspan Lcap hρ)).1

/-- The field `hbadL` for `badL = t18pdbBadL … ∪ Ex` below `t18pdbEps0`. -/
theorem t18pdbEps0_spec (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {AUp pUp : ℝ} (hpUp : 0 < pUp)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ)
    (hle : εMax₀ ≤ t18pdbEps0 p D c Work G hpUp hwork hspan Lcap hρ)
    (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) :
    ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤
        pUp / 24 :=
  (Classical.choose_spec (t18pdb_hbadL_union p D c Work G hpUp hwork hspan Lcap hρ)).2 Ex εMax₀
    hle hEx

open Classical in
/-- **`S18PairPredecessorDataR` with part (b) discharged**: every field except `badL`/`hbadL`
(with `hlabCR` asked outside `t18pdbBadL … ∪ Ex`), Lemma 2.9 for the working events (dense form),
Lemma 13.14 (capped form, span constant `AUp`), further failure events `Ex` of probability
`≤ pUp/48`, and `εMax₀ ≤ t18pdbEps0 …` give the record. -/
theorem t18pdb_dataR (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ) (hpUp : 0 < pUp)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap ρ : ℝ) (hρ : 0 < ρ)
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
    (hεle : εMax₀ ≤ t18pdbEps0 p D c Work G hpUp hwork hspan Lcap hρ)
    (Ex : ℝ → ℝ → Set (Distribution p.d))
    (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWS p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f (grid ε R e b) (((grid ε R e b).powersetCard m).filter fun Z => addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))) (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
    (htransport : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D → ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D) (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof)
    : S18PairPredecessorDataR p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ :=
  S18PairPredecessorDataR.intro C hCdef hpt₁ hpt₂ hU₁ hU₂ B₀ hB₀ Lab nc J θ₀ H hθ₀ hH grid f hf U hUo hUb F M hF Gprof σ r k hk θ v₀ α κ hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb c₁ bl Arest H₀ hc₁ hCc hbl hArest εMax₀ hεMax₀ hεsmall hgrid hxy (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) (t18pdbEps0_spec p D c Work G hpUp hwork hspan Lcap hρ Ex εMax₀ hεle hEx) hlabCR hlabLCV htransport

end PositiveQMetric

#print axioms PositiveQMetric.t18pdbEps0_pos
#print axioms PositiveQMetric.t18pdbEps0_spec
#print axioms PositiveQMetric.t18pdb_dataR
