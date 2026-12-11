import PositiveQMetric.S18.AssemblyRecordCoreL
import PositiveQMetric.S18.AssemblyRecordCoreR
import PositiveQMetric.S18.AssemblyRecordLabels

/-!
# The consumers from label cores, with the survivor restoration from S17's path obligations

`i11_suppressionPredecessors_of_coresR` and `s18_prop_13_31_canonical_of_coresR`: as `…_of_cores`,
with the survivor side given by `S18SurvivorLabelCoreR` (restoration windows on the base paths and
S17's path obligations in place of the restoration bound) and the survivor's a.s. set
`s18GoodSet` (both good fields and the comparison, `s18GoodSet_ae`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **IF-11's SV-18.3–SV-18.22 predecessors from the complete record.** -/
theorem i11_suppressionPredecessors_of_coresR (p : Parameters) (Hx : XferS11Inputs p)
    {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C AUp pUp ARev pRev : ℝ} (hCdef : C = i11Upper p D E)
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreR p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
    (hlabLC : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCore p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀ (F ε R e b m) c))
    (htransport : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ →
      b₂ < i11Upper p E D →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < i11Upper p D E := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (i11Upper p D E) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  have hAUp' := hAUp
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordA_of_labelData p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂ hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
    hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0
    hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy badL hbadL
    (fun _ _ => s18GoodSet p D E (i11Upper p D E)) (fun _ _ _ _ => s18GoodSet_ae p Hx hD hDpre hE hEpre hup) (s18_hlab_of_coreR p c hc hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r k θ v₀ κ θb bA c₁ εMax₀ badL hxy hlabCR) (s18_hlabL_of_core p Hx hD hDpre hE hEpre c hc hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U F Gprof r k θ κ θb bA hθb hc₁ hArest εMax₀ hxy hlabLC)
  exact i11_suppressionPredecessors_of_scenes_swa p D E c hc hCpos hAUp' X
    (by rw [hG, hσ]; exact htransport)

open Classical in
/-- **Proposition 13.31 for canonical pairs from the complete record.** -/
theorem s18_prop_13_31_canonical_of_coresR (p : Parameters) (Hx : XferS11Inputs p)
    {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc0 : ∀ r, 0 ≤ c r) (hcpos' : ∀ r, 0 < r → 0 < c r)
    {C aUp AUp pUp aRev ARev pRev : ℝ}
    (hCdef : C = optUpper (i11Law p) (i11Metric D) (i11Metric E))
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreR p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b)
    (hlabLC : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCore p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀ (F ε R e b m) c))
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (haRev : 0 < aRev) (haARev : aRev ≤ ARev)
    (hpRev : 0 < pRev)
    (hlabelUp : S18LocalLabelConcentrationInput (i11Law p) (i11Metric D) (i11Metric E)
      (i11RawUnit p c) (optUpper (i11Law p) (i11Metric D) (i11Metric E)) aUp AUp pUp)
    (hspanUp : S18SpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (hlabelRev : S18LocalLabelConcentrationInput (i11Law p) (i11Metric E) (i11Metric D)
      (i11RawUnit p c) (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ aRev ARev pRev)
    (hspanRev : S18SpanEnvelopeInput (i11Law p) (i11Metric E) (i11RawUnit p c) ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput (i11Law p) (i11Metric E) (i11RawUnit p c))
    (hoccRev : S18ParentOccupationInput (i11Law p) (i11Metric E) (i11RawUnit p c))
    (htransport : ∀ b₂ : ℝ, (optUpper (i11Law p) (i11Metric D) (i11Metric E))⁻¹ < b₂ →
      (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ / 2 ≤ b₂ →
      b₂ < (optLower (i11Law p) (i11Metric D) (i11Metric E))⁻¹ →
      ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂i11Law p,
      (∀ x y, i11Metric E h (x, y) = ENNReal.ofReal a * i11Metric D h (x, y)) ∧
      ∀ (f : C(Space p.d, ℝ)) (x y : Space p.d),
        i11Metric E (HigherDimLQGMetric.addFun h f) (x, y) =
          ENNReal.ofReal a * i11Metric D (HigherDimLQGMetric.addFun h f) (x, y) := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < optUpper (i11Law p) (i11Metric D) (i11Metric E) := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E)
      (optUpper (i11Law p) (i11Metric D) (i11Metric E)) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordA_of_labelData p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂ hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
    hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0
    hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy badL hbadL
    (fun _ _ => s18GoodSet p D E (optUpper (i11Law p) (i11Metric D) (i11Metric E))) (fun _ _ _ _ => s18GoodSet_ae p Hx hD hDpre hE hEpre hup) (s18_hlab_of_coreR p c hc0 hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r k θ v₀ κ θb bA c₁ εMax₀ badL hxy hlabCR) (s18_hlabL_of_core p Hx hD hDpre hE hEpre c hc0 hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U F Gprof r k θ κ θb bA hθb hc₁ hArest εMax₀ hxy hlabLC)
  exact s18_prop_13_31_canonical_of_scenes_swa p Hx hD hDpre hE hEpre hc0 hcpos' hc₀ hlow hup₀ hnd
    haUp haAUp hpUp haRev haARev hpRev hlabelUp hspanUp hlabelRev hspanRev hcrossRev hoccRev X
    (by rw [hG, hσ]; exact htransport)

end PositiveQMetric

#print axioms PositiveQMetric.i11_suppressionPredecessors_of_coresR
#print axioms PositiveQMetric.s18_prop_13_31_canonical_of_coresR
