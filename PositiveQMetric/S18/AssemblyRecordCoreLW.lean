import PositiveQMetric.S18.AssemblyLedgerLabelCoreW
import PositiveQMetric.S18.AssemblyRecordCoreL

/-!
# The record's ledger cores from cores with constructed windows

`S18LedgerLabelCoreW.toCore` discharges the path facts of `S18LedgerLabelCoreW.core` (positive
common length, endpoints, visits) from the good field, the selector property and the output
family; `s18_hlabLC_of_coreW` lifts it to the record's a.s. ledger-core clause `hlabLC`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **A ledger core with constructed windows gives a ledger core** at a good field. -/
theorem S18LedgerLabelCoreW.toCore {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreW p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
    (hgD : h ∈ s18GoodField p D)
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    {θ : ℝ}
    (hfamEv : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent2 p D E Sel f U Z (Fof Z)
      (cappedConstraint (0 : Space p.d) R) x y c R θ bA c₁ n Cl δ) :
    Nonempty (S18LedgerLabelCore p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀
      Fof c) := by
  have hK : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  have hpin := s18_pin_eq p D hgD
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel hK x y hxy hSelRel h (Real.exp_pos _) hpin L.hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set Lc : ℝ := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h with hLdef
  have hLL' : (L' : ℝ) = Lc := by
    rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < Lc := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h
    with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / Lc) := fun _ => rfl
  obtain ⟨-, -, -, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D h).toExtMetric x y γ hγc hγK hγ0 hγ1 hLL' hL
      hspeed hIL P hPγ
  exact L.core hL hP0 hPL (fun Z hZ => (hfamEv Z hZ).1.1.1)

open Classical in
/-- **The record's ledger cores from ledger cores with constructed windows** (the `hlabLC` binder of `s18_prop_13_31_canonical_of_coresRD`). -/
theorem s18_hlabLC_of_coreW (p : Parameters) (H : XferS11Inputs p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D)
    (c : ℝ → ℝ) {C : ℝ}
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ κ : ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    {c₁ bl Arest H₀ : ℝ} (εMax₀ : ℝ)
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabLCW : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreW p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀ (F ε R e b m) c)) : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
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
        Arest bl H₀ (F ε R e b m) c)  := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hlabLCW Sel hSel ε hε R hR hdens e he b hb m hm, s18GoodField_ae p H hD hDpre]
    with ω hL hgD
  obtain ⟨L⟩ := hL
  exact L.toCore hgD (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg)
    (fun Z hZ => (Finset.mem_filter.mp hZ).2)

end PositiveQMetric

#print axioms PositiveQMetric.S18LedgerLabelCoreW.toCore
#print axioms PositiveQMetric.s18_hlabLC_of_coreW
