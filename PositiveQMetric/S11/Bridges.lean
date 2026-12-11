import PositiveQMetric.S11.Realization
import PositiveQMetric.S11.AnnularDensity

/-!
# Bridges from the probabilistic steps SV-11.1–SV-11.3 and SV-11.9 to the realization fields

SV-11.1 (Proposition 11.2 and (12.1) imported), SV-11.2 (retained bits), SV-11.3 (annular
density, exact rational centres) and SV-11.9 (menu errors); paper §12.1–12.2, text lines
2154–2216 and 2286–2300.

* `eventually_events_of_retained` — SV-11.1/SV-11.2: a retained bit equal to one is eventually one
  along the sequence, so the Proposition 11.2 success implication gives the eventual prelimit
  attachment and connector events (`S11Realization.attach`, `.connect`).
* `density_of_coupling` — SV-11.3 on the coupling gives `B_AnnularDensityInput` almost surely
  (`S11Realization.density`).
* `exactCenter_of_menu_errors` — SV-11.3's exact-centre count together with SV-11.9's vanishing
  menu errors gives the `S11Realization.exactCenter` field.
* `menu_errors_of_input` — SV-11.9 from the named (12.1) input `S11SmallPointMomentInput`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

/-- SV-11.1/SV-11.2: a successful retained annulus carries the prelimit events eventually. -/
theorem eventually_events_of_retained {d : ℕ} {A : Type*} (Dn : ℕ → ExtMetric (Space d))
    (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (menu : A → Finset (Fin d → ℚ)) (C0 : ℝ≥0) (bit : ℕ → A → Bool) (retained : A → Bool)
    (hEv : S11SuccessEventInput Dn inner outer work menu C0 bit)
    (hconv : ∀ ann, Tendsto (fun n => bit n ann) atTop (𝓝 (retained ann)))
    (ann : A) (hs : retained ann = true) :
    (∀ᶠ n in atTop,
      S11PrelimitAttachmentEvent (Dn n) (inner ann) (outer ann) (work ann) (menu ann) C0) ∧
    (∀ᶠ n in atTop,
      S11PrelimitConnectorEvent (Dn n) (inner ann) (outer ann) (work ann) C0) := by
  have h := s11_bit_eventually_eq (hconv ann)
  exact ⟨h.mono fun n hn => (hEv n ann (hn.trans hs)).1,
    h.mono fun n hn => (hEv n ann (hn.trans hs)).2⟩

/-- SV-11.3: almost surely the retained successful annuli satisfy the all-point density
conclusion used by SV-11.8, .16, .23. -/
theorem density_of_coupling {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L Cg : ℕ} (hL : 0 < L) (hCg : 0 < Cg)
    (a : {r : ℚ // 0 < r}) {b : ℝ} (hb : 0 < b)
    (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : ℕ → ℕ → (Fin d → ℚ) → ℕ → Ω → Bool)
    (retained : ℕ → (Fin d → ℚ) → ℕ → Ω → Bool)
    (hs : ∀ C n z m, Measurable (success C n z m))
    (hr : ∀ C z m, Measurable (retained C z m))
    (hc : ∀ C z m, ∀ᵐ ω ∂P,
      Tendsto (fun n => success C n z m ω) atTop (𝓝 (retained C z m ω)))
    (hblock : S11AnnularBlockInput P L success)
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ))) :
    ∃ C0 : ℕ, ∀ᵐ ω ∂P,
      B_AnnularDensityInput (s11AnnularInner a) work
        (fun A => retained C0 A.1 A.2.2 ω = true) ∧
      ∀ z : Fin d → ℚ, ∀ᶠ k in atTop,
        ((k / L + 1 : ℕ) : ℝ) / 2 ≤
          (((Finset.univ : Finset (Fin (k / L + 1))).filter
            (fun i => retained C0 z (k + L * i.val) ω = true)).card : ℝ) := by
  obtain ⟨C0, hC0⟩ := s11_annular_density_on_coupling P hL hCg a hb hmesh success retained
    hs hr hc hblock work hwork
  exact ⟨C0, hC0.mono fun ω h => ⟨h.2.1, h.2.2⟩⟩

open Classical in
/-- SV-11.3 + SV-11.9: exact-centre successful annuli whose finite menus have retained errors
below any accuracy (the `S11Realization.exactCenter` field). -/
theorem exactCenter_of_menu_errors {d L Cg : ℕ} (hL : 0 < L) (hCg : 0 < Cg)
    (a : {r : ℚ // 0 < r}) {b : ℝ} (hb : 0 < b) (hmesh : 1 / (Cg : ℝ) ≤ (a.1 : ℝ) / 4)
    (success : (Fin d → ℚ) → ℕ → Prop)
    (hcenter : ∀ z : Fin d → ℚ, ∀ᶠ k in atTop,
      ((k / L + 1 : ℕ) : ℝ) / 2 ≤
        (((Finset.univ : Finset (Fin (k / L + 1))).filter
          (fun i => success z (k + L * i.val))).card : ℝ))
    (work : S11AnnularIndex d → Set (Space d))
    (hwork : ∀ A y, y ∈ work A →
      (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ b * (A.2.1.1 : ℝ)))
    (F : (Fin d → ℚ) → ℕ → Finset (Fin d → ℚ)) (R : (Fin d → ℚ) → (Fin d → ℚ) → ℝ≥0∞)
    (herr : ∀ z, Tendsto (fun j => (F z j).sup (fun v => R z v)) atTop (𝓝 0))
    (p : Fin d → ℚ) (N : ℕ) (r : ℝ) (hr : 0 < r) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ ann : Fin N → S11AnnularIndex d, (∀ i, success (ann i).1 (ann i).2.2) ∧
      (∀ i, HigherDimLFPP.ratPt p ∈ (s11AnnularInner a (ann i)).openSet) ∧
      (∀ i, work (ann i) ⊆ HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt p) r) ∧
      Pairwise (fun i j => Disjoint (work (ann i)) (work (ann j))) ∧
      (∀ i, ∀ v ∈ F (ann i).1 (ann i).2.2, R p v < δ) := by
  obtain ⟨ann, hz, hs, hg, hi, hw, hd⟩ := s11_exact_center_disjoint_annuli_with_property hL hCg
    a hb hmesh success hcenter (fun z m => (F z m).sup (fun v => R z v) < δ)
    (fun z => (herr z).eventually (gt_mem_nhds hδ)) work hwork p N r hr
  refine ⟨ann, hs, hi, hw, hd, fun i v hv => ?_⟩
  have hgi := hg i
  rw [hz i] at hgi hv
  exact (Finset.le_sup (f := fun v => R p v) hv).trans_lt hgi

/-- SV-11.9 from the named (12.1) input. -/
theorem menu_errors_of_input {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : (Fin d → ℚ) → ℕ → Finset (Fin d → ℚ)) (M : ℕ) (hcard : ∀ x j, (F x j).card ≤ M)
    (Dn : ℕ → (Fin d → ℚ) → (Fin d → ℚ) → Ω → ℝ≥0∞)
    (R : (Fin d → ℚ) → (Fin d → ℚ) → Ω → ℝ≥0∞)
    (hDn : ∀ n x v, Measurable (Dn n x v)) (hR : ∀ x v, Measurable (R x v))
    (hconv : ∀ᵐ ω ∂P, ∀ x v, Tendsto (fun n => Dn n x v ω) atTop (𝓝 (R x v ω)))
    (hinput : S11SmallPointMomentInput P F Dn) :
    ∀ᵐ ω ∂P, ∀ x, Tendsto (fun j => (F x j).sup (fun v => R x v ω)) atTop (𝓝 0) := by
  obtain ⟨p, hp, C, hC, θ, hθ, hpoint⟩ := hinput
  have h := (s11_rational_menu_errors P F M hcard Dn R hDn hR hconv hp C hC hθ hpoint).2.2
  exact h.mono fun ω hω x => (hω x).2

/-- The closed band of two rational cubes is compact (a legitimate compact working set). -/
theorem isCompact_B_band {d : ℕ} (I O : RationalCube d) : IsCompact (B_band I O) :=
  O.isCompact_closedSet.diff I.isOpen

/-- The concrete outer cube of an annular index with rational radius factor `bf`. -/
def s11AnnularOuter {d : ℕ} (bf : {r : ℚ // 0 < r}) (A : S11AnnularIndex d) : RationalCube d :=
  (A.1, ⟨bf.1 * A.2.1.1, mul_pos bf.2 A.2.1.2⟩)

/-- The closed band between the SV-11.3 inner hole and the concrete outer cube satisfies the
shell bounds `hwork` required by `s11_annular_density_on_coupling` (with `b = bf`). -/
theorem B_band_shell {d : ℕ} (a bf : {r : ℚ // 0 < r}) (A : S11AnnularIndex d) (y : Space d)
    (hy : y ∈ B_band (s11AnnularInner a A) (s11AnnularOuter bf A)) :
    (∃ i, (a.1 : ℝ) * (A.2.1.1 : ℝ) ≤ |y i - HigherDimLFPP.ratPt A.1 i|) ∧
      (∀ i, |y i - HigherDimLFPP.ratPt A.1 i| ≤ (bf.1 : ℝ) * (A.2.1.1 : ℝ)) := by
  obtain ⟨hout, hin⟩ := hy
  refine ⟨?_, fun i => ?_⟩
  · by_contra h
    push Not at h
    apply hin
    intro i
    have := h i
    change |y i - HigherDimLFPP.ratPt A.1 i| < ((a.1 * A.2.1.1 : ℚ) : ℝ)
    push_cast
    exact this
  · have := hout i
    change |y i - HigherDimLFPP.ratPt A.1 i| ≤ ((bf.1 * A.2.1.1 : ℚ) : ℝ) at this
    push_cast at this
    exact this

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.eventually_events_of_retained
#print axioms PositiveQMetric.S11.density_of_coupling
#print axioms PositiveQMetric.S11.exactCenter_of_menu_errors
#print axioms PositiveQMetric.S11.menu_errors_of_input
#print axioms PositiveQMetric.S11.B_band_shell
