import PositiveQMetric.S18.AssemblySurvivorLabelData
import PositiveQMetric.S18.AssemblySceneRecordA

/-!
# The record's survivor clause from label-level data

`s18_hsurvL_of_labelData`: the survivor clause `hsurvL` of `s18_sceneRecordA_canonical` from the
label system's per-realization data `S18SurvivorLabelData`, for every selector with the record's
selector property. The data's scene for `i11FullOutputEvent2` is the scene for the record's event
`s18RecordEvent` (they agree for `R > 0` and menu points in the constraint).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The record's survivor clause from label data.** -/
theorem s18_hsurvL_of_labelData (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C AUp : ℝ}
    (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d)) (Good : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlab : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelData p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneA (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ ε R e b
              Z.card Z)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨e, he, b, hb, L, hL0, hunit⟩ := hlab Sel hSel ε hε R hR hdens ω hω hbad hgood
  have hxR := hpt₁ R hR e.1
  have hyR := hpt₂ R hR e.2
  have hsc := L.scene (hxy ε hε R hR e he) (fun g hg => hSel R e hxR hyR g hg) hC.le
  have hOut : (fun Z : Finset Lab => ω ∈ s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀
      ε R e b Z.card Z) = (fun Z => ω ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
        (F ε R e b Z.card Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
        (bA b) c₁ ⌈κ * (Z.card : ℝ)⌉₊ C (ε ^ (B₀ + 1))) := by
    funext Z
    unfold s18RecordEvent
    rw [dif_pos ⟨hR, hxR, hyR⟩]
  refine ⟨e, he, b, hb, L.S0, hL0, hunit, ?_⟩
  rw [hOut]
  exact hsc

end PositiveQMetric

#print axioms PositiveQMetric.s18_hsurvL_of_labelData
