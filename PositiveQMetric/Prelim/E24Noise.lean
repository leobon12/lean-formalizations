import HigherDimLQGMetric.WNSplit.Sigma

/-!
# E-24: independent fine-noise blocks with different cutoffs

The library's disjoint-spatial-region theorem uses a common cutoff. This
small adapter permits a different cutoff for every annulus, and retains the
completed local noise sigma algebras.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN)
open HigherDimLQGMetric

namespace PositiveQMetric

private theorem e24_noiseSpace_mono {d : ℕ} {S : Set (Rd d)} {b c : ℝ}
    (hbc : b ≤ c) : wnsNoiseSpace S b ⊆ wnsNoiseSpace S c := by
  intro f hf
  dsimp only [wnsNoiseSpace, mem_ofPred_eq] at hf ⊢
  filter_upwards [hf] with p hp hn
  apply hp
  intro hmem
  exact hn ⟨⟨hmem.1.1, hmem.1.2.trans_le hbc⟩, hmem.2⟩

/-- Fine noise in disjoint spatial footprints is mutually independent even
when the intervals `(0,b i)` overlap and have different endpoints. -/
theorem e24_independent_fine_noise {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    (S : ι → Set (Rd d)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (b : ι → ℝ) : iIndep (fun i => wnsSigma P W (S i) (b i)) P := by
  apply iIndep_wnsComplete
  have hi := hW.iIndepFun_of_ae_eq
    (fun i (f : wnsNoiseSpace (S i) (b i)) => (f : WN d))
    (fun i j hij f g => inner_eq_zero_of_mem_wnsNoiseSpace (b := max (b i) (b j))
      (hS hij) (e24_noiseSpace_mono (le_max_left _ _) f.2)
      (e24_noiseSpace_mono (le_max_right _ _) g.2))
    (X := fun i (f : wnsNoiseSpace (S i) (b i)) => W f)
    (fun _ _ => EventuallyEq.rfl)
  exact hi.iIndep

/-- Local measurable fine labels inherit the fine-noise independence.
For residual random labels, the product conditional-kernel theorem must
establish the corresponding joint independence separately. -/
theorem e24_independent_fine_labels {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    (S : ι → Set (Rd d)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (b : ι → ℝ) (bad : ι → Set Ω)
    (hbad : ∀ i, MeasurableSet[wnsSigma P W (S i) (b i)] (bad i)) :
    iIndepSet bad P := by
  have hi := e24_independent_fine_noise hW S hS b
  exact hi.iIndepSets'.iIndepSet_of_mem hbad
    (fun i => wnsComplete_le _ P _ (hbad i))

#print axioms e24_independent_fine_noise
#print axioms e24_independent_fine_labels

end PositiveQMetric
