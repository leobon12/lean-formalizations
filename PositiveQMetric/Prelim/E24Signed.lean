import LQGMetric.Gaussian.SupTailField

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace PositiveQMetric

/-- The two signed copies of a buffer coordinate. Its supremum is the
absolute supremum, while its coordinates remain Gaussian. -/
def e24Signed {T : Type*} (f : T → ℝ) : T ⊕ T → ℝ := Sum.elim f (fun t => -f t)

theorem e24_signed_continuous {T : Type*} [TopologicalSpace T] {f : T → ℝ}
    (hf : Continuous f) : Continuous (e24Signed f) := hf.sumElim hf.neg

theorem e24_signed_sup {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (f : T → ℝ) (hf : Continuous f) : (⨆ t, e24Signed f t) = ⨆ t, |f t| := by
  have hs := (isCompact_range (e24_signed_continuous hf)).bddAbove
  have ha := (isCompact_range hf.abs).bddAbove
  apply le_antisymm
  · apply ciSup_le
    intro t
    cases t with
    | inl u => exact (le_abs_self _).trans (le_ciSup ha u)
    | inr u => exact (neg_le_abs _).trans (le_ciSup ha u)
  · apply ciSup_le
    intro t
    rw [abs_eq_max_neg]
    exact max_le (le_ciSup hs (.inl t)) (le_ciSup hs (.inr t))

theorem e24_signed_gaussian {Ω ι T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι × T → Ω → ℝ} (hX : IsGaussianProcess X P) :
    IsGaussianProcess (fun (p : ι × (T ⊕ T)) ω => e24Signed (fun t => X (p.1,t) ω) p.2) P := by
  have hg := hX.comp_right (fun p : ι × (T ⊕ T) =>
    (p.1, Sum.elim id id p.2))
  have hh := hg.smul (fun p : ι × (T ⊕ T) => Sum.elim (fun _ => (1:ℝ)) (fun _ => -1) p.2)
  apply hh.congr
  intro p
  exact Filter.Eventually.of_forall fun ω => by
    rcases p with ⟨i, t⟩
    cases t <;> simp [e24Signed, Function.comp_apply]

end PositiveQMetric
