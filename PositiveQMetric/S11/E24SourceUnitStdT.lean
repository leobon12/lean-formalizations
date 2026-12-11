import PositiveQMetric.S11.E24SourceUnitStd
import PositiveQMetric.Interfaces.I07CloseCore

/-!
# The standard-template input in PR-SV-10's log-scale variable

Packet PR-SV-11 round 8. `S11StdProp112FineT p γ` is `S11StdProp112Fine p γ` with the cutoff
written as I07's `i07cScale t = 2^{-t}` and the threshold as `t ≥ t₀`, the form of
`s10br_proposition_11_2` ("for all large real `t`"). `S11StdProp112FineT.toStd` converts it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

/-- **Proposition 11.2 at unit scale on the standard template, log-scale form**: for every `q > 0`
there are `C` and `t₀` such that, at every real cutoff `t ≥ t₀` (physical scale `2^{-t}`), S11's
events for the fine field below `γ` fail with probability at most `q`. Owner: PR-SV-10. -/
def S11StdProp112FineT (p : Parameters) (γ : Scale) : Prop :=
  ∀ qq : ℝ, 0 < qq → ∃ C : ℝ≥0, ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    srcP.real {ω | ¬ S11EventsAt p (i07cScale t) (srcFineAt p.d (e24SplitScale γ ⟨1, one_pos⟩) ω)
      (s11AnnularInner stdA0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter stdB0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter stdB1 (s11DyadicAnnulus 0 0))) (stdMenu p.d 0 0) C} ≤ qq

/-- The log-scale form gives the cutoff form: take `s₁ = min 1 (2^{-t₀}/2)`. -/
theorem S11StdProp112FineT.toStd {p : Parameters} {γ : Scale} (h : S11StdProp112FineT p γ) :
    S11StdProp112Fine p γ := by
  intro qq hqq
  obtain ⟨C, t₀, ht⟩ := h qq hqq
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-t₀) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C, min 1 ((2 : ℝ) ^ (-t₀) / 2), lt_min one_pos (by positivity), fun s hs => ?_⟩
  have hs1 : s.1 ≤ 1 := hs.trans (min_le_left _ _)
  have hs2 : s.1 < (2 : ℝ) ^ (-t₀) := by
    have := hs.trans (min_le_right _ _)
    linarith
  have := ht (i07cCutoff s) (i07c_le_cutoff hs2)
  rwa [i07cScale_cutoff s hs1] at this

/-- **`S11Prop112A` along every cutoff sequence** from the log-scale form. -/
theorem s11Prop112A_of_stdT {p : Parameters} {γ : Scale} (h : S11StdProp112FineT p γ)
    {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) : Nonempty (S11Prop112A p ε) :=
  s11Prop112A_of_std h.toStd hε

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.S11StdProp112FineT.toStd
#print axioms PositiveQMetric.S11.s11Prop112A_of_stdT
