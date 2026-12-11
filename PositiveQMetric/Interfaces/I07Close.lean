import PositiveQMetric.Interfaces.I07CloseCrossing
import PositiveQMetric.S10.CappedMenu

/-!
# IF-07-c: interface I07 with its capped-core input discharged by §10

`i07_holds` (IF-07, `I07Connectors.lean`, unchanged) proves `ConnectorsStatement p` from the
named input `I07CappedCoreInput p` (SV-10.14 for the pinned field). Here that input is a
theorem of §10's own results:

* `i07CappedCoreInput_of_cappedMenu`: from §10's SV-10.14 conclusion `S10BCappedMenuInput`
  (PR-SV-10-B's vocabulary, `S10/B_Inputs.lean`) for the pinned field `mollify p.ρ (2^{-t}) h`
  under `normLGFLaw`, in the pinned units `a p (2^{-t})`. The crossing clause of I07 (the
  unrestricted crossing, not only the arms in the buffer) comes from I06's `UniformEstimates`
  (SV-10.11's inverse moments) by Markov (`i07c_crossing_lower_tail`), on the spare probability.
* `i07CappedCoreInput_of_realCutoffCore`: from §10's SV-10.14 **theorem**
  `s10_cappedMenuInput` (PR-SV-10, `S10/CappedMenu.lean`), whose crossing hypotheses are
  discharged here (`i07cCross`, from `UniformEstimates`), so that the only remaining input is
  `I07cRealCutoffCoreInput p`: the remaining hypotheses of `s10_cappedMenuInput` (SV-10.13's
  uncapped real-cutoff core with its grid-vertex witness, the core moment, and the (8.3)
  first-good-depth tail), for the pinned field in pinned units.
* `i07_holds_of_realCutoffCore` / `i07_holds_of_cappedMenu`: `i07_holds` restated with
  `I07CappedCoreInput` discharged.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The I07 law is a probability measure. -/
theorem i07c_isProbability (p : Parameters) :
    IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw p.d) :=
  (wholeSpaceLaw_characterization ⟨p.d, p.dimension⟩).1

/-- **§10's SV-10.14 conclusion for the pinned field in pinned units**, for every assembly
annulus: `S10BCappedMenuInput` (`S10/B_Inputs.lean`, blueprint wording in its docstring) with
law `normLGFLaw`, field `mollify p.ρ (2^{-t}) h`, buffer `annularBuffer A`, boundary components
the frontiers of the two boxes, and normalizer `a p (2^{-t})`. Under the standing premises of
`I07CappedCoreInput`. -/
def I07cCappedMenuInput (p : Parameters) : Prop :=
  0 < Q p → UniformEstimates p → ∀ A : Annulus p.d,
    S10BCappedMenuInput (HigherDimLQGMetric.normLGFLaw p.d) p.ξ.1 (i07cField p)
      (annularBuffer A) (i07cInner A) (i07cOuter A) (i07cNormalizer p)

/-- **`I07CappedCoreInput` from §10's capped menu.** -/
theorem i07CappedCoreInput_of_cappedMenu (p : Parameters) (hMenu : I07cCappedMenuInput p) :
    I07CappedCoreInput p := by
  have := i07c_isProbability p
  intro hQ hU A δ failure hδ hf hf1
  obtain ⟨S, t₀, T, b₀, -, hT, -, hev⟩ :=
    hMenu hQ hU A δ (failure / 2) hδ (by positivity) (by linarith)
  obtain ⟨lower, hlower, htail⟩ :=
    i07c_crossing_lower_tail p hU A (η := failure / 4) (by positivity)
  refine ⟨↑S, min 1 ((2 : ℝ) ^ (-t₀)), T, lower, S.finite_toSet, by positivity, hT, hlower,
    fun ε hε => ?_⟩
  have hε1 : ε.1 ≤ 1 := (hε.trans_le (min_le_left _ _)).le
  obtain ⟨Gt, hGm, hGp, hG⟩ := hev (i07cCutoff ε) (i07c_le_cutoff (hε.trans_le (min_le_right _ _)))
  have hF : i07cField p (i07cCutoff ε) = mollify p.ρ ε := by
    funext h
    simp only [i07cField, i07cScale_cutoff ε hε1]
  have hN : i07cNormalizer p (i07cCutoff ε) = a p ε := by
    simp only [i07cNormalizer, i07cScale_cutoff ε hε1]
  rw [hF, hN] at hG
  set Ec : Set (Distribution p.d) := {h | ENNReal.ofReal (lower * a p ε) ≤ crossing p ε A h}
    with hEc
  have hEm : MeasurableSet Ec :=
    measurableSet_le measurable_const (i08_measurable_crossing p ε A)
  refine ⟨Gt ∩ Ec, hGm.inter hEm, ?_, fun h hh => ?_⟩
  · have hbad : HigherDimLQGMetric.normLGFLaw p.d Ecᶜ ≤ ENNReal.ofReal (failure / 4) := by
      refine (measure_mono fun h hh => ?_).trans (htail ε hε1)
      simpa [hEc] using hh
    have hsplit : HigherDimLQGMetric.normLGFLaw p.d Gt ≤
        HigherDimLQGMetric.normLGFLaw p.d (Gt ∩ Ec) + HigherDimLQGMetric.normLGFLaw p.d Ecᶜ :=
      calc HigherDimLQGMetric.normLGFLaw p.d Gt
          ≤ HigherDimLQGMetric.normLGFLaw p.d ((Gt ∩ Ec) ∪ Ecᶜ) := by
            refine measure_mono fun x hx => ?_
            by_cases hxE : x ∈ Ec
            · exact Or.inl ⟨hx, hxE⟩
            · exact Or.inr hxE
        _ ≤ _ := measure_union_le _ _
    calc ENNReal.ofReal (1 - 3 * failure / 4)
        ≤ ENNReal.ofReal (1 - 3 * (failure / 2) / 4) - ENNReal.ofReal (failure / 4) := by
          rw [← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ HigherDimLQGMetric.normLGFLaw p.d Gt - HigherDimLQGMetric.normLGFLaw p.d Ecᶜ :=
          tsub_le_tsub hGp hbad
      _ ≤ HigherDimLQGMetric.normLGFLaw p.d (Gt ∩ Ec) := tsub_le_iff_right.mpr hsplit
  · obtain ⟨hhG, hhE⟩ := hh
    obtain ⟨G, hmenu, hmass, -, hatt⟩ := hG h hhG
    refine ⟨i07cFiniteCore p ε A h G, fun v hv => hmenu v hv,
      (i07cFiniteCore_totalLength_le p ε A h G).trans hmass, hhE, ?_⟩
    intro P hP hPV h0 h1 _
    exact hatt P ⟨hP, hPV, h0, h1⟩

/-- **The remaining §10 input** (PR-SV-10, SV-10.13 with the core moment and the (8.3)
first-good-depth tail), for the pinned field in pinned units: exactly the hypotheses of
`s10_cappedMenuInput` (`S10/CappedMenu.lean`) other than its crossing hypotheses
(`cross`, `hcrossm`, `hlen`, `hcross`, discharged here from `UniformEstimates`) and the
normalizer positivity (`hb`, from I01), for law `normLGFLaw`, field `mollify p.ρ (2^{-t}) h`,
buffer `annularBuffer A`, the two box frontiers, and normalizer `a p (2^{-t})`.

Blueprint SV-10.13 ("uncapped real-cutoff common core"): for every `L ≥ L₀`, every real
`t ≥ 0` and every outcome, a finite connected core in the buffer with realized piecewise-C¹
edges, mass at most `b_t Y_{t,L}`, eligible vertices in the deterministic finite grid union
`S L M` once the first good depth `M_{t,L}` is at most `M < t`, and every crossing arm attached
to an eligible vertex at cost at most `C 2^{-cL}` times its length; `E Y_{t,L} ≤ K_L` uniformly
in `t ≥ 0`; and (8.3), `P[M_{t,L} > m] ≤ C_m exp(-c_m m²/log(m+2))` for `m ≥ L`. -/
def I07cRealCutoffCoreInput (p : Parameters) : Prop :=
  0 < Q p → UniformEstimates p → ∀ A : Annulus p.d,
    ∃ (L₀ : ℕ) (C c : ℝ) (Y : ℝ → ℕ → Distribution p.d → ℝ≥0∞)
      (Mdep : ℝ → ℕ → Distribution p.d → ℕ) (S : ℕ → ℕ → Set (Space p.d)),
      0 < c ∧ (∀ t L, Measurable (Y t L)) ∧
      (∀ L : ℕ, L₀ ≤ L → ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
        (∫⁻ h, Y t L h ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal K) ∧
      (∀ t L, Measurable (Mdep t L)) ∧
      (∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
        ∀ m : ℕ, L ≤ m → (HigherDimLQGMetric.normLGFLaw p.d).real {h | m < Mdep t L h} ≤
          Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2))) ∧
      (∀ L M, (S L M).Finite) ∧ (∀ L M, S L M ⊆ annularBuffer A) ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 ≤ t → ∀ h : Distribution p.d,
        ∃ G : S10BFieldCore p.ξ.1 (i07cField p t h) (annularBuffer A),
          G.mass ≤ ENNReal.ofReal (i07cNormalizer p t) * Y t L h ∧
          (∀ M : ℕ, Mdep t L h ≤ M → (M : ℝ) < t → ∀ v ∈ G.eligible, G.vertex v ∈ S L M) ∧
          ∀ P, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P →
            ∃ v ∈ G.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p t h) (annularBuffer A) (P s) (G.vertex v) ≤
                ENNReal.ofReal (C * (2 : ℝ) ^ (-c * L)) *
                  weightedLength p.ξ.1 (i07cField p t h) P

/-- §10's SV-10.14 theorem `s10_cappedMenuInput`, applied to the pinned field, with its crossing
hypotheses discharged from `UniformEstimates`. -/
theorem i07cCappedMenuInput_of_realCutoffCore (p : Parameters)
    (hCore : I07cRealCutoffCoreInput p) : I07cCappedMenuInput p := by
  have := i07c_isProbability p
  intro hQ hU A
  obtain ⟨L₀, C, c, Y, Mdep, S, hc, hYm, hYmom, hMm, hMtail, hS, hSV, hcore⟩ := hCore hQ hU A
  exact s10_cappedMenuInput p.ξ.1 (i07cField p) (annularBuffer A) (i07cInner A) (i07cOuter A)
    (i07cNormalizer p) (fun t _ => (i01_holds p).1 _) (i07cCross p A) (i07c_measurable_cross p A)
    (fun t h P hP => i07c_cross_le_arm p A t h hP) hc Y hYm hYmom Mdep hMm hMtail S hS hSV
    hcore (i07c_cross_tail p hU A)

/-- **`I07CappedCoreInput` from §10's SV-10.14 theorem.** The only remaining input is the
pinned-field form of SV-10.13 + core moment + (8.3). -/
theorem i07CappedCoreInput_of_realCutoffCore (p : Parameters)
    (hCore : I07cRealCutoffCoreInput p) : I07CappedCoreInput p :=
  i07CappedCoreInput_of_cappedMenu p (i07cCappedMenuInput_of_realCutoffCore p hCore)

/-- **Interface I07 with `I07CappedCoreInput` discharged by §10's SV-10.14 theorem.** -/
theorem i07_holds_of_realCutoffCore (p : Parameters) (hQ : 0 < Q p)
    (hCore : I07cRealCutoffCoreInput p) : ConnectorsStatement p :=
  i07_holds p hQ (i07CappedCoreInput_of_realCutoffCore p hCore)

/-- **Interface I07 from §10's SV-10.14 conclusion** (for any other producer of the pinned
capped menu, e.g. a stationary-to-pinned transfer of PR-SV-10-B's events). -/
theorem i07_holds_of_cappedMenu (p : Parameters) (hQ : 0 < Q p)
    (hMenu : I07cCappedMenuInput p) : ConnectorsStatement p :=
  i07_holds p hQ (i07CappedCoreInput_of_cappedMenu p hMenu)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i07CappedCoreInput_of_cappedMenu
#print axioms PositiveQMetric.Interfaces.i07cCappedMenuInput_of_realCutoffCore
#print axioms PositiveQMetric.Interfaces.i07CappedCoreInput_of_realCutoffCore
#print axioms PositiveQMetric.Interfaces.i07_holds_of_realCutoffCore
#print axioms PositiveQMetric.Interfaces.i07_holds_of_cappedMenu
