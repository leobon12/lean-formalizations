import PositiveQMetric.S18.Amplification
import PositiveQMetric.S18.B_Inputs

/-!
# XR-F04: amplification at the trial radius (SV-18.11/.12, Lemma 13.28)

Cross-blueprint finding XR-F04 (ruling Q14: closed by PR-SV-18). Lemma 13.28's
general-family wording assumes a strict witness of probability `≥ q'` under
each law of a given family, but the amplification uses the witness at the
*trial* radius, i.e. under trial-rescaled laws, which the family need not
contain. Repair (XR-1): "expose a separate amplification helper whose actual
witness probability is available at the trial radius. For the weak uniqueness
application, finish the deterministic transport of admissible trial-radius
sets to profile-radius sets, retaining every fixed shift in the nested-window
count of SV-18.24." PR-SV-18-B proved the SV-18.24 part (`B_24`: the field
`∀ j ∈ G_cap, j + σ ∈ Gprof` and `s18_eventually_shifted_density`).

This file proves the helper, with no rescaled law anywhere: the trial radius
**is** the admissible radius `64^j` itself, and the profile radius is
`64^{j+σ}` (`σ` the fixed microscopic ratio, `ρ = 64^{-σ}`). Paper text lines
4100–4140 (PDF pp. 77–78), blueprint SV-18.11: "For the weak application start
with an admissible trial radius `r` and take the output/profile radius
`R = r/ρ` … the admissible profile-radius set is the corresponding fixed shift
of the admissible trial-radius set."

* `witness_prob_of_capped` (SV-18.9/18.10, Lemma 13.30's probability count):
  capped witness probability `≥ q` and two failures `≤ q/8` give the strict
  local witness with probability `≥ 3q/4` at the **same** radius.
* `fine_witness_prob` (SV-18.11, Weyl transfer): a full-field witness of
  probability `≥ p` and coarse failure `≤ p/2` give a fine witness of
  probability `≥ p/2` at that radius.
* `marks_in_all_boxes`: amplification in every target box (union over the
  finitely many boxes).
* `trial_radius_transport`: for every admissible level `j` (capped witness
  probability `≥ q` at radius `64^j`), the protected marks at the profile level
  `j+σ` have failure `≤ ζ/2`; hence `G_cap + σ ⊆ Gprof` with
  `Gprof = {J : P(no mark at level J) ≤ ζ/2}` — the transport field of
  PR-SV-18-B's bundle.

The Weyl-transfer inclusions, translation of the witness to the trial centres,
footprint disjointness and fine-block independence (SV-12.16, XR-F05) are
hypotheses on the literal events at the trial radius.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.9/18.10: the strict local witness inherits `3/4` of the capped
witness probability at the same radius. -/
theorem witness_prob_of_capped {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Cap B₁ B₂ W : Set Ω) {q : ℝ} (hq : 0 ≤ q)
    (hCap : ENNReal.ofReal q ≤ P Cap) (hB₁ : P B₁ ≤ ENNReal.ofReal (q / 8))
    (hB₂ : P B₂ ≤ ENNReal.ofReal (q / 8)) (hW : Cap ⊆ W ∪ B₁ ∪ B₂) :
    ENNReal.ofReal (3 * q / 4) ≤ P W := by
  have h1 : ENNReal.ofReal q ≤ P W + ENNReal.ofReal (q / 8) + ENNReal.ofReal (q / 8) :=
    hCap.trans ((measure_mono hW).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl hB₁)) hB₂)))
  have h2 : ENNReal.ofReal q ≤ P W + ENNReal.ofReal (q / 4) := by
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    convert h1 using 3; ring
  have h3 : ENNReal.ofReal q - ENNReal.ofReal (q / 4) ≤ P W := tsub_le_iff_right.mpr h2
  rw [← ENNReal.ofReal_sub _ (by positivity)] at h3
  convert h3 using 2; ring

/-- SV-18.11, Weyl transfer: a fine witness of probability `≥ p/2`. -/
theorem fine_witness_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Wfull O Wfine : Set Ω) {p : ℝ} (hp : 0 ≤ p)
    (hW : ENNReal.ofReal p ≤ P Wfull) (hO : P Oᶜ ≤ ENNReal.ofReal (p / 2))
    (hincl : Wfull ∩ O ⊆ Wfine) :
    ENNReal.ofReal (p / 2) ≤ P Wfine := by
  have hsub : Wfull ⊆ Wfine ∪ Oᶜ := by
    intro ω hω
    by_cases hO' : ω ∈ O
    · exact Or.inl (hincl ⟨hω, hO'⟩)
    · exact Or.inr hO'
  have h1 : ENNReal.ofReal p ≤ P Wfine + ENNReal.ofReal (p / 2) :=
    hW.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hO)))
  have h2 : ENNReal.ofReal p - ENNReal.ofReal (p / 2) ≤ P Wfine := tsub_le_iff_right.mpr h1
  rw [← ENNReal.ofReal_sub _ (by positivity)] at h2
  convert h2 using 2; ring

/-- Amplification in every one of finitely many target boxes: the event that
some box carries no protected mark has probability `≤ ζ/2`. -/
theorem marks_in_all_boxes {Ω κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Bx : Finset κ) (hBx : Bx.Nonempty) {n : ℕ} (hn : 0 < n)
    (F O M : κ → Fin n → Set Ω) (Mark : κ → Set Ω)
    (hF : ∀ b i, MeasurableSet (F b i)) (hind : ∀ b ∈ Bx, iIndepSet (F b) P)
    {p ζ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 < ζ)
    (hFp : ∀ b ∈ Bx, ∀ i, ENNReal.ofReal p ≤ P (F b i))
    (hO : ∀ b ∈ Bx, ∀ i, P (O b i)ᶜ ≤ ENNReal.ofReal (ζ / Bx.card / (4 * n)))
    (hFOM : ∀ b ∈ Bx, ∀ i, F b i ∩ O b i ⊆ M b i)
    (hMark : ∀ b ∈ Bx, ∀ i, M b i ⊆ Mark b)
    (htrials : (1 - p) ^ n ≤ ζ / Bx.card / 4) :
    P (⋃ b ∈ Bx, (Mark b)ᶜ) ≤ ENNReal.ofReal (ζ / 2) := by
  have hcard : (0 : ℝ) < Bx.card := by exact_mod_cast hBx.card_pos
  have hbox : ∀ b ∈ Bx, P (Mark b)ᶜ ≤ ENNReal.ofReal (ζ / Bx.card / 2) := by
    intro b hb
    have hamp := protected_mark_amplification P hn (F b) (O b) (M b) (hF b) (hind b hb) hp0 hp1
      (by positivity) (hFp b hb) (hO b hb) (hFOM b hb) htrials
    refine (measure_mono ?_).trans hamp
    intro ω hω
    exact Set.mem_iInter.mpr fun i hMi => hω (hMark b hb i hMi)
  calc P (⋃ b ∈ Bx, (Mark b)ᶜ) ≤ ∑ b ∈ Bx, P (Mark b)ᶜ := measure_biUnion_finset_le Bx _
    _ ≤ ∑ _b ∈ Bx, ENNReal.ofReal (ζ / Bx.card / 2) := Finset.sum_le_sum hbox
    _ = ENNReal.ofReal (ζ / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        field_simp

/-- XR-F04 resolved for the weak route: amplification at the trial radius
`64^j` of every admissible level `j` (capped reverse witness of probability
`≥ q` there) produces protected marks in all target boxes at the profile level
`j + σ`, outside probability `ζ/2`. The witness probability is used only at the
trial radius where it is available (no rescaled law). -/
theorem trial_radius_transport {Ω κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Gcap : Set ℤ) (σ : ℤ) (Bx : Finset κ) (hBx : Bx.Nonempty)
    {n : ℕ} (hn : 0 < n) {q ζ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hζ : 0 < ζ)
    -- level-`j` events: capped reverse witness, barrier/menu failures, strict full-field
    -- witness and its fine version at trial `i` of box `b`, coarse oscillation, mark
    (Cap B₁ B₂ : ℤ → κ → Fin n → Set Ω) (Wfull Wfine O O' : ℤ → κ → Fin n → Set Ω)
    (M : ℤ → κ → Fin n → Set Ω) (Mark : ℤ → κ → Set Ω)
    (hcap : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, ENNReal.ofReal q ≤ P (Cap j b i))
    (hB₁ : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, P (B₁ j b i) ≤ ENNReal.ofReal (q / 8))
    (hB₂ : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, P (B₂ j b i) ≤ ENNReal.ofReal (q / 8))
    (h1330 : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, Cap j b i ⊆ Wfull j b i ∪ B₁ j b i ∪ B₂ j b i)
    (hO' : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, P (O' j b i)ᶜ ≤ ENNReal.ofReal (3 * q / 4 / 2))
    (hweyl : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, Wfull j b i ∩ O' j b i ⊆ Wfine j b i)
    (hmeas : ∀ j b i, MeasurableSet (Wfine j b i))
    (hind : ∀ j ∈ Gcap, ∀ b ∈ Bx, iIndepSet (Wfine j b) P)
    (hO : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, P (O j b i)ᶜ ≤ ENNReal.ofReal (ζ / Bx.card / (4 * n)))
    (hrestore : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, Wfine j b i ∩ O j b i ⊆ M j b i)
    (hMark : ∀ j ∈ Gcap, ∀ b ∈ Bx, ∀ i, M j b i ⊆ Mark (j + σ) b)
    (htrials : (1 - 3 * q / 8) ^ n ≤ ζ / Bx.card / 4) :
    ∀ j ∈ Gcap, j + σ ∈ {J : ℤ | P (⋃ b ∈ Bx, (Mark J b)ᶜ) ≤ ENNReal.ofReal (ζ / 2)} := by
  intro j hj
  have hfull : ∀ b ∈ Bx, ∀ i, ENNReal.ofReal (3 * q / 4) ≤ P (Wfull j b i) := fun b hb i =>
    witness_prob_of_capped P _ _ _ _ hq.le (hcap j hj b hb i) (hB₁ j hj b hb i)
      (hB₂ j hj b hb i) (h1330 j hj b hb i)
  have hfine : ∀ b ∈ Bx, ∀ i, ENNReal.ofReal (3 * q / 4 / 2) ≤ P (Wfine j b i) :=
    fun b hb i => fine_witness_prob P _ _ _ (by positivity) (hfull b hb i)
      (hO' j hj b hb i) (hweyl j hj b hb i)
  have hp : 3 * q / 4 / 2 = 3 * q / 8 := by ring
  exact marks_in_all_boxes P Bx hBx hn (Wfine j) (O j) (M j) (Mark (j + σ)) (hmeas j)
    (hind j hj) (by positivity) (by linarith) hζ (fun b hb i => hp ▸ hfine b hb i)
    (hO j hj) (hrestore j hj) (hMark j hj) htrials

/-- **XR-F04, closed at the bundle's levels.** PR-SV-18-B's transport field
`∀ j ∈ S18CappedGoodLevels P D E s AH p c, j + σ ∈ Gprof` with
`Gprof = {J : P(some target box has no protected mark at level J) ≤ ζ/2}`.
The admissible levels are literally those where the capped witness at radius
`64^j` has probability `≥ p`; the only law hypothesis is that each trial copy
of the capped event (box `b`, trial `i`, at the **same** radius `64^j`) has
probability at least that of the centred one (`hlaw`, translation invariance
of the normalized pair, SV-18.11; equality in the source). No rescaled law
occurs. -/
theorem capped_levels_transport {d : ℕ} {Ω κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    {AH p c : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (σ : ℤ) (Bx : Finset κ) (hBx : Bx.Nonempty)
    {n : ℕ} (hn : 0 < n) {ζ : ℝ} (hζ : 0 < ζ)
    (Cap B₁ B₂ : ℤ → κ → Fin n → Set Ω) (Wfull Wfine O O' : ℤ → κ → Fin n → Set Ω)
    (M : ℤ → κ → Fin n → Set Ω) (Mark : ℤ → κ → Set Ω)
    (hlaw : ∀ j : ℤ, ∀ b ∈ Bx, ∀ i,
      S18CappedProbability P D E s AH c ((64 : ℝ) ^ j) ≤ P (Cap j b i))
    (hB₁ : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      P (B₁ j b i) ≤ ENNReal.ofReal (p / 8))
    (hB₂ : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      P (B₂ j b i) ≤ ENNReal.ofReal (p / 8))
    (h1330 : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      Cap j b i ⊆ Wfull j b i ∪ B₁ j b i ∪ B₂ j b i)
    (hO' : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      P (O' j b i)ᶜ ≤ ENNReal.ofReal (3 * p / 4 / 2))
    (hweyl : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      Wfull j b i ∩ O' j b i ⊆ Wfine j b i)
    (hmeas : ∀ j b i, MeasurableSet (Wfine j b i))
    (hind : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, iIndepSet (Wfine j b) P)
    (hO : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      P (O j b i)ᶜ ≤ ENNReal.ofReal (ζ / Bx.card / (4 * n)))
    (hrestore : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i,
      Wfine j b i ∩ O j b i ⊆ M j b i)
    (hMark : ∀ j ∈ S18CappedGoodLevels P D E s AH p c, ∀ b ∈ Bx, ∀ i, M j b i ⊆ Mark (j + σ) b)
    (htrials : (1 - 3 * p / 8) ^ n ≤ ζ / Bx.card / 4) :
    ∀ j ∈ S18CappedGoodLevels P D E s AH p c,
      j + σ ∈ {J : ℤ | P (⋃ b ∈ Bx, (Mark J b)ᶜ) ≤ ENNReal.ofReal (ζ / 2)} :=
  trial_radius_transport P (S18CappedGoodLevels P D E s AH p c) σ Bx hBx hn hp hp1 hζ
    Cap B₁ B₂ Wfull Wfine O O' M Mark
    (fun j hj b hb i => (show ENNReal.ofReal p ≤ _ from hj).trans (hlaw j b hb i))
    hB₁ hB₂ h1330 hO' hweyl hmeas hind hO hrestore hMark htrials

end PositiveQMetric

#print axioms PositiveQMetric.witness_prob_of_capped
#print axioms PositiveQMetric.fine_witness_prob
#print axioms PositiveQMetric.marks_in_all_boxes
#print axioms PositiveQMetric.trial_radius_transport
#print axioms PositiveQMetric.capped_levels_transport
