import PositiveQMetric.S01.OpenInputs4
import PositiveQMetric.Interfaces.I03Close
import PositiveQMetric.Prelim.E24I11Dense
import PositiveQMetric.S10.B2_LocalizedBundle
import PositiveQMetric.S14.BridgedSrcFinal

/-!
# SV-01.21, fifth round: Theorem 1.2 from the inputs still open at commit a67bd1407

SV-01.21; Theorem 1.2, paper text lines 144–170, completion p. 98, lines 5146–5156. Packet ASM-5
(worker ASM-5b; supersedes the first ASM-5 draft of this file, which went through IF-11's
contradictory label bundle). Ruling Q26: no field may carry a contradictory input, and every field
must be satisfiable as far as we can tell; the report `planning/reports/ASM-5.md` checks each.

Changes from `Theorem12OpenInputs4` (`S01/OpenInputs4.lean`, 8 fields, commit 2969c4fe4):

* **I03** (`sharpAttachment`, `sharpLemma54`): proved with no input beyond `0 < Q p`
  (`Interfaces.i03_holds_proved`, e296dae9c). Both fields go.
* **I05, I06** (`i05Section10`, `i06Section10`): from (9.8) for the convolution objective
  (`s10y_i05Section10Input`, `s10y_i06Section10Input`, d5c190d97): field `convBernstein`.
* **`XferS11Inputs`** (`xfer`): `s10y_xferS11Inputs` (d5c190d97) from `0 < Q p`, `convBernstein`,
  `I2` (field `prop112`) and `I8`, discharged by the empty core family (`asm5_s11Prop82_empty`).
* **I09** (`enhancedFieldDetermination`): `S14.i09_holds_src_bridged'` with SV-14.2 for the
  coupling's limit metric discharged (`S14.src_SV13_16`, a67bd1407); what is left per coupling is
  SV-14.14's replica bound (field `srcReplicaMixedBound`). PR-SV-14's further reduction
  `SrcMeshOpen` (`S14.i09_holds_src_open`) is not used: its clause `hind` asks exact independence
  of labels that share the random pin factor `e^{-ξ h_1(0)}` (PR-SV-14's F13), which fails.
* **I11** (`canonicalRigidityRest`): not through `i11_holds_close4` (its label input
  `S18LocalLabelConcentrationInput` is contradictory, `e24_allJ_false`), nor through
  `e24_i11_holds_close4_dense` as it stands, whose span and occupation inputs are uncapped: the
  span form forces "no singular point" (PR-SV-15 round 4), and neither is what the paper proves.
  Here (`asm5_i11_holds`): Lemma 2.9's density and dense labels from E-24's producer
  `e24_i11_pair_lemma29_inputs` (fields `pairMixedBound`, `pairMixedLocality`,
  `pairLabelLocality`); Lemmas 13.13/13.14 in the **length-capped** forms that SV-18.5/SV-18.6
  actually apply (fields `cappedOccupation`, `cappedSpan`; consumers re-proved with the caps:
  `asm5_capped_density_of_dense`, `asm5_capped_to_buffered`); and SV-18.23's predecessors (field
  `pairPredecessors`) instead of IF-11's scene data, whose `S18SceneDataSw` PR-SV-18 reports
  over-strong. The old forms imply the new ones (`asm5_cappedSpan_of_span`,
  `asm5_i11CappedSpan_of_span`, `asm5_i11CappedOccupation_of_uniform`).
* **I15**: no committed theorem; `strongRigidity` is unchanged.

The rest of the assembly is that of `sv01_21_theorem_1_2_open4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S01

/-! ## 1. Lemma 13.14's span envelope in the capped form SV-18.5 uses -/

/-- **Lemma 13.14 (span envelopes) in the length-capped, central form** that SV-18.5 applies:
for every length cap `Lcap` and endpoint margin `ρ` there are `Cs, as > 0` such that, outside
probability `≤ Cs e^{-as |Win(ε,R)|}`, for every unit-speed `A[K_{0,R}]`-geodesic of length
`≤ Lcap s_R(0)` and every central time `t ∈ [L/4, 3L/4]` whose point is at Euclidean distance
`≥ ρR` from both endpoints, at most a sixteenth of the levels of `Win(ε,R)` violate the
visit-span bound `AH s_r(z)` (`SpanGood`). This is `S18SpanEnvelopeInput` restricted to the
buffered witnesses of SV-18.5 (length `≤ ABuf s_R(0)`, margins `ρEnd R`); the uncapped form
forces the absence of singular points (PR-SV-15 round 4), which the paper does not prove. -/
def ASM5CappedSpanEnvelopeInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ) : Prop :=
  ∀ Lcap ρ : ℝ, 0 < Lcap → 0 < ρ → ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ε < 1 / 64 →
    P {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        L ≤ Lcap * s R 0 ω →
        ∀ t ∈ Icc (L / 4) (3 * L / 4), ρ * R ≤ dist (Q t : Space d) (Q 0 : Space d) →
          ρ * R ≤ dist (Q t : Space d) (Q L : Space d) →
          16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
            ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
              ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard}
      ≤ ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard))

/-- The uncapped span envelope implies the capped one (so the capped form is weaker). -/
theorem asm5_cappedSpan_of_span {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ} {AH : ℝ}
    (h : S18SpanEnvelopeInput P A s AH) : ASM5CappedSpanEnvelopeInput P A s AH := by
  intro Lcap ρ _ _
  obtain ⟨Cs, as, has, hS⟩ := h
  refine ⟨Cs, as, has, fun R hR ε hε hε64 => (measure_mono ?_).trans (hS R hR ε hε hε64)⟩
  intro ω hω hall
  apply hω
  intro L Q hgeo hunit _ t ht _ _
  have hL0 : 0 ≤ L := hgeo.1.1
  exact hall L Q hgeo hunit t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `SpanGood` is monotone in the span constant (nonnegative unit). -/
theorem asm5_spanGood_mono {d : ℕ} {s : ℝ → Space d → ℝ} (hs : ∀ r z, 0 ≤ s r z) {AH AH' : ℝ}
    (hle : AH ≤ AH') {P : ℝ → Space d} {L : ℝ} {x : Space d} {r : ℝ}
    (h : SpanGood s AH P L x r) : SpanGood s AH' P L x r := by
  intro z hz t₁ ht₁ t₂ ht₂ h1 h2
  exact (h z hz t₁ ht₁ t₂ ht₂ h1 h2).trans (mul_le_mul_of_nonneg_right hle (hs r z))

/-- The capped span envelope is monotone in the span constant (nonnegative unit). -/
theorem asm5_cappedSpan_mono {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ExtMetric (Space d)} {s : ℝ → Space d → Ω → ℝ}
    (hs : ∀ r z ω, 0 ≤ s r z ω) {AH AH' : ℝ} (hle : AH ≤ AH')
    (h : ASM5CappedSpanEnvelopeInput P A s AH) : ASM5CappedSpanEnvelopeInput P A s AH' := by
  intro Lcap ρ hL hρ
  obtain ⟨Cs, as, has, hS⟩ := h Lcap ρ hL hρ
  refine ⟨Cs, as, has, fun R hR ε hε hε64 => (measure_mono ?_).trans (hS R hR ε hε hε64)⟩
  intro ω hω hall
  apply hω
  intro L Q hgeo hunit hcap t ht h0 hLd
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_ ?_))
    (hall L Q hgeo hunit hcap t ht h0 hLd)
  · intro j hj
    exact ⟨hj.1, fun hgood => hj.2 (asm5_spanGood_mono (fun r z => hs r z ω) hle hgood)⟩
  · exact (HigherDimLQGMetric.s4c_scaleWin_finite hε hR).subset (fun j hj => hj.1)

/-- SV-18.5, deterministic core (`buffered_excluded_of_labels`) with the span envelope required
only along geodesics of length `≤ ABuf sR` and at central times `ρEnd R` away from the
endpoints — the only place the proof uses it. -/
theorem asm5_buffered_excluded_of_labels {d : ℕ} (A B : ExtMetric (Space d))
    (s : ℝ → Space d → ℝ) {C₀ c aH AH ε R sR aBuf ABuf ρBuf ρEnd : ℝ} (J : Set ℤ)
    (hC₀ : 0 < C₀) (hc0 : 0 ≤ c) (hcC : c < C₀) (haH : 0 < aH) (hAH : 0 < AH)
    (haA : aH ≤ AH) (hs : ∀ r z, 0 ≤ s r z)
    (hWfin : (HigherDimLQGMetric.scaleWin ε R).Finite)
    (hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R)
    (hJcard : (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ))
    (hsmallB : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R,
      Real.sqrt d * (9 / 2 * (64 : ℝ) ^ j) < ρBuf * R)
    (hsmallE : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R,
      Real.sqrt d * (7 / 2 * (64 : ℝ) ^ j) < ρEnd * R)
    (hloc : ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | LocalLabel A B s c aH AH x j}.ncard)
    (hspan : ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
      HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
      L ≤ ABuf * sR →
      ∀ t ∈ Icc (L / 4) (3 * L / 4), ρEnd * R ≤ dist (Q t : Space d) (Q 0 : Space d) →
        ρEnd * R ≤ dist (Q t : Space d) (Q L : Space d) →
        16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
            (HigherDimLQGMetric.scaleWin ε R).ncard)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C₀ * A (x, y)) :
    ¬ BufferedWitness A B (cappedConstraint (0 : Space d) R)
        (C₀ - (C₀ - c) * aH / AH / 8) sR aBuf ABuf (ρBuf * R) (ρEnd * R) := by
  rintro ⟨-, -, L, Q, hpos, hlo, hhi, hgeo, hunit, hcont, hratio, hclear, hend⟩
  have hLpos : 0 < L := lt_of_lt_of_le hpos hlo
  refine not_buffered_of_site_cover A B _ Q hLpos.le hC₀ hc0 hcC haH hAH haA hcomp
    hgeo hunit hcont ?_ hratio
  intro t ht
  have htI : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hloct := hloc (Q t : Space d) (Q t).2
  have hspant := hspan L Q hgeo hunit hhi t ht (hend t ht).1 (hend t ht).2
  have hG2fin : {j ∈ HigherDimLQGMetric.scaleWin ε R |
      ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.Finite :=
    hWfin.subset (fun j hj => hj.1)
  have hlt : {j ∈ HigherDimLQGMetric.scaleWin ε R |
      ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard <
      {j ∈ J | LocalLabel A B s c aH AH (Q t : Space d) j}.ncard := by
    have hlocR : (J.ncard : ℝ) ≤
        2 * ({j ∈ J | LocalLabel A B s c aH AH (Q t : Space d) j}.ncard : ℝ) := by
      exact_mod_cast hloct
    have hspanR : 16 * ({j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard : ℝ) ≤
        ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
      exact_mod_cast hspant
    have hW0 : (0 : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := Nat.cast_nonneg _
    have : ({j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard : ℝ) <
        ({j ∈ J | LocalLabel A B s c aH AH (Q t : Space d) j}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  obtain ⟨j, hjG1, hjG2⟩ := Set.not_subset.mp fun hsub =>
    absurd (Set.ncard_le_ncard hsub hG2fin) (not_le.mpr hlt)
  have hjW : j ∈ HigherDimLQGMetric.scaleWin ε R := hJW hjG1.1
  have hspanj : SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j) := by
    by_contra hbad
    exact hjG2 ⟨hjW, hbad⟩
  obtain ⟨z, hz, hno, hcross⟩ := hjG1.2
  have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  exact siteSuccess_of_label A B _ Q hcont (by linarith [ht.1]) (by linarith [ht.2])
    hr (hs _ _) (hclear t htI) (hend t ht).2 (hsmallB j hjW) (hsmallE j hjW)
    hz hno hcross (hspanj z hz)

/-- **SV-18.5 (Lemma 13.29, main assertion) from the dense label input and the capped span
envelope** (`e24_capped_density_of_dense` with `S18SpanEnvelopeInput` replaced by
`ASM5CappedSpanEnvelopeInput`; the span constants are taken after the buffered witness's length
cap `ABuf` and end margin `ρEnd`, which `S18UniformCappedDensityInput` fixes before `ε₀`). -/
theorem asm5_capped_density_of_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ aH AH pStar : ℝ} (hC₀ : 0 < C₀) (haH : 0 < aH) (hAH : 0 < AH) (haA : aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y))
    (hlabel : E24DenseLabelConcentrationInput P A B s C₀ aH AH pStar)
    (hspanI : ASM5CappedSpanEnvelopeInput P A s AH) :
    S18UniformCappedDensityInput P A B (fun R ω => s R 0 ω) C₀ aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := hspanI ABuf ρEnd hABuf hρEnd
  have hc0 : 0 ≤ c := by linarith
  have ha0 : 0 < min ac as := lt_min hac has
  have hM0 : 0 ≤ max Cc 0 + max Cs 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hε₂pos : 0 < min ρBuf ρEnd / (5 * (Real.sqrt d + 1)) :=
    div_pos (lt_min hρBuf hρEnd) (by positivity)
  have hε₁pos : 0 < (64 : ℝ) ^ (-(max 0 (4 * Real.log
      ((max Cc 0 + max Cs 0 + 1) / p) / min ac as) + 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (1 / 64) (min ((64 : ℝ) ^ (-(max 0 (4 * Real.log
      ((max Cc 0 + max Cs 0 + 1) / p) / min ac as) + 1)))
      (min ρBuf ρEnd / (5 * (Real.sqrt d + 1)))),
    lt_min (by norm_num) (lt_min hε₁pos hε₂pos), ?_⟩
  intro R hR hbuf ε hε
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεε₁ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₂ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 hR
  by_contra hdens
  have hdens' : (({j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c} : Set ℤ).ncard : ℝ) <
      (3 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
    unfold S18ScaleDensity at hdens
    exact not_le.mp hdens
  have hJcard := HigherDimLQGMetric.s4c_bad_scale_count hWfin
    (· ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c) hdens'
  set J := HigherDimLQGMetric.scaleWin ε R \ {j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c} with hJ
  have hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R := sdiff_subset
  have hJbad : ∀ j ∈ J, P {ω | CappedWitness (A ω) (B ω) 0 ((64 : ℝ) ^ j) c
      (s ((64 : ℝ) ^ j) 0 ω) AH} < ENNReal.ofReal pStar := by
    intro j hj
    have hjG : j ∉ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c :=
      fun hjG => hj.2 ⟨hj.1, hjG⟩
    exact not_le.mp hjG
  have hLJ := hL R hR ε hε0 hε64 J hJW hJcard hJbad
  have hSW := hS R hR ε hε0 hε64
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hincl : {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R)
      (C₀ - (C₀ - c) * aH / AH / 8) (s R 0 ω) aBuf ABuf (ρBuf * R) (ρEnd * R)} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard} ∪
      {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        L ≤ ABuf * s R 0 ω →
        ∀ t ∈ Icc (L / 4) (3 * L / 4), ρEnd * R ≤ dist (Q t : Space d) (Q 0 : Space d) →
          ρEnd * R ≤ dist (Q t : Space d) (Q L : Space d) →
          16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
            ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
              ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact asm5_buffered_excluded_of_labels (A ω) (B ω) (fun r z => s r z ω) J hC₀ hc0 hc2 haH
      hAH haA (fun r z => hs r z ω) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 hnot.1.2 hnot.2 hω
  have hnull : P {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} = 0 :=
    ae_iff.mp hcomp
  have hupper := (measure_mono (μ := P) hincl).trans ((measure_union_le (μ := P) _ _).trans
    (add_le_add (measure_union_le (μ := P) _ _) le_rfl))
  rw [hnull, add_zero] at hupper
  have hupper' := hupper.trans (add_le_add hLJ hSW)
  have hW0 : (0 : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := Nat.cast_nonneg _
  have hexpJ : Real.exp (-ac * J.ncard) ≤
      Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_left ac as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤ J.ncard)
      (by positivity) hac.le
    linarith
  have hexpW : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤
      Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_right ac as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤
        (HigherDimLQGMetric.scaleWin ε R).ncard) (by positivity) has.le
    linarith
  have hsum : ENNReal.ofReal (Cc * Real.exp (-ac * J.ncard)) +
      ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)) ≤
      ENNReal.ofReal ((max Cc 0 + max Cs 0) *
        Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4))) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cc 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpJ (le_max_right _ _))))
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cs 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpW (le_max_right _ _))))
  have htail := exp_tail_lt hM0 ha0 hp hWlong
  have hfinal := (hbuf.trans hupper').trans hsum
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  linarith

/-! ## 2. Lemma 13.13's occupation in the capped form SV-18.6 uses -/

/-- S18's `ParentOccupation` restricted to parents of length at most `Lcap` (Lemma 13.29's
parents have length at most `A_H s_r`; Lemma 13.13's interior bound carries the length, text
line 3410). Same statement as PR-SV-15's `S15.CappedParentOccupation` (uncommitted). -/
def ASM5CappedParentOccupation {d : ℕ} (A : ExtMetric (Space d)) (R η m Lcap : ℝ) : Prop :=
  ∀ (a b : ℝ) (P : ℝ → cappedConstraint (0 : Space d) R),
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) P a b →
    HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc a b) →
    b - a ≤ Lcap →
    cubicalRadius ((P a : Space d) - 0) = R / 2 →
    cubicalRadius ((P b : Space d) - 0) = 3 * R →
    ∀ w ∈ Icc a b, R ≤ cubicalRadius ((P w : Space d) - 0) →
      cubicalRadius ((P w : Space d) - 0) ≤ 2 * R →
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, dist (P t₁ : Space d) (P w) < η * R →
      dist (P t₂ : Space d) (P w) < η * R → t₂ - t₁ < m

/-- The uncapped predicate implies the capped one. -/
theorem asm5_parentOccupation_capped {d : ℕ} {A : ExtMetric (Space d)} {R η m : ℝ}
    (h : ParentOccupation A R η m) (Lcap : ℝ) : ASM5CappedParentOccupation A R η m Lcap :=
  fun a b P hg hu _ ha hb w hw h1 h2 t₁ ht₁ t₂ ht₂ hd₁ hd₂ =>
    h a b P hg hu ha hb w hw h1 h2 t₁ ht₁ t₂ ht₂ hd₁ hd₂

/-- SV-18.6, deterministic part (`buffered_of_capped`) with the occupation bound required only
for the capped witness's own parent, whose length is `≤ AH s`. -/
theorem asm5_buffered_of_capped {d : ℕ} (A B : ExtMetric (Space d)) {R c s AH aH η : ℝ}
    (hR : 0 < R) (hAH : 0 < AH) (haH : 0 < aH) (hη : 0 < η)
    (hcap : CappedWitness A B 0 R c s AH)
    (hcross : MiddleShellLowerCrossing A 0 R (aH * s))
    (hocc : ASM5CappedParentOccupation A R η (aH / 4 * s) (AH * s)) :
    BufferedWitness A B (cappedConstraint (0 : Space d) R) c s aH AH (3 / 4 * R) (η * R) := by
  obtain ⟨a, b, P, u, v, hab, hgeo, hunit, hcont, hlen, hPa, hPb, hau, huv, hvb, hPu, hPv,
    hmid, hratio⟩ := hcap
  have huvI : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hlenuv : A.len (fun t => (P t : Space d)) u v = ENNReal.ofReal (v - u) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hau, huv.le.trans hvb⟩ ⟨hau.trans huv.le, hvb⟩
      huv.le
  have hspos : 0 < s := by
    have : 0 < AH * s := by linarith
    exact pos_of_mul_pos_right this hAH.le
  have hlo : aH * s ≤ v - u := by
    have h1 := hcross (P u : Space d) (P v : Space d) hPu hPv
    have h2 : A ((P u : Space d), (P v : Space d)) ≤ ENNReal.ofReal (v - u) :=
      hlenuv ▸ A.le_len (fun t => (P t : Space d)) huv.le
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (h1.trans h2)
  have hfin : A.internal (cappedConstraint (0 : Space d) R) (P a, P b) ≠ ∞ := by
    rw [← hgeo.2, ExtMetric.len,
      curveLength_of_hasUnitSpeedOn_Icc hunit (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]
    exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) P u v :=
    constrained_geodesic_subconstraint A (subset_refl _) P hgeo hfin hau huv.le hvb
  have hshift := constrainedGeodesic_shift A _ hsub
  have hmaps : ∀ t ∈ Icc 0 (v - u), t + u ∈ Icc u v :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨by positivity, by positivity, v - u, fun t => P (t + u), by positivity, hlo,
    by linarith, hshift, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc (0 + u) (v - u + u)) := by
      rw [zero_add, sub_add_cancel]
      exact hasUnitSpeedOn_restrict hunit huvI (fun _ _ => rfl)
    exact hasUnitSpeedOn_comp_add hu
  · exact (hcont.mono huvI).comp (continuous_id.add continuous_const).continuousOn hmaps
  · simp only [zero_add, sub_add_cancel]
    rw [← hlenuv]
    exact hratio
  · intro t ht y hy
    obtain ⟨h1, h2⟩ := hmid (t + u) (hmaps t ht)
    have hyK : ¬ (R / 4 ≤ cubicalRadius (y - 0) ∧ cubicalRadius (y - 0) ≤ 4 * R) := hy
    have hd : cubicalRadius ((P (t + u) : Space d) - y) ≤ dist (P (t + u) : Space d) y := by
      rw [dist_eq_norm]; exact cubicalRadius_le_norm _
    have t1 := cubicalRadius_sub_le (P (t + u) : Space d) y 0
    have t2 := cubicalRadius_sub_le y (P (t + u) : Space d) 0
    have hsym := cubicalRadius_sub_comm (P (t + u) : Space d) y
    by_cases hlow : cubicalRadius (y - 0) < R / 4
    · linarith
    · have hhigh : 4 * R < cubicalRadius (y - 0) := by
        by_contra hc
        exact hyK ⟨not_lt.mp hlow, not_lt.mp hc⟩
      linarith
  · intro t ht
    have htI : t ∈ Icc 0 (v - u) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htu : t + u ∈ Icc a b := huvI (hmaps t htI)
    have huI : u ∈ Icc a b := ⟨hau, huv.le.trans hvb⟩
    have hvI : v ∈ Icc a b := ⟨hau.trans huv.le, hvb⟩
    constructor
    · by_contra hlt
      push Not at hlt
      simp only [zero_add] at hlt
      have hspan := hocc a b P hgeo hunit hlen hPa hPb u huI (le_of_eq hPu.symm)
        (by rw [hPu]; linarith) u huI (t + u) htu
        (by rw [dist_self]; positivity) hlt
      linarith [ht.1]
    · by_contra hlt
      push Not at hlt
      simp only [sub_add_cancel] at hlt
      have hspan := hocc a b P hgeo hunit hlen hPa hPb v hvI (by rw [hPv]; linarith)
        (le_of_eq hPv) (t + u) htu v hvI hlt (by rw [dist_self]; positivity)
      linarith [ht.2]

/-- **SV-18.6 (Lemma 13.29, last assertion) with the capped occupation** (`capped_to_buffered`
with `S18ParentOccupationInput` replaced by its length-capped form at the witness cap
`AH s_R(0)`). -/
theorem asm5_capped_to_buffered {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ AH qCap : ℝ} (hAH : 0 < AH) (hq : 0 < qCap)
    (hcrossI : S18MiddleCrossingQuantileInput P A s)
    (hoccI : ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ ASM5CappedParentOccupation (A ω) R η (κ * s R 0 ω) (AH * s R 0 ω)} ≤
        ENNReal.ofReal (q / 8)) :
    S18CappedToBufferedInput P A B (fun R ω => s R 0 ω) C₀ AH qCap := by
  obtain ⟨aH, haH, hX⟩ := hcrossI qCap hq
  obtain ⟨η, hη, hY⟩ := hoccI qCap (aH / 4) hq (by positivity)
  refine ⟨aH, AH, 3 / 4, η, haH, hAH, by norm_num, hη, ?_⟩
  intro c _ _ R hR hcap
  have hincl : {ω | CappedWitness (A ω) (B ω) 0 R c (s R 0 ω) AH} ⊆
      {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} ∪
      {ω | ¬ MiddleShellLowerCrossing (A ω) 0 R (aH * s R 0 ω)} ∪
      {ω | ¬ ASM5CappedParentOccupation (A ω) R η (aH / 4 * s R 0 ω) (AH * s R 0 ω)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact hnot.1.1 (asm5_buffered_of_capped (A ω) (B ω) hR hAH haH hη hω hnot.1.2 hnot.2)
  have hbound := (hcap.trans (measure_mono (μ := P) hincl)).trans
    ((measure_union_le (μ := P) _ _).trans (add_le_add (measure_union_le (μ := P) _ _) le_rfl))
  have hX' := hX R hR
  have hY' := hY R hR
  have h2 : ENNReal.ofReal qCap ≤
      P {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} + ENNReal.ofReal (qCap / 4) := by
    calc ENNReal.ofReal qCap ≤ _ := hbound
      _ ≤ P {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
            aH AH (3 / 4 * R) (η * R)} + ENNReal.ofReal (qCap / 8) +
            ENNReal.ofReal (qCap / 8) := add_le_add (add_le_add le_rfl hX') hY'
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  have h3 : ENNReal.ofReal qCap - ENNReal.ofReal (qCap / 4) ≤
      P {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R) c (s R 0 ω)
        aH AH (3 / 4 * R) (η * R)} := tsub_le_iff_right.mpr h2
  rw [← ENNReal.ofReal_sub _ (by positivity)] at h3
  change ENNReal.ofReal (qCap / 2) ≤ P {ω | BufferedWitness (A ω) (B ω)
    (cappedConstraint (0 : Space d) R) c (s R 0 ω) aH AH (3 / 4 * R) (η * R)}
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h3

/-! ## 3. Proposition 13.31 with the dense labels and the capped span and occupation -/

/-- `e24_s18_forward_scalar_unique_dense` with the span envelope and the reverse occupation in
their capped forms (and the reverse capped-to-buffered step through
`asm5_capped_to_buffered`). -/
theorem asm5_s18_forward_scalar_unique {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (Df Ef : Ω → C(Space d, ℝ) → ExtMetric (Space d)) (ξ : ℝ)
    (hs0 : ∀ r z ω, 0 ≤ s r z ω) (hspos : ∀ R z ω, 0 < R → 0 < s R z ω)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst P D E c₀) (hup : UpperConst P D E C₀)
    (hnd : ¬ ∀ᵐ ω ∂P, ∀ x y, D ω (x, y) = 0 ∨ D ω (x, y) = ∞)
    (hgeoD : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (D ω))
    (hgeoE : ∀ᵐ ω ∂P, S18UnitSpeedGeodesicInput (E ω))
    (htransDE : S18BufferedTranslationInput P D E s)
    (htransED : S18BufferedTranslationInput P E D s)
    {aUp AUp pUp aRev ARev pRev : ℝ}
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hlabelUp : E24DenseLabelConcentrationInput P D E s (optUpper P D E) aUp AUp pUp)
    (hspanUp : ASM5CappedSpanEnvelopeInput P D s AUp)
    (hlabelRev : E24DenseLabelConcentrationInput P E D s (optUpper P E D) aRev ARev pRev)
    (hspanRev : ASM5CappedSpanEnvelopeInput P E s ARev)
    (hcrossRev : S18MiddleCrossingQuantileInput P E s)
    (hoccRev : ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
      P {ω | ¬ ASM5CappedParentOccupation (E ω) R η (κ * s R 0 ω) (ARev * s R 0 ω)} ≤
        ENNReal.ofReal (q / 8))
    (hsuppression : ∀ b₂ : ℝ, (optUpper P D E)⁻¹ < b₂ →
      ((optUpper P E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((optUpper P E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput P D E (fun R ω => s R 0 ω) (optUpper P D E)
        AUp pUp ARev pRev b₂)
    (hDweyl : S18SimultaneousWeylInput P ξ D Df)
    (hEweyl : S18SimultaneousWeylInput P ξ E Ef) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂P,
      (∀ x y, E ω (x, y) = ENNReal.ofReal a * D ω (x, y)) ∧
      ∀ (f : C(Space d, ℝ)) (x y : Space d),
        Ef ω f (x, y) = ENNReal.ofReal a * Df ω f (x, y) := by
  obtain ⟨hC'pos, hbounds, hupDE, hupED⟩ := optimal_bounds_input hc₀ hlow hup hnd
  have hCpos : 0 < optUpper P D E :=
    lt_of_lt_of_le (inv_pos.mpr hC'pos) hbounds.2.1
  have hoptUp := optimal_buffered_witness P D E s hspos hgeoD htransDE
  have hoptRev : S18OptimalBufferedWitnessInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ := by
    rw [inv_inv]; exact optimal_buffered_witness P E D s hspos hgeoE htransED
  have hdenUp := asm5_capped_density_of_dense P D E s hCpos haUp (lt_of_lt_of_le haUp haAUp)
    haAUp hs0 hupDE hlabelUp hspanUp
  have hdenRev : S18UniformCappedDensityInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ aRev ARev pRev := by
    rw [inv_inv]
    exact asm5_capped_density_of_dense P E D s hC'pos haRev (lt_of_lt_of_le haRev haARev)
      haARev hs0 hupED hlabelRev hspanRev
  have hbufRev : S18CappedToBufferedInput P E D (fun R ω => s R 0 ω)
      ((optUpper P E D)⁻¹)⁻¹ ARev pRev :=
    asm5_capped_to_buffered P E D s (lt_of_lt_of_le haRev haARev) hpRev hcrossRev hoccRev
  exact s18_scalar_unique_of_density_and_suppression P D E (fun R ω => s R 0 ω) Df Ef ξ
    hbounds haUp haAUp hpUp haRev haARev hpRev hoptUp hoptRev hdenUp hdenRev hbufRev
    hsuppression hDweyl hEweyl


/-! ## 4. The I11 vocabulary and Proposition 13.31 for one canonical pair -/

open Assembly Interfaces

/-- The capped span envelope (`ASM5CappedSpanEnvelopeInput`) for a rule `D` at the pinned law,
in the raw unit of a profile `c` (IF-11's `I11SpanEnvelopeInput`, capped). -/
def ASM5I11CappedSpanInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (AH : ℝ) : Prop :=
  ASM5CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AH

/-- IF-11's span input implies the capped one. -/
theorem asm5_i11CappedSpan_of_span {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {AH : ℝ}
    (h : I11SpanEnvelopeInput p D c AH) : ASM5I11CappedSpanInput p D c AH :=
  asm5_cappedSpan_of_span h

/-- **Lemma 13.13 at every radius for capped parents** (length `≤ AH s_R(0)`), in the raw unit of
the profile `c` — the form SV-18.6 consumes (PR-SV-15's `I11CappedParentOccupationInput`,
uncommitted, has the same statement). -/
def ASM5I11CappedOccupationInput (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (AH : ℝ) : Prop :=
  ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
    i11Law p {h | ¬ ASM5CappedParentOccupation (i11Metric E h) R η (κ * i11RawUnit p c R 0 h)
      (AH * i11RawUnit p c R 0 h)} ≤ ENNReal.ofReal (q / 8)

/-- IF-11's uncapped radius-one occupation input implies the capped one at every radius, for
every rescaling profile (so the capped form is weaker). -/
theorem asm5_i11CappedOccupation_of_uniform {p : Parameters} (hU : I11UniformOccupationInput p)
    {E : Rule p} {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (AH : ℝ) :
    ASM5I11CappedOccupationInput p E c AH := by
  intro q κ hq hκ
  obtain ⟨η, hη, hb⟩ := i11_parentOccupation_of_profile hU hc q κ hq hκ
  refine ⟨η, hη, fun R hR => le_trans (measure_mono ?_) (hb R hR)⟩
  intro h hh hocc
  exact hh (asm5_parentOccupation_capped hocc _)

/-- **Proposition 13.31 for one pair of canonical `PreStrong` rules** from IF-11's round-4
per-pair data, with Lemma 2.9's labels in E-24's dense form, Lemma 13.13 / 13.14 in their
capped forms, and SV-18.23's predecessors (`I11SuppressionPredecessorsInput`) in place of
SV-18's scene data. The conversions are those of `e24_i11_pairInputsDense_of_close4`; the scalar
identity is `asm5_s18_forward_scalar_unique`. -/
theorem asm5_i11_pair_scalar (p : Parameters) (H : XferS11Inputs p) (est : UniformEstimates p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {c cD cE : ℝ → ℝ} {aUp AUp pUp aRev ARev pRev : ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c)
    (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (haUp : 0 < aUp) (haAUp : aUp ≤ AUp) (hpUp : 0 < pUp)
    (haRev : 0 < aRev) (haARev : aRev ≤ ARev) (hpRev : 0 < pRev)
    (hdDE : I11DensityInput p D E cD cE) (hdED : I11DensityInput p E D cE cD)
    (hlabelUp : E24I11DenseLabelInput p D E c (i11Upper p D E) aUp AUp pUp)
    (hspanUp : ASM5I11CappedSpanInput p D c AUp)
    (hlabelRev : E24I11DenseLabelInput p E D c (i11Upper p E D) aRev ARev pRev)
    (hspanRev : ASM5I11CappedSpanInput p E c ARev)
    (hocc : ASM5I11CappedOccupationInput p E c ARev)
    (hpred : I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∀ x y, E h (x, y) = ENNReal.ofReal a * D h (x, y) := by
  have hdenseDE := i11_profileDense_of_split H hD hDpre hE hEpre
    (i11_denseSplit_of_density H est hD hE hdDE)
  have hdenseED := i11_profileDense_of_split H hE hEpre hD hDpre
    (i11_denseSplit_of_density H est hE hD hdED)
  obtain ⟨htransDE, htransED⟩ := tl_i11BufferedTranslationInput_both p hD hE c
  obtain ⟨C₀, hC₀, hlow, hup, hnd⟩ := i11_comparison hcD hcE hdenseDE hdenseED
    (i11_pointFiniteness_of_xfer H hD) (i11_pointFiniteness_of_xfer H hE)
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hspos : ∀ R z h, 0 < R → 0 < i11RawUnit p c R z h := fun R z h hR =>
    mul_pos (hprof R hR).1 (Real.exp_pos _)
  have hsupp : ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ →
      ((i11Upper p E D)⁻¹)⁻¹ / 2 ≤ b₂ → b₂ < ((i11Upper p E D)⁻¹)⁻¹ →
      S18FixedThresholdSuppressionInput (i11Law p) (i11Metric D) (i11Metric E)
        (fun R h => i11RawUnit p c R 0 h) (i11Upper p D E) AUp pUp ARev pRev b₂ := by
    intro b₂ h1 h2 h3
    rw [inv_inv] at h2 h3
    obtain ⟨ι, β, L, hP⟩ := hpred b₂ h1 h2 h3
    exact s18_fixed_threshold_suppression_of_predecessors (i11_two_le_dim p) (i11Law p) id
      (i11_isNormalizedLGF_id p) ι β L (i11Metric D) (i11Metric E) _ hpUp hP
  obtain ⟨a, ha, hae⟩ := asm5_s18_forward_scalar_unique (i11Law p) (i11Metric D) (i11Metric E)
    (i11RawUnit p c) _ _ p.ξ.1 hs0 hspos (inv_pos.mpr hC₀) hlow hup hnd
    (i11_unitSpeedGeodesic_of_xfer H hD hDpre) (i11_unitSpeedGeodesic_of_xfer H hE hEpre)
    htransDE htransED haUp haAUp hpUp haRev haARev hpRev hlabelUp hspanUp hlabelRev hspanRev
    (i11_middleCrossing_of_profile H hprof) hocc hsupp (i11_weyl hDpre) (i11_weyl hEpre)
  exact ⟨a, ha, hae.mono fun _ hh => hh.1⟩

/-! ## 5. The remaining I11 inputs, one per owner -/

/-- I11, Lemma 2.9's mixed-success density (SV-14.14's event bound on rational annuli), both
orders, for every pair of canonical `PreStrong` rules with their profiles `cD`, `cE`. Owner:
**PR-SV-14** (`FullMixedEventBoundOn` for the pair; needs `MeshCoreEventBoundOn` for the pair and
`DInverseCrossingInput` for canonical rules). Consumer: `e24_i11_pair_lemma29_inputs`. -/
def ASM5PairMixedBoundInput (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∃ cD cE : ℝ → ℝ, (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
      S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
        (fun h => S14.LSCMetric.toFin (D h)) (fun h => S14.LSCMetric.toFin (E h))
        (fun r => cE r / cD r) ∧
      S14.FullMixedEventBoundOn S14.RatDyadic (i11Law p)
        (fun h => S14.LSCMetric.toFin (E h)) (fun h => S14.LSCMetric.toFin (D h))
        (fun r => cD r / cE r)

/-- I11, locality of mixed success in the paper's sandwich form (a local test of the field on
`ann z (a 2^{-m}) (b 2^{-m})` modulo constants between failure at `(ε, A)` and at `(ε/2, A/2)`),
both orders. Owner: **PR-SV-14 / INDEP-1** (SV-14.15–16 locality, §12 local rule, INDEP-1's
intrinsic tests). Consumer: `e24_i11_pair_lemma29_inputs`. -/
def ASM5PairMixedLocalityInput (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24MixedSuccessLocalTestInput p D E a b ∧
      E24MixedSuccessLocalTestInput p E D a b

/-- I11, locality of Lemma 13.29's capped-witness and lower-crossing events (a.e. measurable for
the field on `ann z (a 64^j) (b 64^j)` modulo constants), both orders, in the raw unit of every
rescaling profile of `E`. Owner: **PR-SV-13 / PR-SV-15 / PR-SV-11** (§12 local rule,
Proposition 13.10, Appendix A.2/A.8). Consumer: `e24_i11_pair_lemma29_inputs`. -/
def ASM5PairLabelLocalityInput (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24CappedLabelLocalityInput p D E c a b ∧
      E24CappedLabelLocalityInput p E D c a b

/-- I11, Lemma 13.14 (span envelopes) in the capped form, for a canonical `PreStrong` rule `D` in
the raw unit of a rescaling profile of a canonical `PreStrong` rule `E` (possibly `E = D`).
Owner: **PR-SV-15** (SV-15.14–15.16; `constrained_lemma_13_14_chain`, uncommitted). -/
def ASM5CappedSpanField (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ASM5I11CappedSpanInput p D c A₀

/-- I11, Lemma 13.13 (occupation) for capped parents at every radius, for every canonical
`PreStrong` rule in the raw unit of each of its rescaling profiles and every cap. Owner:
**PR-SV-15** (`i11_cappedParentOccupation`, uncommitted, from Lemma 12.9's shell density). -/
def ASM5CappedOccupationField (p : Parameters) : Prop :=
  ∀ E : Rule p, Canonical p E → PreStrong p E → ∀ c : ℝ → ℝ, I11RescalingProfile p E c →
    ∀ AH : ℝ, 0 < AH → ASM5I11CappedOccupationInput p E c AH

/-- I11, the predecessors of SV-18.23 (`I11SuppressionPredecessorsInput`: SV-18.3/.10–.12/
.14–.19/.21/.22's conclusions with their deterministic constants, at every inner reverse
threshold) at some span caps above any prescribed `A₀` and capped-witness levels below any
prescribed `p₀`. This replaces IF-11's `I11SceneInputs`, whose `S18SceneDataSw` asks for the
survivor restoration on every subset of the heavy bin and may be unsatisfiable (PR-SV-18 run c4;
the faithful `S18SceneDataSwA` and `i11_suppressionPredecessors_of_scenes_swa` are uncommitted;
`i11_suppressionPredecessors_of_scenes_sw` gives this input from the old scene data). Owner:
**PR-SV-18**. -/
def ASM5PairPredecessorField (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
    ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
      pRev ≤ p₀ ∧ I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev

/-- **Assembly row I11** (`CanonicalRigidityStatement`) from XFER-1's bundle, I06 and the six
I11 inputs above: E-24's Lemma 2.9 producers for the density and the dense labels, the capped
span and occupation, and SV-18.23's predecessors. -/
theorem asm5_i11_holds (p : Parameters) (H : XferS11Inputs p) (est : UniformEstimates p)
    (hmix : ASM5PairMixedBoundInput p) (hmixLoc : ASM5PairMixedLocalityInput p)
    (hlabLoc : ASM5PairLabelLocalityInput p) (hspan : ASM5CappedSpanField p)
    (hocc : ASM5CappedOccupationField p) (hpredF : ASM5PairPredecessorField p) :
    CanonicalRigidityStatement p := by
  intro D E hD hDpre hE hEpre
  obtain ⟨c, hc0, hprof⟩ := i11_exists_rescalingProfile p est hE hEpre
  obtain ⟨cD, cE, hcD, hcE, hfullDE, hfullED⟩ := hmix D E hD hDpre hE hEpre
  obtain ⟨a, b, ha, hab, hmixDE, hmixED⟩ := hmixLoc D E hD hDpre hE hEpre
  obtain ⟨a', b', ha', hab', hlabDE, hlabED⟩ := hlabLoc D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨hdDE, hdED, aH₀, pS₀, haH₀, hpS₀, hlab⟩ := e24_i11_pair_lemma29_inputs p H est hD
    hDpre hE hEpre hc0 hprof hcD hcE hfullDE hfullED ha hab hmixDE hmixED ha' hab' hlabDE hlabED
  obtain ⟨AD, hAD, hspanD⟩ := hspan D E hD hDpre hE hEpre c hc0 hprof
  obtain ⟨AE, hAE, hspanE⟩ := hspan E E hE hEpre hE hEpre c hc0 hprof
  obtain ⟨AUp, pUp, ARev, pRev, hAUp, hpUp, hpUp₀, hARev, hpRev, hpRev₀, hX⟩ :=
    hpredF D E hD hDpre hE hEpre c hc0 hprof pS₀ (max AD AE) hpS₀ (lt_max_of_lt_left hAD)
  have hs0 : ∀ r z h, 0 ≤ i11RawUnit p c r z h := fun r z h =>
    mul_nonneg (hc0 r) (Real.exp_pos _).le
  have hADUp : AD ≤ AUp := (le_max_left _ _).trans hAUp
  have hAERev : AE ≤ ARev := (le_max_right _ _).trans hARev
  set aH := min aH₀ (min AD AE) with haH_def
  have haH : 0 < aH := lt_min haH₀ (lt_min hAD hAE)
  have haHUp : aH ≤ AUp := (min_le_right _ _).trans ((min_le_left _ _).trans hADUp)
  have haHRev : aH ≤ ARev := (min_le_right _ _).trans ((min_le_right _ _).trans hAERev)
  have hlabelUp := (hlab aH pUp (i11Upper p D E) AUp haH (min_le_left _ _) hpUp₀).1
  have hlabelRev := (hlab aH pRev (i11Upper p E D) ARev haH (min_le_left _ _) hpRev₀).2
  exact asm5_i11_pair_scalar p H est hD hDpre hE hEpre hc0 hprof hcD hcE haH haHUp hpUp haH
    haHRev hpRev hdDE hdED hlabelUp (asm5_cappedSpan_mono hs0 hADUp hspanD) hlabelRev
    (asm5_cappedSpan_mono hs0 hAERev hspanE)
    (hocc E hE hEpre c hprof ARev (hAE.trans_le hAERev)) hX


/-! ## 6. XFER-1's bundle and I06 from (9.8) and Proposition 11.2 -/

/-- **The empty core family satisfies `S11Prop82`** (S11's import of Proposition 8.2 /
Theorem 11.1(4)): every field is quantified over the countable core type `Core`, and nothing
requires it to be nonempty (PR-SV-10 round 3; PR-SV-11 round 7 has the same construction in the
uncommitted `S11/XferProp82.lean`, `s11Prop82_empty`). -/
def asm5_s11Prop82_empty (p : Parameters) (ε : ℕ → Scale) : S11.S11Prop82 p ε where
  Core := Empty
  countable := inferInstance
  I := Empty.elim
  O := Empty.elim
  Ipre := Empty.elim
  Opre := Empty.elim
  hIbuffer := fun c => c.elim
  hObuffer := fun c => c.elim
  hIOpre := fun c => c.elim
  K := Empty.elim
  compact := fun c => c.elim
  α := Empty.elim
  αlim := Empty.elim
  tendsto_α := fun c => c.elim
  αlim_lt := fun c => c.elim
  mass := Empty.elim
  measurable_mass := fun c => c.elim
  mass_moment := fun c => c.elim
  network := fun c => c.elim

/-- **`XferS11Inputs.I8` holds along every cutoff sequence** (the empty core family). -/
theorem asm5_xferI8 (p : Parameters) :
    ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop82 p ε) :=
  fun ε _ => ⟨asm5_s11Prop82_empty p ε⟩

/-- **XFER-1's bundle from (9.8) and Proposition 11.2 in S11's form** (`I8` discharged). -/
theorem asm5_xferS11Inputs (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop112 p ε)) :
    Interfaces.XferS11Inputs p :=
  s10y_xferS11Inputs p hQ hb hI2 (asm5_xferI8 p)

/-- **Theorem 1.2's `UniformEstimates` (I06's conclusion) from (9.8) alone**: I03 proved, I04
proved, I05 and I06 through PR-SV-10-B2's corrected bundle. -/
theorem asm5_uniformEstimates (p : Parameters) (hQ : 0 < Q p)
    (hb : S10yConvBernsteinInputs p) : UniformEstimates p :=
  Interfaces.i06_holds_closed p hQ (s10y_i06Section10Input p hb) (Interfaces.i01_holds p)
    (Interfaces.i02_exponent p) (Interfaces.i03_holds_proved p hQ) (Interfaces.i04_holds_all p)
    (Interfaces.i05_holds_closed p hQ (Interfaces.i02_exponent p) (s10y_i05Section10Input p hb))

/-- PR-SV-14 round 5's reduction of the I09 field: `SrcMeshOpen` on every coupling gives
SV-14.14's replica bound (`S14.SrcMeshOpen.fullMixed`). -/
theorem asm5_srcReplicaMixedBound_of_open (p : Parameters) [NeZero p.d]
    (H : Interfaces.XferS11Inputs p)
    (hin : ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11.S11Prop112 p ε)
      (I8 : S11.S11Prop82 p ε) (C : S11.SrcCoupling p ε I2 I8), Nonempty (S14.SrcMeshOpen C))
    (ε : ℕ → Scale) (hε : Tendsto ε atTop smallScales) (I2 : S11.S11Prop112 p ε)
    (I8 : S11.S11Prop82 p ε) (C : S11.SrcCoupling p ε I2 I8) :
    S14.FullMixedEventBoundOn S14.RatDyadic
      (S15.replicaLaw (C.P.map C.noiseLim) (Interfaces.i09CloseKernel C))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCode C x.2.1))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCode C x.2.2)) (fun _ => 1) :=
  (hin ε hε I2 I8 C).some.fullMixed p.dimension H hε

/-! ## 7. The open inputs and Theorem 1.2 -/

/-- The inputs of Theorem 1.2 that no committed theorem supplies (state of commit a67bd1407),
one field per owner. Ten fields. See `planning/reports/ASM-5.md` for the satisfiability notes
(fields `prop112` and the `hind` clause of `srcMeshOpen` are flagged there). -/
structure Theorem12OpenInputs5 (p : Parameters) : Prop where
  /-- I05, I06 and `XferS11Inputs`' Theorem 11.1(1)–(3): Proposition 9.3 / (9.8) for the
  convolution objective on deterministic menu families. Owner: **PR-SV-09**
  (`s09_conv_networkBernsteinInput_split`, uncommitted `S09/BridgedConvS10.lean`, open hypothesis
  `hblocks : S09BlockPresentation`); consumer PR-SV-10-B2 (`s10y_*`). -/
  convBernstein : S10yConvBernsteinInputs p
  /-- `XferS11Inputs.I2`: Proposition 11.2 in S11's form `S11Prop112` (annular template, finite
  rational menus, measurable success bits with the prelimit attachment/connector events, and an
  E-24 label system for them at every cutoff index and scale). Owner: **PR-SV-10** (Proposition
  11.2) with **PR-SV-11** (S11's form) and E-24 (label system). Flag: PR-SV-11 round 7
  (uncommitted `S11/Prop112Allowed.lean`) argues that the labels at cutoffs coarser than the
  annulus cannot be produced by the paper's construction; corrected form `S11Prop112A`, which
  needs `XferS11Inputs.I2` retyped (orchestrator decision). -/
  prop112 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop112 p ε)
  /-- I09: SV-14.14's mixed-success event bound on rational annuli for the two conditional
  replicas of every source-model coupling (the second component of PR-SV-14's
  `I09SrcCouplingInputs'`; the first, SV-14.2 for the limit metric, is `S14.src_SV13_16`).
  Owner: **PR-SV-14** (SV-14.11–14.14). PR-SV-14 round 5 reduces it to `SrcMeshOpen`
  (`asm5_srcReplicaMixedBound_of_open`), but that bundle's `hind` asks exact independence of
  labels that all carry the common random pin `e^{-ξ h_1(0)}` (PR-SV-14 finding F13), which
  fails for nondegenerate labels; so the bound itself is kept here (see the report). -/
  srcReplicaMixedBound : ∀ [NeZero p.d] (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales)
    (I2 : S11.S11Prop112 p ε) (I8 : S11.S11Prop82 p ε) (C : S11.SrcCoupling p ε I2 I8),
    S14.FullMixedEventBoundOn S14.RatDyadic
      (S15.replicaLaw (C.P.map C.noiseLim) (Interfaces.i09CloseKernel C))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCode C x.2.1))
      (fun x => S14.LSCMetric.toFin (Interfaces.i09CloseCode C x.2.2)) (fun _ => 1)
  /-- I11: SV-14.14's mixed-success event bound for every canonical pair, both orders. Owner:
  **PR-SV-14**. -/
  pairMixedBound : ASM5PairMixedBoundInput p
  /-- I11: locality of mixed success (sandwich form), both orders. Owner: **PR-SV-14 /
  INDEP-1**. -/
  pairMixedLocality : ASM5PairMixedLocalityInput p
  /-- I11: locality of Lemma 13.29's capped-witness and lower-crossing events, both orders.
  Owner: **PR-SV-13 / PR-SV-15 / PR-SV-11**. -/
  pairLabelLocality : ASM5PairLabelLocalityInput p
  /-- I11: Lemma 13.14's span envelope, length-capped (replaces the uncapped
  `I11SpanEnvelopeInput`). Owner: **PR-SV-15**. -/
  cappedSpan : ASM5CappedSpanField p
  /-- I11: Lemma 13.13's occupation for capped parents (replaces the uncapped
  `I11UniformOccupationInput`). Owner: **PR-SV-15**. -/
  cappedOccupation : ASM5CappedOccupationField p
  /-- I11: SV-18.23's predecessors for every canonical pair (replaces IF-11's scene data).
  Owner: **PR-SV-18**. -/
  pairPredecessors : ASM5PairPredecessorField p
  /-- Interface I15 (Theorem 13.46), no committed theorem. Owner: **PR-SV-21** (IF-15),
  SV-21.4–21.19. -/
  strongRigidity : StrongRigidityStatement p

/-- Theorem 1.2 in ASM-0's form from the fifth-round open inputs. -/
theorem sv01_21_theorem_1_2_open5 (p : Parameters) (hQ : 0 < Q p)
    (h : Theorem12OpenInputs5 p) : Theorem12Statement p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have normalizer : NormalizerStatement p := Interfaces.i01_holds p
  have exponent : ExponentStatement p := Interfaces.i02_exponent p
  have estimates : UniformEstimates p := asm5_uniformEstimates p hQ h.convBernstein
  have xfer : Interfaces.XferS11Inputs p := asm5_xferS11Inputs p hQ h.convBernstein h.prop112
  have compactness : SubsequenceCompactness p :=
    S11.s11_subsequenceCompactness xfer.hQ xfer.I1 xfer.I2c
      (S11.pointMoment_of_internal xfer.I3) (fun ε hε => (xfer.I2 ε hε).some)
      (fun ε hε => (xfer.I8 ε hε).some)
  have determination : FieldDeterminationStatement p :=
    S14.i09_holds_src_bridged' p xfer fun ε hε I2 I8 C =>
      ⟨S14.src_SV13_16 xfer estimates hε C, h.srcReplicaMixedBound ε hε I2 I8 C⟩
  have reconstruction : ReconstructionStatement p :=
    Interfaces.xfer_i10_holds xfer determination
  have canonicalRigidity : CanonicalRigidityStatement p :=
    asm5_i11_holds p xfer estimates h.pairMixedBound h.pairMixedLocality h.pairLabelLocality
      h.cappedSpan h.cappedOccupation h.pairPredecessors
  have covariance : ExactCovarianceStatement p := Interfaces.i12_holds_proved p
  have referenceLaw : ReferenceLawStatement p := Interfaces.xfer_i13_holds xfer
  obtain ⟨φ, C, _hφ, hC⟩ := compactness openScales3 openScales3_tendsto
  obtain ⟨D₀, hD₀Borel, hD₀graph⟩ := determination (openScales3 ∘ φ) C hC
  have hD₀ : Canonical p D₀ := ⟨hD₀Borel, openScales3 ∘ φ, C, hC, hD₀graph⟩
  obtain ⟨D, hD, hPre, _hVersion⟩ := reconstruction D₀ hD₀
  have hCov : ExactCovariance p D := covariance estimates canonicalRigidity D hD hPre
  have hStrong : Strong p D := ⟨hQ, hPre, hCov⟩
  have hLaw : ReferenceLawRegular D := referenceLaw D hD hPre hCov
  have hGood : Interfaces.I14OriginalSpaceGoodInput p :=
    Interfaces.I14OriginalSpaceGoodInput_holds xfer
  obtain ⟨hNorm, hcubeD⟩ := Interfaces.i14_normalized p hGood D hD hPre hCov
  obtain ⟨hConv, hRefConv⟩ := Interfaces.i14_convergence p compactness determination
    reconstruction canonicalRigidity hGood D hD hPre hNorm hLaw hcubeD
  have hRatios : RegularVariation p := Interfaces.i14_regular_variation p estimates D hPre hCov hConv
  have hUnique : UniqueStrong p D := h.strongRigidity D hD hStrong hNorm
  have hGeometry : Geometry p D := by
    refine Interfaces.i16_geometry_of_ae D ?_
      (Interfaces.I10DeterministicPointFinitenessInput_holds xfer D hD)
    filter_upwards [Interfaces.xfer_ae_isLength xfer hD,
      Interfaces.I13CanonicalBoundedBallsInput_holds xfer D hD,
      Interfaces.xfer_ae_localIntrinsicRationalDensity xfer hD] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hMedian : ∀ m : ℝ≥0∞,
      SupercriticalLQGUniqueness.IsMedian (HigherDimLQGMetric.normLGFLaw p.d) (reference D) m ↔
        m = 1 := by
    obtain ⟨m₀, hm₀, hm₀Unique⟩ := hLaw.2.2.2
    have hOne : (1 : ℝ≥0∞) = m₀ := hm₀Unique 1 hNorm
    intro m
    constructor
    · intro hm
      exact (hm₀Unique m hm).trans hOne.symm
    · rintro rfl
      exact hNorm
  exact ⟨normalizer, exponent, D, hStrong, hNorm, hConv, hRefConv,
    ⟨hLaw, hMedian⟩, hRatios, hUnique, hGeometry⟩

/-- SV-01.21: the conclusion of the frozen `STMTREC.theorem12`, verbatim, from its premise
`0 < upperExponent p` and the fifth-round open inputs. -/
theorem sv01_21_frozen_theorem12_open5 (p : Parameters)
    (hQ : 0 < STMTREC.upperExponent p) (h : Theorem12OpenInputs5 p) :
    ∃ q : Scale, STMTREC.upperExponent p = (q.1 : EReal) ∧
      Tendsto (fun ε : Scale => Real.log (Assembly.a p ε) / Real.log ε.1)
        Assembly.smallScales (𝓝 (1 - p.ξ.1 * q.1)) ∧
      (∀ r : Scale, Tendsto
        (fun ε : Scale => Assembly.a p (Assembly.mulScale r ε) / Assembly.a p ε)
        Assembly.smallScales (𝓝 (r.1 ^ (1 - p.ξ.1 * q.1)))) ∧
      ∃ D : Assembly.Rule p,
        STMTREC.IsStrongAssignment p q D ∧
        Assembly.Normalized D ∧
        Assembly.JointConvergence p D ∧
        Assembly.ReferenceConvergence p D ∧
        (AEMeasurable (Assembly.reference D) (HigherDimLQGMetric.normLGFLaw p.d) ∧
          (∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
            0 < Assembly.reference D h ∧ Assembly.reference D h < ∞) ∧
          (∀ t : ℝ≥0∞, HigherDimLQGMetric.normLGFLaw p.d
            {h | Assembly.reference D h = t} = 0) ∧
          ∀ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian
            (HigherDimLQGMetric.normLGFLaw p.d) (Assembly.reference D) m ↔ m = 1) ∧
        (∀ E : Assembly.Rule p, STMTREC.IsStrongAssignment p q E →
          (∃ c : ℝ, 0 < c ∧ Assembly.WeylEquivalent E D c) ∧
          (Assembly.Normalized E → Assembly.WeylEquivalent E D 1)) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → Distribution p.d), HigherDimLQGMetric.IsNormalizedLGF h P →
          (∀ᵐ ω ∂P, Assembly.OneCompleteGeodesicComponent (D (h ω)) ∧
            Assembly.BoundedSetsEuclideanBounded (D (h ω))) ∧
          ∀ (U : TopologicalSpace.Opens (Space p.d)),
            IsConnected (U : Set (Space p.d)) →
            ∀ (x y : Space p.d), x ∈ U → y ∈ U →
              ∀ᵐ ω ∂P, Assembly.internal (D (h ω)) U x y < ∞ := by
  have hQ' : 0 < Q p := by
    rw [frozen_upperExponent_eq] at hQ
    exact_mod_cast hQ
  exact sv01_21_frozen_theorem12 p hQ (sv01_21_theorem_1_2_open5 p hQ' h)

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.asm5_cappedSpan_of_span
#print axioms PositiveQMetric.S01.asm5_capped_density_of_dense
#print axioms PositiveQMetric.S01.asm5_capped_to_buffered
#print axioms PositiveQMetric.S01.asm5_s18_forward_scalar_unique
#print axioms PositiveQMetric.S01.asm5_i11CappedOccupation_of_uniform
#print axioms PositiveQMetric.S01.asm5_i11_pair_scalar
#print axioms PositiveQMetric.S01.asm5_i11_holds
#print axioms PositiveQMetric.S01.asm5_s11Prop82_empty
#print axioms PositiveQMetric.S01.asm5_xferS11Inputs
#print axioms PositiveQMetric.S01.asm5_uniformEstimates
#print axioms PositiveQMetric.S01.asm5_srcReplicaMixedBound_of_open
#print axioms PositiveQMetric.S01.sv01_21_theorem_1_2_open5
#print axioms PositiveQMetric.S01.sv01_21_frozen_theorem12_open5
