import PositiveQMetric.S06.ExponentGap
import PositiveQMetric.S06.LowEvent
import PositiveQMetric.S06.Concentration
import PositiveQMetric.S06.Extraction
import PositiveQMetric.S03.DistanceLaws
import PositiveQMetric.S06.PointLimits

/-!
# Proposition 6.2: the crossing and upper point exponents coincide

SV-06.16 of `blueprint/SV-06.md` (with SV-06.12–SV-06.15 instantiated on the actual objects);
Proposition 6.2, paper p. 27, text lines 1438–1476: "If the upper point exponent `Qp` in (4.3) is
positive, then `Qa = Qp`."

`s06_crossingExponent_eq_upperPointExponent` instantiates the contradiction
`s06_no_exponent_gap` with

* the literal infimum `Fₙ,ₘ,λ` (`s06_fieldF`) of (6.2) with density `exp(ξXₙ)`, barriers (5.9) of
  the sharp fields `Hₖ`, normalization `Cₙ`;
* the literal internal LFPP distance `Dₙ(x,y;U)` (`weightedDistanceIn ξ Xₙ U`);
* SV-06.7 (`measurable_s06_fieldF`, `networkF_ge_two`, `integrable_log_s06_fieldF_of_compactSup`),
  SV-06.11 with Lemma 2.4 (`s06_logF_concentration`), SV-06.12 (`s06_low_event`), SV-06.15
  (`s06_extract_attachment_points`), symmetry and the triangle inequality of `Dₙ` (landed in
  `S03/DistanceLaws`).

The parameters are chosen in the source order: `τ = Qp log 2/32`, `ε₁ = ξQp log 2/16`,
`ε = min(g/32, τ/32)`; then the slack-dependent data of §5 (hypothesis `hslack`: for every barrier
tolerance `ε` and attachment slack `ε₁` the envelope slacks can be chosen so that the inputs of
Lemmas 5.1–5.5 and Lemma 2.7 hold); then, inside `s06_no_exponent_gap`, the integer `λ`.

Inputs (all in `S06/Inputs.lean`): `S02CoordinateRealizationInput`, `S02CompactSupInput`,
`S02CenterPairQuantileInput`, `S05CrossingEnvelopeExponentInput`, `S05ContactSequenceInput`,
`S05ContactCrossingInput`, `S05TargetMenuInput`, `S05CheapArmsInput`, `S05AttachmentInput`.
The inequality `Qa ≤ Qp` (end of §4.1) is the input `S04ExponentOrderInput`.
`s06_proposition_6_2` adds SV-06.17: the full integer point limit (6.4) and its extension to
real cutoffs, uniformly over fractional parts.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The penalty parameter `max λ 1`, equal to `λ` in the source range `λ ≥ 1`. -/
def s06_penaltyParam (lam : ℝ) : NetworkPenaltyParameter := ⟨max lam 1, le_max_right _ _⟩

theorem s06_penaltyParam_eq {lam : ℝ} (h : 1 ≤ lam) : s06_penaltyParam lam = ⟨lam, h⟩ :=
  Subtype.ext (max_eq_left h)

/-- **Proposition 6.2 (SV-06.16).** If `Qp > 0` (and `Qa ≤ Qp`, end of §4.1), then `Qa = Qp`,
conditional on the named inputs from §§2 and 5. -/
theorem s06_crossingExponent_eq_upperPointExponent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (X : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hreal : S02CoordinateRealizationInput P W K q H X) (hsup : S02CompactSupInput P X)
    (U Kwork : Set (Space d)) {ξ Qa Qp α : ℝ} (hξ : 0 < ξ) (hQp : 0 < Qp)
    (hQaQp : S04ExponentOrderInput Qa Qp) (b : ℕ → ℝ)
    (hslack : ∀ ε ε₁ : ℝ, 0 < ε → 0 < ε₁ → ε₁ < ξ * Qp * Real.log 2 / 2 →
      ∃ (Cn B : ℕ → ℝ) (N : ℕ → ℕ) (Menu : ℕ → Finset (NetworkGeometry d))
        (Crosses : (ℝ → Space d) → Prop) (A CW cI : ℝ) (C₀ : ℕ),
        (∀ n, 0 < Cn n) ∧ (∀ n, 0 < B n) ∧ 0 ≤ CW ∧ 0 < cI ∧
        S05CrossingEnvelopeExponentInput Cn ξ Qa ∧
        S05ContactSequenceInput b B ξ Qp N ∧
        S05ContactCrossingInput P ξ X U Crosses Cn N ∧
        S05TargetMenuInput U Kwork Menu A CW cI ∧
        S05CheapArmsInput P ξ α ε (3 / 2) H X U Crosses Cn Menu C₀ ∧
        S05AttachmentInput P ξ α Qp ε₁ CW H X U Kwork B ∧
        S02CenterPairQuantileInput P ξ X U Menu b) :
    Qa = Qp := by
  classical
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  by_contra hne
  have hgap : Qa < Qp := lt_of_le_of_ne hQaQp hne
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the parameters, in the source order
  set τ : ℝ := Qp * Real.log 2 / 32 with hτ_def
  set ε₁ : ℝ := ξ * Qp * Real.log 2 / 16 with hε₁_def
  set ε : ℝ := min (ξ * (Qp - Qa) * Real.log 2 / 32) (τ / 32) with hε_def
  have hτ : 0 < τ := by positivity
  have hε₁ : 0 < ε₁ := by positivity
  have hgpos : 0 < ξ * (Qp - Qa) * Real.log 2 := by
    have := sub_pos.mpr hgap; positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεg : ε < ξ * (Qp - Qa) * Real.log 2 / 16 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hετ : ε < τ / 16 := (min_le_right _ _).trans_lt (by linarith)
  have hτs : 2 * ξ * τ < ξ * Qp * Real.log 2 / 8 := by
    have : 2 * ξ * τ = ξ * Qp * Real.log 2 / 16 := by rw [hτ_def]; ring
    rw [this]; linarith [show 0 < ξ * Qp * Real.log 2 from by positivity]
  have hε₁s : ε₁ < ξ * Qp * Real.log 2 / 8 := by
    rw [hε₁_def]; linarith [show 0 < ξ * Qp * Real.log 2 from by positivity]
  have hε₁2 : ε₁ < ξ * Qp * Real.log 2 / 2 := by
    rw [hε₁_def]; linarith [show 0 < ξ * Qp * Real.log 2 from by positivity]
  -- the slack-dependent data of §5
  obtain ⟨Cn, B, N, Menu, Crosses, A, CW, cI, C₀, hCn, hB, hCW, hcI, hCexp, hcontact, hcross,
    hmenu, harms, hattach, hmed⟩ := hslack ε ε₁ hε hε₁ hε₁2
  obtain ⟨hN, hbN, hBN⟩ := hcontact
  have hCN : Tendsto (fun j => Real.log (Cn (N j)) / (N j : ℝ)) atTop
      (𝓝 (-(1 - ξ * Qa) * Real.log 2)) := hCexp.comp hN.tendsto_atTop
  obtain ⟨⟨V, hV, hq⟩, v, hv, hR⟩ := hreal
  choose R hRm hRcov hRae using hR
  -- measurability and integrable suprema of the sharp fields
  have hHm (k : ℕ) : Measurable (H k) :=
    ContinuousMap.measurable_iff_eval.mpr (fun x => (hsharp k).measurable x)
  have hHsup (Kc : Set (Space d)) (hKc : IsCompact Kc) (k : ℕ) :
      Integrable (fun ω => ⨆ x : Kc, |H k ω x|) P :=
    HigherDimLFPP.IsBandVersion.integrable_iSup_abs_of_isCompact K.property hW
      (dyadicScale (k : ℝ≥0)).property (hsharp k) hKc
  -- SV-06.11 with Lemma 2.4: one constant before every datum and `λ`
  obtain ⟨D, hD, hconcD⟩ := s06_logF_concentration K hCW hcI ξ hV
  -- SV-06.12
  obtain ⟨m₀, c₀, hc₀, hlow⟩ := s06_low_event P ξ α ε hε H X U Kwork Crosses Cn hCn N Menu
    A CW cI C₀ hmenu hcross harms
  obtain ⟨-, hmenu'⟩ := hmenu
  -- the functional
  let F : NetworkGeometry d → ℕ → ℕ → ℝ → Ω → ℝ := fun T n m lam ω =>
    s06_fieldF T ξ α (fun k => H k ω) (X n ω) m n ⟨Cn n, hCn n⟩ (s06_penaltyParam lam)
  have hFi : ∀ (T : NetworkGeometry d) (n m : ℕ) (lam : ℝ), T ∈ Menu m →
      Integrable (fun ω => Real.log (F T n m lam ω / Cn n)) P := by
    intro T n m lam hT
    have hTU : T.ambient = U := ((hmenu' m).2 T hT).1
    have hK : IsCompact (closure T.ambient) := T.ambient_bounded.isCompact_closure
    exact integrable_log_s06_fieldF_of_compactSup T hK subset_closure (hXm n) hHm
      (hsup _ hK n) (fun k => hHsup _ hK k) ξ α m n ⟨Cn n, hCn n⟩ (s06_penaltyParam lam)
  refine s06_no_exponent_gap P (Θ := NetworkGeometry d) (X := Space d) hξ hQp hgap hτ hτs
    hε₁s hε hεg hετ b Cn B hCn hB N hN hbN hBN hCN (fun m T => T ∈ Menu m) F
    (fun T n m lam => measurable_s06_fieldF T (hXm n) hHm ξ α m n _ _)
    (fun T n m lam ω => networkF_ge_two T (s06_fieldDensity ξ (X n ω))
      (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) ⟨Cn n, hCn n⟩
      (s06_penaltyParam lam)) hFi D hD ?_ m₀ C₀ c₀ hc₀ ?_
    (fun T => T.center) (fun T => T.target)
    (fun n x y ω => weightedDistanceIn ξ (X n ω) U x y)
    (fun m n z x ω => s06_barrier (fun k => H k ω) m n z α x)
    (fun n x y w ω => weightedDistanceIn_triangle ξ (X n ω).continuous U x y w)
    (fun n x y ω => weightedDistanceIn_comm ξ (X n ω).continuous U x y) ?_ ?_ ?_ ?_
  · -- SV-06.11 with Lemma 2.4
    intro T n m lam hT hmn hlam u hu
    obtain ⟨hTU, -, hTtarget, hTlen⟩ := (hmenu' m).2 T hT
    have h := hconcD m n n T hmn hTtarget hTlen α (q n) (fun x _ => hq n x)
      ⟨Cn n, hCn n⟩ (s06_penaltyParam lam) hW v hv (R n) (hRm n) (hRcov n) H (X n) (hRae n)
      (hFi T n m lam hT) u hu.le
    have hval : (s06_penaltyParam lam).val = lam := max_eq_left hlam
    rw [hval] at h
    exact h
  · -- SV-06.12
    intro j m hm hmn
    obtain ⟨T, hT, hTlow⟩ := hlow j m hm hmn
    refine ⟨T, hT, fun lam hlam => ?_⟩
    have h := hTlow ⟨lam, hlam⟩
    simp only [F, s06_penaltyParam_eq hlam]
    exact h
  · -- SV-06.15, deterministic extraction
    intro T n m lam ω hT hlam hτm hpen
    have hTU : T.ambient = U := ((hmenu' m).2 T hT).1
    simp only [F, s06_penaltyParam_eq hlam] at hpen ⊢
    obtain ⟨x, hx, hD01⟩ := s06_extract_attachment_points T ξ α (fun k => H k ω) (X n ω) m n
      ⟨Cn n, hCn n⟩ ⟨lam, hlam⟩ hτm hpen
    rw [hTU] at hD01
    exact ⟨x, hx, hD01⟩
  · -- Lemma 5.5 at the two deterministic centers
    intro a ha
    obtain ⟨M, hM⟩ := hattach a ha
    refine ⟨M, fun m n hMm hmn T hT i => ?_⟩
    obtain ⟨-, hTcenter, hTtarget, -⟩ := (hmenu' m).2 T hT
    obtain ⟨E, hEm, hEp, hE⟩ := hM m n hMm hmn (T.center i) (hTcenter i)
    refine ⟨E, hEm, hEp, fun ω hω x hx u hu hZ => hE ω hω x ?_ u hu hZ⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hTtarget i x hx
  · -- measurability of the center distances (Lemma 2.7 input)
    obtain ⟨Cq, hCq⟩ := hmed
    exact fun n m T hn hT => (hCq n m hn T hT).1
  · -- Lemma 2.7 on the menu family
    obtain ⟨Cq, hCq⟩ := hmed
    exact ⟨Cq, fun n m T hn hT => (hCq n m hn T hT).2⟩

/-- **Proposition 6.2 with (6.4) (SV-06.16–SV-06.17).** If `Qp > 0` then `Qa = Qp`, the integer
point quantiles satisfy `log₂ bₙ / n → -(1-ξQp)`, and the real-cutoff quantiles obey the same
limit uniformly over fractional parts. Conditional on the named inputs of §§2, 4, 5. -/
theorem s06_proposition_6_2 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (X : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hreal : S02CoordinateRealizationInput P W K q H X) (hsup : S02CompactSupInput P X)
    (U Kwork : Set (Space d)) {ξ Qa Qp α : ℝ} (hξ : 0 < ξ) (hQp : 0 < Qp)
    (hQaQp : S04ExponentOrderInput Qa Qp) (b c : ℕ → ℝ) (breal : ℝ → ℝ)
    (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hpoint : S04PointLimsupInput b ξ Qp) (hcrossLim : S04CrossingLimitInput c ξ Qa)
    (hcompare : S05PointCrossingComparisonInput b c) (hfrac : S04FractionalCutoffInput b breal)
    (hslack : ∀ ε ε₁ : ℝ, 0 < ε → 0 < ε₁ → ε₁ < ξ * Qp * Real.log 2 / 2 →
      ∃ (Cn B : ℕ → ℝ) (N : ℕ → ℕ) (Menu : ℕ → Finset (NetworkGeometry d))
        (Crosses : (ℝ → Space d) → Prop) (A CW cI : ℝ) (C₀ : ℕ),
        (∀ n, 0 < Cn n) ∧ (∀ n, 0 < B n) ∧ 0 ≤ CW ∧ 0 < cI ∧
        S05CrossingEnvelopeExponentInput Cn ξ Qa ∧
        S05ContactSequenceInput b B ξ Qp N ∧
        S05ContactCrossingInput P ξ X U Crosses Cn N ∧
        S05TargetMenuInput U Kwork Menu A CW cI ∧
        S05CheapArmsInput P ξ α ε (3 / 2) H X U Crosses Cn Menu C₀ ∧
        S05AttachmentInput P ξ α Qp ε₁ CW H X U Kwork B ∧
        S02CenterPairQuantileInput P ξ X U Menu b) :
    Qa = Qp ∧
      Tendsto (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) atTop
        (𝓝 (-(1 - ξ * Qp))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |Real.log (breal ((n : ℝ) + u)) / (Real.log 2 * ((n : ℝ) + u)) - (-(1 - ξ * Qp))| < ε := by
  have hQ := s06_crossingExponent_eq_upperPointExponent P hW K H hsharp X hXm q hreal hsup U
    Kwork hξ hQp hQaQp b hslack
  have hlim := s06_pointLimit_of_exponent_eq hb hc hpoint hcrossLim hcompare hQ
  exact ⟨hQ, hlim, s06_pointLimit_uniform_fractional hlim hfrac⟩

end PositiveQMetric

#print axioms PositiveQMetric.s06_crossingExponent_eq_upperPointExponent
#print axioms PositiveQMetric.s06_proposition_6_2
