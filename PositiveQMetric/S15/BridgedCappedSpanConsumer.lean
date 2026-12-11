import PositiveQMetric.S15.BridgedCappedConsumer
import PositiveQMetric.S18.CappedDensity

/-!
# SV-18.5 (Lemma 13.29, main assertion) with the paper's capped span envelope

S18's `capped_density_of_buffered` consumes Lemma 13.14 through `S18SpanEnvelopeInput`, which
quantifies over every constrained geodesic and every point. `BridgedNonsingular` shows that this
form forces the canonical metric to have no singular point. Its use (`buffered_excluded_of_labels`)
is on the geodesic of a `BufferedWitness`, which has
* length at most `ABuf · s_R(0)`;
* clearance `ρBuf R` from the complement of `K_{0,R}`;
* central-half points (`t ∈ [L/4, 3L/4]`) at distance at least `ρEnd R` from both endpoints.

So the following capped event is enough there:
* `CappedSpanEvent`, `S18CappedSpanEnvelopeInput`: Lemma 13.14's span envelope for those
  geodesics and points only, for every cap `Lcap` and margin `ρ > 0` (constants may depend on them);
* `s18CappedSpanEnvelope_of_uncapped`: the uncapped input implies it;
* `buffered_excluded_of_labels_capped`, `capped_density_of_buffered_capped`: S18's proofs, with
  the span input replaced by the capped one (copied; the clearance and separation are read off
  the buffered witness).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- Lemma 13.14's span-envelope event on capped, buffered geodesics, at central-half points
separated from both endpoints (the geodesics and points of SV-18.5). -/
def CappedSpanEvent {d : ℕ} (A : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (AH Lcap ρ R ε sR : ℝ) : Prop :=
  ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    L ≤ Lcap * sR →
    (∀ t ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space d) R, ρ * R ≤ dist (Q t : Space d) y) →
    ∀ t ∈ Icc (L / 4) (3 * L / 4), ρ * R ≤ dist (Q t : Space d) (Q 0 : Space d) →
      ρ * R ≤ dist (Q t : Space d) (Q L : Space d) →
      16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
          (HigherDimLQGMetric.scaleWin ε R).ncard

/-- **Lemma 13.14 in the form SV-18.5 uses** (the paper's capped span envelope): for every cap
and margin, outside probability `≤ Cs e^{-as |Win(ε,R)|}` the capped span event holds. -/
def S18CappedSpanEnvelopeInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ) : Prop :=
  ∀ Lcap ρ : ℝ, 0 < ρ → ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
    P {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} ≤
      ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard))

/-- The uncapped input implies the capped one. -/
theorem s18CappedSpanEnvelope_of_uncapped {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (h : S18SpanEnvelopeInput P A s AH) : S18CappedSpanEnvelopeInput P A s AH := by
  intro Lcap ρ _
  obtain ⟨Cs, as, has, hS⟩ := h
  refine ⟨Cs, as, has, fun R hR ε hε hε1 => (measure_mono fun ω hω => ?_).trans (hS R hR ε hε hε1)⟩
  intro hall
  apply hω
  intro L Q hgeo hunit _ _ t ht _ _
  exact hall L Q hgeo hunit t ⟨by linarith [ht.1, (show (0 : ℝ) ≤ L from hgeo.1.1)],
    by linarith [ht.2, (show (0 : ℝ) ≤ L from hgeo.1.1)]⟩

/-- SV-18.5's site cover (S18's `buffered_excluded_of_labels`) with the capped span event. -/
theorem buffered_excluded_of_labels_capped {d : ℕ} (A B : ExtMetric (Space d))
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
    (hR : 0 < R) (hspan : CappedSpanEvent A s AH ABuf (min ρBuf ρEnd) R ε sR)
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
  have hclear' : ∀ t ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space d) R,
      min ρBuf ρEnd * R ≤ dist (Q t : Space d) y := fun τ hτ y hy =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le).trans (hclear τ hτ y hy)
  have hspant := hspan L Q hgeo hunit hhi hclear' t ht
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans (hend t ht).1)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans (hend t ht).2)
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

/-- **SV-18.5 with the capped span envelope** (S18's `capped_density_of_buffered`, with
`S18SpanEnvelopeInput` replaced by `S18CappedSpanEnvelopeInput`). -/
theorem capped_density_of_buffered_capped {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ aH AH pStar : ℝ} (hC₀ : 0 < C₀) (haH : 0 < aH) (hAH : 0 < AH) (haA : aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y))
    (hlabel : S18LocalLabelConcentrationInput P A B s C₀ aH AH pStar)
    (hspanI : S18CappedSpanEnvelopeInput P A s AH) :
    S18UniformCappedDensityInput P A B (fun R ω => s R 0 ω) C₀ aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := hspanI ABuf (min ρBuf ρEnd) (lt_min hρBuf hρEnd)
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
  have hLJ := hL R hR ε hε0 hε64 J hJW hJbad
  have hSW := hS R hR ε hε0 hε64
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hincl : {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R)
      (C₀ - (C₀ - c) * aH / AH / 8) (s R 0 ω) aBuf ABuf (ρBuf * R) (ρEnd * R)} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard} ∪
      {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH ABuf (min ρBuf ρEnd) R ε
        (s R 0 ω)} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact buffered_excluded_of_labels_capped (A ω) (B ω) (fun r z => s r z ω) J hC₀ hc0 hc2 haH hAH
      haA (fun r z => hs r z ω) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 hR hnot.1.2 hnot.2 hω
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

end PositiveQMetric

#print axioms PositiveQMetric.s18CappedSpanEnvelope_of_uncapped
#print axioms PositiveQMetric.buffered_excluded_of_labels_capped
#print axioms PositiveQMetric.capped_density_of_buffered_capped
