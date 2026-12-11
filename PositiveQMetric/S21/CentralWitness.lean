import PositiveQMetric.S21.CanonicalEnvelope
import PositiveQMetric.S21.WitnessScale

/-!
# SV-21.5 from the canonical slack-envelope density

SV-21.5's proof (Lemma 13.44) uses the span envelope only at central good times
`t ∈ [L/4, 3L/4]` of the buffered witness, whose central points are at distance
`≥ ρ_End R` from both endpoints. This file reruns SV-21.5's density argument with
the **central** competitor envelope of `s21_competitor_envelope_of_canonical`, so
that the only SV-21.3 input is the canonical density
`S21CanonicalSlackDensity` (a property of the canonical metric alone):

* `s21_buffered_excluded_of_labels_central`: the deterministic exclusion with the
  central span hypothesis;
* `s21_uniform_capped_density_central`: SV-21.5's density conclusion from Lemma 2.9's
  label input and the canonical density;
* `s21_uniform_capped_witness_actual_canonical`: Lemma 13.44 at radius `1` for the
  actual assignments, from S18's label input and the canonical density.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-- **SV-21.5, deterministic exclusion with the central span envelope.** -/
theorem s21_buffered_excluded_of_labels_central {d : ℕ} (A B : ExtMetric (Space d))
    (s : ℝ → Space d → ℝ) {C c aH AH ε R sR aBuf ABuf ρBuf ρEnd ρ2 : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hcC2 : C / 2 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hs : ∀ r z, 0 ≤ s r z)
    (hρ2 : ρ2 * (Real.sqrt d + 1) ≤ ρEnd * R)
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
      L ≤ ABuf * sR →
      ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
      HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc 0 L, S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
        ρ2 ≤ cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) →
        ρ2 ≤ cubicalRadius ((Q t : Space d) - (Q L : Space d)) →
        16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
            (HigherDimLQGMetric.scaleWin ε R).ncard)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) :
    ¬ BufferedWitness A B (cappedConstraint (0 : Space d) R)
        (C - (C - c) * aH / AH / 128) sR aBuf ABuf (ρBuf * R) (ρEnd * R) := by
  rintro ⟨-, -, L, Q, hpos, hlo, hhi, hgeo, hunit, hcont, hratio, hclear, hend⟩
  have hL : 0 < L := lt_of_lt_of_le hpos hlo
  have hAH : 0 < AH := by linarith
  have hc0 : 0 ≤ c := by linarith
  set γ := (C - c) * aH / AH with hγdef
  have hγpos : 0 < γ := by
    have : 0 < C - c := by linarith
    positivity
  have hγC : γ ≤ C := by
    have h1 : aH / AH ≤ 1 := (div_le_one hAH).mpr (by linarith)
    have h2 : γ = (C - c) * (aH / AH) := by rw [hγdef]; ring
    rw [h2]; nlinarith
  have hup := s21_subarc_internal_le A B (cappedConstraint (0 : Space d) R) Q hC hcomp hgeo.1
    hunit le_rfl hL.le le_rfl
  have hfin : B.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L) ≠ ⊤ :=
    (hup.trans_lt ENNReal.ofReal_lt_top).ne
  set e := (B.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L)).toReal with he
  have heup : e ≤ C * L := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rw [ENNReal.toReal_ofReal (by nlinarith)] at h
    simpa using h
  have hlow : (C - γ / 128) * L < e := by
    have hγ128 : 0 ≤ C - γ / 128 := by linarith
    rw [← ENNReal.ofReal_mul hγ128, ← ENNReal.ofReal_toReal hfin] at hratio
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hratio
  refine s21_no_macro_witness_of_goodTime_sites A B (cappedConstraint (0 : Space d) R) Q hL hC
    hcC2 hcC haH hAH2 (Δ := C * L - e) (by linarith) hcomp hgeo hunit hcont (by linarith)
    (by nlinarith) ?_
  intro t ht hgood
  have htI : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgood' := s21_goodTime_of_not_bad B (cappedConstraint (0 : Space d) R) Q _ hgood
  have hloct := hloc (Q t : Space d) (Q t).2
  have hfar (y : Space d) (hy : ρEnd * R ≤ dist (Q t : Space d) y) :
      ρ2 ≤ cubicalRadius ((Q t : Space d) - y) := by
    have h1 := norm_le_sqrt_mul_cubicalRadius ((Q t : Space d) - y)
    have h2 : 0 ≤ cubicalRadius ((Q t : Space d) - y) := norm_nonneg _
    rw [← dist_eq_norm] at h1
    have h3 : ρ2 * (Real.sqrt d + 1) ≤ cubicalRadius ((Q t : Space d) - y) * (Real.sqrt d + 1) := by
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hspant := hspan L Q hhi hgeo hunit hcont t htI hgood' (hfar _ (hend t ht).1)
    (hfar _ (hend t ht).2)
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
  exact siteSuccess_of_label A B _ Q hcont (by linarith [ht.1, hL]) (by linarith [ht.2, hL])
    hr (hs _ _) (hclear t htI) (hend t ht).2 (hsmallB j hjW) (hsmallE j hjW)
    hz hno hcross (hspanj z hz)

theorem s21_uniform_capped_density_central {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C aH AH pStar : ℝ} (hC : 0 < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y))
    (hlabel : E24DenseLabelConcentrationInput P A B s C aH AH pStar)
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P B s (fun R ω => s R 0 ω) C (C / 2) κc outerRatio AH) :
    S21UniformCappedDensity P A B (fun R ω => s R 0 ω) C aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := s21_competitor_envelope_of_canonical P A B s (fun R ω => s R 0 ω)
    hC (by linarith : C / 2 < C) hκc hratio hcan (A := ABuf) (ρ := ρEnd / (2 * (Real.sqrt d + 1)))
    hABuf (by positivity)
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
  have hSW := hS R hR ε hε0 hε64 (fun j hj => by
    have hrle : (64 : ℝ) ^ j ≤ ε * R := hj.2
    have hεE : ε < ρEnd / (5 * (Real.sqrt d + 1)) :=
      lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
    have hden : 0 < Real.sqrt d + 1 := by positivity
    rw [lt_div_iff₀ (by positivity)] at hεE
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (d : ℝ)])
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hincl : {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R)
      (C - (C - c) * aH / AH / 128) (s R 0 ω) aBuf ABuf (ρBuf * R) (ρEnd * R)} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard} ∪
      {ω | ¬ ((∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y)) →
          ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
          L ≤ ABuf * s R 0 ω →
          ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
          HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
          ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
          ∀ t ∈ Icc 0 L, S21GoodTime (B ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
            2 * (ρEnd / (2 * (Real.sqrt d + 1))) * R ≤
              cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) →
            2 * (ρEnd / (2 * (Real.sqrt d + 1))) * R ≤
              cubicalRadius ((Q t : Space d) - (Q L : Space d)) →
            16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
              ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
                ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard)} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact s21_buffered_excluded_of_labels_central (A ω) (B ω) (fun r z => s r z ω) J hC hc1 hc2 haH
      hAH2 (fun r z => hs r z ω) (le_of_eq (by field_simp)) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 (hnot.1.2 hnot.2) hnot.2 hω
  have hnull : P {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y)} = 0 :=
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


/-- **Lemma 13.44 (SV-21.5) from the canonical density**, at radius `1`, for the
actual assignments and unit: the only SV-21.3 input is the canonical slack
density `S21CanonicalSlackDensity` (no competitor-dependent span envelope). -/
theorem s21_uniform_capped_witness_actual_canonical (p : Parameters) (D E : Rule p)
    (hD : Strong p D) (hE : Strong p E) {C aH AH pStar κc outerRatio : ℝ} (hC : 0 < C)
    (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH) (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcomp : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
      (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y))
    (hopt : ∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
      {g | ∃ x y, ENNReal.ofReal c * (D g).toExtMetric (x, y) < (E g).toExtMetric (x, y)})
    (hlabel : E24DenseLabelConcentrationInput (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (D g).toExtMetric) (fun g => (E g).toExtMetric) (s21Unit p) C aH AH pStar)
    (hcan : S21CanonicalSlackDensity (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (E g).toExtMetric) (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc
      outerRatio AH) :
    ∀ c : ℝ, C / 2 ≤ c → c < C → ∀ r : ℝ, 0 < r →
      ENNReal.ofReal pStar ≤ HigherDimLQGMetric.normLGFLaw p.d (s21CappedEvent p D E r c AH) := by
  have hdens := s21_uniform_capped_density_central (HigherDimLQGMetric.normLGFLaw p.d)
    (fun g => (D g).toExtMetric) (fun g => (E g).toExtMetric) (s21Unit p) hC haH hAH2
    (s21Unit_nonneg p) hcomp hlabel hκc hratio hcan
  have hAH : aH ≤ AH := by linarith
  have h1 := s21_uniform_capped_witness_probability_unit (HigherDimLQGMetric.normLGFLaw p.d)
    (fun g => (D g).toExtMetric) (fun g => (E g).toExtMetric) (fun R g => s21Unit p R 0 g)
    hdens (s21_hbuf_of_discrepancy p D E hD hE haH hAH hopt)
    (fun c j => s21_cappedWitness_scale_eq_64 p D E hD hE c AH j)
  intro c hc1 hc2 r hr
  rw [← s21_cappedWitness_scale_eq p D E hD hE c AH hr]
  exact h1 c hc1 hc2

end PositiveQMetric

#print axioms PositiveQMetric.s21_buffered_excluded_of_labels_central
#print axioms PositiveQMetric.s21_uniform_capped_density_central
#print axioms PositiveQMetric.s21_uniform_capped_witness_actual_canonical
