import PositiveQMetric.S21.WitnessContradiction
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.Prelim.E24DenseLabelsS18

/-!
# SV-21.5: uniform capped-witness probability (Lemma 13.44)

Lemma 13.44, paper p. 95, text lines 4993–5007 (SV-21.5 of the blueprint).
This is the one-sided, good-time version of SV-18.5 (`capped_density_of_buffered`,
`S18/CappedDensity.lean`), whose proof is followed step by step. The only
change is the one the blueprint prescribes: for a competitor path the span
envelope is available only at **good** times (SV-21.3), so successful sites
are produced only at good central times, and the deterministic contradiction
is `s21_no_macro_witness_of_goodTime_sites` (bad set `< L/32`) at the
threshold `C - γ(c)/128`, `γ(c) = (C-c)a_H/A_H`, instead of SV-18.4's
all-central-time version at `C - γ/8`.

* `S21GoodTime`: the good-time predicate (complement of `s21_badTimes`).
* `S21GoodTimeSpanEnvelope`: SV-21.3's envelope conclusion in the form used
  here (density `15/16` of span-good levels at every good time of every
  unit-speed constrained competitor geodesic, exponential failure rate).
* `s21_buffered_excluded_of_labels`: deterministic exclusion on the label and
  envelope events.
* `s21_uniform_capped_density`: three quarters of the levels of every small
  window have capped probability `≥ p_*`, with `p_*` the fixed level of
  Lemma 2.9's label input (independent of `c`) and a cutoff depending on `c`.
* `s21_uniform_capped_witness_probability`: with radius invariance of the
  capped probability (exact covariance) and a positive-probability buffered
  witness at each threshold below `C` (SV-21.4), the capped probability is
  `≥ p_*` at **every** radius, uniformly in `c ∈ [C/2,C)`.

Inputs from other sections: `S18LocalLabelConcentrationInput` (Lemma 2.9
applied to the local labels, as in SV-18.5). SV-21-internal hypothesis:
`S21GoodTimeSpanEnvelope` (SV-21.3's envelope, not proved in this packet).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- Good times (SV-21.2): every bracketing interval has defect at most
`α` times its length. This is the complement of `s21_badTimes`, without the
finiteness certificate. -/
def S21GoodTime {X : Type*} (E : ExtMetric X) (K : Set X) (P : ℝ → K) (L C α t : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ t → t ≤ b → b ≤ L →
    C * (b - a) - (E.internal K (P a, P b)).toReal ≤ α * (b - a)

theorem s21_goodTime_of_not_bad {X : Type*} (E : ExtMetric X) (K : Set X) (P : ℝ → K)
    {L C α t : ℝ} (hfin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, E.internal K (P a, P b) ≠ ⊤)
    (h : t ∉ s21_badTimes E K P L hfin C α) : S21GoodTime E K P L C α t := by
  intro a b ha hat htb hb
  by_contra hlt
  push Not at hlt
  exact h ⟨a, b, ha, hat, htb, hb, hlt⟩

/-- SV-21.3's high-density span envelope at good times, in the form consumed by
SV-21.5: outside probability `Cs e^{-as |Win(ε,R)|}`, for every unit-speed
constrained competitor geodesic in `cappedConstraint 0 R` and every good time
(with `α = C/2`), at most a sixteenth of the window levels violate `SpanGood`. -/
def S21GoodTimeSpanEnvelope {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (C AH : ℝ) : Prop :=
  ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
    P {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, S21GoodTime (B ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
          16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
            ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
              ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard}
      ≤ ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard))

/-- **SV-21.5, deterministic exclusion on the label/envelope events.** -/
theorem s21_buffered_excluded_of_labels {d : ℕ} (A B : ExtMetric (Space d))
    (s : ℝ → Space d → ℝ) {C c aH AH ε R sR aBuf ABuf ρBuf ρEnd : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hcC2 : C / 2 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hs : ∀ r z, 0 ≤ s r z)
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
      ∀ t ∈ Icc 0 L, S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
        16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
            (HigherDimLQGMetric.scaleWin ε R).ncard)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) :
    ¬ BufferedWitness A B (cappedConstraint (0 : Space d) R)
        (C - (C - c) * aH / AH / 128) sR aBuf ABuf (ρBuf * R) (ρEnd * R) := by
  rintro ⟨-, -, L, Q, hpos, hlo, -, hgeo, hunit, hcont, hratio, hclear, hend⟩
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
  have hup := s21_subarc_internal_le A B (cappedConstraint (0 : Space d) R) Q hC hcomp hgeo.1 hunit le_rfl hL.le le_rfl
  have hfin : B.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L) ≠ ⊤ := (hup.trans_lt ENNReal.ofReal_lt_top).ne
  set e := (B.internal (cappedConstraint (0 : Space d) R) (Q 0, Q L)).toReal with he
  have heup : e ≤ C * L := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rw [ENNReal.toReal_ofReal (by nlinarith)] at h
    simpa using h
  have hlow : (C - γ / 128) * L < e := by
    have hγ128 : 0 ≤ C - γ / 128 := by linarith
    rw [← ENNReal.ofReal_mul hγ128, ← ENNReal.ofReal_toReal hfin] at hratio
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hratio
  refine s21_no_macro_witness_of_goodTime_sites A B (cappedConstraint (0 : Space d) R) Q hL hC hcC2 hcC haH hAH2
    (Δ := C * L - e) (by linarith) hcomp hgeo hunit hcont (by linarith) (by nlinarith) ?_
  intro t ht hgood
  have htI : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgood' := s21_goodTime_of_not_bad B (cappedConstraint (0 : Space d) R) Q _ hgood
  have hloct := hloc (Q t : Space d) (Q t).2
  have hspant := hspan L Q hgeo hunit t htI hgood'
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

/-- SV-21.5's density conclusion: for each `c ∈ [C/2,C)` and each positive
buffered-witness probability at threshold `C - γ(c)/128` (with relative margins),
every sufficiently small window has three quarters of its levels with capped
probability at least the fixed `p_*`. -/
def S21UniformCappedDensity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C aH AH pStar : ℝ) : Prop :=
  ∀ c : ℝ, C / 2 ≤ c → c < C →
    ∀ p aBuf ABuf ρBuf ρEnd : ℝ,
      0 < p → 0 < aBuf → 0 < ABuf → 0 < ρBuf → 0 < ρEnd →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 0 < R →
        ENNReal.ofReal p ≤ S18BufferedProbability P D E s
          (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R →
        ∀ ε ∈ Set.Ioo 0 ε₀,
          S18ScaleDensity (S18CappedGoodLevels P D E s AH pStar c) ε R

/-- **SV-21.5, uniform density** (good-time version of SV-18.5), from E-24's **dense** label
concentration (ruling Q26: the label input is applied only to level sets covering more than a
quarter of the window). -/
theorem s21_uniform_capped_density_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C aH AH pStar : ℝ} (hC : 0 < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y))
    (hlabel : E24DenseLabelConcentrationInput P A B s C aH AH pStar)
    (hspanI : S21GoodTimeSpanEnvelope P A B s C AH) :
    S21UniformCappedDensity P A B (fun R ω => s R 0 ω) C aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := hspanI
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
      (C - (C - c) * aH / AH / 128) (s R 0 ω) aBuf ABuf (ρBuf * R) (ρEnd * R)} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard} ∪
      {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, S21GoodTime (B ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
          16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
            ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
              ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
    exact s21_buffered_excluded_of_labels (A ω) (B ω) (fun r z => s r z ω) J hC hc1 hc2 haH
      hAH2 (fun r z => hs r z ω) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 hnot.1.2 hnot.2 hω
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

/-- **SV-21.5, uniform density**, with the bundle's label input (kept for I15; by ruling Q26 that
input is contradictory, so use `s21_uniform_capped_density_dense`). -/
theorem s21_uniform_capped_density {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C aH AH pStar : ℝ} (hC : 0 < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C * A ω (x, y))
    (hlabel : S18LocalLabelConcentrationInput P A B s C aH AH pStar)
    (hspanI : S21GoodTimeSpanEnvelope P A B s C AH) :
    S21UniformCappedDensity P A B (fun R ω => s R 0 ω) C aH AH pStar :=
  s21_uniform_capped_density_dense P A B s hC haH hAH2 hs hcomp (e24_denseLabel_of_all hlabel) hspanI

/-- **SV-21.5 (Lemma 13.44).** Fix `a_H > 0`, `A_H ≥ 2a_H` and the label level
`p_* > 0` of Lemma 2.9's input. Suppose (i) the uniform density of
`s21_uniform_capped_density`; (ii) for each `c ∈ [C/2,C)` a buffered witness
at threshold `C - γ(c)/128` of positive probability at some radius, with
positive length bounds and relative margins (SV-21.4, centred at `0` by
translation covariance); (iii) radius invariance of the capped probability
(exact covariance, Definition 1.1(iv)). Then the capped witness at threshold
`c` has probability at least `p_*` at **every** radius, uniformly in `c`. -/
theorem s21_uniform_capped_witness_probability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ)
    {C aH AH pStar : ℝ}
    (hdens : S21UniformCappedDensity P A B s C aH AH pStar)
    (hbuf : ∀ c : ℝ, C / 2 ≤ c → c < C → ∃ p aBuf ABuf ρBuf ρEnd R : ℝ,
      0 < p ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R ∧
      ENNReal.ofReal p ≤ S18BufferedProbability P A B s
        (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R)
    (hscale : ∀ c r r' : ℝ, 0 < r → 0 < r' →
      P {ω | CappedWitness (A ω) (B ω) 0 r c (s r ω) AH} =
        P {ω | CappedWitness (A ω) (B ω) 0 r' c (s r' ω) AH}) :
    ∀ c : ℝ, C / 2 ≤ c → c < C → ∀ r : ℝ, 0 < r →
      ENNReal.ofReal pStar ≤ P {ω | CappedWitness (A ω) (B ω) 0 r c (s r ω) AH} := by
  intro c hc1 hc2 r hr
  obtain ⟨p, aBuf, ABuf, ρBuf, ρEnd, R, hp, haBuf, hABuf, hρBuf, hρEnd, hR, hbufR⟩ :=
    hbuf c hc1 hc2
  obtain ⟨ε₀, hε₀, hd⟩ := hdens c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  set ε := min (ε₀ / 2) ((64 : ℝ) ^ (-(0 + 1 : ℝ)) / 2) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε64 : ε < (64 : ℝ) ^ (-(0 + 1 : ℝ)) :=
    (min_le_right _ _).trans_lt (by
      have : (0 : ℝ) < (64 : ℝ) ^ (-(0 + 1 : ℝ)) := by positivity
      linarith)
  have hε1 : ε < 1 / 64 := by
    have : (64 : ℝ) ^ (-(0 + 1 : ℝ)) = 1 / 64 := by
      rw [show (-(0 + 1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [this] at hε64; exact hε64
  have hDens := hd R hR hbufR ε ⟨hεpos, hεε₀⟩
  have hWlong := scaleWin_long (R := R) (N := 0) hεpos hε1 hR hε64
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hεpos hR
  have hpos : 0 < ({j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B s AH pStar c} : Set ℤ).ncard := by
    unfold S18ScaleDensity at hDens
    have h : (0 : ℝ) < (({j ∈ HigherDimLQGMetric.scaleWin ε R |
        j ∈ S18CappedGoodLevels P A B s AH pStar c} : Set ℤ).ncard : ℝ) := by
      linarith
    exact_mod_cast h
  obtain ⟨j, -, hjG⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hjr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  rw [hscale c r ((64 : ℝ) ^ j) hr hjr]
  exact hjG

end PositiveQMetric

#print axioms PositiveQMetric.s21_goodTime_of_not_bad
#print axioms PositiveQMetric.s21_buffered_excluded_of_labels
#print axioms PositiveQMetric.s21_uniform_capped_density_dense
#print axioms PositiveQMetric.s21_uniform_capped_density
#print axioms PositiveQMetric.s21_uniform_capped_witness_probability
