import PositiveQMetric.Interfaces.I11Close4
import PositiveQMetric.S18.NormalizedExit
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S18.CappedToBuffered

/-!
# The two IF-11 round-4 span inputs force the absence of geodesically accessible singular points

IF-11's bundle `i11_holds_close4` carries two inputs owned by PR-SV-15:
* `I11UniformOccupationInput` (Lemma 13.13 at radius one, uniformly over canonical rules), whose
  predicate is S18's `ParentOccupation`;
* `I11SpanEnvelopeInput` (Lemma 13.14 spans), whose predicate is S18's `S18SpanEnvelopeInput`.

Both predicates quantify over **every** constrained unit-speed geodesic in the capped
constraint, with **no length cap**, and `SpanGood` asks for the span bound at **every** point and
level, including balls that contain the geodesic's own endpoint. The paper's estimates are
weaker. Lemma 13.13's interior bound is `T(B_r(x)) ≤ A L r^β` with the geodesic length `L`
(text line 3410). Lemma 13.29 applies it to a parent "of length at most `A_H s_r`" (text line
4195). Lemma 13.14's inner span is `q^m L + Σ q^j H_j` (line 3427), for geodesics "whose annular
arms ... are unchanged" (line 3427).

The two predicates as stated are not consequences of the paper's estimates. This file proves
that each of them forces a no-singular-point statement:
* `not_spanEnvelope_of_singular`, `singularGeodesicAccumulation_null_of_spanEnvelope`,
  `i11_spanEnvelope_forces_no_singular`: if `I11SpanEnvelopeInput p D c AH` holds for a
  canonical rule `D`, then almost surely no singular point of `D h` is a limit of starting
  points of unit-speed constrained geodesics in a capped constraint `K_{0,R}`.
  The proof: at a start `u` next to a singular point `y`, lower semicontinuity makes the exit cost of
  every ball around `u` exceed `AH s_r(u)`, so every level of every window is bad at `t = 0`.
* `not_parentOccupation_of_singular`, `singularParentAccumulation_null_of_uniformOccupation`: if
  `I11UniformOccupationInput p` holds, then for every canonical `PreStrong` rule, almost surely
  no singular point is a limit of middle contacts of radius-one parents.

By the paper's own results, nonsingular points are dense (fixed points are nonsingular,
Corollary 12.12). Two nonsingular points of a connected open set have finite intrinsic distance
(text line 2425), and compact constrained minimizers exist (SV-18's direct method). So every
singular point in the interior of some `K_{0,R}` is such a limit. The span input
therefore implies that the canonical metric has a.s. no singular point; the paper does not prove
that, and singular points are part of its setting (line 165: "the nonsingular points form one
complete geodesic component").
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

open Assembly Interfaces

variable {d : ℕ}

/-! ### Cubical radius -/

theorem cubicalRadius_sub_le (a b c : Space d) :
    cubicalRadius (a - c) ≤ cubicalRadius (a - b) + cubicalRadius (b - c) := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (a - c) i) = (fun i => (a - b) i) + (fun i => (b - c) i) := by
    funext i
    simp
  rw [h]
  exact norm_add_le _ _

theorem cubicalRadius_sub_comm (a b : Space d) : cubicalRadius (a - b) = cubicalRadius (b - a) := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (a - b) i) = -(fun i => (b - a) i) := by
    funext i
    simp
  rw [h, norm_neg]

theorem cubicalRadius_sub_self (a : Space d) : cubicalRadius (a - a) = 0 := by
  unfold cubicalRadius
  have h : (fun i : Fin d => (a - a) i) = 0 := funext fun i => by simp
  rw [h, norm_zero]

theorem isCompact_cappedConstraint (R : ℝ) : IsCompact (cappedConstraint (0 : Space d) R) := by
  have hc : Continuous fun x : Space d => cubicalRadius (x - 0) :=
    continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt d * (4 * R), fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_le_sqrt_mul_cubicalRadius x
    have h2 : cubicalRadius x ≤ 4 * R := by simpa using hx.2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-! ### The window of levels -/

theorem scaleWin_finite {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    (HigherDimLQGMetric.scaleWin ε R).Finite := by
  obtain ⟨n, -, hn2⟩ := exists_mem_Ico_zpow (mul_pos hε hR) (by norm_num : (1 : ℝ) < 64)
  obtain ⟨m, hm1, -⟩ := exists_mem_Ico_zpow (mul_pos (pow_pos hε 2) hR)
    (by norm_num : (1 : ℝ) < 64)
  refine (Set.finite_Icc m n).subset fun j hj => ⟨?_, ?_⟩
  · exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mp (hm1.trans hj.1)
  · have h := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mp (hj.2.trans_lt hn2)
    omega

theorem scaleWin_nonempty {ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 64) (hR : 0 < R) :
    (HigherDimLQGMetric.scaleWin ε R).Nonempty := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (mul_pos hε hR) (by norm_num : (1 : ℝ) < 64)
  refine ⟨n, ?_, hn1⟩
  rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)] at hn2
  have h1 : ε ^ 2 * R ≤ ε * R / 64 := by nlinarith
  linarith

theorem le_ncard_scaleWin {R : ℝ} (hR : 0 < R) (M : ℕ) :
    M ≤ (HigherDimLQGMetric.scaleWin ((64 : ℝ) ^ (-(M : ℤ) - 2)) R).ncard := by
  classical
  set e : ℤ := -(M : ℤ) - 2 with he
  have h64 : (0 : ℝ) < 64 := by norm_num
  have h1 : (1 : ℝ) < 64 := by norm_num
  obtain ⟨n0, hn1, hn2⟩ := exists_mem_Ico_zpow hR h1
  have hfin := scaleWin_finite (zpow_pos h64 e) hR
  let f : ℕ → ℤ := fun i => n0 + e - i
  have hf : Function.Injective f := fun i j hij => by
    simp only [f] at hij
    omega
  have hsub : ((Finset.range M).image f : Set ℤ) ⊆ HigherDimLQGMetric.scaleWin ((64 : ℝ) ^ e) R := by
    intro j hj
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    refine ⟨?_, ?_⟩
    · -- ε² R < 64^(2e + n0 + 1) ≤ 64^(n0 + e - i)
      have hsq : ((64 : ℝ) ^ e) ^ 2 = (64 : ℝ) ^ (e + e) := by
        rw [sq, ← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
      rw [hsq]
      calc (64 : ℝ) ^ (e + e) * R ≤ (64 : ℝ) ^ (e + e) * (64 : ℝ) ^ (n0 + 1) :=
            mul_le_mul_of_nonneg_left hn2.le (zpow_pos h64 _).le
        _ = (64 : ℝ) ^ (e + e + (n0 + 1)) := by
            rw [← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
        _ ≤ (64 : ℝ) ^ (f i) := by
            apply (zpow_le_zpow_iff_right₀ h1).mpr
            simp only [f, he]
            omega
    · calc (64 : ℝ) ^ (f i) = (64 : ℝ) ^ (e - i) * (64 : ℝ) ^ n0 := by
            rw [← zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
            congr 1
            simp only [f]
            ring
        _ ≤ (64 : ℝ) ^ e * R := by
            apply mul_le_mul _ hn1 (zpow_pos h64 _).le (zpow_pos h64 _).le
            apply (zpow_le_zpow_iff_right₀ h1).mpr
            omega
  have hcard : ((Finset.range M).image f).card = M := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  calc M = (((Finset.range M).image f : Finset ℤ) : Set ℤ).ncard := by
        rw [Set.ncard_coe_finset, hcard]
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-! ### Lower semicontinuity at a singular point -/

/-- A singular point: infinite distance to every other point. -/
def IsSingularPoint {X : Type*} (A : ExtMetric X) (y : X) : Prop :=
  ∀ w, w ≠ y → A (y, w) = ⊤

/-- **Tube lemma at a singular point.** For a lower semicontinuous metric, every finite level
is exceeded between a neighbourhood of a singular point and any compact set avoiding it. -/
theorem exists_open_lt_of_singular {A : ExtMetric (Space d)}
    (hlsc : LowerSemicontinuous fun z : Space d × Space d => A z) {y : Space d}
    (hy : IsSingularPoint A y) {C : Set (Space d)} (hC : IsCompact C) (hyC : y ∉ C)
    (M : ℝ≥0∞) (hM : M < ⊤) :
    ∃ U : Set (Space d), IsOpen U ∧ y ∈ U ∧ ∀ u ∈ U, ∀ w ∈ C, M < A (u, w) := by
  have hn : IsOpen ((fun z : Space d × Space d => A z) ⁻¹' Ioi M) := hlsc.isOpen_preimage M
  have hp : ({y} : Set (Space d)) ×ˢ C ⊆ (fun z : Space d × Space d => A z) ⁻¹' Ioi M := by
    rintro ⟨y', w⟩ ⟨hy', hw⟩
    rw [mem_singleton_iff] at hy'
    subst hy'
    have hwy : w ≠ y' := fun h => hyC (h ▸ hw)
    show M < A (y', w)
    rw [hy w hwy]
    exact hM
  obtain ⟨u, v, hu, -, hyu, hCv, huv⟩ := generalized_tube_lemma isCompact_singleton hC hn hp
  exact ⟨u, hu, hyu rfl, fun u' hu' w hw => huv ⟨hu', hCv hw⟩⟩

/-- Along a unit-speed curve, the metric distance is at most the elapsed time. -/
theorem le_of_hasUnitSpeedOn {A : ExtMetric (Space d)} {P : ℝ → Space d} {a b s t : ℝ}
    (hunit : HasUnitSpeedOn (A.pt ∘ P) (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : A (P s, P t) ≤ ENNReal.ofReal (t - s) := by
  have h := hunit hs ht
  have hle := eVariationOn.edist_le (A.pt ∘ P) (s := Icc a b ∩ Icc s t)
    ⟨hs, left_mem_Icc.mpr hst⟩ ⟨ht, right_mem_Icc.mpr hst⟩
  rw [h, NNReal.coe_one, one_mul] at hle
  exact hle

/-! ### The span envelope (Lemma 13.14 in S18's form) -/

/-- A singular point which is a limit of starting points of unit-speed constrained geodesics in
`K_{0,R}` of cubical extent at least `R/8`. -/
def SingularGeodesicAccumulation (A : ExtMetric (Space d)) (R : ℝ) : Prop :=
  ∃ y : Space d, IsSingularPoint A y ∧ ∀ U : Set (Space d), IsOpen U → y ∈ U →
    ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), 0 ≤ L ∧ (Q 0 : Space d) ∈ U ∧
      ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L ∧
      HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      R / 8 ≤ cubicalRadius ((Q L : Space d) - (Q 0 : Space d))

/-- **Deterministic failure of the span envelope.** At a start of a geodesic close enough to a
singular point, every level of the window `Win(ε,R)` violates `SpanGood` at `t = 0`. -/
theorem not_spanEnvelope_of_singular {A : ExtMetric (Space d)}
    (hlsc : LowerSemicontinuous fun z : Space d × Space d => A z) (hval : Continuous A.val)
    {s : ℝ → Space d → ℝ} (hs : ∀ r, 0 < r → Continuous (s r)) (AH : ℝ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hε1 : ε < 1 / 64) (hsing : SingularGeodesicAccumulation A R) :
    ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
            (HigherDimLQGMetric.scaleWin ε R).ncard := by
  classical
  obtain ⟨y, hy, hacc⟩ := hsing
  have hWfin := scaleWin_finite hε hR (R := R)
  have hWne := scaleWin_nonempty hε hε1 hR
  set W := HigherDimLQGMetric.scaleWin ε R with hW
  -- a bound on the units at `y`
  set B : ℝ := (∑ j ∈ hWfin.toFinset, |AH * s ((64 : ℝ) ^ j) y|) + 1 with hB
  have hjB : ∀ j ∈ W, AH * s ((64 : ℝ) ^ j) y < B := fun j hj => by
    have h1 := Finset.single_le_sum (f := fun j => |AH * s ((64 : ℝ) ^ j) y|)
      (fun _ _ => abs_nonneg _) (hWfin.mem_toFinset.mpr hj)
    have h2 := le_abs_self (AH * s ((64 : ℝ) ^ j) y)
    linarith
  set U1 : Set (Space d) := ⋂ j ∈ hWfin.toFinset, {u | AH * s ((64 : ℝ) ^ j) u < B}
  have hU1o : IsOpen U1 := isOpen_biInter_finset fun j _ =>
    isOpen_lt (continuous_const.mul (hs _ (zpow_pos (by norm_num) j))) continuous_const
  have hyU1 : y ∈ U1 := mem_iInter₂.mpr fun j hj => hjB j (hWfin.mem_toFinset.mp hj)
  -- the compact far set and the tube
  set C : Set (Space d) := cappedConstraint (0 : Space d) R ∩
    {w | 2 * (ε ^ 2 * R) ≤ cubicalRadius (w - y)}
  have hεR : 0 < ε ^ 2 * R := mul_pos (pow_pos hε 2) hR
  have hC : IsCompact C := (isCompact_cappedConstraint R).inter_right
    (isClosed_le continuous_const (continuous_cubicalRadius.comp (continuous_id.sub continuous_const)))
  have hyC : y ∉ C := fun h => by
    have h2 : 2 * (ε ^ 2 * R) ≤ cubicalRadius (y - y) := h.2
    rw [cubicalRadius_sub_self] at h2
    linarith
  obtain ⟨U2, hU2o, hyU2, hU2⟩ := exists_open_lt_of_singular hlsc hy hC hyC
    (ENNReal.ofReal B) ENNReal.ofReal_lt_top
  set U3 : Set (Space d) := {u | cubicalRadius (u - y) < ε ^ 2 * R / 2}
  have hU3o : IsOpen U3 :=
    isOpen_lt (continuous_cubicalRadius.comp (continuous_id.sub continuous_const)) continuous_const
  have hyU3 : y ∈ U3 := by
    show cubicalRadius (y - y) < ε ^ 2 * R / 2
    rw [cubicalRadius_sub_self]
    positivity
  obtain ⟨L, Q, hL, hQ0, hgeo, hunit, hfar⟩ :=
    hacc (U1 ∩ U2 ∩ U3) ((hU1o.inter hU2o).inter hU3o) ⟨⟨hyU1, hyU2⟩, hyU3⟩
  intro hall
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hcount := hall L Q hgeo hunit 0 h0
  have hQc : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) :=
    hval.comp_continuousOn hgeo.1.2
  -- every level of the window is bad at `t = 0`
  have hbad : {j ∈ W | ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q 0) ((64 : ℝ) ^ j)} = W := by
    ext j
    refine ⟨fun h => h.1, fun hj => ⟨hj, ?_⟩⟩
    set r : ℝ := (64 : ℝ) ^ j with hr
    have hr0 : 0 < r := zpow_pos (by norm_num) j
    have hrlo : ε ^ 2 * R ≤ r := hj.1
    have hrhi : r ≤ ε * R := hj.2
    -- a time at cubical distance `5r/2` from the start
    have hfc : ContinuousOn (fun t => cubicalRadius ((Q t : Space d) - (Q 0 : Space d))) (Icc 0 L) :=
      continuous_cubicalRadius.comp_continuousOn (hQc.sub continuousOn_const)
    have hmem : 5 * r / 2 ∈ Icc (cubicalRadius ((Q 0 : Space d) - (Q 0 : Space d)))
        (cubicalRadius ((Q L : Space d) - (Q 0 : Space d))) := by
      rw [cubicalRadius_sub_self]
      refine ⟨by positivity, ?_⟩
      have : ε * R < R / 64 := by nlinarith
      linarith
    obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc hL hfc hmem
    simp only at hft₂
    -- that point is far from `y`
    have hwC : (Q t₂ : Space d) ∈ C := by
      refine ⟨(Q t₂).2, ?_⟩
      show 2 * (ε ^ 2 * R) ≤ cubicalRadius ((Q t₂ : Space d) - y)
      have h1 := cubicalRadius_sub_le (Q t₂ : Space d) y (Q 0 : Space d)
      have h2 : cubicalRadius (y - (Q 0 : Space d)) < ε ^ 2 * R / 2 := by
        rw [cubicalRadius_sub_comm]
        exact hQ0.2
      linarith
    have hfarA := hU2 _ hQ0.1.2 _ hwC
    have hle := le_of_hasUnitSpeedOn (P := fun t => (Q t : Space d)) hunit h0 ht₂ ht₂.1
    have hlt : ENNReal.ofReal B < ENNReal.ofReal (t₂ - 0) := hfarA.trans_le hle
    have hBt : B < t₂ - 0 := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
    have hU1j : AH * s r (Q 0) < B := by
      have := mem_iInter₂.mp hQ0.1.1 j (hWfin.mem_toFinset.mpr hj)
      exact this
    intro hgood
    have h3 := hgood (Q 0) (by rw [cubicalRadius_sub_self]; positivity) 0 h0 t₂ ht₂
      (by rw [cubicalRadius_sub_self]; positivity) (by rw [hft₂]; linarith)
    linarith
  rw [hbad] at hcount
  have hpos : 0 < W.ncard := (Set.ncard_pos hWfin).mpr hWne
  omega

/-- **The span envelope input forces no geodesically accessible singular points.** If
`S18SpanEnvelopeInput P A s AH` holds for lower semicontinuous metrics with almost surely
continuous metric points and continuous units, then for every `R > 0`, almost surely no
singular point is a limit of starting points of unit-speed constrained geodesics in `K_{0,R}`. -/
theorem singularGeodesicAccumulation_null_of_spanEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) (AH : ℝ)
    (hlsc : ∀ ω, LowerSemicontinuous fun z : Space d × Space d => A ω z)
    (hval : ∀ᵐ ω ∂P, Continuous (A ω).val)
    (hs : ∀ᵐ ω ∂P, ∀ r, 0 < r → Continuous fun z => s r z ω)
    (hspan : S18SpanEnvelopeInput P A s AH) {R : ℝ} (hR : 0 < R) :
    P {ω | SingularGeodesicAccumulation (A ω) R} = 0 := by
  obtain ⟨Cs, as, has, hbound⟩ := hspan
  have hgood : P {ω | ¬ (Continuous (A ω).val ∧ ∀ r, 0 < r → Continuous fun z => s r z ω)} = 0 :=
    ae_iff.mp (hval.and hs)
  set c : ℝ := max Cs 0
  have hstep : ∀ M : ℕ, P {ω | SingularGeodesicAccumulation (A ω) R} ≤
      ENNReal.ofReal (c * Real.exp (-as * M)) := by
    intro M
    set ε : ℝ := (64 : ℝ) ^ (-(M : ℤ) - 2)
    have hε : 0 < ε := zpow_pos (by norm_num) _
    have hε1 : ε < 1 / 64 := by
      have h : (64 : ℝ) ^ (-(M : ℤ) - 2) < (64 : ℝ) ^ (-1 : ℤ) :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mpr (by omega)
      simpa using h
    have hsub : {ω | SingularGeodesicAccumulation (A ω) R} ⊆
        {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
          ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
          HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
          ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
            ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
              ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard} ∪
        {ω | ¬ (Continuous (A ω).val ∧ ∀ r, 0 < r → Continuous fun z => s r z ω)} := by
      intro ω hω
      by_cases hg : Continuous (A ω).val ∧ ∀ r, 0 < r → Continuous fun z => s r z ω
      · exact Or.inl (not_spanEnvelope_of_singular (hlsc ω) hg.1 hg.2 AH hR hε hε1 hω)
      · exact Or.inr hg
    have hN := le_ncard_scaleWin hR M
    calc P {ω | SingularGeodesicAccumulation (A ω) R}
        ≤ _ := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [hgood, add_zero]
      _ ≤ ENNReal.ofReal (Cs * Real.exp (-as *
            (HigherDimLQGMetric.scaleWin ε R).ncard)) := hbound R hR ε hε (by linarith)
      _ ≤ ENNReal.ofReal (c * Real.exp (-as * M)) := by
          apply ENNReal.ofReal_le_ofReal
          have he : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤
              Real.exp (-as * M) := by
            apply Real.exp_le_exp.mpr
            have : (M : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := by exact_mod_cast hN
            nlinarith
          calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)
              ≤ c * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
            _ ≤ c * Real.exp (-as * M) :=
                mul_le_mul_of_nonneg_left he (le_max_right _ _)
  have hlim : Tendsto (fun M : ℕ => ENNReal.ofReal (c * Real.exp (-as * M))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℕ => as * (M : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop has
    have h1 : Tendsto (fun M : ℕ => -as * (M : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp h0).congr fun M => by simp [neg_mul]
    have h2 : Tendsto (fun M : ℕ => c * Real.exp (-as * M)) atTop (𝓝 (c * 0)) :=
      (Real.tendsto_exp_atBot.comp h1).const_mul c
    rw [mul_zero] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rw [ENNReal.ofReal_zero] at h3
    exact h3
  exact le_antisymm (ge_of_tendsto' hlim hstep) bot_le

/-- The raw unit `c_r e^{ξ h_r(z)}` is continuous in the centre when the sphere averages are
jointly continuous. -/
theorem continuous_i11RawUnit_of_continuousOn {p : Parameters} (c : ℝ → ℝ)
    {h : Distribution p.d}
    (hh : ContinuousOn (fun q : ℝ × Space p.d => HigherDimLQGMetric.sphereAvg h q.1 q.2)
      (Ioi 0 ×ˢ univ)) {r : ℝ} (hr : 0 < r) :
    Continuous fun z : Space p.d => i11RawUnit p c r z h := by
  have hcz : Continuous fun z : Space p.d => HigherDimLQGMetric.sphereAvg h r z := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d))) := isOpen_Ioi.prod isOpen_univ
    have hmem : ((r, z) : ℝ × Space p.d) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Space p.d)) :=
      ⟨hr, trivial⟩
    have hat : ContinuousAt (fun q : ℝ × Space p.d => HigherDimLQGMetric.sphereAvg h q.1 q.2)
        ((r, z) : ℝ × Space p.d) := hh.continuousAt (hopen.mem_nhds hmem)
    have hmap : ContinuousAt (fun z : Space p.d => ((r, z) : ℝ × Space p.d)) z :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact hat.comp hmap
  have he : Continuous fun z : Space p.d =>
      c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r z) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hcz))
  exact he

/-- **I11's span input for a canonical rule forces no geodesically accessible singular point.**
If `I11SpanEnvelopeInput p D c AH` holds for a canonical `PreStrong` rule `D` (any profile `c`),
then for every `R > 0`, almost surely in the pinned field no singular point of `D h` is a limit
of starting points of unit-speed constrained geodesics in `K_{0,R}`. -/
theorem i11_spanEnvelope_forces_no_singular {p : Parameters} (H : XferS11Inputs p) {D : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) {c : ℝ → ℝ} {AH : ℝ}
    (hspan : I11SpanEnvelopeInput p D c AH) {R : ℝ} (hR : 0 < R) :
    i11Law p {h | SingularGeodesicAccumulation (i11Metric D h) R} = 0 := by
  have hval : ∀ᵐ h ∂i11Law p, Continuous (i11Metric D h).val :=
    (i11_unitSpeedGeodesic_of_xfer H hD hDpre).mono fun h hh => hh.1
  have hs : ∀ᵐ h ∂i11Law p, ∀ r, 0 < r → Continuous fun z => i11RawUnit p c r z h := by
    filter_upwards [(i11_isNormalizedLGF_id p).1.ae_continuousOn_sphereAvg
      (i11_two_le_dim p)] with h hh r hr
    exact continuous_i11RawUnit_of_continuousOn c hh.2 hr
  exact singularGeodesicAccumulation_null_of_spanEnvelope (i11Law p) (i11Metric D)
    (i11RawUnit p c) AH (fun h => (D h).lowerSemicontinuous) hval hs hspan hR

/-! ### The parent occupation (Lemma 13.13 in S18's form) -/

/-- A singular point which is a limit of middle contacts of parents (unit-speed constrained
geodesics in `K_{0,R}` from radius `R/2` to `3R`, contacts in the middle shell). -/
def SingularParentAccumulation (A : ExtMetric (Space d)) (R : ℝ) : Prop :=
  ∃ y : Space d, IsSingularPoint A y ∧ ∀ U : Set (Space d), IsOpen U → y ∈ U →
    ∃ (a b : ℝ) (P : ℝ → cappedConstraint (0 : Space d) R),
      ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) P a b ∧
      HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc a b) ∧
      cubicalRadius ((P a : Space d) - 0) = R / 2 ∧
      cubicalRadius ((P b : Space d) - 0) = 3 * R ∧
      ∃ w ∈ Icc a b, R ≤ cubicalRadius ((P w : Space d) - 0) ∧
        cubicalRadius ((P w : Space d) - 0) ≤ 2 * R ∧ (P w : Space d) ∈ U

/-- **Deterministic failure of the parent occupation.** If a singular point is a limit of
middle contacts of parents, `ParentOccupation A R η κ` fails for every `η > 0` and `κ`. -/
theorem not_parentOccupation_of_singular {A : ExtMetric (Space d)}
    (hlsc : LowerSemicontinuous fun z : Space d × Space d => A z) (hval : Continuous A.val)
    {R : ℝ} (hR : 0 < R) (hsing : SingularParentAccumulation A R) {η : ℝ} (hη : 0 < η)
    (κ : ℝ) : ¬ ParentOccupation A R η κ := by
  obtain ⟨y, hy, hacc⟩ := hsing
  set η' : ℝ := min η 1
  have hη' : 0 < η' := lt_min hη one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  set ρ0 : ℝ := η' * R / 4 with hρ0def
  have hρ0 : 0 < ρ0 := by positivity
  set C : Set (Space d) := cappedConstraint (0 : Space d) R ∩ {w | ρ0 ≤ dist w y}
  have hC : IsCompact C := (isCompact_cappedConstraint R).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hyC : y ∉ C := fun h => by
    have h2 : ρ0 ≤ dist y y := h.2
    rw [dist_self] at h2
    linarith
  obtain ⟨U2, hU2o, hyU2, hU2⟩ := exists_open_lt_of_singular hlsc hy hC hyC
    (ENNReal.ofReal κ) ENNReal.ofReal_lt_top
  obtain ⟨a, b, P, hgeo, hunit, ha, hb, w, hw, hw1, hw2, hwU⟩ :=
    hacc (U2 ∩ Metric.ball y ρ0) (hU2o.inter Metric.isOpen_ball) ⟨hyU2, Metric.mem_ball_self hρ0⟩
  intro hocc
  have hPc : ContinuousOn (fun t => (P t : Space d)) (Icc a b) :=
    hval.comp_continuousOn hgeo.1.2
  -- the parent leaves the ball of radius `η' R / 2` about its middle contact
  have hgc : ContinuousOn (fun t => dist (P t : Space d) (P w)) (Icc w b) :=
    continuous_dist.comp_continuousOn
      ((hPc.mono (Icc_subset_Icc hw.1 le_rfl)).prodMk continuousOn_const)
  have hfar : R ≤ dist (P b : Space d) (P w) := by
    have h1 := cubicalRadius_sub_le (P b : Space d) (P w : Space d) 0
    have h2 : cubicalRadius ((P b : Space d) - (P w : Space d)) ≤
        ‖(P b : Space d) - (P w : Space d)‖ :=
      cubicalRadius_le_norm _
    rw [dist_eq_norm]
    linarith
  have hmem : η' * R / 2 ∈ Icc (dist (P w : Space d) (P w)) (dist (P b : Space d) (P w)) := by
    rw [dist_self]
    refine ⟨by positivity, le_trans ?_ hfar⟩
    nlinarith
  obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc hw.2 hgc hmem
  simp only at hft₂
  have ht₂ab : t₂ ∈ Icc a b := ⟨hw.1.trans ht₂.1, ht₂.2⟩
  have hwC : (P t₂ : Space d) ∈ C := by
    refine ⟨(P t₂).2, ?_⟩
    show ρ0 ≤ dist (P t₂ : Space d) y
    have h1 := dist_triangle (P t₂ : Space d) y (P w)
    have h2 : dist (P w : Space d) y < ρ0 := hwU.2
    rw [dist_comm y] at h1
    rw [hρ0def] at h2 ⊢
    linarith
  have hfarA := hU2 _ hwU.1 _ hwC
  have hle := le_of_hasUnitSpeedOn (P := fun t => (P t : Space d)) hunit hw ht₂ab ht₂.1
  have hlt : ENNReal.ofReal κ < ENNReal.ofReal (t₂ - w) := hfarA.trans_le hle
  have hκt : κ < t₂ - w := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  have h3 := hocc a b P hgeo hunit ha hb w hw hw1 hw2 w hw t₂ ht₂ab
    (by rw [dist_self]; positivity) (by rw [hft₂]; nlinarith)
  linarith

/-- **The uniform occupation input forces no singular point at middle contacts of parents.** If
`I11UniformOccupationInput p` holds, then for every canonical `PreStrong` rule, almost surely no
singular point of the metric is a limit of middle contacts of radius-one parents. -/
theorem singularParentAccumulation_null_of_uniformOccupation {p : Parameters}
    (H : XferS11Inputs p) (hU : I11UniformOccupationInput p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) :
    i11Law p {h | SingularParentAccumulation (i11Metric E h) 1} = 0 := by
  have hval : ∀ᵐ h ∂i11Law p, Continuous (i11Metric E h).val :=
    (i11_unitSpeedGeodesic_of_xfer H hE hEpre).mono fun h hh => hh.1
  have hgood : i11Law p {h | ¬ Continuous (i11Metric E h).val} = 0 := ae_iff.mp hval
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
  obtain ⟨η, hη, hbound⟩ := hU (8 * δ) 1 (by positivity) one_pos
  have hsub : {h | SingularParentAccumulation (i11Metric E h) 1} ⊆
      {h | ¬ ParentOccupation (i11Metric E h) 1 η 1} ∪
        {h | ¬ Continuous (i11Metric E h).val} := by
    intro h hh
    by_cases hc : Continuous (i11Metric E h).val
    · exact Or.inl (not_parentOccupation_of_singular (E h).lowerSemicontinuous hc one_pos hh hη 1)
    · exact Or.inr hc
  calc i11Law p {h | SingularParentAccumulation (i11Metric E h) 1}
      ≤ _ := measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [hgood, add_zero]
    _ ≤ ENNReal.ofReal (8 * δ / 8) := hbound E hE hEpre
    _ = 0 + (δ : ℝ≥0∞) := by
        rw [zero_add, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), ENNReal.ofReal_coe_nnreal]

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.le_ncard_scaleWin
#print axioms PositiveQMetric.S15.exists_open_lt_of_singular
#print axioms PositiveQMetric.S15.not_spanEnvelope_of_singular
#print axioms PositiveQMetric.S15.singularGeodesicAccumulation_null_of_spanEnvelope
#print axioms PositiveQMetric.S15.i11_spanEnvelope_forces_no_singular
#print axioms PositiveQMetric.S15.not_parentOccupation_of_singular
#print axioms PositiveQMetric.S15.singularParentAccumulation_null_of_uniformOccupation
