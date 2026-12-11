import PositiveQMetric.S06.ExponentEquality
import PositiveQMetric.Prelim.E22SharpFamily
import HigherDimLFPP.Paths.Measurable

/-!
# The Lemma 2.7 inputs of SV-06 from the landed sharp Lemma 2.7 (E-22)

The landed `e22_sharp_buffered_family` (packet E-22, `Prelim/E22SharpFamily.lean`) proves
Lemma 2.7 for sharp band fields with no input. Here it discharges, in the sharp model
`Xₙ = Hₙ` with the reference quantile `bₙ` of (4.2) (`s06_sharpReference`):

* `s06_pointQuantileComparisonInput_sharp`: the input `S02PointQuantileComparisonInput` of
  SV-06.19 for any fixed separated buffered point family;
* `s06_centerPairQuantileInput_sharp`: the input `S02CenterPairQuantileInput` of SV-06.16 for
  the menus of Lemma 5.3, from their separation and clearance (`S05MenuSeparationInput`);
* `s06_crossingExponent_eq_upperPointExponent_sharp`: Proposition 6.2 in the sharp model, with
  no Lemma 2.7 or Lemma 2.5 input left.

The cutoff `n = 0` (scale `2⁰ = 1`, an empty band) is excluded exactly as in the weakened
inputs; every use is asymptotic.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The reference quantile (4.2) of the sharp model: the lower `q`-quantile of
`Dₙ(0,e₁;B₂)`. -/
def s06_sharpReference {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ)
    (H : ℕ → Ω → C(Space d, ℝ)) (q : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => H n ω z))
    (ENNReal.ofReal q)

theorem s06_dyadicScale_lt_one {n : ℕ} (hn : 1 ≤ n) : (dyadicScale (n : ℝ≥0)).1 < 1 := by
  change (2 : ℝ) ^ (-((n : ℝ≥0) : ℝ)) < 1
  apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
  have : (1 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := by exact_mod_cast hn
  linarith

/-- Lemma 2.7 (landed, sharp case) in the cutoff normalization of §6. -/
theorem s06_sharp_quantile_comparison {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    (G : E22BufferedFamily d ι) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ H : ℕ → Ω → C(Space d, ℝ), (∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) →
      ∀ (n : ℕ) (i : ι), 1 ≤ n →
        |Real.log (LQGMetric.lowerQuantile
            (P.map fun ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) (G.domain i)
              (G.x i) (G.y i)) p) - Real.log (s06_sharpReference P ξ H q n)| ≤
          C * Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨C, hC, h⟩ := e22_sharp_buffered_family hd G K.2 hξ hp0 hp1
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  refine ⟨C, hC.le, ?_⟩
  intro Ω _ P W hW H hsharp n i hn
  have ha0 := (dyadicScale (n : ℝ≥0)).2
  have ha1 := s06_dyadicScale_lt_one hn
  have hb := h hW ha0 ha1 (hsharp n) i
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le)
  rw [log_inv_dyadicScale]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have : ((n : ℝ≥0) : ℝ) * Real.log 2 ≤ (n : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  linarith

/-- **Lemma 2.7 input of SV-06.19, sharp model.** -/
theorem s06_pointQuantileComparisonInput_sharp {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    (G : E22BufferedFamily d ι) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {q q' : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq'0 : 0 < q') (hq'1 : q' < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) :
    S02PointQuantileComparisonInput P
      (fun n i ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) (G.domain i) (G.x i) (G.y i))
      q (s06_sharpReference P ξ H q') := by
  obtain ⟨C, hC, h⟩ := s06_sharp_quantile_comparison hd G K hξ
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) hq'0 hq'1
  exact ⟨C, hC, fun n i hn => h hW H hsharp n i hn⟩

/-- Producing steps SV-05.8–SV-05.9 (Lemma 5.3: the two arm centers lie in two fixed separated
slabs of the compact working region), as used in SV-06.12: "the two centers have Euclidean
separation at least a fixed `s₀` and stay in a fixed compact subset of `U`". For a convex `U`
the second clause gives a uniform clearance `ρ` of the segment joining them. -/
def S05MenuSeparationInput {d : ℕ} (U : Set (Space d)) (Menu : ℕ → Finset (NetworkGeometry d)) :
    Prop :=
  ∃ s₀ ρ : ℝ, 0 < s₀ ∧ 0 < ρ ∧ ∀ m : ℕ, ∀ T ∈ Menu m,
    s₀ ≤ ‖T.center 1 - T.center 0‖ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (AffineMap.lineMap (T.center 0) (T.center 1) t) ρ ⊆ U

/-- **Lemma 2.7 input of SV-06.16, sharp model.** -/
theorem s06_centerPairQuantileInput_sharp {d : ℕ} (hd : 2 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (U : Set (Space d)) (hUo : IsOpen U) {R : ℝ} (hR : 0 < R) (hUR : ∀ z ∈ U, ‖z‖ ≤ R)
    (Menu : ℕ → Finset (NetworkGeometry d)) (hsep : S05MenuSeparationInput U Menu) :
    S02CenterPairQuantileInput P ξ H U Menu (s06_sharpReference P ξ H q) := by
  classical
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨s₀, ρ, hs₀, hρ, hsepT⟩ := hsep
  let ι := Σ m : ℕ, {T // T ∈ Menu m}
  let G : E22BufferedFamily d ι :=
    { x := fun i => i.2.1.center 0
      y := fun i => i.2.1.center 1
      domain := fun _ => U
      isOpen := fun _ => hUo
      R := R
      R_pos := hR
      bounded := fun _ z hz => hUR z hz
      separation := s₀
      separation_pos := hs₀
      separated := fun i => (hsepT i.1 i.2.1 i.2.2).1
      clearance := ρ
      clearance_pos := hρ
      segments := 1
      segments_pos := one_pos
      vertex := fun i k => if k = 0 then i.2.1.center 0 else i.2.1.center 1
      start := fun i => by simp
      finish := fun i => by simp
      buffer := by
        intro i j hj t ht
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using (hsepT i.1 i.2.1 i.2.2).2 t ht }
  obtain ⟨C, hC, hcmp⟩ := s06_sharp_quantile_comparison hd G K hξ
    (p := 1 / 2) (by norm_num) (by rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num))
    hq0 hq1
  refine ⟨C, fun n m hn T hT => ?_⟩
  obtain ⟨hsepT', hclear⟩ := hsepT m T hT
  have hne : T.center 0 ≠ T.center 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hsepT'
    linarith
  have hjoin : HigherDimLFPP.PcwJoined U (T.center 0) (T.center 1) := by
    refine ⟨HigherDimLFPP.segPath (T.center 0) (T.center 1),
      HigherDimLFPP.isPcwC1Path_segPath _ _, fun t ht => ?_⟩
    rw [segPath_eq_lineMap]
    exact hclear t ht (Metric.mem_ball_self hρ)
  have heq : (fun ω => (weightedDistanceIn ξ (H n ω) U (T.center 0) (T.center 1)).toReal) =
      fun ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) U (T.center 0) (T.center 1) := by
    funext ω
    rw [weightedDistanceIn_eq_ofReal ξ (H n ω).continuous hjoin,
      ENNReal.toReal_ofReal (HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _)]
  have hmeas : Measurable
      (fun ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) U (T.center 0) (T.center 1)) :=
    HigherDimLFPP.measurable_lfppDistOn (H := fun z ω => H n ω z) (fun ω => (H n ω).continuous)
      (fun z => (hsharp n).measurable z) hUo ξ _ _
  rw [heq]
  refine ⟨hmeas, ?_, ?_⟩
  · exact HigherDimLFPP.Conc.lowerQuantile_map_pos hmeas.aemeasurable
      (Eventually.of_forall fun ω => HigherDimLFPP.lfppDistOn_pos (H n ω).continuous hne hjoin)
      (by norm_num) (by rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num))
  · exact hcmp hW H hsharp n ⟨m, ⟨T, hT⟩⟩ hn

/-- The compact-supremum input `S02CompactSupInput` holds for the sharp fields. -/
theorem s06_compactSupInput_sharp {d : ℕ} (K : NoiseKernel d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) :
    S02CompactSupInput P H := fun _ hKc k =>
  HigherDimLFPP.IsBandVersion.integrable_iSup_abs_of_isCompact K.property hW
    (dyadicScale (k : ℝ≥0)).property (hsharp k) hKc

/-- **Proposition 6.2, sharp model (SV-06.16).** With `Xₙ = Hₙ` and the reference quantile
(4.2) at a fixed level `q`, `Qp > 0` and `Qa ≤ Qp` give `Qa = Qp`; the Lemma 2.5 and
Lemma 2.7 inputs are discharged by landed results. -/
theorem s06_crossingExponent_eq_upperPointExponent_sharp {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (qk : ℕ → C(Space d, WhiteNoiseIndex d))
    (hreal : S02CoordinateRealizationInput P W K qk H H)
    (U Kwork : Set (Space d)) (hUo : IsOpen U) {R : ℝ} (hR : 0 < R) (hUR : ∀ z ∈ U, ‖z‖ ≤ R)
    {ξ Qa Qp α q : ℝ} (hξ : 0 < ξ) (hQp : 0 < Qp) (hq0 : 0 < q) (hq1 : q < 1)
    (hQaQp : S04ExponentOrderInput Qa Qp)
    (hslack : ∀ ε ε₁ : ℝ, 0 < ε → 0 < ε₁ → ε₁ < ξ * Qp * Real.log 2 / 2 →
      ∃ (Cn B : ℕ → ℝ) (N : ℕ → ℕ) (Menu : ℕ → Finset (NetworkGeometry d))
        (Crosses : (ℝ → Space d) → Prop) (A CW cI : ℝ) (C₀ : ℕ),
        (∀ n, 0 < Cn n) ∧ (∀ n, 0 < B n) ∧ 0 ≤ CW ∧ 0 < cI ∧
        S05CrossingEnvelopeExponentInput Cn ξ Qa ∧
        S05ContactSequenceInput (s06_sharpReference P ξ H q) B ξ Qp N ∧
        S05ContactCrossingInput P ξ H U Crosses Cn N ∧
        S05TargetMenuInput U Kwork Menu A CW cI ∧
        S05MenuSeparationInput U Menu ∧
        S05CheapArmsInput P ξ α ε (3 / 2) H H U Crosses Cn Menu C₀ ∧
        S05AttachmentInput P ξ α Qp ε₁ CW H H U Kwork B) :
    Qa = Qp := by
  have hHm (k : ℕ) : Measurable (H k) :=
    ContinuousMap.measurable_iff_eval.mpr (fun x => (hsharp k).measurable x)
  refine s06_crossingExponent_eq_upperPointExponent P hW K H hsharp H hHm qk hreal
    (s06_compactSupInput_sharp K hW H hsharp) U Kwork (α := α) hξ hQp hQaQp
    (s06_sharpReference P ξ H q) ?_
  intro ε ε₁ hε hε₁ hε₁2
  obtain ⟨Cn, B, N, Menu, Crosses, A, CW, cI, C₀, hCn, hB, hCW, hcI, hCexp, hcontact, hcross,
    hmenu, hsep, harms, hattach⟩ := hslack ε ε₁ hε hε₁ hε₁2
  exact ⟨Cn, B, N, Menu, Crosses, A, CW, cI, C₀, hCn, hB, hCW, hcI, hCexp, hcontact, hcross,
    hmenu, harms, hattach,
    s06_centerPairQuantileInput_sharp hd K hξ hq0 hq1 hW H hsharp U hUo hR hUR Menu hsep⟩

/-- The two endpoints of a buffered geometry are joined by a piecewise `C¹` path in its domain
(the buffered polygonal chain). -/
theorem s06_bufferedFamily_joined {d : ℕ} {ι : Type*} (G : E22BufferedFamily d ι) (i : ι) :
    HigherDimLFPP.PcwJoined (G.domain i) (G.x i) (G.y i) := by
  have hseg (j : ℕ) (hj : j < G.segments) :
      HigherDimLFPP.PcwJoined (G.domain i) (G.vertex i j) (G.vertex i (j + 1)) := by
    refine ⟨HigherDimLFPP.segPath (G.vertex i j) (G.vertex i (j + 1)),
      HigherDimLFPP.isPcwC1Path_segPath _ _, fun t ht => ?_⟩
    rw [segPath_eq_lineMap]
    exact G.buffer i j hj t ht (Metric.mem_ball_self G.clearance_pos)
  have hall : ∀ k ≤ G.segments, HigherDimLFPP.PcwJoined (G.domain i) (G.vertex i 0) (G.vertex i k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := hseg 0 G.segments_pos
      exact h0.trans h0.symm
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hseg k (by omega))
  have h := hall G.segments le_rfl
  rwa [G.start, G.finish] at h

/-- **Corollary 6.3 / (6.6), sharp model (SV-06.19).** For a fixed separated buffered point
family, every allowed `p`, given the point limit (6.4) of the reference quantile (SV-06.17) and
the upper bound of Lemma 4.5, the moment roots have the full exponent, with the uniform upper
estimate. The Lemma 2.7 input is discharged by the landed sharp Lemma 2.7. -/
theorem s06_pointMoment_limits_sharp {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    (G : E22BufferedFamily d ι) (K : NoiseKernel d) {ξ Q p q q' : ℝ} (hξ : 0 < ξ)
    (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hq0 : 0 < q) (hq1 : q < 1) (hq'0 : 0 < q')
    (hq'1 : q' < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    (hbL : Tendsto (fun n : ℕ => Real.log (s06_sharpReference P ξ H q' n) /
      (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * Q))))
    (hupper : S04PointMomentUpperInput P
      (fun n i ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) (G.domain i) (G.x i) (G.y i))
      p ξ Q) :
    (∀ i : ι, Tendsto
      (fun n : ℕ => Real.log ((∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z)
        (G.domain i) (G.x i) (G.y i)) ^ p ∂P) ^ (1 / p)) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - ξ * Q)))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i : ι),
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) (G.domain i) (G.x i) (G.y i)) ^ p ∂P)
        ^ (1 / p) ≤ C * (2 : ℝ) ^ ((-(1 - ξ * Q) + δ) * n)) := by
  have hPprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmeas (n : ℕ) (i : ι) : Measurable
      (fun ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) (G.domain i) (G.x i) (G.y i)) :=
    HigherDimLFPP.measurable_lfppDistOn (H := fun z ω => H n ω z) (fun ω => (H n ω).continuous)
      (fun z => (hsharp n).measurable z) (G.isOpen i) ξ _ _
  have hne (i : ι) : G.x i ≠ G.y i := by
    intro h
    have := G.separated i
    rw [h, sub_self, norm_zero] at this
    linarith [G.separation_pos]
  have hpos (n : ℕ) (i : ι) : ∀ᵐ ω ∂P,
      0 < HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) (G.domain i) (G.x i) (G.y i) :=
    Eventually.of_forall fun ω =>
      HigherDimLFPP.lfppDistOn_pos (H n ω).continuous (hne i) (s06_bufferedFamily_joined G i)
  exact s06_pointMoment_limits_of_pointLimit hp hpQ hq0 hq1 (fun n i => (hmeas n i).aemeasurable)
    hpos hbL hupper (s06_pointQuantileComparisonInput_sharp hd G K hξ hq0 hq1 hq'0 hq'1 hW H hsharp)

end PositiveQMetric

#print axioms PositiveQMetric.s06_sharp_quantile_comparison
#print axioms PositiveQMetric.s06_pointQuantileComparisonInput_sharp
#print axioms PositiveQMetric.s06_centerPairQuantileInput_sharp
#print axioms PositiveQMetric.s06_crossingExponent_eq_upperPointExponent_sharp
#print axioms PositiveQMetric.s06_pointMoment_limits_sharp
