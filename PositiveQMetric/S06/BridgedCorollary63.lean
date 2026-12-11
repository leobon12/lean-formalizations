import PositiveQMetric.S06.BridgedI03
import PositiveQMetric.Interfaces.I04CloseConv

/-!
# Corollary 6.3 with Lemma 4.5 / (4.10) discharged (IF-04, landed)

IF-04 (`038f8d64a`) proved the sharp-model point-moment bound (4.10) for one buffered pair with no
input (`Interfaces.I04SharpPointMomentsInput_holds`, via PR-SV-04's `point_moment_upper_of_mesh`).
This file converts it into the §6 input `S04PointMomentUpperInput` (`S06/Inputs.lean`):

* `s06_pointMomentUpper_single`: one pair of a buffered family (the extended distance
  `weightedDistanceIn` is `ofReal` of the real internal distance on a joined domain; lower
  integrals become Bochner integrals);
* `s06_pointMomentUpperInput_of_I04`: a finite buffered family (the constant is the sum of the
  pairwise constants);
* `s06_pointLimsup_of_dyadic`: the upper rate (4.3) `S04PointLimsupInput` for the median of a
  dyadic realization, from the limit `γ` that I03 assumes.

Corollary 6.3 (6.6) is then restated with **no** §4 input: `s06_corollary63_finite` (finite
buffered families: the limits and the uniform upper bound) and `s06_corollary63_pointwise`
(every buffered family: the limit at each pair, through the one-pair family `s06SingleFamily`).
The uniform-in-the-family bound for an infinite family stays with `s06_corollary63_bridged`
(IF-04 proves (4.10) pair by pair).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Interfaces Assembly
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

/-- One member of a buffered family, as a one-element family. -/
def s06SingleFamily {d : ℕ} {ι : Type*} (G : E22BufferedFamily d ι) (i : ι) :
    E22BufferedFamily d Unit where
  x := fun _ => G.x i
  y := fun _ => G.y i
  domain := fun _ => G.domain i
  isOpen := fun _ => G.isOpen i
  R := G.R
  R_pos := G.R_pos
  bounded := fun _ => G.bounded i
  separation := G.separation
  separation_pos := G.separation_pos
  separated := fun _ => G.separated i
  clearance := G.clearance
  clearance_pos := G.clearance_pos
  segments := G.segments
  segments_pos := G.segments_pos
  vertex := fun _ => G.vertex i
  start := fun _ => G.start i
  finish := fun _ => G.finish i
  buffer := fun _ => G.buffer i

/-- **(4.10) for one triple `(U, x, y)`** (IF-04's `I04SharpPointMomentsInput_holds`), for the
real internal distance and Bochner moments: finiteness and the upper bound. -/
theorem s06_pointMomentUpper_triple (pr : Parameters) (K : NoiseKernel pr.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space pr.d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {Q : ℝ} (hQ : 0 < Q)
    (hlim : S04PointLimsupInput (i04SharpReference P pr.ξ.1 (fun n z ω => H n ω z)) pr.ξ.1 Q)
    {U : Set (Space pr.d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {x y : Space pr.d}
    (hjoin : HigherDimLFPP.PcwJoined U x y) (hne : x ≠ y) {q : ℝ} (hq : 0 < q)
    (hqQ : q < 2 * Q / pr.ξ.1) :
    (∀ n : ℕ, Integrable (fun ω =>
      (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => H n ω z) U x y) ^ q) P) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => H n ω z) U x y) ^ q ∂P) ^ (1 / q) ≤
        C * (2 : ℝ) ^ (-(1 - pr.ξ.1 * Q - δ) * (n : ℝ)) := by
  set ξ := pr.ξ.1 with hξdef
  let U' : TopologicalSpace.Opens (Space pr.d) := ⟨U, hUo⟩
  have hI := I04SharpPointMomentsInput_holds pr K P W hW (fun n z ω => H n ω z) (fun n => hsharp n)
    Q hQ hlim U' hUb x y hjoin hne q hq hqQ
  set D : ℕ → Ω → ℝ := fun n ω => HigherDimLFPP.lfppDistOn ξ (fun z => H n ω z) U x y with hDdef
  have hD0 : ∀ n ω, 0 ≤ D n ω := fun n ω => HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
  have hDm : ∀ n, Measurable (D n) := fun n =>
    HigherDimLFPP.measurable_lfppDistOn (H := fun z ω => H n ω z) (fun ω => (H n ω).continuous)
      (fun z => (hsharp n).measurable z) hUo ξ _ _
  -- the extended distance is `ofReal` of the real one
  have hwD : ∀ n, (fun ω => (weightedDistanceIn ξ (fun z => H n ω z)
      (U' : Set (Space pr.d)) x y) ^ q) = fun ω => ENNReal.ofReal (D n ω ^ q) := by
    intro n
    funext ω
    change weightedDistanceIn ξ (fun z => H n ω z) U x y ^ q = _
    rw [weightedDistanceIn_eq_ofReal ξ (φ := fun z => H n ω z) (H n ω).continuous hjoin,
      ENNReal.ofReal_rpow_of_nonneg (hD0 n ω) hq.le]
  have hq1 : 0 < 1 / q := one_div_pos.mpr hq
  -- finiteness of the moments
  have hfin : ∀ n, ∫⁻ ω, ENNReal.ofReal (D n ω ^ q) ∂P ≠ ⊤ := by
    intro n
    obtain ⟨C, -, hC⟩ := hI 1 one_pos
    have h := hC n
    rw [hwD n] at h
    have hlt := lt_of_le_of_lt h ENNReal.ofReal_lt_top
    exact ((ENNReal.rpow_lt_top_iff_of_pos hq1).mp hlt).ne
  have hint : ∀ n, Integrable (fun ω => D n ω ^ q) P := by
    intro n
    have h := integrable_toReal_of_lintegral_ne_top
      (((hDm n).pow_const q).ennreal_ofReal.aemeasurable) (hfin n)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (hD0 n ω) q)
  refine ⟨hint, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hI δ hδ
  refine ⟨C, hC, fun n => ?_⟩
  have h := hCb n
  rw [hwD n] at h
  have hE : ∫ ω, D n ω ^ q ∂P = (∫⁻ ω, ENNReal.ofReal (D n ω ^ q) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω =>
      Real.rpow_nonneg (hD0 n ω) q) ((hDm n).pow_const q).aestronglyMeasurable
  change (∫ ω, D n ω ^ q ∂P) ^ (1 / q) ≤ _
  rw [hE, ENNReal.toReal_rpow]
  have hpos : 0 ≤ C * (2 : ℝ) ^ (-(1 - ξ * Q - δ) * (n : ℝ)) := by positivity
  calc ((∫⁻ ω, ENNReal.ofReal (D n ω ^ q) ∂P) ^ (1 / q)).toReal
      ≤ (ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 - ξ * Q - δ) * (n : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = C * (2 : ℝ) ^ (-(1 - ξ * Q - δ) * (n : ℝ)) := ENNReal.toReal_ofReal hpos

/-- **(4.10) for one buffered pair** (IF-04), in the form of `S04PointMomentUpperInput`. -/
theorem s06_pointMomentUpper_single (pr : Parameters) (K : NoiseKernel pr.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space pr.d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {Q : ℝ} (hQ : 0 < Q)
    (hlim : S04PointLimsupInput (i04SharpReference P pr.ξ.1 (fun n z ω => H n ω z)) pr.ξ.1 Q)
    {ι : Type*} (G : E22BufferedFamily pr.d ι) (i : ι) {q : ℝ} (hq : 0 < q)
    (hqQ : q < 2 * Q / pr.ξ.1) :
    (∀ n : ℕ, Integrable (fun ω =>
      (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => H n ω z) (G.domain i) (G.x i) (G.y i)) ^ q) P) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => H n ω z) (G.domain i) (G.x i) (G.y i))
        ^ q ∂P) ^ (1 / q) ≤ C * (2 : ℝ) ^ ((-(1 - pr.ξ.1 * Q) + δ) * n) := by
  have hbdd : Bornology.IsBounded (G.domain i) := by
    refine (Metric.isBounded_closedBall (x := (0 : Space pr.d)) (r := G.R)).subset ?_
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact G.bounded i z hz
  have hne : G.x i ≠ G.y i := by
    intro h
    have := G.separated i
    rw [h, sub_self, norm_zero] at this
    linarith [G.separation_pos]
  obtain ⟨hint, hb⟩ := s06_pointMomentUpper_triple pr K hW H hsharp hQ hlim (G.isOpen i) hbdd
    (s06_bufferedFamily_joined G i) hne hq hqQ
  refine ⟨hint, fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hb δ hδ
  refine ⟨C, hC, fun n => (hCb n).trans (le_of_eq ?_)⟩
  congr 2
  ring

/-- **`S04PointMomentUpperInput` for a finite buffered family (IF-04).** -/
theorem s06_pointMomentUpperInput_of_I04 (pr : Parameters) (K : NoiseKernel pr.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℕ → Ω → C(Space pr.d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x))
    {Q : ℝ} (hQ : 0 < Q)
    (hlim : S04PointLimsupInput (i04SharpReference P pr.ξ.1 (fun n z ω => H n ω z)) pr.ξ.1 Q)
    {ι : Type*} [Finite ι] (G : E22BufferedFamily pr.d ι) {q : ℝ} (hq : 0 < q)
    (hqQ : q < 2 * Q / pr.ξ.1) :
    S04PointMomentUpperInput P
      (fun n i ω => HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => H n ω z) (G.domain i) (G.x i)
        (G.y i)) q pr.ξ.1 Q := by
  have hs := fun i => s06_pointMomentUpper_single pr K hW H hsharp hQ hlim G i hq hqQ
  refine ⟨fun n i => (hs i).1 n, fun δ hδ => ?_⟩
  choose C hC hCb using fun i => (hs i).2 δ hδ
  have := Fintype.ofFinite ι
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).le
  refine ⟨1 + ∑ j, C j, by linarith, fun n i => (hCb i n).trans ?_⟩
  have hCi : C i ≤ 1 + ∑ j, C j := by
    have := Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)
    linarith
  exact mul_le_mul_of_nonneg_right hCi (by positivity)

/-- **The upper rate (4.3) of a dyadic realization** from the limit `γ` of
`log₂ (median) / n` (I03's hypothesis), with `Qp = (1 + γ)/ξ`. -/
theorem s06_pointLimsup_of_dyadic (pr : Parameters) {K : NoiseKernel pr.d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    {Y : ℕ → Space pr.d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ)) :
    S04PointLimsupInput (i04SharpReference P pr.ξ.1 (fun n z ω => s06SharpOf hY n ω z)) pr.ξ.1
      ((1 + γ) / pr.ξ.1) := by
  have hsharp := s06_isSharpVersion_of_dyadic hY
  have hξ := pr.ξ.2
  have hb : ∀ n : ℕ, i04SharpReference P pr.ξ.1 (fun n z ω => s06SharpOf hY n ω z) n =
      LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹ := by
    intro n
    rw [i04SharpReference, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map P _
      (HigherDimLFPP.measurable_lfppDistance (hsharp n).continuous (hsharp n).measurable
        pr.ξ.1).aemeasurable]
    rfl
  have hχ : -(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)) = γ := by
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => Real.log (i04SharpReference P pr.ξ.1
      (fun n z ω => s06SharpOf hY n ω z) n) / (Real.log 2 * (n : ℝ))) atTop
      (𝓝 (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)))) := by
    rw [hχ]
    refine hγ.congr fun n => ?_
    rw [hb, div_div]
  exact ⟨hlim.isBoundedUnder_le, hlim.limsup_eq⟩

/-- `0 < p < 2Q/ξ` forces `Q > 0`. -/
theorem s06_pos_of_lt_two_mul_div {p Q ξ : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hpQ : p < 2 * Q / ξ) :
    0 < Q := by
  by_contra h
  have : 2 * Q / ξ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp h]) hξ.le
  linarith

/-- **Corollary 6.3, (6.6), finite buffered families, with no §4 input.** The moment exponents
of the internal distances have the limit `-(1 - ξQp)` and obey the uniform upper bound, with
`Qp = (1 + γ)/ξ`. -/
theorem s06_corollary63_finite (pr : Parameters) (K : NoiseKernel pr.d) {ι : Type*} [Finite ι]
    (G : E22BufferedFamily pr.d ι) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex pr.d → Ω → ℝ} {Y : ℕ → Space pr.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p q : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / pr.ξ.1) / pr.ξ.1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    (∀ i : ι, Tendsto
      (fun n : ℕ => Real.log ((∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω)
        (G.domain i) (G.x i) (G.y i)) ^ p ∂P) ^ (1 / p)) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1))))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i : ι),
      (∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω) (G.domain i) (G.x i) (G.y i))
        ^ p ∂P) ^ (1 / p) ≤ C * (2 : ℝ) ^ ((-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)) + δ) * n)) := by
  have hQ : 0 < (1 + γ) / pr.ξ.1 := s06_pos_of_lt_two_mul_div pr.ξ.2 hp hpQ
  exact s06_corollary63_bridged pr.dimension K pr.ξ.2 G hY hγ hp hpQ hq0 hq1
    (s06_pointMomentUpperInput_of_I04 pr K hY.whiteNoise (s06SharpOf hY)
      (s06_isSharpVersion_of_dyadic hY) hQ (s06_pointLimsup_of_dyadic pr hY hγ) G hp hpQ)

/-- **Corollary 6.3, (6.6), at every pair of any buffered family, with no §4 input.** -/
theorem s06_corollary63_pointwise (pr : Parameters) (K : NoiseKernel pr.d) {ι : Type*}
    (G : E22BufferedFamily pr.d ι) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex pr.d → Ω → ℝ} {Y : ℕ → Space pr.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p q : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / pr.ξ.1) / pr.ξ.1) (hq0 : 0 < q)
    (hq1 : q < 1) (i : ι) :
    Tendsto
      (fun n : ℕ => Real.log ((∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω)
        (G.domain i) (G.x i) (G.y i)) ^ p ∂P) ^ (1 / p)) /
        (Real.log 2 * (n : ℝ))) atTop (𝓝 (-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)))) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω) (G.domain i) (G.x i) (G.y i))
        ^ p ∂P) ^ (1 / p) ≤ C * (2 : ℝ) ^ ((-(1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1)) + δ) * n) := by
  obtain ⟨h1, h2⟩ := s06_corollary63_finite pr K (s06SingleFamily G i) hY hγ hp hpQ hq0 hq1
  refine ⟨h1 (), fun δ hδ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := h2 δ hδ
  exact ⟨C, hC, fun n => hCb n ()⟩

end PositiveQMetric

#print axioms PositiveQMetric.s06_pointMomentUpper_triple
#print axioms PositiveQMetric.s06_pointMomentUpper_single
#print axioms PositiveQMetric.s06_pointMomentUpperInput_of_I04
#print axioms PositiveQMetric.s06_pointLimsup_of_dyadic
#print axioms PositiveQMetric.s06_corollary63_finite
#print axioms PositiveQMetric.s06_corollary63_pointwise
