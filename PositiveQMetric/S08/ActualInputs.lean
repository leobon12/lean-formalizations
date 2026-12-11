import PositiveQMetric.S08.PrelimitMetric
import PositiveQMetric.S08.B_Source
import PositiveQMetric.S07.Final
import PositiveQMetric.S05.B_ConvSteps
import PositiveQMetric.Prelim.E21StationaryOscillation
import PositiveQMetric.Prelim.E22ReferenceFamily

/-!
# The named inputs of Proposition 8.2, discharged for the actual fields (PR-SV-08, round 2)

The actual objects of the paper in the stationary convolution model (F-0): white noise `W`,
kernel `K`, fine version `Fd`, continuous sharp versions `Hs`, mollifier `ρ`;
`H_k = sourceSharp Hs _ k`, `X_t = sourceStationary ρ Fd t` (`= H_{0,∞} * ρ_{2^{-t}}`),
`X^f = sourceFine ρ Fd Hs _`; the literal §7 envelopes `A = s08SrcA`, `C = s08SrcC`, `B = s08SrcB`
(PR-SV-08-B, `S08/B_Source.lean`) with the paper's exponent `Q = annularQ K ξ`; and the prelimit
metric `D_N(ω) = (approximationLSCMetric ξ ρ 2^{-N} (Fd ω)).toExtMetric` (`s08PrelimitMetric`).

New adapters in this file (everything else is a landed result, cited at its use):

* `s08_stationary_polynomial_oscillation_pairs` — (2.14) for `X` in the pair form
  `E21PolynomialOscillationInput`, from E-21's `stationary_field_polynomial_oscillation_tail`
  (the sharp analogue is E-21's `sharp_field_polynomial_oscillation_pairs`);
* `s08InverseCrossingTailInput_conv` — (5.5) in §8's set-distance form, from §5's input-free
  `crossing_inverse_tail_conv` (S05/B_ConvSteps), with §5's crossing quantile identified with §7's;
* `s08ReferenceUpperMomentInput_conv` — (7.4) at the reference geometry `(0, e₁; cube d)`, from §7's
  input-free `s07_final_conv_normalized_point_moment` (S07/Final) applied to E-22's one-member
  reference family;
* `approximation_internal_le_any` — the upper LFPP comparison of the prelimit metric for EVERY
  constraint set (not only open ones), from `fieldLfppMetric_internal_le_weightedDistanceIn`
  through the identity isometry; this is the orthant form `hDup` on `W ∩ s08Orthant clipped sg`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### (2.14) for the stationary convolution field, pair form -/

/-- **(2.14) for the actual terminal field `X_m = sourceStationary ρ Fd m`, pair form** (E-21,
`stationary_field_polynomial_oscillation_tail`). The proof follows E-21's
`sharp_field_polynomial_oscillation_pairs` line by line. -/
theorem s08_stationary_polynomial_oscillation_pairs [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) :
    E21PolynomialOscillationInput P (fun m x ω => sourceStationary ρ Fd (m : ℝ≥0) ω x) := by
  intro R A b hR hA hb t ht
  obtain ⟨C, c, m₀, hC, hc, hev⟩ := stationary_field_polynomial_oscillation_tail K ρ
    (R := A) (S := R) (A := b) (δ := t) hA.le hR.le hb ht 0
  refine ⟨C, c, hC, hc, ⌈m₀⌉₊, fun m hm => ?_⟩
  have hmM : m₀ ≤ ((m : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact (Nat.le_ceil m₀).trans (by exact_mod_cast hm)
  have htail := hev (m : ℝ≥0) hmM hW hF
  simp only [NNReal.coe_natCast] at htail
  let r := A * (1 + (m : ℝ)) ^ b * rscale m
  have hr0 : 0 ≤ r := by have := rscale_pos m; positivity
  have hr : r = A * ((1 + (m : ℝ)) ^ b * (2 : ℝ) ^ (-(m : ℝ))) := by
    dsimp only [r, rscale]
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    ring
  have hcont : ∀ ω, Continuous fun x => sourceStationary ρ Fd (m : ℝ≥0) ω x := fun ω =>
    (sourceStationary ρ Fd (m : ℝ≥0) ω).continuous
  have hmeas : ∀ x, Measurable fun ω => sourceStationary ρ Fd (m : ℝ≥0) ω x :=
    fun x => measX (ρ := ρ) hF m x
  constructor
  · -- measurability through a dense sequence of admissible pairs
    let S := {p : Space d × Space d | p.1 ∈ cbox 0 R ∧ p.2 ∈ cbox 0 R ∧ ‖p.1 - p.2‖ ≤ r}
    have hS0 : Nonempty S := ⟨⟨(0, 0), fun i => by simpa using hR.le,
      fun i => by simpa using hR.le, by simpa using hr0⟩⟩
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq S
    have hset : {ω | ∃ x ∈ cbox 0 R, ∃ y ∈ cbox 0 R, ‖x - y‖ ≤ r ∧
          t * m < |sourceStationary ρ Fd (m : ℝ≥0) ω x - sourceStationary ρ Fd (m : ℝ≥0) ω y|} =
        ⋃ n : ℕ, {ω | t * m < |sourceStationary ρ Fd (m : ℝ≥0) ω (q n).1.1 -
          sourceStationary ρ Fd (m : ℝ≥0) ω (q n).1.2|} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨x, hx, y, hy, hxy, hlt⟩
        have hc : Continuous fun p : S => |sourceStationary ρ Fd (m : ℝ≥0) ω p.1.1 -
            sourceStationary ρ Fd (m : ℝ≥0) ω p.1.2| :=
          (((hcont ω).comp continuous_subtype_val.fst).sub
            ((hcont ω).comp continuous_subtype_val.snd)).abs
        obtain ⟨n, hn⟩ := hq.exists_mem_open (isOpen_lt continuous_const hc)
          ⟨⟨(x, y), hx, hy, hxy⟩, hlt⟩
        exact ⟨n, hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨(q n).1.1, (q n).2.1, (q n).1.2, (q n).2.2.1, (q n).2.2.2, hn⟩
    change MeasurableSet {ω | ∃ x ∈ cbox 0 R, ∃ y ∈ cbox 0 R, ‖x - y‖ ≤ r ∧
          t * m < |sourceStationary ρ Fd (m : ℝ≥0) ω x - sourceStationary ρ Fd (m : ℝ≥0) ω y|}
    rw [hset]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hmeas _).sub (hmeas _)))
  · have hsub : {ω | ∃ x ∈ cbox 0 R, ∃ y ∈ cbox 0 R, ‖x - y‖ ≤ r ∧
          t * m < |sourceStationary ρ Fd (m : ℝ≥0) ω x - sourceStationary ρ Fd (m : ℝ≥0) ω y|} ⊆
        {ω | ∃ x ∈ Osc.box 0 R,
          ∃ z ∈ Osc.box x (A * ((1 + (m : ℝ)) ^ b * (2 : ℝ) ^ (-(m : ℝ)))),
          ∃ w ∈ Osc.box x (A * ((1 + (m : ℝ)) ^ b * (2 : ℝ) ^ (-(m : ℝ)))),
          t * m < |stationaryField ρ (m : ℝ≥0) (Fd ω) z -
            stationaryField ρ (m : ℝ≥0) (Fd ω) w|} := by
      rintro ω ⟨x, hx, y, hy, hxy, hlt⟩
      refine ⟨x, hx, x, fun i => ?_, y, fun i => ?_, hlt⟩
      · rw [sub_self, abs_zero, ← hr]
        exact hr0
      · rw [← hr]
        have h := PiLp.norm_apply_le (y - x) i
        rw [PiLp.sub_apply, Real.norm_eq_abs, norm_sub_rev] at h
        exact h.trans hxy
    exact (measure_mono hsub).trans htail

/-! ### (5.5) in the set-distance form of §8 -/

/-- Every closed coordinate box lies in an open coordinate box centred at `0` of integer radius. -/
theorem s08_exists_obox_nat (z : Space d) (R : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧ cbox z R ⊆ obox (0 : Space d) M := by
  refine ⟨⌈‖z‖ + R⌉₊ + 1, Nat.le_add_left _ _, fun x hx i => ?_⟩
  have h1 := hx i
  have h2 : |z i| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z i
    rwa [Real.norm_eq_abs] at this
  have h3 : ‖z‖ + R ≤ (⌈‖z‖ + R⌉₊ : ℝ) := Nat.le_ceil _
  have h0 : |x i - (0 : Space d) i| = |x i| := by simp
  rw [h0]
  push_cast
  calc |x i| = |(x i - z i) + z i| := by ring_nf
    _ ≤ |x i - z i| + |z i| := abs_add_le _ _
    _ < (⌈‖z‖ + R⌉₊ : ℝ) + 1 := by linarith

/-- §7's crossing envelope of the actual field (`s08SrcC`, quantiles of `S07.shellCrossing`) is §5's
crossing envelope (quantiles `lowCrossingQuantile` of `acrossDist` at the same radius and level). -/
theorem s08SrcC_eq_conv [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ Q η : ℝ)
    (R : ℕ) (p₀ : ℝ) (ρ : Mollifier d) (Fd : Ω → Distribution d) :
    s08SrcC P ξ Q R η (ENNReal.ofReal p₀) ρ Fd =
      crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) ξ p₀ R) ((1 - ξ * Q) - η) := rfl

/-- **(5.5), §8 form, for the actual field and the literal §7 crossing envelope** (§5's input-free
`crossing_inverse_tail_conv`). The hypotheses are the data and §5's parameter choices (radius `R`,
level `p₀`, percolation parameter `θ`; the split range is `R_K + (R_ρ + 1)`). -/
theorem s08InverseCrossingTailInput_conv [NeZero d] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ) {R : ℕ} (hR : 0 < R)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {θ : ℝ≥0∞} (hθ1 : θ ≤ 1)
    (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    (Q η : ℝ) :
    S08InverseCrossingTailInput P (fun n => sourceStationary ρ Fd (n : ℝ≥0)) ξ
      (s08SrcC P ξ Q R η (ENNReal.ofReal p₀) ρ Fd) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  intro z r R' hr hrR
  obtain ⟨M, hM1, hA⟩ := s08_exists_obox_nat z R'
  obtain ⟨CA, hCA, cA, hcA, tA, htA, h⟩ := crossing_inverse_tail_conv P hW K hH hF ρ hRK hK
    (by linarith : 0 ≤ Rρ + 1) (mollifier_support_radius ρ hρ) hξ hR hp₀ hp₁ hθ1 hθ hsmall hM1
    z hr.le hrR hA (1 - ξ * Q) η
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hCpos : ∀ n, 0 < s08SrcC P ξ Q R η (ENNReal.ofReal p₀) ρ Fd n :=
    crossingEnvelope_pos (s08SrcQuantile_pos hF ρ hRpos (ENNReal.ofReal_pos.mpr hp₀)
      (ENNReal.ofReal_lt_one.mpr hp₁)) _
  refine ⟨CA, cA, tA, hCA, hcA, by linarith, fun n t ht => ?_⟩
  have hset : {ω | weightedSetDistanceIn ξ (sourceStationary ρ Fd (n : ℝ≥0) ω)
        (cbox z R' \ obox z r) (lsph z r) (lsph z R') <
          ENNReal.ofReal (Real.exp (-t) * s08SrcC P ξ Q R η (ENNReal.ofReal p₀) ρ Fd n)} =
      {ω | acrossDist ξ (convField ρ Fd n ω) z R' r <
          Real.exp (-t) * crossingEnvelope (lowCrossingQuantile P (convField ρ Fd) ξ p₀ R)
            (1 - ξ * Q - η) n} := by
    ext ω
    have heq := closed_crossing_eq_ofReal_acrossDist hd0 ξ
      (sourceStationary ρ Fd (n : ℝ≥0) ω).continuous z hr.le hrR
    rw [closed_crossing_eq_shell ξ (sourceStationary ρ Fd (n : ℝ≥0) ω).continuous z hrR] at heq
    simp only [mem_ofPred_eq]
    rw [heq, ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.exp_pos _) (hCpos n))]
    rfl
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (h n t ht)

/-! ### (7.4) at the reference geometry -/

/-- **(7.4) in §8's form, for the actual field and the literal §7 combined envelope** (§7's
input-free `s07_final_conv_normalized_point_moment` at E-22's one-member reference family
`(0, e₁; cube d)`, at the order `u = p`). -/
theorem s08ReferenceUpperMomentInput_conv [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ R p η : ℝ} (hξ : 0 < ξ) (hR : 0 < R)
    (hη : 0 < η) (hp : 0 < p) {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5*R+RK+(Rρ+1))/R⌉₊+1)^d)) (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hp8 : p < 1/8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ K ξ) :
    S08ReferenceUpperMomentInput P (fun k => sourceStationary ρ Fd (k : ℝ≥0)) ξ p
      (s08SrcB P ξ p (annularQ K ξ) R η p0 ρ Fd) := by
  have hd0 : 0 < d := by omega
  have hQ : 0 < annularQ K ξ := by
    have : 0 < ξ * annularQ K ξ := lt_of_le_of_lt (by positivity) hpξ
    exact pos_of_mul_pos_right this hξ.le
  set δ0 : ℝ := (ξ * annularQ K ξ - 2 * p * ξ ^ 2) / 2 with hδ0def
  have hδ0 : 0 < δ0 := by rw [hδ0def]; linarith
  have hδ0' : δ0 < ξ * annularQ K ξ - 2 * p * ξ ^ 2 := by rw [hδ0def]; linarith
  obtain ⟨M, hM, h⟩ := s07_final_conv_normalized_point_moment (ι := Unit) hd hW K hF ρ hH hK
    hRK hRρ hρ hξ hR hη hp hp0 hp1 hθ1 hpSmall hθ hQ hp8 hδ0 hδ0' (e22ReferenceFamily d hd0) p
    (Or.inl rfl)
  refine ⟨M, hM, fun n => ?_⟩
  obtain ⟨hi, hb⟩ := h n ()
  have hB : 0 < s08SrcB P ξ p (annularQ K ξ) R η p0 ρ Fd n := s08SrcB_pos hF ρ hR hp0 hp1 n
  have hnn : ∀ ω, 0 ≤ pointDistance ξ (fun k => sourceStationary ρ Fd (k : ℝ≥0)) n ω /
      s08SrcB P ξ p (annularQ K ξ) R η p0 ρ Fd n :=
    fun ω => div_nonneg (lfppDistOn_nonneg _ _ _ _ _) hB.le
  calc (∫⁻ ω, ENNReal.ofReal (pointDistance ξ (fun k => sourceStationary ρ Fd (k : ℝ≥0)) n ω /
          s08SrcB P ξ p (annularQ K ξ) R η p0 ρ Fd n) ^ p ∂P)
      = ∫⁻ ω, ENNReal.ofReal ((pointDistance ξ (fun k => sourceStationary ρ Fd (k : ℝ≥0)) n ω /
          s08SrcB P ξ p (annularQ K ξ) R η p0 ρ Fd n) ^ p) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (hnn ω) hp.le]
    _ = ENNReal.ofReal (∫ ω, (pointDistance ξ (fun k => sourceStationary ρ Fd (k : ℝ≥0)) n ω /
          s08SrcB P ξ p (annularQ K ξ) R η p0 ρ Fd n) ^ p ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (ae_of_all _ fun ω => Real.rpow_nonneg (hnn ω) _)).symm
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hb

/-! ### The prelimit metric -/

/-- The prelimit metric `D_N(ω)` of the paper at the cutoff `2^{-N}`: the global LFPP metric of the
mollified field `X_N(ω) = Fd(ω) * ρ_{2^{-N}}` in the shared carrier (S01's `approximationLSCMetric`). -/
def s08PrelimitMetric {Ω : Type*} (ξ : ℝ) (ρ : Mollifier d) (Fd : Ω → Distribution d) (N : ℕ)
    (ω : Ω) : ExtMetric (Space d) :=
  (approximationLSCMetric ξ ρ (dyadicScale (N : ℝ≥0)) (Fd ω)).toExtMetric

/-- Internal distances of the shared prelimit metric in ANY constraint set are at most the
constrained LFPP distances (the open case is `approximation_internal_le`). -/
theorem approximation_internal_le_any (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (g : Distribution d)
    (U : Set (Space d)) (x y : Space d) (hx : x ∈ U) (hy : y ∈ U) :
    (approximationLSCMetric ξ ρ ε g).toExtMetric.internal U (⟨x, hx⟩, ⟨y, hy⟩) ≤
      weightedDistanceIn ξ (mollifiedField ρ ε g) U x y := by
  let E := (approximationLSCMetric ξ ρ ε g).toExtMetric
  let L := lfppMetric ξ ρ ε g
  let e : E.Space ≃ L.Space :=
    { toFun := fun a => L.pt (E.val a)
      invFun := fun b => E.pt (L.unpt b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ a b, edist (e a) (e b) = 1 * edist a b := by
    intro a b
    rw [one_mul]
    exact lfppMetric_edist ξ ρ ε g (E.val a) (E.val b)
  have h1 := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq e one_ne_zero
    ENNReal.one_ne_top he (E.pt '' U) (E.pt x) (E.pt y)
  rw [one_mul] at h1
  have himg : e '' (E.pt '' U) = L.pt '' U := by
    ext z
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨E.pt u, ⟨u, hu, rfl⟩, rfl⟩
  rw [himg] at h1
  have h2 : E.internal U (⟨x, hx⟩, ⟨y, hy⟩) = L.internal U x y := h1.symm
  rw [h2]
  exact fieldLfppMetric_internal_le_weightedDistanceIn ξ
    (mollifiedField ρ ε g) U x y

end PositiveQMetric

#print axioms PositiveQMetric.s08_stationary_polynomial_oscillation_pairs
#print axioms PositiveQMetric.s08InverseCrossingTailInput_conv
#print axioms PositiveQMetric.s08ReferenceUpperMomentInput_conv
#print axioms PositiveQMetric.approximation_internal_le_any
