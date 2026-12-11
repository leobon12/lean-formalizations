import PositiveQMetric.S10.Quantiles
import PositiveQMetric.S10.Inputs
import PositiveQMetric.S10.Normalizers
import PositiveQMetric.S10.Parameters
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The endpoint contradiction: Theorem 10.3 and the integer normalizers

SV-10.7 (Theorem 10.3, (10.3), text lines 2023–2071, PDF pp. 37–38) and the
assembly of SV-10.8 (Theorem 11.1(1), (11.1) for integer cutoffs, text lines
2093–2107, PDF p. 39).

The record sequence is the output of Proposition 7.4 / (7.6) (SV-07.13) and the
short bridges are Lemma 7.5 / (7.7) (SV-07.15); both are named inputs in
`S10/Inputs.lean`. The vanishing bridge `Y_j → 0` along the record sequence is
this packet's step SV-10.6 (`S10/VanishingBridge.lean`); here it is consumed in
exactly the form proved there, for every admissible radius `δ`.

`D n ω x y` is the actual internal distance `D_n(x,y;B₂)` (finite at every
finite cutoff), `x₀,x₁` are the reference endpoints `0,e₁`, `U` is the open
reference domain, and `A n = (E D_n(x₀,x₁)^p)^{1/p}` is (7.1).
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The conclusion of SV-10.6 for one record sequence: for every admissible
radius there are deterministic centers within `δ` of the reference
endpoints along which the normalized `p`-th moment tends to zero. -/
def S10VanishingBridge {E : Type*} [NormedAddCommGroup E] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (D : ℕ → Ω → E → E → ℝ) (B : ℕ → ℝ)
    (x₀ x₁ : E) (p δ₀ : ℝ) (ns : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ z₀ z₁ : ℕ → E,
    (∀ j, ‖z₀ j - x₀‖ ≤ δ ∧ ‖z₁ j - x₁‖ ≤ δ) ∧
    (∀ j, Integrable (fun ω => (D (ns j) ω (z₀ j) (z₁ j) / B (ns j)) ^ p) μ) ∧
    Tendsto (fun j => ∫ ω, (D (ns j) ω (z₀ j) (z₁ j) / B (ns j)) ^ p ∂μ) atTop (𝓝 0)

/-- Subadditivity of the `p`-th power, `0<p≤1`, for three nonnegative terms. -/
theorem s10_rpow_add3_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (a + b + c) ^ p ≤ a ^ p + b ^ p + c ^ p := by
  have h2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ x ^ p + y ^ p := by
    intro x y hx hy
    have := NNReal.rpow_add_le_add_rpow ⟨x, hx⟩ ⟨y, hy⟩ hp hp1
    exact_mod_cast this
  calc (a + b + c) ^ p ≤ (a + b) ^ p + c ^ p := h2 _ _ (add_nonneg ha hb) hc
    _ ≤ a ^ p + b ^ p + c ^ p := by linarith [h2 a b ha hb]

/-- **SV-10.7, first part (proof of Theorem 10.3).** If the record ratio were
unbounded, the record sequence of Proposition 7.4 together with the vanishing
bridge SV-10.6 and the short bridges (7.7) would give
`c_*^p ≤ (A/B)^p ≤ 2Mδ^β + E Y_j^p`, contradicting (10.4). Hence `R_n` is
bounded by a finite deterministic constant. -/
theorem s10_recordRatio_bounded
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : ℕ → Ω → E → E → ℝ) (hD0 : ∀ n ω x y, 0 ≤ D n ω x y)
    (hDm : ∀ n x y, Measurable fun ω => D n ω x y)
    (htri : ∀ n ω x y z, D n ω x z ≤ D n ω x y + D n ω y z)
    (U : Set E) (hU : IsOpen U) (x₀ x₁ : E) (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (A c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (a : ℝ)
    (hApow : ∀ n, A n ^ p = ∫ ω, D n ω x₀ x₁ ^ p ∂μ) (hA0 : ∀ n, 0 ≤ A n)
    (records : S07SimultaneousRecordsInput A c a)
    (bridge : S07ShortBridgeInput μ D (combinedEnvelope A (crossingEnvelope c a)) U p)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (vanish : ∀ cstar : ℝ, 0 < cstar → ∀ ns : ℕ → ℕ, StrictMono ns →
      Tendsto (fun i => recordRatio A (crossingEnvelope c a) (ns i)) atTop atTop →
      (∀ i, crossingEnvelope c a (ns i) = c (ns i) ∧
        cstar ≤ A (ns i) / combinedEnvelope A (crossingEnvelope c a) (ns i)) →
      S10VanishingBridge μ D (combinedEnvelope A (crossingEnvelope c a)) x₀ x₁ p δ₀ ns) :
    ∃ KR : ℝ, 1 ≤ KR ∧ ∀ n, recordRatio A (crossingEnvelope c a) n ≤ KR := by
  set C := crossingEnvelope c a with hCdef
  set B := combinedEnvelope A C with hBdef
  have hC : ∀ n, 0 < C n := crossingEnvelope_pos hc a
  have hB : ∀ n, 0 < B n := combinedEnvelope_pos hC
  by_contra hcon
  have hunb : ¬ BddAbove (Set.range (recordRatio A C)) := by
    rintro ⟨K, hK⟩
    apply hcon
    refine ⟨max K 1, le_max_right _ _, fun n => ?_⟩
    exact (hK ⟨n, rfl⟩).trans (le_max_left _ _)
  obtain ⟨cstar, hcstar, ns, hns, hRns, hrec⟩ := records hunb
  -- a fixed compact neighborhood of the two endpoints inside `U`
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU x₁ hx₁
  set r := min r₀ r₁ / 2 with hrdef
  have hr : 0 < r := by positivity
  set V₀ := Metric.closedBall x₀ r ∪ Metric.closedBall x₁ r with hV₀
  have hV₀c : IsCompact V₀ := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hV₀U : V₀ ⊆ U := by
    rintro y (hy | hy)
    · apply hball₀
      have : dist y x₀ ≤ r := hy
      exact Metric.mem_ball.mpr (by
        have : r < r₀ := by
          have := min_le_left r₀ r₁; rw [hrdef]; linarith
        linarith)
    · apply hball₁
      have : dist y x₁ ≤ r := hy
      exact Metric.mem_ball.mpr (by
        have : r < r₁ := by
          have := min_le_right r₀ r₁; rw [hrdef]; linarith
        linarith)
  obtain ⟨M, β, hM, hβ, hbr⟩ := bridge V₀ hV₀c hV₀U
  -- the choice (10.4)
  have hcp : 0 < cstar ^ p := Real.rpow_pos_of_pos hcstar p
  obtain ⟨δ, hδ, hδlt, hδsmall⟩ := s10_exists_small_radius (M := M) (p := p)
    hβ hcstar (show 0 < min δ₀ r from lt_min hδ₀ hr)
  have hδδ₀ : δ < δ₀ := hδlt.trans_le (min_le_left _ _)
  have hδr : δ < r := hδlt.trans_le (min_le_right _ _)
  obtain ⟨z₀, z₁, hz, hYint, hY⟩ := vanish cstar hcstar ns hns hRns
    (fun i => ⟨(hrec i).1, (hrec i).2.1⟩) δ hδ hδδ₀
  have hmemx₀ : x₀ ∈ V₀ := Or.inl (Metric.mem_closedBall_self hr.le)
  have hmemx₁ : x₁ ∈ V₀ := Or.inr (Metric.mem_closedBall_self hr.le)
  have hmemz₀ (j : ℕ) : z₀ j ∈ V₀ := Or.inl (by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hz j).1.trans hδr.le)
  have hmemz₁ (j : ℕ) : z₁ j ∈ V₀ := Or.inr (by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hz j).2.trans hδr.le)
  -- the key inequality at each record index
  have hkey : ∀ j, cstar ^ p ≤ 2 * M * δ ^ β +
      ∫ ω, (D (ns j) ω (z₀ j) (z₁ j) / B (ns j)) ^ p ∂μ := by
    intro j
    set n := ns j
    have hBn := hB n
    have hYj : Integrable (fun ω => (D n ω (z₀ j) (z₁ j) / B n) ^ p) μ := hYint j
    have hb0 := hbr n x₀ hmemx₀ (z₀ j) (hmemz₀ j)
    have hb1 := hbr n (z₁ j) (hmemz₁ j) x₁ hmemx₁
    -- `(A/B)^p = E (D/B)^p`
    have hAB : (A n / B n) ^ p = ∫ ω, (D n ω x₀ x₁ / B n) ^ p ∂μ := by
      rw [Real.div_rpow (hA0 n) hBn.le, hApow n, ← integral_div]
      congr 1; ext ω
      rw [Real.div_rpow (hD0 _ _ _ _) hBn.le]
    have hlow : cstar ^ p ≤ (A n / B n) ^ p :=
      Real.rpow_le_rpow hcstar.le (hrec j).2.1 hp.le
    have hpt : ∀ ω, (D n ω x₀ x₁ / B n) ^ p ≤
        (D n ω x₀ (z₀ j) / B n) ^ p + (D n ω (z₀ j) (z₁ j) / B n) ^ p +
          (D n ω (z₁ j) x₁ / B n) ^ p := by
      intro ω
      have h3 : D n ω x₀ x₁ ≤ D n ω x₀ (z₀ j) + D n ω (z₀ j) (z₁ j) + D n ω (z₁ j) x₁ := by
        have := htri n ω x₀ (z₀ j) x₁
        have := htri n ω (z₀ j) (z₁ j) x₁
        linarith
      calc (D n ω x₀ x₁ / B n) ^ p
          ≤ (D n ω x₀ (z₀ j) / B n + D n ω (z₀ j) (z₁ j) / B n +
              D n ω (z₁ j) x₁ / B n) ^ p := by
            apply Real.rpow_le_rpow (div_nonneg (hD0 _ _ _ _) hBn.le) _ hp.le
            rw [← add_div, ← add_div]
            exact div_le_div_of_nonneg_right h3 hBn.le
        _ ≤ _ := s10_rpow_add3_le (div_nonneg (hD0 _ _ _ _) hBn.le)
            (div_nonneg (hD0 _ _ _ _) hBn.le) (div_nonneg (hD0 _ _ _ _) hBn.le) hp.le hp1
    have hint3 : Integrable (fun ω => (D n ω x₀ (z₀ j) / B n) ^ p +
        (D n ω (z₀ j) (z₁ j) / B n) ^ p + (D n ω (z₁ j) x₁ / B n) ^ p) μ :=
      (hb0.1.add hYj).add hb1.1
    have hint0 : Integrable (fun ω => (D n ω x₀ x₁ / B n) ^ p) μ := by
      refine Integrable.mono' hint3 ?_ (ae_of_all _ fun ω => ?_)
      · exact (((hDm n x₀ x₁).div_const (B n)).pow_const p).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
          (div_nonneg (hD0 _ _ _ _) hBn.le) _)]
        exact hpt ω
    have hI : (∫ ω, (D n ω x₀ x₁ / B n) ^ p ∂μ) ≤
        (∫ ω, (D n ω x₀ (z₀ j) / B n) ^ p ∂μ) +
          (∫ ω, (D n ω (z₀ j) (z₁ j) / B n) ^ p ∂μ) +
          (∫ ω, (D n ω (z₁ j) x₁ / B n) ^ p ∂μ) := by
      have e1 := integral_add hb0.1 hYj
      have e2 := integral_add (hb0.1.add hYj) hb1.1
      simp only [Pi.add_apply] at e1 e2
      rw [← e1, ← e2]
      exact integral_mono hint0 hint3 hpt
    have hd0 : ‖x₀ - z₀ j‖ ^ β ≤ δ ^ β := by
      rw [norm_sub_rev]; exact Real.rpow_le_rpow (norm_nonneg _) (hz j).1 hβ.le
    have hd1 : ‖z₁ j - x₁‖ ^ β ≤ δ ^ β :=
      Real.rpow_le_rpow (norm_nonneg _) (hz j).2 hβ.le
    have e0 := hb0.2.trans (mul_le_mul_of_nonneg_left hd0 hM)
    have e1 := hb1.2.trans (mul_le_mul_of_nonneg_left hd1 hM)
    linarith
  -- pass to the limit
  have hev := hY.eventually (gt_mem_nhds (show (0 : ℝ) < cstar ^ p / 2 by positivity))
  obtain ⟨j, hj⟩ := hev.exists
  have := hkey j
  linarith

/-- **SV-10.7 / Theorem 10.3, (10.3).** Under the same inputs, the record
ratio is bounded and the low crossing quantile dominates the high point
quantile: `c_n ≥ κ b_n` for every `n`, where `b_n` is the lower `q`-quantile of
`D_n(x₀,x₁)`. The constant comes from Markov at level `q`:
`b_n ≤ (1-q)^{-1/p} A_n ≤ (1-q)^{-1/p} K_R C_n ≤ (1-q)^{-1/p} K_R c_n`. -/
theorem s10_theorem_10_3
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : ℕ → Ω → E → E → ℝ) (hD0 : ∀ n ω x y, 0 ≤ D n ω x y)
    (hDm : ∀ n x y, Measurable fun ω => D n ω x y)
    (htri : ∀ n ω x y z, D n ω x z ≤ D n ω x y + D n ω y z)
    (U : Set E) (hU : IsOpen U) (x₀ x₁ : E) (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (A c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (a : ℝ)
    (hApow : ∀ n, A n ^ p = ∫ ω, D n ω x₀ x₁ ^ p ∂μ) (hApos : ∀ n, 0 < A n)
    (hint : ∀ n, Integrable (fun ω => D n ω x₀ x₁ ^ p) μ)
    (records : S07SimultaneousRecordsInput A c a)
    (bridge : S07ShortBridgeInput μ D (combinedEnvelope A (crossingEnvelope c a)) U p)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (vanish : ∀ cstar : ℝ, 0 < cstar → ∀ ns : ℕ → ℕ, StrictMono ns →
      Tendsto (fun i => recordRatio A (crossingEnvelope c a) (ns i)) atTop atTop →
      (∀ i, crossingEnvelope c a (ns i) = c (ns i) ∧
        cstar ≤ A (ns i) / combinedEnvelope A (crossingEnvelope c a) (ns i)) →
      S10VanishingBridge μ D (combinedEnvelope A (crossingEnvelope c a)) x₀ x₁ p δ₀ ns)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∃ KR : ℝ, 1 ≤ KR ∧ ∀ n, recordRatio A (crossingEnvelope c a) n ≤ KR) ∧
    (∃ f : ℝ, 0 < f ∧ ∀ n,
      f * LQGMetric.lowerQuantile (μ.map fun ω => D n ω x₀ x₁) (ENNReal.ofReal q) ≤ A n) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ n,
      κ * LQGMetric.lowerQuantile (μ.map fun ω => D n ω x₀ x₁) (ENNReal.ofReal q) ≤ c n := by
  obtain ⟨KR, hKR1, hKR⟩ := s10_recordRatio_bounded D hD0 hDm htri U hU x₀ x₁ hx₀ hx₁
    hp hp1 A c hc a hApow (fun n => (hApos n).le) records bridge hδ₀ vanish
  refine ⟨⟨KR, hKR1, hKR⟩, ?_⟩
  set K := (1 - q) ^ (-1 / p) with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  have hb : ∀ n, LQGMetric.lowerQuantile (μ.map fun ω => D n ω x₀ x₁) (ENNReal.ofReal q) ≤
      K * A n := fun n =>
    s10_lowerQuantile_le_markov (hDm n x₀ x₁) (fun ω => hD0 n ω x₀ x₁) hp hq0 hq1 (hApos n)
      (hint n) (hApow n).ge
  refine ⟨⟨K⁻¹, inv_pos.mpr hKpos, fun n => ?_⟩, ?_⟩
  · have := hb n
    rw [inv_mul_le_iff₀ hKpos]
    linarith
  have hC : ∀ n, 0 < crossingEnvelope c a n := crossingEnvelope_pos hc a
  refine ⟨(K * KR)⁻¹, inv_pos.mpr (mul_pos hKpos (by linarith)), fun n => ?_⟩
  have hA : A n ≤ KR * c n := by
    calc A n ≤ combinedEnvelope A (crossingEnvelope c a) n :=
          pointMoment_le_combinedEnvelope hC n
      _ = recordRatio A (crossingEnvelope c a) n * crossingEnvelope c a n := rfl
      _ ≤ KR * c n := mul_le_mul (hKR n) (crossingEnvelope_le c a n) (hC n).le (by linarith)
  rw [inv_mul_le_iff₀ (mul_pos hKpos (by linarith))]
  calc _ ≤ K * A n := hb n
    _ ≤ K * (KR * c n) := mul_le_mul_of_nonneg_left hA hKpos.le
    _ = _ := by ring

/-- **SV-10.8 assembly** (Theorem 11.1(1) / (11.1) at integer cutoffs). For
every sufficiently small envelope slack the record ratio is bounded (SV-10.7);
with (5.1) and the integer large-gap estimate (SV-07.4) this gives, for every
prescribed `η'>0`, the two-sided integer ratio bounds of `b`. The envelope used
for a given `η'` has slack `min η₀ η'`; envelopes for different `η'` need not be
fixed simultaneously, as the blueprint allows. -/
theorem s10_integer_normalizer_ratios {A b c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {χ η₀ f : ℝ} (hη₀ : 0 < η₀) (hf : 0 < f) (hmarkov : ∀ n, f * b n ≤ A n)
    (hJ : S05PointCrossingComparisonInput b c)
    (hgap : S07CrossingLargeGapInput c χ)
    (hbounded : ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ KR : ℝ, ∀ n, recordRatio A (crossingEnvelope c (χ - η)) n ≤ KR) :
    (∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ n,
      k * crossingEnvelope c (χ - η₀) n ≤ b n ∧ b n ≤ K * crossingEnvelope c (χ - η₀) n) ∧
    ∀ η' : ℝ, 0 < η' → ∃ clo chi : ℝ, 0 < clo ∧ 0 < chi ∧ ∀ s t : ℕ, s ≤ t →
      clo * pow2 ((χ - η') * ((t : ℝ) - s)) ≤ b s / b t ∧
      b s / b t ≤ chi * pow2 ((χ + η') * ((t : ℝ) - s)) := by
  constructor
  · obtain ⟨KR, hKR⟩ := hbounded η₀ hη₀ le_rfl
    exact s10_normalizers_of_bounded_record hc (χ - η₀) hf hmarkov hJ hKR
  intro η' hη'
  set η := min η₀ η' with hηdef
  have hη : 0 < η := lt_min hη₀ hη'
  obtain ⟨KR, hKR⟩ := hbounded η hη (min_le_left _ _)
  obtain ⟨k, K, hk, hK, hcomp⟩ := s10_normalizers_of_bounded_record hc (χ - η) hf hmarkov hJ hKR
  obtain ⟨clo, chi, hclo, hchi, hrat⟩ := s10_integer_ratios_of_normalizer_comparison
    (A := A) hc hη.le hη' hk hK hgap hcomp
  refine ⟨clo, chi, hclo, hchi, fun s t hst => ⟨?_, (hrat s t hst).2⟩⟩
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := by
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    linarith
  have hmono : pow2 ((χ - η') * ((t : ℝ) - s)) ≤ pow2 ((χ - η) * ((t : ℝ) - s)) := by
    apply pow2_mono
    have : η ≤ η' := min_le_right _ _
    nlinarith
  exact (mul_le_mul_of_nonneg_left hmono hclo.le).trans (hrat s t hst).1

end PositiveQMetric

#print axioms PositiveQMetric.s10_rpow_add3_le
#print axioms PositiveQMetric.s10_recordRatio_bounded
#print axioms PositiveQMetric.s10_theorem_10_3
#print axioms PositiveQMetric.s10_integer_normalizer_ratios
