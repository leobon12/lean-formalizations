import PositiveQMetric.S06.BridgedArms
import PositiveQMetric.S05.Contacts
import PositiveQMetric.S05.Envelope
import PositiveQMetric.S05.Quantiles

/-!
# Contacts, the crossing envelope and the reference crossing at contacts (§5, landed)

Bridges of the §6 inputs `S05ContactCrossingInput`, `S05CrossingEnvelopeExponentInput` and
`S05ContactSequenceInput` (`S06/Inputs.lean`) to PR-SV-05's landed results:

* `s06_crossing_path`: a wide-shell crossing distance `< K` gives a piecewise `C¹` crossing path
  of LFPP cost `< K` from `∂B₁` that stays in `B̄₂` and ends on `∂B₂` (stopped at its first exit
  from `B₂`, as in the source: "a path can be stopped at its first outer-boundary hit");
* `s06_contactCrossing_of_quantile`: at the contacts `Cₙ = cₙ` the low crossing quantile
  (`lowCrossingQuantile_cdf`) gives `S05ContactCrossingInput`;
* `s06_crossingEnvelopeExponent_of_rate`: `lowerEnvelope_log_rate` (SV-05.2);
* `s06_contactSequence_of_S05`: `exists_joint_contact_subsequence` (SV-05.3, Lemma 5.1), with
  its four named §4 inputs.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- A wide-shell crossing distance below `K` gives a stopped crossing path of cost below `K`. -/
theorem s06_crossing_path {d : ℕ} (hd : 0 < d) (xi : ℝ) (φ : C(Space d, ℝ)) {K : ℝ}
    (h : acrossDist xi φ 0 (2 * ((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ) < K) :
    ∃ (γ : ℝ → Space d) (x y : Space d), s06Crosses γ ∧
      HigherDimLQGMetric.IsPiecewiseC1Path γ x y ∧ MapsTo γ (Icc 0 1) (obox (0 : Space d) 3) ∧
      weightedLength xi φ γ < ENNReal.ofReal K := by
  simp only [Nat.cast_one, mul_one] at h
  unfold acrossDist lfppSetDist at h
  have hne : ((fun p : Space d × Space d => lfppDistOn xi φ univ p.1 p.2) ''
      (lsph (0 : Space d) 1 ×ˢ lsph (0 : Space d) 2)).Nonempty :=
    ((lsph_nonempty hd 0 zero_le_one).prod (lsph_nonempty hd 0 zero_le_two)).image _
  obtain ⟨_, ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
  obtain ⟨γ0, hγ0, -, hlen⟩ := exists_lfppLength_lt (pcwJoined_univ p q) hlt
  have hγ0c : ContinuousOn γ0 (Icc 0 1) := hγ0.continuousOn
  have hp' : γ0 0 ∈ obox (0 : Space d) 2 := by
    rw [hγ0.source]
    exact cbox_subset_obox (by norm_num : (1 : ℝ) < 2) ((mem_lsph.mp hp).1)
  have hq' : γ0 1 ∉ obox (0 : Space d) 2 := by
    rw [hγ0.target]; exact (mem_lsph.mp hq).2
  obtain ⟨τ, hτ, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit
    (HigherDimLFPP.DGZ.isOpen_obox 0 2) hγ0c hp' ⟨zero_le_one, le_rfl⟩ hq'
  have hτ1 : τ ≤ 1 := hτ.2
  have hτ0 : 0 ≤ τ := hτ.1
  set γ := HigherDimLFPP.subPath γ0 0 τ with hγdef
  have hγ : IsPcwC1Path γ (γ0 0) (γ0 τ) := hγ0.subPath le_rfl hτ0 hτ1
  have hfr : γ0 τ ∈ cbox (0 : Space d) 2 ∧ γ0 τ ∉ obox (0 : Space d) 2 := by
    rw [(HigherDimLFPP.DGZ.isOpen_obox 0 2).frontier_eq] at hfront
    refine ⟨?_, hfront.2⟩
    exact ((HigherDimLFPP.DGZ.isClosed_cbox 0 2).closure_subset_iff.mpr
      (HigherDimLFPP.DGZ.obox_subset_cbox 0 2)) hfront.1
  have hmap2 : MapsTo γ (Icc 0 1) (cbox (0 : Space d) 2) := by
    intro u hu
    have ht := affine_mem_Icc hτ0 hu
    simp only [sub_zero, add_zero] at ht
    simp only [hγdef, HigherDimLFPP.subPath, sub_zero, add_zero]
    rcases ht.2.lt_or_eq with hlt | heq
    · exact HigherDimLFPP.DGZ.obox_subset_cbox 0 2 (hbefore _ ⟨ht.1, hlt⟩)
    · rw [heq]; exact hfr.1
  refine ⟨γ, γ0 0, γ0 τ, ⟨hmap2, ?_, ?_⟩, hγ, fun u hu =>
    cbox_subset_obox (by norm_num : (2 : ℝ) < 3) (hmap2 hu), ?_⟩
  · simp only [hγdef, HigherDimLFPP.subPath_zero]
    rw [hγ0.source]; exact (mem_lsph.mp hp).1
  · simp only [hγdef, HigherDimLFPP.subPath_one]; exact hfr.2
  · have hK : 0 < K := lt_of_le_of_lt (lfppLength_nonneg _ _ _) hlen
    change HigherDimLQGMetric.lfppLen xi φ γ < ENNReal.ofReal K
    rw [HigherDimLQGMetric.lfppLen_eq_ofReal φ.continuous hγ, ENNReal.ofReal_lt_ofReal_iff hK]
    rw [hγdef, lfppLength_subPath _ _ _ hτ0]
    refine lt_of_le_of_lt ?_ hlen
    rw [lfppLength_eq_integral]
    exact intervalIntegral.integral_mono_interval le_rfl hτ0 hτ1
      (Eventually.of_forall fun t => lfppIntegrand_nonneg _ _ _ t)
      (hγ0.intervalIntegrable_lfppIntegrand φ.continuous xi)

/-- **`S05ContactCrossingInput` at the contacts.** If `Cₙ = cₙ` along `N` (contacts of the
crossing envelope, Lemma 5.1), the low wide-shell quantile `cₙ` gives, with probability at least
`p₀`, a stopped crossing path of cost `< 3Cₙ/2`. -/
theorem s06_contactCrossing_of_quantile {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → C(Space d, ℝ))
    (hX : ∀ n, Measurable (X n)) (xi : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    (Cn : ℕ → ℝ) (N : ℕ → ℕ)
    (hcontact : ∀ j, Cn (N j) = lowCrossingQuantile P X xi p₀ 1 (N j)) :
    S05ContactCrossingInput P xi X (obox (0 : Space d) 3) s06Crosses Cn N := by
  refine ⟨p₀, hp₀, fun j => (lowCrossingQuantile_cdf P X hX xi hp₀ hp₁ 1 (N j)).trans
    (measure_mono fun ω hω => ?_)⟩
  have hc := lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ one_pos (N j)
  have hlt : acrossDist xi (X (N j) ω) 0 (2 * ((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ) <
      3 / 2 * Cn (N j) := by
    rw [hcontact]
    exact lt_of_le_of_lt hω (by linarith)
  exact s06_crossing_path hd xi (X (N j) ω) hlt

/-- **`S05CrossingEnvelopeExponentInput` (SV-05.2).** -/
theorem s06_crossingEnvelopeExponent_of_rate {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {xi Qa eta : ℝ}
    (heta : 0 < eta) (hrate : AnnularQuantileRateInput c (1 - xi * Qa)) :
    S05CrossingEnvelopeExponentInput (fun n => crossingEnvelope c (1 - xi * Qa - eta) n) xi Qa := by
  have h := lowerEnvelope_log_rate hc heta hrate
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold S05CrossingEnvelopeExponentInput
  convert h.mul_const (Real.log 2) using 1
  · funext n
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hL]

/-- Normalization change `log x/(n log 2) → -χ` into `log x/n → -χ log 2`. -/
theorem s06_tendsto_log_div_of_log2 {f : ℕ → ℝ} {N : ℕ → ℕ} {chi : ℝ}
    (h : Tendsto (fun a => f (N a) / ((N a : ℝ) * Real.log 2)) atTop (𝓝 (-chi))) :
    Tendsto (fun a => f (N a) / (N a : ℝ)) atTop (𝓝 (-chi * Real.log 2)) := by
  have hL : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert h.mul_const (Real.log 2) using 1
  funext a
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hL]

/-- **`S05ContactSequenceInput` and the contact equality (SV-05.3, Lemma 5.1).** The four
named inputs are those of `exists_joint_contact_subsequence` (owners: §4, PR-SV-04). -/
theorem s06_contactSequence_of_S05 {c b A : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hb : ∀ n, 0 < b n)
    (hA : ∀ n, 0 < A n) {xi Qa Qp eta etaP p q : ℝ} (heta : 0 < eta) (hetaP : 0 < etaP)
    (hp : 0 < p) (hq : q < 1) (hrate : AnnularQuantileRateInput c (1 - xi * Qa))
    (hupper : UpperPointRateInput b (1 - xi * Qp)) (hslow : PointQuantileSlowChangeInput b)
    (hmoment : PointMomentGrowthInput b A (1 - xi * Qp) p q) :
    ∃ N : ℕ → ℕ,
      (∀ a, crossingEnvelope c (1 - xi * Qa - eta) (N a) = c (N a)) ∧
      S05ContactSequenceInput b (fun n => pointMomentEnvelope A (1 - xi * Qp) etaP n) xi Qp N := by
  obtain ⟨N, hN, hcont, hbN, hBN⟩ := exists_joint_contact_subsequence hc hb hA heta hetaP hp hq
    hrate hupper hslow hmoment
  refine ⟨N, hcont, hN, ?_, ?_⟩
  · have := s06_tendsto_log_div_of_log2 (f := fun n => Real.log (b n)) hbN
    simpa [neg_mul] using this
  · have := s06_tendsto_log_div_of_log2
      (f := fun n => Real.log (pointMomentEnvelope A (1 - xi * Qp) etaP n)) hBN
    simpa [neg_mul] using this

end PositiveQMetric

#print axioms PositiveQMetric.s06_crossing_path
#print axioms PositiveQMetric.s06_contactCrossing_of_quantile
#print axioms PositiveQMetric.s06_crossingEnvelopeExponent_of_rate
#print axioms PositiveQMetric.s06_contactSequence_of_S05
