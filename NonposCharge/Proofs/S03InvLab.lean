import NonposCharge.Proofs.S03RatShell
import NonposCharge.Proofs.S02Ind
import PositiveQMetric.S03.ClusterTail

/-!
# Labels in the proof of Lemma 3.4 (`lem:invtail`)

A vertex `z ∈ 2^{-m}ℤ^d` is bad if the fine shell crossing about it is less than `θ 2^{-m} a_{t-m}`. The probability is at most `θ`, and the labels
have a finite range which depends only on `R_K`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The bad labels of step 1. -/
def shellBad (S : Setup K P) (ξ θ : ℝ) (m : ℕ) (t : ℝ≥0) (z : Zd d) : Set Ω :=
  {ω | shellCross ξ (fun x => S.H m t x ω) m (latPt ((2 : ℝ) ^ (-(m : ℝ))) z) <
    ENNReal.ofReal (θ * (2 : ℝ) ^ (-(m : ℝ)) * S.a ξ (t - m))}

omit [NeZero d] in
theorem noiseBlockSigma_mono {W : WhiteNoiseIndex d → Ω → ℝ} {A B : Set (ℝ × Space d)} (h : A ⊆ B) :
    noiseBlockSigma P W A ≤ noiseBlockSigma P W B := by
  refine noiseComplete_mono (Measurable.comap_le (m₂ := MeasurableSpace.pi) ?_)
  refine @Measurable.of_eval _ _ _ (_) _ _ fun f => ?_
  have h1 : Measurable[MeasurableSpace.comap (fullNoiseRestriction W B) MeasurableSpace.pi]
      (fullNoiseRestriction W B) := comap_measurable _
  have hf : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f.1 p = 0 := f.2
  exact (measurable_pi_apply (⟨f.1, hf.mono fun p hp hpB => hp fun hA => hpB (h hA)⟩ : supportedNoiseVectors B)).comp h1

/-- The region of the noise which determines the label of `z`. -/
def labelBox (d : ℕ) (R : ℝ) (m : ℕ) (t : ℝ) (z : Zd d) : Set (ℝ × Space d) :=
  noiseBox (cbox (latPt ((2 : ℝ) ^ (-(m : ℝ))) z) ((2 : ℝ) ^ (1 - (m : ℝ)))) (R * (2 : ℝ) ^ (-(m : ℝ))) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-(m : ℝ)))

theorem measurableSet_shellBad_block (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) (θ : ℝ)
    {m : ℕ} {t : ℝ≥0} (hmt : (m : ℝ≥0) ≤ t) (z : Zd d) :
    MeasurableSet[noiseBlockSigma P S.W (labelBox d R m t z)] (shellBad S ξ θ m t z) :=
  (shell_scaling hd hξ hR S hmt _).2 measurableSet_Iio

theorem measurableSet_shellBad (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) (θ : ℝ)
    {m : ℕ} {t : ℝ≥0} (hmt : (m : ℝ≥0) ≤ t) (z : Zd d) : MeasurableSet (shellBad S ξ θ m t z) :=
  wnsComplete_le _ P _ (measurableSet_shellBad_block hd hξ hR S θ hmt z)

/-- Markov's inequality for `T_t⁻¹`. -/
theorem measure_T_lt_le (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) :
    P {ω | S.T ξ t ω < ENNReal.ofReal (θ * S.a ξ t)} ≤ ENNReal.ofReal θ := by
  have ha := S.a_pos hξ t
  have hc : 0 < θ * S.a ξ t := mul_pos hθ ha
  set c := ENNReal.ofReal (θ * S.a ξ t) with hcd
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hcT : c ≠ ∞ := ENNReal.ofReal_ne_top
  have h := mul_meas_ge_le_lintegral (μ := P) (S.measurable_T ξ t).inv c⁻¹
  have hsub : {ω | S.T ξ t ω < c} ⊆ {ω | c⁻¹ ≤ (S.T ξ t)⁻¹ ω} := fun ω hω => ENNReal.inv_le_inv.2 (le_of_lt hω)
  have h2 : c⁻¹ * P {ω | S.T ξ t ω < c} ≤ ENNReal.ofReal (S.a ξ t)⁻¹ := by
    rw [S.ofReal_inv_a hξ t]
    exact (mul_le_mul_right (measure_mono hsub) _).trans h
  calc P {ω | S.T ξ t ω < c} = c * (c⁻¹ * P {ω | S.T ξ t ω < c}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hcT, one_mul]
    _ ≤ c * ENNReal.ofReal (S.a ξ t)⁻¹ := by gcongr
    _ = ENNReal.ofReal θ := by
        rw [hcd, ← ENNReal.ofReal_mul hc.le, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]

theorem measure_shellBad_le (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (S : Setup K P) {θ : ℝ} (hθ : 0 < θ)
    {m : ℕ} {t : ℝ≥0} (hmt : (m : ℝ≥0) ≤ t) (z : Zd d) : P (shellBad S ξ θ m t z) ≤ ENNReal.ofReal θ := by
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  obtain ⟨hlaw, hmb⟩ := shell_scaling hd hξ hR S hmt (latPt r z)
  rw [← hr] at hlaw
  have hm1 : Measurable fun ω => shellCross ξ (fun x => S.H m t x ω) m (latPt r z) := hmb.mono (wnsComplete_le _ P) le_rfl
  have hm2 : Measurable fun ω => ENNReal.ofReal r * S.T ξ (t - m) ω := (S.measurable_T ξ _).const_mul _
  have h := congrArg (fun μ : Measure ℝ≥0∞ => μ (Iio (ENNReal.ofReal (θ * r * S.a ξ (t - m))))) hlaw
  simp only [Measure.map_apply hm1 measurableSet_Iio, Measure.map_apply hm2 measurableSet_Iio] at h
  refine (h.le.trans (measure_mono fun ω hω => ?_)).trans (measure_T_lt_le S hξ (t - m) hθ)
  have hω' : ENNReal.ofReal r * S.T ξ (t - m) ω < ENNReal.ofReal (θ * r * S.a ξ (t - m)) := hω
  rw [show θ * r * S.a ξ (t - m) = r * (θ * S.a ξ (t - m)) by ring, ENNReal.ofReal_mul hr0.le] at hω'
  exact lt_of_mul_lt_mul_left' hω'

/-- The labels have range `4 + 2 R_K`. -/
theorem finiteRange_shellBad (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) (θ : ℝ)
    {m : ℕ} {t : ℝ≥0} (hmt : (m : ℝ≥0) ≤ t) : FiniteRangeLabels P (shellBad S ξ θ m t) (4 + 2 * R) := by
  intro A C hAC
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr2 : (2 : ℝ) ^ (1 - (m : ℝ)) = 2 * r := by rw [hr, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  let E : Set (Zd d) → Set (ℝ × Space d) := fun A => ⋃ z ∈ A, labelBox d R m t z
  have hle : ∀ A, labelSigma (shellBad S ξ θ m t) A ≤ noiseBlockSigma P S.W (E A) := fun A => by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨z, hz, rfl⟩
    exact noiseBlockSigma_mono (subset_biUnion_of_mem (u := fun z => labelBox d R m t z) hz) _ (measurableSet_shellBad_block hd hξ hR S θ hmt z)
  have hdis : Disjoint (E A) (E C) := by
    refine disjoint_left.2 fun p h1 h2 => ?_
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 h1
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 h2
    obtain ⟨i, hi⟩ := hAC x hx y hy
    have key : ∀ z : Zd d, p ∈ labelBox d R m t z → |p.2 i - r * z i| ≤ 2 * r + R * r := by
      rintro z ⟨-, u, hu, w, hw, huw⟩
      have hu' := hu i
      rw [hr2, HigherDimLFPP.DGZ.latPt_apply] at hu'
      have hw' := (HigherDimLFPP.DGZ.abs_apply_le_norm w i).trans (mem_closedBall_zero_iff.1 hw)
      have e : p.2 i = u i + w i := by rw [← huw]; rfl
      rw [e, show u i + w i - r * z i = (u i - r * z i) + w i by ring]
      exact (abs_add_le _ _).trans (add_le_add hu' hw')
    have h4 := abs_le.1 (key x hpx)
    have h5 := abs_le.1 (key y hpy)
    have h6 : |r * (x i : ℝ) - r * y i| ≤ 2 * (2 * r + R * r) := abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
    rw [← mul_sub, abs_mul, abs_of_pos hr0] at h6
    linarith [mul_lt_mul_of_pos_left hi hr0]
  let F : Bool → Set (ℝ × Space d) := fun b => cond b (E A) (E C)
  have hF : Pairwise fun i j => Disjoint (F i) (F j) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl h
  have hi := (iIndep_noiseBlockSigma S.whiteNoise F hF).indep (i := true) (j := false) (by simp)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hi (hle C)) (hle A)

end NonposCharge.Proofs
