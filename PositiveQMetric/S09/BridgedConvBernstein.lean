import PositiveQMetric.S09.BridgedConvLogBound

/-!
# Proposition 9.3, (9.8), for the convolution objective: realization and split (bridged)

The objective of SV-10.6 is `log(F/Cₙ)` with density `exp(ξ Xₙ)` of the convolution field
`Xₙ = srcX ρ Fd n` and the barriers of the sharp fields `H_k = srcH Hs`. This file instantiates round
2's `network_bernstein_bridged` (any terminal field) with
* the realization `coordRfT (coordBasis d) Kn (convKernelMap Kn ρ n)` (`coordRfT_realization`,
  versions `convKernel_version`),
* the coarse × fine cell split at `2^{-K}` (`convRc`), with the coarse projection
  `coarseConvKernel` of the convolution kernel as coarse terminal kernel (`splitRcT_covariant`,
  `inner_coarseConvKernel`, `coarseConvKernel_variance`),
* the integrability of the literal `log(F/Cₙ)` on the paper's space (`integrable_logRatio_conv`,
  E-21's suprema of the sharp and convolution fields),

leaving the block presentation of the split coarse average (`hblocks`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The split realization of the convolution objective at depth `K` (cell blocks, box `Mb`). -/
def convRc (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ) (p : Coord × Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  splitRcT (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb) Kn (convKernelMap Kn ρ n) p

/-- The full-coordinate realization of the convolution objective. -/
def convRf (Kn : NoiseKernel d) (ρ : Mollifier d) (n : ℕ) (y : Coord) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  coordRfT (coordBasis d) Kn (convKernelMap Kn ρ n) y

omit [NeZero d] in
theorem s09_measurable_srcH {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {Kn : NoiseKernel d} {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W Kn k (Hs k)) (k : ℕ) :
    Measurable (srcH Hs (fun k => (hH k).continuous) k) :=
  HigherDimLFPP.measurable_contField (fun ω => (hH k).continuous ω) (fun x => (hH k).measurable x)

/-- **SV-09.6 for the convolution objective:** the literal `log(F/Cₙ)` is integrable. -/
theorem integrable_logRatio_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (Kn : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W Kn k (Hs k))
    (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter) :
    Integrable (fun ω => s06_logRatioF T ξ α m n C lam
      ((fun k => srcH Hs (fun k => (hH k).continuous) k ω), srcX ρ Fd n ω)) P := by
  have := hW.isProbabilityMeasure
  obtain ⟨R₀, c₀, hR₀, hc₀, hb⟩ := abs_s06_logRatioF_le_boxX T ξ α m n C lam
  have hbox : Bornology.IsBounded (Osc.box (0 : Space d) R₀) :=
    (HigherDimLFPP.Osc.isCompact_box _ _).isBounded
  set S : ℕ → Ω → ℝ := fun j ω => ⨆ z : Osc.box (0 : Space d) R₀,
    |srcH Hs (fun k => (hH k).continuous) j ω z| with hSdef
  have hSi : ∀ j, Integrable (S j) P := fun j =>
    integrable_sharp_box_sup Kn.2 hW (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
      (isBandVersion_of_isSharpVersion (hH (j : ℝ≥0))) 0 hR₀
  set SX : Ω → ℝ := fun ω => ⨆ z : Osc.box (0 : Space d) R₀, |srcX ρ Fd n ω z| with hSXdef
  have hSX0 : ∀ ω, 0 ≤ SX ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hSXi : Integrable SX P := by
    obtain ⟨C₁, _, hmom⟩ := stationary_field_exp_sup_abs Kn ρ hW hF _ hbox 1 one_pos
    have hint := (hmom n).1
    simp only [one_mul] at hint
    have hm : Measurable SX :=
      measurable_iSup_abs_of_continuous (H := fun z ω => srcX ρ Fd n ω z)
        (fun z => (ContinuousMap.measurable_eval z).comp
          (measurable_sourceStationary ρ hF.measurable _)) (fun ω => (srcX ρ Fd n ω).continuous) _
    refine hint.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hSX0 ω)]
    have hS : SX ω = ⨆ z : Osc.box (0 : Space d) R₀, |stationaryField ρ (n : ℝ≥0) (Fd ω) z| :=
      rfl
    have := Real.add_one_le_exp (⨆ z : Osc.box (0 : Space d) R₀,
      |stationaryField ρ (n : ℝ≥0) (Fd ω) z|)
    rw [hS]
    linarith
  have hB : Integrable (fun ω => c₀ + lam.val * (|ξ| * SX ω +
      (2 * ∑ j ∈ Finset.range (m + n + 1), S j ω + |α| * n * Real.log 2))) P := by
    have hs : Integrable (fun ω => ∑ j ∈ Finset.range (m + n + 1), S j ω) P :=
      integrable_finsetSum _ fun j _ => hSi j
    have h2 : Integrable (fun ω => 2 * ∑ j ∈ Finset.range (m + n + 1), S j ω +
        |α| * n * Real.log 2) P := (hs.const_mul 2).add (integrable_const _)
    exact (integrable_const c₀).add (((hSXi.const_mul _).add h2).const_mul lam.val)
  have hmeas : Measurable (fun ω => s06_logRatioF T ξ α m n C lam
      ((fun k => srcH Hs (fun k => (hH k).continuous) k ω), srcX ρ Fd n ω)) :=
    measurable_s06_logRatioF_comp T ξ α m n C lam
      ((measurable_pi_iff.2 fun k => s09_measurable_srcH hH k).prodMk
        (measurable_sourceStationary ρ hF.measurable _))
  refine hB.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hb (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd n) ω

/-- **Proposition 9.3, (9.8), for the convolution objective**, from the block presentation of the
split coarse average. -/
theorem network_bernstein_conv_split (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (Cs : ℕ → Scale) (Rr : ℕ → ℝ) (hRr : ∀ n, 1 ≤ Rr n)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W Kn k (Hs k))
    {C H₀ aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ)
    (haT : 0 < aT) (hξ : 0 < ξ) (hH₀ : 0 ≤ H₀) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 ≤ Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp)
    (hblocks : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09BlockPresentation stdP
        (coarseAverage stdP (fun p => s06_logRatioF T ξ α m n (Cs n) lam (convRc Kn ρ Mb n K p)))
        (∫ y, s06_logRatioF T ξ α m n (Cs n) lam (convRf Kn ρ n y) ∂stdP)
        (Rr n) (1 + Real.log (Rr n)) lam.val m K L (Cs n).val C H₀ aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (Rr n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α
              (fun k => srcH Hs (fun k => (hH k).continuous) k ω) (srcX ρ Fd n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α
                (fun k => srcH Hs (fun k => (hH k).continuous) k ω') (srcX ρ Fd n ω') m n (Cs n)
                lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (Rr n) + lam.val ^ 2 + t))) := by
  obtain ⟨V₁, hV₁, hq⟩ := convKernelMap_variance Kn ρ
  obtain ⟨V₂, hV₂, hqc⟩ := coarseConvKernel_variance Kn ρ
  have hV : (0 : ℝ) < max V₁ V₂ := lt_of_lt_of_le one_pos (le_max_of_le_left hV₁)
  have hreal := fun n => coordRfT_realization hW Kn (convKernelMap Kn ρ n)
    (srcH Hs (fun k => (hH k).continuous)) (fun k => hH (k : ℝ≥0)) (srcX ρ Fd n)
    (convKernel_version Kn hF ρ n)
  have hcan := termCanonical_conv Kn ρ
  exact network_bernstein_bridged (C := C) (Cent := Cent) (H₀ := H₀) Kn hCW hcI hV stdP Rr hRr
    Cs InFamily hfam (fun _ => coordBasis d) (fun _ => orthonormal_coordBasis)
    (convKernelMap Kn ρ) (fun n x => (hq n x).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)))
    (convRf Kn ρ) (fun n => (hreal n).1) (fun n => (hreal n).2.1)
    (fun _ K => coarseBasis d (cutoffScale K))
    (fun _ K => (cellSplit_spec d K Mb).orth_c)
    (fun n K => coarseConvKernel Kn ρ n K)
    (fun n K x => (hqc n K x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)))
    (fun n K => convRc Kn ρ Mb n K) (fun n K => measurable_splitRcT _ _ Kn _)
    (fun n K _ => splitRcT_covariant (cellSplit_spec d K Mb) Kn hcan n (coarseConvKernel Kn ρ n K)
      (fun z u hu => inner_coarseConvKernel Kn ρ n K z hu))
    (fun _ K => splitMapG (coarseBasis d (cutoffScale K)) (cellFineBasis d K Mb))
    (fun _ K _ => measurePreserving_splitMapG (cellSplit_spec d K Mb))
    (fun n K _ => coordRfT_eq_splitRcT (cellSplit_spec d K Mb) Kn hcan n)
    hW (srcH Hs (fun k => (hH k).continuous)) (srcX ρ Fd) (fun n => (hreal n).2.2)
    (fun n m T lam _ _ => integrable_logRatio_conv hW Kn hF ρ hH T ξ α m n (Cs n) lam)
    C₀ L₀ haT hξ hH₀ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp hblocks

end PositiveQMetric

#print axioms PositiveQMetric.integrable_logRatio_conv
#print axioms PositiveQMetric.network_bernstein_conv_split
