import PositiveQMetric.S05.FieldSplit
import PositiveQMetric.Field.FineLocal

/-!
# White-noise locality of the actual convolution fine field (F-0), and (4.1)

Discharges `FineLocalityInput` for the F-0 convolution fine field
`F_(ℓ,n) = (H_{0,∞} - H_ℓ) * ρ_(2^-n)` (`convFine`): its value at `x` is almost
surely the white-noise integral of `convolutionVector K 2^-ℓ ρ 2^-n x`, which is
the fine vector of the test function `mollifierTest ρ 2^-n x` (supported within
`R_ρ 2^-n ≤ R_ρ 2^-ℓ` of `x`), hence supported in scales `< 2^-ℓ` and within
`R_K 2^-ℓ` of that support (F-0's `fineVector_localized`). With
`fineSplitLaw_conv` this gives the full `FineSplitInput` for the convolution
field (`fineSplitInput_conv`), with range `B = R_K + R_ρ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal

namespace PositiveQMetric

/-- A compactly supported function vanishes outside some fixed radius. -/
theorem exists_support_radius {d : ℕ} {f : Space d → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v : Space d, R ≤ ‖v‖ → f v = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, by positivity, fun v hv => image_eq_zero_of_notMem_tsupport
    (fun hmem => ?_)⟩
  have h := hR hmem
  rw [mem_closedBall, dist_zero_right] at h
  linarith [le_max_left R 0]

theorem wnsNoiseSpace_mono_of_subset {d : ℕ} {S S' : Set (Space d)} (hSS : S ⊆ S') {b : ℝ}
    {f : HigherDimLFPP.WN d} (hf : f ∈ HigherDimLQGMetric.wnsNoiseSpace S b) :
    f ∈ HigherDimLQGMetric.wnsNoiseSpace S' b := by
  change ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ Ioo 0 b ×ˢ S' → (f : ℝ × Space d → ℝ) p = 0
  filter_upwards [hf] with p hp hpS'
  exact hp fun hpS => hpS' ⟨hpS.1, hSS hpS.2⟩

/-- The mollifier test function at `x` is supported within `R_ρ ε` of `x`. -/
theorem tsupport_mollifierTest_subset {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d)
    {Rρ : ℝ} (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0) :
    tsupport (mollifierTest ρ ε x : Space d → ℝ) ⊆ closedBall x (Rρ * ε.1) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra hfar
  push Not at hfar
  apply hy
  change mollifierAt ρ ε (x - y) = 0
  unfold mollifierAt
  rw [hRρ, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ε.2, inv_mul_eq_div,
    le_div_iff₀ ε.2]
  linarith

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`FineLocalityInput` for the F-0 convolution fine field**, with range
`R_K + R_ρ` (the kernel and mollifier support radii). -/
theorem fineLocality_conv {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (ρ : Mollifier d) (Hk : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k)) {RK Rρ : ℝ} (hRK0 : 0 ≤ RK)
    (hRK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0) :
    FineLocalityInput P W (convFine ρ F Hk hH) (RK + Rρ) := by
  intro ℓ n hℓn z r hr x hx
  set b := dyadicScale (ℓ : ℝ≥0) with hb
  set ε := dyadicScale (n : ℝ≥0) with hε
  have hbℓ : b.1 = rscale ℓ := dyadicScale_nat ℓ
  have hεb : ε.1 ≤ b.1 := by
    rw [hbℓ, show ε.1 = rscale n from dyadicScale_nat n]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hℓn
  have hvec : convolutionVector K b ρ ε x = fineVector K b (mollifierTest ρ ε x) := by
    rw [convolutionVector_eq_wnsFine, fineVector_eq_wnsFine]
  have hmem := fineVector_localized K b hRK (mollifierTest ρ ε x)
    (tsupport_mollifierTest_subset ρ ε x hRρ)
  have hsub : noiseNeighborhood (closedBall x (Rρ * ε.1)) (RK * b.1) ⊆
      HigherDimLFPP.DGZ.cbox z (r + (RK + Rρ) * rscale ℓ) := by
    rintro y ⟨w, hw, hwy⟩ i
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := HigherDimLFPP.DGZ.abs_apply_le_norm (w - y) i
    have h2 := HigherDimLFPP.DGZ.abs_apply_le_norm (w - x) i
    rw [PiLp.sub_apply] at h1 h2
    have h3 := hx i
    have h4 : Rρ * ε.1 ≤ Rρ * b.1 := mul_le_mul_of_nonneg_left hεb hRρ0
    have := abs_sub_le (y i) (w i) (z i)
    have := abs_sub_le (w i) (x i) (z i)
    rw [abs_sub_comm (y i) (w i)] at *
    rw [← hbℓ]
    nlinarith
  have hmem' := wnsNoiseSpace_mono_of_subset hsub hmem
  have hae := stationaryFine_ae_eq hW K hF ρ (ℓ : ℝ≥0) (n : ℝ≥0) (hH ℓ) x
  have hmeas : Measurable (fun ω => convFine ρ F Hk hH ℓ n ω x) := by
    have hbelow : Measurable fun ω => fineBelow (F ω) (coarseCont Hk hH ℓ ω) :=
      HigherDimLQGMetric.wns_measurable_sub_ofCont hF.measurable (hH ℓ).continuous
        (hH ℓ).measurable
    exact (ContinuousMap.measurable_eval x).comp ((measurable_mollifiedField ρ _).comp hbelow)
  have hae' : (fun ω => convFine ρ F Hk hH ℓ n ω x) =ᵐ[P]
      W (fineVector K b (mollifierTest ρ ε x)) := by
    rw [← hvec]; exact hae
  have hX := HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq (P := P) hmeas hmem' hae'
  rwa [hbℓ] at hX

/-- **`FineSplitInput` for the F-0 convolution field** (law part and locality). -/
theorem fineSplitInput_conv {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (ρ : Mollifier d) (Hk : ℕ → Space d → Ω → ℝ)
    (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (Hk k)) :
    ∃ B : ℝ, 0 ≤ B ∧
      FineSplitInput P W (convField ρ F) (convCoarse ρ Hk hH) (convFine ρ F Hk hH) B := by
  obtain ⟨RK, hRK0, hRK⟩ := exists_support_radius K.2.hasCompactSupport
  obtain ⟨Rρ, hRρ0, hRρ⟩ := exists_support_radius ρ.1.hasCompactSupport
  exact ⟨RK + Rρ, by positivity, fineSplitInput_of_parts (fineSplitLaw_conv hW K hF ρ Hk hH)
    (fineLocality_conv hW K hF ρ Hk hH hRK0 hRK hRρ0 hRρ)⟩

end PositiveQMetric

#print axioms PositiveQMetric.fineLocality_conv
#print axioms PositiveQMetric.fineSplitInput_conv
