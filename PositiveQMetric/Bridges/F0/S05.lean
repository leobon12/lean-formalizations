import PositiveQMetric.S05.Inputs
import PositiveQMetric.S05.FieldLaws
import PositiveQMetric.S03.SourceBridge
import HigherDimLFPP.Field.LawTransfer

/-!
# F-0 exports for §5 (PR-SV-05's named §2 inputs)

The four §2 inputs of `PositiveQMetric/S05/Inputs.lean`, for the actual F-0 fields, at integer
cutoffs `n`, in both cutoff conventions used by §5:

* stationary convolution: `X_n = H_{0,∞} * ρ_{2^{-n}}` (`sourceStationary`), coarse part
  `G_{ℓ,n} = H_ℓ * ρ_{2^{-n}}`, fine part `F_{ℓ,n} = (H_{0,∞} − H_ℓ) * ρ_{2^{-n}}`, range
  `B = R_K + R_ρ`;
* sharp: `X_n = H_n` (continuous sharp versions), `G_{ℓ,n} = H_ℓ`, `F_{ℓ,n} = H_n − H_ℓ`,
  range `B = R_K`.

`CenterPointLawInput` and `CenterBandLawInput` were discharged by PR-SV-05 in
`S05/FieldLaws.lean` (`centerPointLaw_sharp`, `centerBandLaw_sharp`) and are re-exported.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric.Bridges

/-! ### The actual fields at integer cutoffs -/

section Objects

variable {d : ℕ} {Ω : Type*}

/-- Stationary convolution field `X_n = H_{0,∞} * ρ_{2^{-n}}` at integer cutoffs. -/
def natStationary (ρ : Mollifier d) (Fd : Ω → Distribution d) (n : ℕ) : Ω → C(Space d, ℝ) :=
  sourceStationary ρ Fd n

/-- Coarse part `G_{ℓ,n} = H_ℓ * ρ_{2^{-n}}` of the convolution split (2.10). -/
def natCoarse (ρ : Mollifier d) (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (ℓ n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  coarseConvolution ρ (fun t => sourceSharp Hs hc t ω) ℓ n

/-- Fine part `F_{ℓ,n} = (H_{0,∞} − H_ℓ) * ρ_{2^{-n}}` of the convolution split (2.10). -/
def natFine (ρ : Mollifier d) (Fd : Ω → Distribution d) (Hs : ℝ≥0 → Space d → Ω → ℝ)
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (ℓ n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  mollifiedField ρ (dyadicScale n) (fineBelow (Fd ω) (sourceSharp Hs hc ℓ ω))

/-- Sharp field `H_n` at integer cutoffs, as a continuous field. -/
def natSharp (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (n : ℕ) : Ω → C(Space d, ℝ) :=
  sourceSharp Hs hc n

/-- Sharp fine part `H_n − H_ℓ` (the band `(2^{-n}, 2^{-ℓ})`). -/
def natSharpFine (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (ℓ n : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  sourceSharp Hs hc n ω - sourceSharp Hs hc ℓ ω

end Objects

section Proofs

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

omit [NeZero d] [MeasurableSpace Ω] in
theorem natFine_eq_sourceFine (ρ : Mollifier d) (Fd : Ω → Distribution d)
    (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    {ℓ n : ℕ} (h : ℓ ≤ n) : natFine ρ Fd Hs hc ℓ n = sourceFine ρ Fd Hs hc (natCutoffs ℓ n h) :=
  rfl

theorem natCast_sub_nnreal {ℓ n : ℕ} (_h : ℓ ≤ n) :
    ((n : ℝ≥0) - (ℓ : ℝ≥0)) = ((n - ℓ : ℕ) : ℝ≥0) :=
  (Nat.cast_tsub n ℓ).symm

omit [NeZero d] in
theorem measurable_sourceSharp {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x)) (k : ℝ≥0) :
    Measurable (sourceSharp Hs hc k) :=
  ContinuousMap.measurable_iff_eval.2 (hm k)

omit [NeZero d] in
theorem measurable_natSharpFine {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hc : ∀ k ω, Continuous fun x => Hs k x ω) (hm : ∀ k x, Measurable (Hs k x)) (ℓ n : ℕ) :
    Measurable (natSharpFine Hs hc ℓ n) :=
  ContinuousMap.measurable_iff_eval.2 fun x => (hm n x).sub (hm ℓ x)

/-- `FieldTranslationInput` for the actual stationary convolution field. -/
theorem FieldTranslationInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) : FieldTranslationInput P (natStationary ρ Fd) := by
  intro n z
  exact convolutionSymmetryInput_source hW K hF ρ n z (LinearIsometryEquiv.refl ℝ (Space d))

omit [NeZero d] in
/-- The scaled sharp band law: `x ↦ (H_n − H_ℓ)(y + 2^{-ℓ}x)` has the law of `x ↦ H_{n−ℓ}(x)`
on the product σ-algebra. -/
theorem map_sharpBand_scaled (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {ℓ n : ℕ} (hℓn : ℓ ≤ n) (y : Space d) :
    P.map (fun ω (x : Space d) => Hs n (y + rscale ℓ • x) ω - Hs ℓ (y + rscale ℓ • x) ω) =
      P.map (fun ω (x : Space d) => Hs (n - ℓ : ℕ) x ω) := by
  have := hW.isProbabilityMeasure
  have e1 : (⟨(dyadicScale ℓ).1 * (dyadicScale (n - ℓ : ℕ)).1,
      mul_pos (dyadicScale ℓ).2 (dyadicScale (n - ℓ : ℕ)).2⟩ : Scale) = dyadicScale n := by
    apply Subtype.ext
    have h := dyadicScale_mul_sub (ℓ : ℝ≥0) (n : ℝ≥0) (by exact_mod_cast hℓn)
    rwa [natCast_sub_nnreal hℓn] at h
  have e2 : (⟨(dyadicScale ℓ).1 * (1 : ℝ), mul_pos (dyadicScale ℓ).2 zero_lt_one⟩ : Scale) =
      dyadicScale ℓ := Subtype.ext (mul_one _)
  have hsc : P.map (fun ω (x : Space d) =>
        bandIntegral W K (dyadicScale n) (dyadicScale ℓ) (y + rscale ℓ • x) ω) =
      P.map (fun ω (x : Space d) =>
        bandIntegral W K (dyadicScale (n - ℓ : ℕ)) ⟨1, zero_lt_one⟩ x ω) := by
    have h := bandIntegral_scaling hW K (dyadicScale ℓ) y
      (fun _ : Space d => dyadicScale (n - ℓ : ℕ)) (fun _ : Space d => ⟨1, zero_lt_one⟩) id
    beta_reduce at h
    rw [e1, e2] at h
    simpa only [id_eq, dyadicScale_nat] using h
  have hsplit : ∀ x : Space d, ∀ᵐ ω ∂P,
      Hs n (y + rscale ℓ • x) ω - Hs ℓ (y + rscale ℓ • x) ω =
        bandIntegral W K (dyadicScale n) (dyadicScale ℓ) (y + rscale ℓ • x) ω := by
    intro x
    have hs := sharpIntegral_split hW K (ℓ : ℝ≥0) (n : ℝ≥0) (by exact_mod_cast hℓn)
      (y + rscale ℓ • x)
    filter_upwards [(hH (n : ℝ≥0)).ae_eq (y + rscale ℓ • x), (hH (ℓ : ℝ≥0)).ae_eq (y + rscale ℓ • x),
      hs] with ω h1 h2 h3
    simp only [sharpIntegral, bandIntegral, bandVector_eq_bandVec] at h3 ⊢
    rw [h1, h2, h3]
    ring
  have hlast : ∀ x : Space d, ∀ᵐ ω ∂P,
      bandIntegral W K (dyadicScale (n - ℓ : ℕ)) ⟨1, zero_lt_one⟩ x ω = Hs (n - ℓ : ℕ) x ω := by
    intro x
    filter_upwards [(hH ((n - ℓ : ℕ) : ℝ≥0)).ae_eq x] with ω h
    simp only [bandIntegral, bandVector_eq_bandVec]
    exact h.symm
  calc P.map (fun ω (x : Space d) => Hs n (y + rscale ℓ • x) ω - Hs ℓ (y + rscale ℓ • x) ω)
      = P.map (fun ω (x : Space d) =>
          bandIntegral W K (dyadicScale n) (dyadicScale ℓ) (y + rscale ℓ • x) ω) :=
        HigherDimLQGMetric.map_eq_of_forall_ae_eq
          (measurable_pi_iff.mpr fun x => ((hH n).measurable _).sub ((hH ℓ).measurable _))
          (measurable_pi_iff.mpr fun x => hW.measurable _) hsplit
    _ = _ := hsc
    _ = _ := HigherDimLQGMetric.map_eq_of_forall_ae_eq
          (measurable_pi_iff.mpr fun x => hW.measurable _)
          (measurable_pi_iff.mpr fun x => (hH _).measurable x) hlast

omit [NeZero d] in
/-- Translation invariance of the sharp band laws on the product σ-algebra. -/
theorem map_sharp_translate (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (n : ℕ)
    (z : Space d) :
    P.map (fun ω (x : Space d) => Hs n (z + x) ω) = P.map (fun ω (x : Space d) => Hs n x ω) := by
  have := hW.isProbabilityMeasure
  have e1 : (⟨(1 : ℝ) * (dyadicScale n).1, mul_pos zero_lt_one (dyadicScale n).2⟩ : Scale) =
      dyadicScale n := Subtype.ext (one_mul _)
  have e2 : (⟨(1 : ℝ) * (1 : ℝ), mul_pos zero_lt_one zero_lt_one⟩ : Scale) =
      ⟨1, zero_lt_one⟩ := Subtype.ext (one_mul _)
  have hsc : P.map (fun ω (x : Space d) =>
        bandIntegral W K (dyadicScale n) ⟨1, zero_lt_one⟩ (z + x) ω) =
      P.map (fun ω (x : Space d) => bandIntegral W K (dyadicScale n) ⟨1, zero_lt_one⟩ x ω) := by
    have h := bandIntegral_scaling hW K ⟨1, zero_lt_one⟩ z (fun _ : Space d => dyadicScale n)
      (fun _ : Space d => ⟨1, zero_lt_one⟩) id
    beta_reduce at h
    rw [e1, e2] at h
    simpa only [id_eq, one_smul] using h
  have h1 : ∀ x : Space d, ∀ᵐ ω ∂P,
      Hs n (z + x) ω = bandIntegral W K (dyadicScale n) ⟨1, zero_lt_one⟩ (z + x) ω := by
    intro x
    filter_upwards [(hH (n : ℝ≥0)).ae_eq (z + x)] with ω h
    simp only [bandIntegral, bandVector_eq_bandVec]
    exact h
  have h2 : ∀ x : Space d, ∀ᵐ ω ∂P,
      bandIntegral W K (dyadicScale n) ⟨1, zero_lt_one⟩ x ω = Hs n x ω := by
    intro x
    filter_upwards [(hH (n : ℝ≥0)).ae_eq x] with ω h
    simp only [bandIntegral, bandVector_eq_bandVec]
    exact h.symm
  calc P.map (fun ω (x : Space d) => Hs n (z + x) ω)
      = P.map (fun ω (x : Space d) =>
          bandIntegral W K (dyadicScale n) ⟨1, zero_lt_one⟩ (z + x) ω) :=
        HigherDimLQGMetric.map_eq_of_forall_ae_eq
          (measurable_pi_iff.mpr fun x => (hH n).measurable _)
          (measurable_pi_iff.mpr fun x => hW.measurable _) h1
    _ = _ := hsc
    _ = _ := HigherDimLQGMetric.map_eq_of_forall_ae_eq
          (measurable_pi_iff.mpr fun x => hW.measurable _)
          (measurable_pi_iff.mpr fun x => (hH n).measurable x) h2

omit [NeZero d] in
/-- `FieldTranslationInput` for the actual sharp field `H_n`. -/
theorem FieldTranslationInput_holds_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    FieldTranslationInput P (natSharp Hs fun k => (hH k).continuous) := by
  intro n z
  have hc : ∀ k, ∀ ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  refine ⟨?_, (measurable_sourceSharp hc (fun k => (hH k).measurable) _).aemeasurable, ?_⟩
  · exact ((ContinuousMap.continuous_precomp
      (⟨fun x => z + x, continuous_const.add continuous_id⟩ : C(Space d, Space d))).measurable.comp
      (measurable_sourceSharp hc (fun k => (hH k).measurable) _)).aemeasurable
  · exact HigherDimLFPP.map_contField_eq_of_map_eq
      (fun ω => (hc n ω).comp (continuous_const.add continuous_id))
      (fun x => (hH n).measurable (z + x)) (hc n) (fun x => (hH n).measurable x)
      (map_sharp_translate hW K hH n z)

/-- `FineSplitInput` for the actual stationary convolution field, with range `R_K + R_ρ`. -/
theorem FineSplitInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) :
    FineSplitInput P W (natStationary ρ Fd) (natCoarse ρ Hs fun k => (hH k).continuous)
      (natFine ρ Fd Hs fun k => (hH k).continuous) (R_K + Rρ) := by
  have hc : ∀ k, ∀ ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  intro ℓ n hℓn
  have h3 : ∀ y : Space d, IdentDistrib
      (fun ω => fieldPullback (dyadicScale (ℓ : ℝ≥0)).1 y (natFine ρ Fd Hs hc ℓ n ω))
      (sourceStationary ρ Fd ((n : ℝ≥0) - (ℓ : ℝ≥0))) P P :=
    fun y => (convolutionDecompositionInput_source hW K hF ρ hH (natCutoffs ℓ n hℓn)).2.2 y
  have h4 : ∀ (z : Space d) (r : ℝ), 0 ≤ r → ∀ x ∈ HigherDimLFPP.DGZ.cbox z r,
      Measurable[HigherDimLQGMetric.wnsSigma P W
        (HigherDimLFPP.DGZ.cbox z (r + (R_K + Rρ) * (dyadicScale (ℓ : ℝ≥0)).1))
        (dyadicScale (ℓ : ℝ≥0)).1] (fun ω => natFine ρ Fd Hs hc ℓ n ω x) :=
    fineRestrictionInput_source hW K hF ρ hH hK hRρ hρ (natCutoffs ℓ n hℓn)
  refine ⟨ae_of_all _ fun ω => ContinuousMap.ext fun x =>
      stationaryField_split ρ n (Fd ω) (sourceSharp Hs hc ℓ ω) x, ?_, fun y => ?_,
    fun z r hr x hx => ?_⟩
  · exact measurable_sourceFine ρ hF.measurable hc (fun k => (hH k).measurable)
      (natCutoffs ℓ n hℓn)
  · have h := h3 y
    rw [dyadicScale_nat, natCast_sub_nnreal hℓn] at h
    exact h
  · have h := h4 z r hr x hx
    rw [dyadicScale_nat] at h
    exact h

omit [NeZero d] in
/-- `FineSplitInput` for the actual sharp field, with range `R_K`. -/
theorem FineSplitInput_holds_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) :
    FineSplitInput P W (natSharp Hs fun k => (hH k).continuous)
      (fun ℓ _ => natSharp Hs (fun k => (hH k).continuous) ℓ)
      (natSharpFine Hs fun k => (hH k).continuous) R_K := by
  have hc : ∀ k, ∀ ω, Continuous fun x => Hs k x ω := fun k => (hH k).continuous
  have hm : ∀ k x, Measurable (Hs k x) := fun k => (hH k).measurable
  intro ℓ n hℓn
  refine ⟨ae_of_all _ fun ω => ?_, measurable_natSharpFine hc hm ℓ n, fun y => ?_,
    fun z r _hr x hx => ?_⟩
  · simp only [natSharp, natSharpFine, add_sub_cancel]
  · refine ⟨?_, (measurable_sourceSharp hc hm _).aemeasurable, ?_⟩
    · exact ((ContinuousMap.continuous_precomp
        (⟨fun x => y + rscale ℓ • x, by fun_prop⟩ : C(Space d, Space d))).measurable.comp
        (measurable_natSharpFine hc hm ℓ n)).aemeasurable
    · exact HigherDimLFPP.map_contField_eq_of_map_eq
        (fun ω => ((hc n ω).sub (hc ℓ ω)).comp (by fun_prop :
          Continuous fun x : Space d => y + rscale ℓ • x))
        (fun x => (hm n _).sub (hm ℓ _)) (hc _) (fun x => hm _ x)
        (map_sharpBand_scaled hW K hH hℓn y)
  · -- locality: the band vector at `x` lives in the kernel neighbourhood of `{x}`
    have hRK : 0 < R_K := K.2.radius_pos hK
    have hx0 : x ∈ HigherDimLFPP.DGZ.cbox x ((0 : ℝ) * 0) := by
      intro i; simp
    have hvec := bandVector_localized K hK (dyadicScale n) (dyadicScale ℓ) hx0
    have hsub := noiseNeighborhood_cbox_subset (R_K := R_K) hx le_rfl (dyadicScale ℓ).2.le
    have hvec' : bandVector K (dyadicScale n) (dyadicScale ℓ) x ∈
        HigherDimLQGMetric.wnsNoiseSpace (HigherDimLFPP.DGZ.cbox z (r + R_K * rscale ℓ))
          (rscale ℓ) := by
      have := wnsNoiseSpace_mono hsub (dyadicScale ℓ).1 hvec
      simpa only [add_zero, dyadicScale_nat] using this
    have hae : (fun ω => natSharpFine Hs hc ℓ n ω x) =ᵐ[P]
        W (bandVector K (dyadicScale n) (dyadicScale ℓ) x) := by
      have hs := sharpIntegral_split hW K (ℓ : ℝ≥0) (n : ℝ≥0) (by exact_mod_cast hℓn) x
      filter_upwards [(hH (n : ℝ≥0)).ae_eq x, (hH (ℓ : ℝ≥0)).ae_eq x, hs] with ω h1 h2 h3
      simp only [sharpIntegral, bandIntegral, bandVector_eq_bandVec] at h3
      change Hs n x ω - Hs ℓ x ω = W (bandVector K (dyadicScale n) (dyadicScale ℓ) x) ω
      rw [h1, h2, h3, bandVector_eq_bandVec]
      ring
    exact HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
      ((ContinuousMap.measurable_eval x).comp (measurable_natSharpFine hc hm ℓ n)) hvec' hae

omit [NeZero d] in
/-- `CenterPointLawInput` for the actual sharp field. Reference: `centerPointLaw_sharp`. -/
theorem CenterPointLawInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) :
    CenterPointLawInput P H :=
  centerPointLaw_sharp hW K H hH

omit [NeZero d] in
/-- `CenterBandLawInput` for the actual sharp field. Reference: `centerBandLaw_sharp`. -/
theorem CenterBandLawInput_holds (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Space d → Ω → ℝ) (hH : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (H k)) :
    CenterBandLawInput P H :=
  centerBandLaw_sharp hW K H hH

end Proofs

end PositiveQMetric.Bridges
