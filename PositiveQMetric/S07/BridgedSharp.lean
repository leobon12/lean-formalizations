import PositiveQMetric.S07.BridgedInputs
import PositiveQMetric.S07.SharpModel
import PositiveQMetric.S01.StationarySplit
import HigherDimLQGMetric.Sphere.Scaling

/-!
# §7 in the sharp cutoff model, bridged to the actual sharp field

The sharp-model wrappers of `SharpModel.lean` for the actual continuous sharp versions
`H_n` (F-0's `IsSharpVersion`, the field of (2.1)), with the §2 inputs discharged:

* the exact split for the sharp model, `H_{j+m} = H_m + (H_{j+m} - H_m)`, with independence of
  the coarse field and the band, and the band's translated scaling law (`sv01_19_sharp_split`,
  SV-01.19; `s02ExactIndependentSplitInput_sharp`);
* the coarse field is `H_m` itself, so the coarse/sharp deviation and the terminal residual
  vanish; the supremum moments are E-21's sharp Lemma 2.5.

The fine finite range of the sharp band is proved here from `bandVector_localized`.
Still named in the sharp model (besides §4/§5/§6): `SV03RawSuccessiveMeshInput` with `Y = H`
(Proposition 3.3 for the sharp field), used only by the SV-07.8 wrapper, because §3 exports
Proposition 3.3 for the stationary convolution field only (owner: §3; the main line of the paper
and §10 use the convolution model, `BridgedConvolution.lean`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

section SharpSplit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {Hs : ℝ≥0 → Space d → Ω → ℝ}

/-- The coarse part of the sharp split: `G_{j,m} = H_m`. -/
def sharpG (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (j m : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  srcH Hs hc m ω

/-- The fine part of the sharp split: the band `H_{j+m} - H_m`. -/
def sharpF (Hs : ℝ≥0 → Space d → Ω → ℝ) (hc : ∀ k ω, Continuous fun x => Hs k x ω)
    (j m : ℕ) (ω : Ω) : C(Space d, ℝ) :=
  srcH Hs hc (j + m) ω - srcH Hs hc m ω

theorem measurable_srcH {K : NoiseKernel d} (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (n : ℕ) :
    Measurable (srcH Hs (fun k => (hH k).continuous) n) :=
  measurable_continuousMap_of_eval (fun x => (hH n).measurable x)

theorem sharp_isDyadicRealization (hW : IsWhiteNoise P W) {K : NoiseKernel d}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    HigherDimLQGMetric.DGZ.IsDyadicRealization K.1 P W
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) := by
  refine ⟨hW, fun n => ?_⟩
  have h := hH (n : ℝ≥0)
  rw [IsSharpVersion, dyadicScale_nat, rscale] at h
  exact h

/-- **`S02ExactIndependentSplitInput` in the sharp model** (SV-01.19, sharp split). -/
theorem s02ExactIndependentSplitInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02ExactIndependentSplitInput P (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
      (fun n ω => (srcH Hs (fun k => (hH k).continuous) n ω).continuous)
      (sharpG Hs (fun k => (hH k).continuous)) (sharpF Hs (fun k => (hH k).continuous)) := by
  have := hW.isProbabilityMeasure
  have hHm := measurable_srcH hH
  have hev : ∀ n x, Measurable fun ω => Hs n x ω := fun n x => (hH n).measurable x
  refine ⟨fun j m => ⟨hHm m, measurable_continuousMap_of_eval (fun x =>
      (hev _ x).sub (hev _ x))⟩, fun j m => ae_of_all _ fun ω x => ?_, fun j m => ?_,
    fun j m z => ?_⟩
  · simp only [sharpG, sharpF, srcH, sourceSharp, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.coe_mk]
    ring
  · -- independence of the coarse field and the band
    rw [indepFun_continuousMap_iff]
    have ha : 0 < (dyadicScale ((j + m : ℕ) : ℝ≥0)).1 := (dyadicScale _).2
    have hb : 0 < (dyadicScale (m : ℝ≥0)).1 := (dyadicScale _).2
    have hab : (dyadicScale ((j + m : ℕ) : ℝ≥0)).1 ≤ (dyadicScale (m : ℝ≥0)).1 := by
      rw [dyadicScale_nat, dyadicScale_nat]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m j)
    have hb1 : (dyadicScale (m : ℝ≥0)).1 ≤ 1 := dyadicScale_le_one _
    refine hW.indepFun_of_ae_eq (fun x => HigherDimLFPP.bandVec K.1 (dyadicScale (m : ℝ≥0)).1 1 x)
      (fun x => HigherDimLFPP.bandVec K.1 (dyadicScale ((j + m : ℕ) : ℝ≥0)).1
        (dyadicScale (m : ℝ≥0)).1 x)
      (fun x y => HigherDimLFPP.inner_bandVec_eq_zero_of_le K.2 hb ha
        (by rw [min_eq_right hb1]; exact le_max_left _ _) x y)
      (fun x => (hH m).ae_eq x) (fun x => ?_)
    have h1 := (hH ((j + m : ℕ) : ℝ≥0)).ae_eq x
    have h2 := (hH (m : ℝ≥0)).ae_eq x
    have h3 := hW.bandVec_add_ae K.2 ha hab hb1 x
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    simp only [sharpF, srcH, sourceSharp, ContinuousMap.sub_apply, ContinuousMap.coe_mk] at e1 e2 ⊢
    rw [e1, e2, e3]
    ring
  · -- the translated scaling law of the band
    have hkt : (m : ℝ≥0) ≤ ((j + m : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_add_left m j
    have hsplit := (S01.sv01_19_sharp_split hW K (m : ℝ≥0) ((j + m : ℕ) : ℝ≥0) hkt z).2.2
    have hsub : ((j + m : ℕ) : ℝ≥0) - (m : ℝ≥0) = (j : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hkt]; push_cast; ring
    rw [hsub] at hsplit
    have hr : (dyadicScale (m : ℝ≥0)).1 = ((2 : ℝ) ^ m)⁻¹ := by
      rw [dyadicScale_nat, rscale, inv_pow]
    rw [hr] at hsplit
    -- replace the integrals by the continuous versions
    let Xb : Ω → Space d → ℝ := fun ω x =>
      sharpF Hs (fun k => (hH k).continuous) j m ω (z + ((2 : ℝ) ^ m)⁻¹ • x)
    let Xj : Ω → Space d → ℝ := fun ω x => Hs (j : ℝ≥0) x ω
    have hXb : Measurable Xb := measurable_pi_iff.mpr fun x =>
      (hev _ _).sub (hev _ _)
    have hXj : Measurable Xj := measurable_pi_iff.mpr fun x => hev _ x
    have hIb : Measurable (fun ω x => bandIntegral W K (dyadicScale ((j + m : ℕ) : ℝ≥0))
        (dyadicScale (m : ℝ≥0)) (z + ((2 : ℝ) ^ m)⁻¹ • x) ω) :=
      measurable_pi_iff.mpr fun x => hW.measurable _
    have hIj : Measurable (fun ω x => sharpIntegral W K (j : ℝ≥0) x ω) :=
      measurable_pi_iff.mpr fun x => hW.measurable _
    have hL1 : P.map Xb = P.map (fun ω x => bandIntegral W K (dyadicScale ((j + m : ℕ) : ℝ≥0))
        (dyadicScale (m : ℝ≥0)) (z + ((2 : ℝ) ^ m)⁻¹ • x) ω) := by
      refine HigherDimLQGMetric.map_eq_of_forall_ae_eq hXb hIb fun x => ?_
      have ha : 0 < (dyadicScale ((j + m : ℕ) : ℝ≥0)).1 := (dyadicScale _).2
      have hab : (dyadicScale ((j + m : ℕ) : ℝ≥0)).1 ≤ (dyadicScale (m : ℝ≥0)).1 := by
        rw [dyadicScale_nat, dyadicScale_nat]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m j)
      have h1 := (hH ((j + m : ℕ) : ℝ≥0)).ae_eq (z + ((2 : ℝ) ^ m)⁻¹ • x)
      have h2 := (hH (m : ℝ≥0)).ae_eq (z + ((2 : ℝ) ^ m)⁻¹ • x)
      have h3 := hW.bandVec_add_ae K.2 ha hab (dyadicScale_le_one _) (z + ((2 : ℝ) ^ m)⁻¹ • x)
      filter_upwards [h1, h2, h3] with ω e1 e2 e3
      simp only [Xb, sharpF, srcH, sourceSharp, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
        bandIntegral, bandVector_eq_bandVec] at e1 e2 ⊢
      rw [e1, e2, e3]
      ring
    have hL2 : P.map (fun ω x => sharpIntegral W K (j : ℝ≥0) x ω) = P.map Xj := by
      refine HigherDimLQGMetric.map_eq_of_forall_ae_eq hIj hXj fun x => ?_
      filter_upwards [(hH (j : ℝ≥0)).ae_eq x] with ω e
      simp only [Xj, sharpIntegral, bandIntegral, bandVector_eq_bandVec] at e ⊢
      exact e.symm
    have hlaw : P.map Xb = P.map Xj := hL1.trans (hsplit.trans hL2)
    have hcb : ∀ ω, Continuous fun x => Xb ω x := fun ω =>
      (sharpF Hs (fun k => (hH k).continuous) j m ω).continuous.comp (by fun_prop)
    have hcj : ∀ ω, Continuous fun x => Xj ω x := fun ω => (hH (j : ℝ≥0)).continuous ω
    have hC := HigherDimLFPP.map_contField_eq_of_map_eq (H := fun x ω => Xb ω x)
      (H' := fun x ω => Xj ω x) hcb (fun x => (measurable_pi_apply x).comp hXb) hcj
      (fun x => (measurable_pi_apply x).comp hXj) hlaw
    refine ⟨?_, ?_, ?_⟩
    · exact ((ContinuousMap.continuous_precomp
        (⟨fun x => z + ((2 : ℝ) ^ m)⁻¹ • x, by fun_prop⟩ : C(Space d, Space d))).measurable.comp
        (measurable_continuousMap_of_eval (fun x => (hev _ x).sub (hev _ x)))).aemeasurable
    · exact (hHm j).aemeasurable
    · have e1 : (fun ω => (sharpF Hs (fun k => (hH k).continuous) j m ω).comp
          (⟨fun x => z + ((2 : ℝ) ^ m)⁻¹ • x, by fun_prop⟩ : C(Space d, Space d))) =
          HigherDimLFPP.contField (fun x ω => Xb ω x) hcb := by
        funext ω; ext x; rfl
      have e2 : (fun ω => (⟨fun x => srcH Hs (fun k => (hH k).continuous) j ω x,
          (srcH Hs (fun k => (hH k).continuous) j ω).continuous⟩ : C(Space d, ℝ))) =
          HigherDimLFPP.contField (fun x ω => Xj ω x) hcj := by
        funext ω; ext x; rfl
      rw [e1, e2]
      exact hC

end SharpSplit

section SharpAdapters

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {Fd : Ω → Distribution d} {Hs : ℝ≥0 → Space d → Ω → ℝ}

/-- **`S02FineFiniteRangeInput` in the sharp model**: the band `H_{j+m} - H_m` is local at
scale `2⁻ᵐ` (`bandVector_localized`), range `⌈2(2+R_K)⌉`. -/
theorem s02FineFiniteRangeInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K : ℝ} (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0)
    (hRK : 0 ≤ R_K) :
    S02FineFiniteRangeInput P (sharpF Hs (fun k => (hH k).continuous)) := by
  refine ⟨⌈2 * (2 + R_K)⌉₊, fun j m E hE => ?_⟩
  apply productBound_of_noise_local hW E (rscale_pos m) (R := 2 + R_K)
  · exact_mod_cast Nat.le_ceil _
  · intro z
    obtain ⟨Fj, hFj⟩ : ∃ Fj : Ω → C(Space d, ℝ),
        Fj = sharpF Hs (fun k => (hH k).continuous) j m := ⟨_, rfl⟩
    have ha : 0 < (dyadicScale ((j + m : ℕ) : ℝ≥0)).1 := (dyadicScale _).2
    have hab : (dyadicScale ((j + m : ℕ) : ℝ≥0)).1 ≤ (dyadicScale (m : ℝ≥0)).1 := by
      rw [dyadicScale_nat, dyadicScale_nat]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left m j)
    have hx : ∀ x : cbox (latPt (rscale m) z) (2 * rscale m),
        Measurable[HigherDimLQGMetric.wnsSigma P W
          (cbox (latPt (rscale m) z) ((2 + R_K) * rscale m)) (rscale m)] (fun ω => Fj ω x) := by
      intro x
      rw [hFj]
      have hloc := bandVector_localized K hK (dyadicScale ((j + m : ℕ) : ℝ≥0))
        (dyadicScale (m : ℝ≥0)) x.2
      rw [dyadicScale_nat m] at hloc
      have hsub : noiseNeighborhood (cbox (latPt (rscale m) z) (2 * rscale m)) (R_K * rscale m) ⊆
          cbox (latPt (rscale m) z) ((2 + R_K) * rscale m) := by
        rintro y ⟨w, hw, hwy⟩ i
        have h1 := (PiLp.norm_apply_le (w - y) i).trans_lt hwy
        have h2 := hw i
        simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
        have h3 := abs_sub_le (y i) (w i) ((latPt (rscale m) z) i)
        rw [abs_sub_comm] at h1
        nlinarith
      have hmem := wnsNoiseSpace_mono hsub (rscale m) hloc
      refine HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq
        ((ContinuousMap.measurable_eval (x : Space d)).comp
          (measurable_continuousMap_of_eval (fun y =>
            ((hH _).measurable y).sub ((hH _).measurable y)))) hmem ?_
      have h1 := (hH ((j + m : ℕ) : ℝ≥0)).ae_eq x
      have h2 := (hH (m : ℝ≥0)).ae_eq x
      have h3 := hW.bandVec_add_ae K.2 ha hab (dyadicScale_le_one _) x
      filter_upwards [h1, h2, h3] with ω e1 e2 e3
      simp only [sharpF, srcH, sourceSharp, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
        Function.comp_apply, bandVector_eq_bandVec] at e1 e2 ⊢
      rw [e1, e2, e3, dyadicScale_nat m]
      ring
    have hm : Measurable[HigherDimLQGMetric.wnsSigma P W
          (cbox (latPt (rscale m) z) ((2 + R_K) * rscale m)) (rscale m)]
        (fun ω (x : cbox (latPt (rscale m) z) (2 * rscale m)) => Fj ω x) := by
      letI : MeasurableSpace Ω := HigherDimLQGMetric.wnsSigma P W
          (cbox (latPt (rscale m) z) ((2 + R_K) * rscale m)) (rscale m)
      exact measurable_pi_iff.mpr hx
    have hE' := hE z
    rw [← hFj] at hE'
    exact hm.comap_le _ hE'

/-- **`E21LocalSupMomentInput` in the sharp model** (both fields sharp). -/
theorem e21LocalSupMomentInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    E21LocalSupMomentInput P (fun k x ω => srcH Hs (fun k => (hH k).continuous) k ω x)
      (fun k x ω => srcH Hs (fun k => (hH k).continuous) k ω x) := by
  intro u hu A hA a ha V hV
  obtain ⟨C, b, hC, hb, h⟩ := e21LocalSupMomentInput_source hW K hF ρ hH u hu A hA a ha V hV
  exact ⟨C, b, hC, hb, fun k x hx => ⟨(h k x hx).1, (h k x hx).1⟩⟩

/-- **`S02GlobalSupMomentInput` in the sharp model**. -/
theorem s02GlobalSupMomentInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02GlobalSupMomentInput P (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) := by
  intro u R hu hR
  obtain ⟨C, hC, h⟩ := s02GlobalSupMomentInput_source hW K hF ρ hH u R hu hR
  exact ⟨C, hC, fun k => ⟨(h k).1, (h k).1⟩⟩

/-- **`S02CoarseSharpDeviationInput` in the sharp model**: `G_{j,m} = H_m`, no deviation. -/
theorem s02CoarseSharpDeviationInput_sharp (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02CoarseSharpDeviationInput P (sharpG Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) := by
  intro t ht
  refine ⟨1, 1, one_pos, one_pos, 0, fun j m _ => ?_⟩
  have h : {ω | ∃ w ∈ cbox (0 : Space d) 2, t * m <
      |sharpG Hs (fun k => (hH k).continuous) j m ω w -
        srcH Hs (fun k => (hH k).continuous) m ω w|} = ∅ := by
    ext ω
    simp only [sharpG, sub_self, abs_zero, mem_setOf_eq, mem_empty_iff_false, iff_false,
      not_exists, not_and, not_lt]
    intro _ _
    positivity
  rw [h]
  exact ⟨MeasurableSet.empty, by simp⟩

/-- **`S02CoarseSupGrowthInput` in the sharp model**. -/
theorem s02CoarseSupGrowthInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02CoarseSupGrowthInput P (sharpG Hs (fun k => (hH k).continuous)) := by
  intro u hu
  obtain ⟨C, hC, h⟩ := s02GlobalSupMomentInput_sharp hW K hF ρ hH u 2 hu two_pos
  exact ⟨C, hC, fun j m => (h m).1⟩

/-- **`S02BoundedCoarseSupInput` in the sharp model**. -/
theorem s02BoundedCoarseSupInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02BoundedCoarseSupInput P (sharpG Hs (fun k => (hH k).continuous)) := by
  intro u hu M
  obtain ⟨C, hC, h⟩ := s02CoarseSupGrowthInput_sharp hW K hF ρ hH u hu
  refine ⟨Real.exp (C * ((M : ℝ) + 1)), Real.exp_pos _, fun j m hm => ⟨(h j m).1, ?_⟩⟩
  refine (h j m).2.trans (Real.exp_le_exp.mpr ?_)
  have : (m : ℝ) ≤ M := by exact_mod_cast hm
  nlinarith

/-- **`S02FixedCutoffLocalMomentInput` in the sharp model** (fixed-enlargement (2.13)). -/
theorem s02FixedCutoffLocalMomentInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) :
    S02FixedCutoffLocalMomentInput P (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
      (sharpG Hs (fun k => (hH k).continuous)) := by
  intro u A hu hA
  obtain ⟨C1, hC1, h1⟩ := sharp_field_enlarged_exp_sup K.2 (R := Real.sqrt d * A)
    (by positivity) hu
  have hone : ∀ k : ℕ, ∀ x : Space d,
      Integrable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale k),
        srcH Hs (fun k => (hH k).continuous) k ω z)) P ∧
      (∫ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale k),
        srcH Hs (fun k => (hH k).continuous) k ω z) ∂P) ≤
        Real.exp C1 * (2 : ℝ) ^ (u ^ 2 * k / 2) := by
    intro k x
    have hrk : rscale k = (2 : ℝ) ^ (-(k : ℝ)) := by rw [rscale_eq_pow2_neg]; rfl
    have hk := h1 hW (a := (2 : ℝ) ^ (-(k : ℝ))) (b := (2 : ℝ) ^ (-(k : ℝ))) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) le_rfl
      (sharpVersion_nat_band hH k) x
    have hpt : ∀ ω, Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale k),
        srcH Hs (fun k => (hH k).continuous) k ω z) ≤
        Real.exp (u * ⨆ z : Metric.closedBall x (Real.sqrt d * A * (2 : ℝ) ^ (-(k : ℝ))),
          Hs k z ω) := by
      intro ω
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hu.le
      apply iSup_box_le (by have := rscale_pos k; positivity)
      intro z hz
      apply le_iSup_closedBall' (fun w => Hs k w ω) ((hH k).continuous ω)
      rw [Metric.mem_closedBall, dist_eq_norm, ← hrk]
      have hzx := HigherDimLFPP.Osc.norm_sub_le_of_mem_box
        (by have := rscale_pos k; positivity) hz
      linarith
    have hm : Measurable (fun ω => Real.exp (u * ⨆ z : HigherDimLFPP.Osc.box x (A * rscale k),
        srcH Hs (fun k => (hH k).continuous) k ω z)) :=
      (((s07_measurable_iSup_box x (by have := rscale_pos k; positivity)).comp
        (measurable_srcH hH k)).const_mul u).exp
    have hI := hk.1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
    refine ⟨hI, (integral_mono hI hk.1 hpt).trans (hk.2.trans (le_of_eq ?_))⟩
    rw [div_self (by positivity), Real.log_one, zero_add, mul_one, Real.exp_add]
    have hlog : Real.log (1 / (2 : ℝ) ^ (-(k : ℝ))) = k * Real.log 2 := by
      rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
    rw [hlog]
    congr 1
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  exact ⟨Real.exp C1, Real.exp_pos _, fun j k x => hone k x, fun n x => hone n x⟩

end SharpAdapters

section BridgedWrappers

/-- **SV-07.7, sharp model, actual sharp field**. -/
theorem bridged_sharp_normalized_point_moment {ι : Type}
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η)
    (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) ξ Q)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (Γ : E22BufferedFamily d ι) (u : ℝ) (hu : u = p ∨ u = 2*p ∨ u = 4*p) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (g : ι),
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω) (Γ.domain g)
          (Γ.x g) (Γ.y g) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^u) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω) (Γ.domain g)
          (Γ.x g) (Γ.y g) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^u ∂P) ≤ M :=
  sharp_normalized_point_moment hd K (sharp_isDyadicRealization hW hH) hK
    (e21PolynomialOscillationInput_source hW K hH) hErase hξ hQ hR hη hp hp8 hδ0 hδ0' hp0 hp1
    hθ1 hpSmall hθ hRate (e21LocalSupMomentInput_sharp hW K hF ρ hH)
    (s02GlobalSupMomentInput_sharp hW K hF ρ hH) hRaw hMoment Γ u hu

/-- **SV-07.11, sharp model, actual sharp field**. -/
theorem bridged_sharp_upper_comparison
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η)
    (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) ξ Q)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Kε : ℝ, 0 < Kε ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (j+m) ≤
        Kε * s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 j *
          pow2 (-((1 - ξ * Q) - ε) * m) :=
  sharp_upper_comparison hd K (sharp_isDyadicRealization hW hH) hK (e21PolynomialOscillationInput_source hW K hH)
    hErase hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ hRate
    (e21LocalSupMomentInput_sharp hW K hF ρ hH) (s02GlobalSupMomentInput_sharp hW K hF ρ hH)
    hRaw hMoment _ _ (s02ExactIndependentSplitInput_sharp hW K hH) (s02FineFiniteRangeInput_sharp hW K hH hK hRK)
    (s02CoarseSharpDeviationInput_sharp hH) (s02CoarseSupGrowthInput_sharp hW K hF ρ hH)
    (s02BoundedCoarseSupInput_sharp hW K hF ρ hH) hSharp hε

/-- **SV-07.13, sharp model, actual sharp field**. -/
theorem bridged_sharp_simultaneous_records
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η)
    (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) ξ Q)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (hSharp : S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p Q
      (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d))
    (hunbdd : ¬ BddAbove (range (recordRatio
      (referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x))
      (crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
        (1 - ξ*Q - η))))) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i => recordRatio
        (referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x))
        (crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
          (1 - ξ*Q - η)) (ns i)) atTop atTop ∧
      ∀ i, crossingEnvelope (s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0)
          (1 - ξ*Q - η) (ns i) =
          s07CrossingQuantile P (srcH Hs (fun k => (hH k).continuous)) ξ R p0 (ns i) ∧
        cstar ≤ referencePointMoment P ξ p
          (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) (ns i) /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 (ns i) ∧
        referencePointMoment P ξ p (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x)
          (ns i) / s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 (ns i) ≤ 1 :=
  sharp_simultaneous_records hd K (sharp_isDyadicRealization hW hH) hK (e21PolynomialOscillationInput_source hW K hH)
    hErase hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ hRate
    (e21LocalSupMomentInput_sharp hW K hF ρ hH) (s02GlobalSupMomentInput_sharp hW K hF ρ hH)
    hRaw hMoment _ _ (s02ExactIndependentSplitInput_sharp hW K hH) (s02FineFiniteRangeInput_sharp hW K hH hK hRK)
    (s02CoarseSharpDeviationInput_sharp hH) (s02CoarseSupGrowthInput_sharp hW K hF ρ hH)
    (s02BoundedCoarseSupInput_sharp hW K hF ρ hH) hSharp hunbdd

/-- **SV-07.14–15, sharp model, actual sharp field**: the bridge estimates; the integrable
form of (7.7) is `s07B_deterministic_short_bridges_integrable` with the same inputs. -/
theorem bridged_sharp_deterministic_short_bridges
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0) (hRK : 0 ≤ RK)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η δ0 : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hR : 1 ≤ R) (hη : 0 < η)
    (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q) (hδ0 : 0 < δ0)
    (hδ0' : δ0 < ξ*Q - 2*p*ξ^2)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hRaw : S04RawCoreConstructionInput P (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) ξ Q)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    {V0 : Set (Space d)} (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d) :
    (∃ k0 : ℕ, ∃ Cb : ℝ, 0 < Cb ∧ ∀ n k : ℕ, k ≤ n → k0 ≤ k →
      ∀ x ∈ V0, ∀ y ∈ V0,
      pow2 (-(k:ℝ)) ≤ dist x y → dist x y < pow2 (-(k:ℝ)+1) →
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω)
        (HigherDimLFPP.cube d) x y /
        s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^p ∂P) ≤
          Cb * pow2 (-(p*(ξ*Q-δ0)-p^2*ξ^2/2)*k)) ∧
    (∃ β M : ℝ, 0 < β ∧ 0 < M ∧
      ∀ n : ℕ, ∀ x ∈ V0, ∀ y ∈ V0,
        (∫ ω, (HigherDimLFPP.lfppDistOn ξ (srcH Hs (fun k => (hH k).continuous) n ω)
          (HigherDimLFPP.cube d) x y /
          s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n)^p ∂P) ≤
            M * (dist x y)^β) :=
  sharp_deterministic_short_bridges hd K (sharp_isDyadicRealization hW hH) hK (e21PolynomialOscillationInput_source hW K hH)
    hErase hξ hQ hR hη hp hp8 hpQ hδ0 hδ0' hp0 hp1 hθ1 hpSmall hθ hRate
    (e21LocalSupMomentInput_sharp hW K hF ρ hH) (s02GlobalSupMomentInput_sharp hW K hF ρ hH)
    hRaw hMoment _ _ (s02ExactIndependentSplitInput_sharp hW K hH) (s02FixedCutoffLocalMomentInput_sharp hW K hH)
    hcompact hinside

/-- **SV-07.8, sharp model, actual sharp field**: tame attachment; Proposition 3.3 for the
sharp field (`hraw`) stays a named input. -/
theorem bridged_sharp_tame_attachment
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W K k (Hs k))
    {RK : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → K.1 v = 0)
    (hErase : S04WeightedErasureInput d)
    {ξ Q R p η α : ℝ} (hξ : 0 < ξ) (hR : 1 ≤ R) (hη : 0 < η) (hp : 0 < p)
    (hα : 0 < α) (hαQ : α < Q)
    {p0 θ : ℝ≥0∞} (hp0 : 0 < p0) (hp1 : p0 < 1) (hθ1 : θ ≤ 1)
    (hpSmall : 7^d*p0 ≤ θ^((⌈2*(5+RK)⌉₊+1)^d))
    (hθ : (3 : ℝ≥0∞)^d*θ ≤ 2⁻¹)
    (hRate : S04AnnularQuantileRateInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ R (1-ξ*Q) p0)
    (hMoment : S06ReferenceMomentInput P
      (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p Q)
    (Wk : Set (Space d)) (C₀ : ℝ)
    (hraw : SV03RawSuccessiveMeshInput P ξ (srcH Hs (fun k => (hH k).continuous))
      (srcH Hs (fun k => (hH k).continuous)) Wk C₀)
    (Kwork U : Set (Space d)) (hU : IsOpen U) {Rb ρb : ℝ} (hRb : 0 < Rb) (hρb : 0 < ρb)
    (hbuf : ∀ z ∈ Kwork, ∀ y, maxDistance y z ≤ ρb →
      y ∈ U ∩ Wk ∧ y ∈ cbox (0 : Space d) Rb)
    (hCenter : S05CenterBarrierInput P (srcH Hs (fun k => (hH k).continuous)) α Kwork)
    {ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ m n : ℕ, m ≤ n → ∀ z ∈ Kwork, ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ err m ∧
        ∀ ω ∈ E, ∀ x : Space d, maxDistance x z ≤ C₀ * rscale m →
        ∀ u : ℝ, 0 ≤ u →
          barrier α m n (fun k y => srcH Hs (fun k => (hH k).continuous) k ω y) z x ≤ u →
          weightedDistanceIn ξ (srcH Hs (fun k => (hH k).continuous) n ω) U x z ≤ ENNReal.ofReal
            (s07Envelope P (srcH Hs (fun k => (hH k).continuous)) ξ p Q R η p0 n *
              Real.exp (-(ξ*Q*Real.log 2 - ε1)*m + ξ*u)) :=
  sharp_tame_attachment hd K (sharp_isDyadicRealization hW hH) hK
    (e21PolynomialOscillationInput_source hW K hH) hErase hξ hR hη hp hα hαQ hp0 hp1 hθ1 hpSmall
    hθ hRate hMoment Wk C₀ hraw Kwork U hU hRb hρb hbuf hCenter hε1

end BridgedWrappers

end PositiveQMetric

#print axioms PositiveQMetric.sharp_isDyadicRealization
#print axioms PositiveQMetric.s02ExactIndependentSplitInput_sharp
#print axioms PositiveQMetric.s02FineFiniteRangeInput_sharp
#print axioms PositiveQMetric.e21LocalSupMomentInput_sharp
#print axioms PositiveQMetric.s02GlobalSupMomentInput_sharp
#print axioms PositiveQMetric.s02CoarseSharpDeviationInput_sharp
#print axioms PositiveQMetric.s02CoarseSupGrowthInput_sharp
#print axioms PositiveQMetric.s02BoundedCoarseSupInput_sharp
#print axioms PositiveQMetric.s02FixedCutoffLocalMomentInput_sharp
#print axioms PositiveQMetric.bridged_sharp_normalized_point_moment
#print axioms PositiveQMetric.bridged_sharp_upper_comparison
#print axioms PositiveQMetric.bridged_sharp_simultaneous_records
#print axioms PositiveQMetric.bridged_sharp_deterministic_short_bridges
#print axioms PositiveQMetric.bridged_sharp_tame_attachment
