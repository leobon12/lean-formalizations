import PositiveQMetric.Field.Fine
import PositiveQMetric.Field.StationaryScaling
import HigherDimLQGMetric.Field.StandardBorel
import Mathlib.Probability.IdentDistrib

/-!
# Own-scale law of the actual unpinned fine distribution

Blueprint SV-13.12, paper Lemma 13.2, text lines 2818–2827; field formula
(2.1), text lines 190–202. Versions are the existing F-0 `IsFineVersion`.
The proof changes variables in its actual white-noise vectors, including
nonzero-integral tests, and never inserts a pinning scalar.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open HigherDimLQGMetric
open HigherDimLFPP (scaleKernel simL2 simFun)

namespace PositiveQMetric.S13
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The fine spatial convolution transforms on all smooth tests. -/
theorem wnsConv_testAffinePull (K : NoiseKernel d) (r : Scale) (z y : Space d)
    (φ : Test d) {s : ℝ} (hs : 0 < s) :
    (r.1 ^ d)⁻¹ * KernelBand.wnsConv K s y (testAffinePull r.1 z φ) =
      r.1 ^ (-((d : ℝ) + 1) / 2) *
        KernelBand.wnsConv K (r.1⁻¹ * s) (r.1⁻¹ • (y - z)) φ := by
  let f : Space d → ℝ := fun u => scaleKernel K.1 s (u - y) * testAffinePull r.1 z φ u
  have hc : (∫ u, f (z + r.1 • u)) = (r.1 ^ d)⁻¹ * ∫ u, f u := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun u => f (z + u)) r.1
      (hR := r.2.le)
    simpa only [finrank_euclideanSpace, Fintype.card_fin, integral_add_left_eq_self,
      smul_eq_mul] using h
  have hp (u : Space d) : testAffinePull r.1 z φ (z + r.1 • u) = φ u := by
    rw [testAffinePull_apply r.2.ne']
    congr 1
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ r.2.ne', one_smul]
  have he : (fun u => f (z + r.1 • u)) = fun u =>
      r.1 ^ (-((d : ℝ) + 1) / 2) *
        (scaleKernel K.1 (r.1⁻¹ * s) (u - r.1⁻¹ • (y - z)) * φ u) := by
    funext u
    dsimp [f]
    rw [hp, PositiveQMetric.scaleKernel_scale K r z u y hs]
    ring
  change (r.1 ^ d)⁻¹ * (∫ u, f u) = _
  rw [← hc, he, integral_const_mul]
  rfl

/-- The exact Hilbert-space transport for the distribution's fine vectors. -/
theorem fineVector_affine (K : NoiseKernel d) (r b : Scale) (z : Space d) (φ : Test d) :
    (r.1 ^ d)⁻¹ • fineVector K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ (testAffinePull r.1 z φ) =
      simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2 (fineVector K b φ) := by
  apply Lp.ext
  have ha := (KernelBand.memLp_wnsFn_fine K (mul_pos r.2 b.2)
    (testAffinePull r.1 z φ)).coeFn_toLp
  have hb := (KernelBand.memLp_wnsFn_fine K b.2 φ).coeFn_toLp
  filter_upwards [Lp.coeFn_smul (r.1 ^ d)⁻¹
      (fineVector K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ (testAffinePull r.1 z φ)),
    ha, HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2 (fineVector K b φ),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Space d)) z r.2 hb] with p h1 h2 h3 h4
  change (fineVector K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ (testAffinePull r.1 z φ) :
    ℝ × Space d → ℝ) p = _ at h2
  change simFun (LinearIsometryEquiv.refl ℝ (Space d)) z r.1
    (fineVector K b φ) p = _ at h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4]
  obtain ⟨s, y⟩ := p
  have hm : r.1⁻¹ * s ∈ Ioo (0 : ℝ) b.1 ↔ s ∈ Ioo 0 (r.1 * b.1) := by
    simp only [mem_Ioo, inv_mul_eq_div, div_pos_iff_of_pos_right r.2, div_lt_iff₀ r.2]
    rw [mul_comm b.1 r.1]
  change (r.1 ^ d)⁻¹ * (Ioo 0 (r.1 * b.1)).indicator _ s =
    r.1 ^ (-((d : ℝ) + 1) / 2) *
      (Ioo 0 b.1).indicator (fun t => KernelBand.wnsConv K t (r.1⁻¹ • (y - z)) φ) (r.1⁻¹ * s)
  by_cases hs : s ∈ Ioo 0 (r.1 * b.1)
  · rw [indicator_of_mem hs, indicator_of_mem (hm.mpr hs)]
    exact wnsConv_testAffinePull K r z y φ hs.1
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hm.mp h)), mul_zero, mul_zero]

/-- SV-13.12's field-law ingredient at all real scales and centers.
The fine distributions are their actual versions on the given white noise. -/
theorem fine_affine_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {W : WhiteNoiseIndex d → Ω → ℝ}
    {W' : WhiteNoiseIndex d → Ω' → ℝ}
    (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W') (K : NoiseKernel d)
    (r b : Scale) (z : Space d) {F : Ω → Distribution d} {G : Ω' → Distribution d}
    (hF : IsFineVersion P W K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ F)
    (hG : IsFineVersion P' W' K b G) :
    IdentDistrib (fun ω => affineComp r.1 z (F ω)) G P P' := by
  have hm : Measurable (fun ω => affineComp r.1 z (F ω)) := hF.measurable.affineComp r.1 z
  refine ⟨hm.aemeasurable, hG.measurable.aemeasurable, ?_⟩
  let U : TopologicalSpace.Opens (Space d) := ⊤
  let e := HigherDimLQGMetric.measurableEmbedding_pairJ U
  apply e.map_injective
  rw [Measure.map_map e.measurable hm, Measure.map_map e.measurable hG.measurable]
  have hleftPoint : ∀ j, (fun ω => pairJ U (affineComp r.1 z (F ω)) j) =ᵐ[P]
      (fun ω => W (simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2
        (fineVector K b (HigherDimLQGMetric.comb U j))) ω) := by
    intro j
    filter_upwards [hF.ae_pairing (testAffinePull r.1 z (HigherDimLQGMetric.comb U j)),
      hW.smul_ae (r.1 ^ d)⁻¹
        (fineVector K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ (testAffinePull r.1 z (HigherDimLQGMetric.comb U j)))]
      with ω hφ hsmul
    change (r.1 ^ d)⁻¹ * F ω (testAffinePull r.1 z (HigherDimLQGMetric.comb U j)) = _
    rw [hφ, ← hsmul, fineVector_affine]
  have hleft : (fun ω j => pairJ U (affineComp r.1 z (F ω)) j) =ᵐ[P]
      (fun ω j => W (simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2
        (fineVector K b (HigherDimLQGMetric.comb U j))) ω) :=
    (ae_all_iff.mpr hleftPoint).mono (fun ω hω => funext hω)
  have hright : (fun ω j => pairJ U (G ω) j) =ᵐ[P']
      (fun ω j => W' (fineVector K b (HigherDimLQGMetric.comb U j)) ω) :=
    (ae_all_iff.mpr (fun j => hG.ae_pairing (HigherDimLQGMetric.comb U j))).mono
      (fun ω hω => funext hω)
  change P.map (fun ω j => pairJ U (affineComp r.1 z (F ω)) j) =
    P'.map (fun ω j => pairJ U (G ω) j)
  rw [Measure.map_congr hleft, Measure.map_congr hright]
  exact (hW.comp_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2).map_eq hW'
    (fun j => fineVector K b (HigherDimLQGMetric.comb U j))

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.fine_affine_identDistrib
