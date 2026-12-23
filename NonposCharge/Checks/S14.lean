import NonposCharge.Defs.S14
import NonposCharge.Proofs.S02CM

/-!
# Checks for the definitions of Section 14

* `exists_fineVersion_zoom`, `exists_fineVersion_shift`: the noises `W^{z,j}` and `W + v` have a version of the field `H_{0,∞}`, so (a) and (b) of Lemma 14.2 are not empty.
* `axData_noise`: under the law in Proposition 14.4 the first component is white noise, if `(W, D̄, Ē)` is almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_fineVersion_zoom (S : Setup K P) (z : Space d) (j : ℕ) : ∃ F : Ω → Distribution d,
    IsFineVersion P (fun v ω => S.W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ F :=
  S01.exists_fineVersion (S.whiteNoise.comp_linearIsometryEquiv _) K _

omit [NeZero d] in
/-- `W + v` is white noise for the probability measure with density `exp(-W(v) - ‖v‖²/2)`. -/
theorem isWhiteNoise_shift {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (v : WhiteNoiseIndex d) :
    IsWhiteNoise (P.withDensity fun ω => cmDensity (-v) fun u => W u ω) (fun u ω => W u ω + ⟪v, u⟫) := by
  have hm : Measurable fun ω (f : WhiteNoiseIndex d) => W f ω := measurable_pi_iff.2 hW.measurable
  have hg : Measurable (cmDensity (-v) : Noise d → ℝ≥0∞) :=
    (Real.measurable_exp.comp ((measurable_pi_apply (-v)).sub_const _)).ennreal_ofReal
  have hlaw : (P.withDensity fun ω => cmDensity (-v) fun u => W u ω).map (fun ω f => W f ω) =
      P.map fun ω f => W f ω + ⟪-v, f⟫ := by
    rw [whiteNoise_cameronMartin hW (-v)]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
    exact (setLIntegral_map hs hg hm).symm
  refine ⟨fun f => (hW.measurable f).add_const _, fun {ι} _ f c => ?_⟩
  have h := hW.hasLaw f c
  have hΦ : Measurable fun w : Noise d => ∑ i, c i * (w (f i) + ⟪v, f i⟫) :=
    Finset.measurable_fun_sum _ fun i _ => by
      have h1 : Measurable fun w : Noise d => w (f i) := measurable_pi_apply (f i)
      exact (h1.add_const ⟪v, f i⟫).const_mul (c i)
  have hm' : Measurable fun ω (f : WhiteNoiseIndex d) => W f ω + ⟪-v, f⟫ :=
    measurable_pi_iff.2 fun f => (hW.measurable f).add_const _
  refine ⟨(hΦ.comp hm).aemeasurable, ?_⟩
  change Measure.map ((fun w : Noise d => ∑ i, c i * (w (f i) + ⟪v, f i⟫)) ∘ fun ω f => W f ω) _ = _
  rw [← Measure.map_map hΦ hm, hlaw, Measure.map_map hΦ hm', ← h.map_eq]
  congr 1
  funext ω
  refine Finset.sum_congr rfl fun i _ => ?_
  change c i * (W (f i) ω + ⟪-v, f i⟫ + ⟪v, f i⟫) = _
  rw [inner_neg_left, neg_add_cancel_right]

theorem exists_fineVersion_shift (S : Setup K P) (v : TestNoise d) : ∃ F : Ω → Distribution d,
    IsFineVersion P (fun u ω => shiftNoise v.toL2 (fun u' => S.W u' ω) u) K ⟨1, zero_lt_one⟩ F := by
  obtain ⟨F, hF⟩ := S01.exists_fineVersion (isWhiteNoise_shift S.whiteNoise v.toL2) K ⟨1, zero_lt_one⟩
  have hm : Measurable fun ω (f : WhiteNoiseIndex d) => S.W f ω := measurable_pi_iff.2 S.whiteNoise.measurable
  have hg' : Measurable (cmDensity (-v.toL2) : Noise d → ℝ≥0∞) :=
    (Real.measurable_exp.comp ((measurable_pi_apply (-v.toL2)).sub_const _)).ennreal_ofReal
  have hg : Measurable fun ω => cmDensity (-v.toL2) fun u => S.W u ω := hg'.comp hm
  have hac : P ≪ P.withDensity fun ω => cmDensity (-v.toL2) fun u => S.W u ω :=
    withDensity_absolutelyContinuous' hg.aemeasurable
      (Eventually.of_forall fun ω => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  exact ⟨F, hF.measurable, fun φ => hac.ae_eq (hF.ae_pairing φ)⟩

theorem axData_noise (S : Setup K P) (ξ : ℝ) (X D : Distribution d → LSCMetric (Space d)) (hX : AEMeasurable (S.barMet X) P)
    (hD : AEMeasurable (S.barMet D) P) : IsWhiteNoise ((S.axData ξ X D).law ()) fun v p => p.1 v := by
  have hm : Measurable fun ω (f : WhiteNoiseIndex d) => S.W f ω := measurable_pi_iff.2 S.whiteNoise.measurable
  have hT : AEMeasurable (fun ω => ((fun v => S.W v ω, S.barMet X ω, S.barMet D ω) : Triple d)) P :=
    hm.aemeasurable.prodMk (hX.prodMk hD)
  refine ⟨fun f => (measurable_pi_apply f).comp measurable_fst, fun {ι} _ f c => ?_⟩
  have hΦ : Measurable fun p : Triple d => ∑ i, c i * p.1 (f i) :=
    Finset.measurable_fun_sum _ fun i _ => by
      have h1 : Measurable fun p : Triple d => p.1 (f i) := (measurable_pi_apply (f i)).comp measurable_fst
      exact h1.const_mul (c i)
  refine ⟨hΦ.aemeasurable, ?_⟩
  change Measure.map _ (P.map _) = _
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hT]
  exact (S.whiteNoise.hasLaw f c).map_eq

end NonposCharge
