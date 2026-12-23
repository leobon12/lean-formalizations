import NonposCharge.Checks.S14
import NonposCharge.Proofs.S15Tra
import NonposCharge.Proofs.S02BandCov

/-!
# Tilting the band fields (`inp:CM` for `(H_{s,t}, H_{s',t'})`), and a bound for the covariance away from the diagonal
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `z ↦ ⟨v, k_{s,t,z}⟩` as a continuous function. -/
def shiftB (K : NoiseKernel d) (v : WhiteNoiseIndex d) (s t : ℝ) : C(Space d, ℝ) :=
  ⟨fun z => ⟪v, bandKer K s t z⟫, continuous_const.inner
    (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos (by norm_num) _) _)⟩

/-- All evaluations of a pair `(f, g)`. -/
def evalTwo (q : C(Space d, ℝ) × C(Space d, ℝ)) : (Space d ⊕ Space d) → ℝ := Sum.elim (fun x => q.1 x) fun x => q.2 x

omit [NeZero d] in
theorem measurable_evalTwo : Measurable (evalTwo (d := d)) := by
  refine measurable_pi_iff.2 ?_
  rintro (x | x)
  · exact (ContinuousMap.measurable_iff_eval.1 measurable_id x).comp measurable_fst
  · exact (ContinuousMap.measurable_iff_eval.1 measurable_id x).comp measurable_snd

omit [NeZero d] in
theorem measurable_of_evalTwo {γ : Type*} [MeasurableSpace γ] {f : γ → C(Space d, ℝ) × C(Space d, ℝ)}
    (h : Measurable fun c => evalTwo (f c)) : Measurable f := by
  have h1 : Measurable fun c => (f c).1 :=
    ContinuousMap.measurable_iff_eval.2 fun x => (measurable_pi_apply (Sum.inl x)).comp h
  have h2 : Measurable fun c => (f c).2 :=
    ContinuousMap.measurable_iff_eval.2 fun x => (measurable_pi_apply (Sum.inr x)).comp h
  exact h1.prodMk h2

omit [NeZero d] in
theorem le_comap_evalTwo : (inferInstance : MeasurableSpace (C(Space d, ℝ) × C(Space d, ℝ))) ≤
    MeasurableSpace.comap evalTwo MeasurableSpace.pi := fun _ hs =>
  @measurable_of_evalTwo d _ (MeasurableSpace.comap evalTwo MeasurableSpace.pi) id (comap_measurable _) _ hs

theorem measurable_add_shiftB (S : Setup K P) (v : WhiteNoiseIndex d) (s t : ℝ) : Measurable fun ω => S.bandC s t ω + shiftB K v s t :=
  ContinuousMap.measurable_iff_eval.2 fun x => (ContinuousMap.measurable_iff_eval.1 (S.measurable_bandC s t) x).add_const _

/-- **Cameron-Martin for the band fields**: the density `exp(W(v) - ‖v‖²/2)` shifts `H_{s,t}` by `⟨v, k_{s,t,·}⟩`, for two bands jointly. -/
theorem lintegral_tilt_band (S : Setup K P) (v : WhiteNoiseIndex d) {s t s' t' : ℝ} (hst : s ≤ t) (hst' : s' ≤ t')
    {G : C(Space d, ℝ) × C(Space d, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (S.W v ω - ‖v‖ ^ 2 / 2)) * G (S.bandC s t ω, S.bandC s' t' ω) ∂P =
      ∫⁻ ω, G (S.bandC s t ω + shiftB K v s t, S.bandC s' t' ω + shiftB K v s' t') ∂P := by
  set ρ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (S.W v ω - ‖v‖ ^ 2 / 2)) with hρ
  have hρm : Measurable ρ := (((S.whiteNoise.measurable v).sub_const _).exp).ennreal_ofReal
  have hQ : IsWhiteNoise (P.withDensity ρ) fun u ω => S.W u ω + ⟪-v, u⟫ := by
    have h := isWhiteNoise_shift S.whiteNoise (-v)
    have e : (fun ω => cmDensity (- -v) fun u => S.W u ω) = ρ := by
      funext ω; simp only [neg_neg, hρ]; rfl
    rwa [e] at h
  have hX : Measurable fun ω => (S.bandC s t ω, S.bandC s' t' ω) := (S.measurable_bandC s t).prodMk (S.measurable_bandC s' t')
  have hX' : Measurable fun ω => (S.bandC s t ω + shiftB K v s t, S.bandC s' t' ω + shiftB K v s' t') :=
    (measurable_add_shiftB S v s t).prodMk (measurable_add_shiftB S v s' t')
  have hac : P.withDensity ρ ≪ P := withDensity_absolutelyContinuous _ _
  let ker : (Space d ⊕ Space d) → WhiteNoiseIndex d := Sum.elim (bandKer K s t) (bandKer K s' t')
  have hE : ∀ i, (fun ω => evalTwo (S.bandC s t ω, S.bandC s' t' ω) i) =ᵐ[P] S.W (ker i) := by
    rintro (x | x)
    · filter_upwards [(S.band_le hst).ae_eq x] with ω h
      exact (S.bandC_apply hst ω x).trans h
    · filter_upwards [(S.band_le hst').ae_eq x] with ω h
      exact (S.bandC_apply hst' ω x).trans h
  have hsh : ∀ ω i, evalTwo (S.bandC s t ω + shiftB K v s t, S.bandC s' t' ω + shiftB K v s' t') i =
      evalTwo (S.bandC s t ω, S.bandC s' t' ω) i + ⟪v, ker i⟫ := by
    rintro ω (x | x) <;> rfl
  have hm : ∀ i, Measurable fun ω => evalTwo (S.bandC s t ω, S.bandC s' t' ω) i := fun i =>
    (measurable_pi_apply i).comp (measurable_evalTwo.comp hX)
  -- subtract the shift under the tilted measure
  have h1 := hQ.map_eq_of_ae_eq S.whiteNoise ker (X := fun i ω => evalTwo (S.bandC s t ω, S.bandC s' t' ω) i - ⟪v, ker i⟫)
    (X' := fun i ω => evalTwo (S.bandC s t ω, S.bandC s' t' ω) i) (fun i => (hm i).sub_const _) hm
    (fun i => by
      filter_upwards [hac.ae_eq (hE i)] with ω h
      rw [h, inner_neg_left, sub_eq_add_neg]) hE
  have hadd : Measurable fun (f : (Space d ⊕ Space d) → ℝ) i => f i + ⟪v, ker i⟫ :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).add_const _
  have h2 := congrArg (fun μ => Measure.map (fun (f : (Space d ⊕ Space d) → ℝ) i => f i + ⟪v, ker i⟫) μ) h1
  rw [Measure.map_map hadd (measurable_pi_iff.2 fun i => (hm i).sub_const _), Measure.map_map hadd (measurable_pi_iff.2 hm)] at h2
  have h3 : (P.withDensity ρ).map (fun ω => (S.bandC s t ω, S.bandC s' t' ω)) =
      P.map fun ω => (S.bandC s t ω + shiftB K v s t, S.bandC s' t' ω + shiftB K v s' t') := by
    refine map_eq_of_map_comp_eq hX hX' measurable_evalTwo le_comap_evalTwo ?_
    refine Eq.trans ?_ (h2.trans ?_)
    · congr 1; funext ω i; simp only [Function.comp, sub_add_cancel]
    · congr 1; funext ω i; exact (hsh ω i).symm
  calc _ = ∫⁻ ω, G (S.bandC s t ω, S.bandC s' t' ω) ∂(P.withDensity ρ) :=
        (lintegral_withDensity_eq_lintegral_mul P hρm (hG.comp hX)).symm
    _ = ∫⁻ q, G q ∂((P.withDensity ρ).map fun ω => (S.bandC s t ω, S.bandC s' t' ω)) := (lintegral_map hG hX).symm
    _ = _ := by rw [h3, lintegral_map hG hX']

/-- `C_{s,t}(x,y) ≤ log(2R_K) + |log δ|` for `0 ≤ s ≤ t` and `|x-y| ≥ δ > 0`. -/
theorem bandCov_le_of_dist {R : ℝ} (hR : IsKernelRadius K R) (S : Setup K P) {δ : ℝ} (hδ : 0 < δ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {x y : Space d} (h : δ ≤ ‖x - y‖) : S.bandCov s t x y ≤ Real.log (2 * R) + |Real.log δ| := by
  have hr : 0 < ‖x - y‖ := hδ.trans_le h
  have ha := scale_pos (-t)
  have hb := scale_pos (-s)
  have hab := scale_le hst
  have hb1 : (2 : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hl : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith [hR.1])
  have hlog : Real.log ((2 : ℝ) ^ (-s) / ‖x - y‖) ≤ |Real.log δ| := by
    rw [Real.log_div hb.ne' hr.ne']
    have h1 := Real.log_nonpos hb.le hb1
    have h2 := Real.log_le_log hδ h
    have h3 := neg_abs_le (Real.log δ)
    linarith
  rw [bandCov_eq_covInt S hst]
  rcases le_total ‖x - y‖ ((2 : ℝ) ^ (-t)) with h1 | h1
  · refine (covInt_le K _ ha hab).trans ?_
    have : Real.log ((2 : ℝ) ^ (-s) / (2 : ℝ) ^ (-t)) ≤ Real.log ((2 : ℝ) ^ (-s) / ‖x - y‖) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hb.le hr h1)
    linarith
  · have h0 := covInt_below_le hR ha h1
    rcases le_total ‖x - y‖ ((2 : ℝ) ^ (-s)) with h2 | h2
    · rw [← covInt_add K (x - y) ha h1 h2]
      linarith [covInt_le K (x - y) hr h2]
    · have h3 := covInt_add K (x - y) ha hab h2
      have h4 := covInt_nonneg K (x - y) hb h2
      linarith [abs_nonneg (Real.log δ)]

theorem bandCov_nonneg' (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x y : Space d) : 0 ≤ S.bandCov s t x y := by
  rw [bandCov_eq_covInt S hst]; exact covInt_nonneg K _ (scale_pos _) (scale_le hst)

end NonposCharge.Proofs
