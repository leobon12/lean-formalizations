import AlmostSureLFPP.DirConv
import AlmostSureLFPP.NzrMetric
import AlmostSureLFPP.NzrHeat
import AlmostSureLFPP.ShjCell
import AlmostSureLFPP.ShjMol
import AlmostSureLFPP.JshJoint
import AlmostSureLFPP.SkelVocB
import NonposCharge.Proofs.S16Rea
import NonposCharge.Proofs.S10CanD
import NonposCharge.Proofs.S10SclC

/-!
# J20, ninth part: the worlds with one kernel are images of one model

`exists_model`: for a world `W₀` with the kernel `k` there is a measure space `(E, μ)` with cutoff fields `Φ` and a field `H` such that every world `W` with the kernel `k` is, almost surely and for all `ε` at once, the pull back of `(Φ, H)` under a map with law `μ`. For the field model `E` is the space of distributions; for the noise model it is the space of noises with one jointly continuous family of sharp fields.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF addFun ofCont normLGFLaw)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Dir

variable {d : ℕ}

/-! ### Continuity in `ε` -/

theorem continuous_of_joint {F : Scale → C(Space d, ℝ)} (h : Continuous fun p : Scale × Space d => F p.1 p.2) : Continuous F :=
  (ContinuousMap.curry ⟨fun p : Scale × Space d => F p.1 p.2, h⟩).continuous.congr fun _ => ContinuousMap.ext fun _ => rfl

/-- `ε ↦ F_ε ∗ κ_ε` is continuous if `ε ↦ F_ε` is. -/
theorem continuous_mollify_family (κ : Mollifier d) {F : Scale → C(Space d, ℝ)} (h : Continuous F) : Continuous fun ε => mollifiedField κ ε (ofCont (F ε)) := by
  refine continuous_of_joint ?_
  have h1 : Continuous fun p : Scale × Space d => F p.1 p.2 := (h.comp continuous_fst).eval continuous_snd
  have h2 : Continuous (Function.uncurry fun (p : Scale × Space d) (w : Space d) => κ.1 w * F p.1 (p.2 - p.1.1 • w)) :=
    (κ.1.contDiff.continuous.comp continuous_snd).mul (h1.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul continuous_snd))))
  refine (continuous_parametric_integral_of_continuous (μ := volume) h2 κ.1.hasCompactSupport.isCompact).congr fun p => ?_
  change _ = mollify κ p.1 (ofCont (F p.1)) p.2
  rw [Shj.mollify_ofCont_eq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
  rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]

/-! ### The metric -/

section Metric
variable {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

theorem ae_fin (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∃ p, D (h ω) p ≠ 0 ∧ D (h ω) p ≠ ∞ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ : ∃ e : Space d, ‖e‖ = 3 := exists_norm_eq _ (by norm_num)
  have h12 : Disjoint (Metric.closedBall (0 : Space d) 1) (Metric.closedBall e 1) := Metric.closedBall_disjoint_closedBall (by rw [dist_zero_left, he]; norm_num)
  filter_upwards [Nzr.ae_exists_balls P h hD hh (U := ⊤) (by simpa using isConnected_univ) one_pos one_pos (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) h12] with ω ⟨x, hx, y, hy, hxy⟩
  refine ⟨(x, y), fun h0 => ?_, ((LQGMetric.MetricGeometry.edist_le_internalEDist _ ((D (h ω)).toExtMetric.pt x) ((D (h ω)).toExtMetric.pt y)).trans_lt hxy).ne⟩
  have h1 : x = y := (D (h ω)).2.1.2.1 _ _ h0
  exact disjoint_left.1 h12 hx (h1 ▸ hy)

/-- the field model -/
theorem mdl_field (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (κ : Mollifier d) : Mdl (normLGFLaw d) (fun ε => mollifiedField κ ε) D := by
  have H := HigherDimLQGMetric.normLGFLaw_spec d hd
  have := H.1
  exact ⟨fun ε => (measurable_mollifiedField κ ε).aemeasurable, ae_of_all _ fun h => continuous_of_joint (ST.continuous_mollify_joint κ h),
    fun A B hA hB => (Nzr.measurable_setDist hD hA hB).aemeasurable, ae_fin hd hD (normLGFLaw d) id H.2.1⟩

/-! ### The noise -/

variable [NeZero d]

section Noise
variable {K : NoiseKernel d}

/-- the cutoffs of a noise world -/
def ncut {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (o : Option (Mollifier d)) (ε : Scale) (ω : Ω) : C(Space d, ℝ) :=
  match o with
  | none => S.hcut .sphere ε.1 ω
  | some κ => mollifiedField κ ε (ofCont (S.hcut .sphere ε.1 ω))

theorem mdl_noise (hd : 3 ≤ d) (hD : IsLQGMetric ψ q D) {E : Type} [MeasurableSpace E] {μ : Measure E} (S : Setup K μ) (hS : HasJointSharpField S) (o : Option (Mollifier d)) : Mdl μ (ncut S o) (fun x => D (S.hp .sphere x)) := by
  have := S.isProbabilityMeasure
  have hh : IsNormalizedLGF (S.hp .sphere) μ := S.isNormalizedLGF_h hd
  refine ⟨fun ε => ?_, ?_, fun A B hA hB => ((Nzr.measurable_setDist hD hA hB).comp hh.1.measurable).aemeasurable, ae_fin (by omega) hD μ _ hh⟩
  · cases o with
    | none => exact (S.measurable_hcut .sphere ε.1).aemeasurable
    | some κ => exact ((measurable_mollifiedField κ ε).comp (HigherDimLQGMetric.measurable_ofCont.comp (S.measurable_hcut .sphere ε.1))).aemeasurable
  · filter_upwards [ST.HasJointSharpField.hcut hS] with x hx
    have h1 : Continuous fun ε : Scale => S.hcut .sphere ε.1 x := continuous_of_joint hx
    cases o with
    | none => exact h1
    | some κ => exact continuous_mollify_family κ h1

/-- the fields of two setups with the same noise are equal for all depths at once -/
theorem ae_pull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Type} [MeasurableSpace E] {T : Ω → E} (hT : Measurable T) (S : Setup K P) (hS : HasJointSharpField S) (S' : Setup K (P.map T)) (hS' : HasJointSharpField S')
    (h : ∀ f, (fun ω => S'.W f (T ω)) =ᵐ[P] S.W f) : ∀ᵐ ω ∂P, S'.hp .sphere (T ω) = S.hp .sphere ω ∧ ∀ (o : Option (Mollifier d)) (ε : Scale), ncut S' o ε (T ω) = ncut S o ε ω := by
  have h1 : (fun ω => S'.Hfine (T ω)) =ᵐ[P] S.Hfine := by
    refine S14.distribution_ae_eq_of_pairings fun φ => ?_
    filter_upwards [ae_of_ae_map hT.aemeasurable (S'.fine.ae_pairing φ), h (fineVector K ⟨1, zero_lt_one⟩ φ), S.fine.ae_pairing φ] with ω e1 e2 e3
    exact e1.trans (e2.trans e3.symm)
  have h2 : IsCoarseVersion P S.W K fun x ω => S'.g (T ω) x := by
    refine ⟨fun ω => (S'.g (T ω)).continuous, fun x => (S'.coarse.measurable x).comp hT, fun x => ?_⟩
    filter_upwards [ae_of_ae_map hT.aemeasurable (S'.coarse.ae_eq x), h (coarseVector K ⟨1, zero_lt_one⟩ x)] with ω e1 e2
    exact e1.trans e2
  have h3 : ∀ᵐ ω ∂P, ∀ (i j : ℕ), S'.sharp (denseSeq ℝ≥0 i) (T ω) (denseSeq (Space d) j) = S.sharp (denseSeq ℝ≥0 i) ω (denseSeq (Space d) j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    filter_upwards [ae_of_ae_map hT.aemeasurable (Shj.sharp_ae_eq S' (denseSeq ℝ≥0 i) (denseSeq (Space d) j)), h (Jsh.sharpVec K.1 (denseSeq ℝ≥0 i) (denseSeq (Space d) j)), Shj.sharp_ae_eq S (denseSeq ℝ≥0 i) (denseSeq (Space d) j)] with ω e1 e2 e3
    exact e1.trans (e2.trans e3.symm)
  filter_upwards [h1, h2.ae_eq_forall S.coarse, h3, hS, ae_of_ae_map hT.aemeasurable hS'] with ω e1 e2 e3 e4 e5
  have e2 : S'.g (T ω) = S.g ω := ContinuousMap.ext e2
  have hG : S'.Gp .sphere (T ω) = S.Gp .sphere ω := by simp only [Setup.Gp, Setup.pinConst, fineCoarseSum, e1, e2]
  have hs : ∀ t, S'.sharp t (T ω) = S.sharp t ω := fun t => by
    have h6 := Continuous.ext_on ((denseRange_denseSeq ℝ≥0).prodMap (denseRange_denseSeq (Space d))) e5 e4 (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact e3 i j)
    exact ContinuousMap.ext fun x => congrFun h6 (t, x)
  have hc : ∀ ε : ℝ, S'.hcut .sphere ε (T ω) = S.hcut .sphere ε ω := fun ε => by simp only [Setup.hcut, hs, hG]
  refine ⟨by simp only [Setup.hp, e1, hG], fun o ε => ?_⟩
  cases o with
  | none => exact hc ε.1
  | some κ => exact congrArg (fun f => mollifiedField κ ε (ofCont f)) (hc ε.1)

end Noise

/-! ### The common model -/

/-- **one model for all worlds with the kernel of `W₀`** -/
theorem exists_model (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (W₀ : Skel.World (d := d) P₀) (o : Option (Mollifier d)) (ho : W₀.ker = none → o ≠ none) :
    ∃ (E : Type) (_ : MeasurableSpace E) (μ : Measure E) (Φ : Scale → E → C(Space d, ℝ)) (H : E → Distribution d), Mdl μ Φ (fun x => D (H x)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Skel.World (d := d) P), W.ker = W₀.ker → ∃ T : Ω → E, AEMeasurable T P ∧ P.map T = μ ∧ ∀ᵐ ω ∂P, H (T ω) = W.h ω ∧ ∀ ε, Φ ε (T ω) = W.cut o ε ω := by
  cases W₀ with
  | field h₀ hh₀ =>
    cases o with
    | none => exact absurd rfl (ho rfl)
    | some κ =>
      refine ⟨Distribution d, inferInstance, normLGFLaw d, fun ε => mollifiedField κ ε, id, mdl_field hd hD κ, fun {Ω} _ P _ W hW => ?_⟩
      cases W with
      | noise hd' K S hS => exact absurd hW (by simp [Skel.World.ker])
      | field h hh => exact ⟨h, hh.1.measurable.aemeasurable, ST.map_eq_normLGFLaw hd hh, ae_of_all _ fun ω => ⟨rfl, fun ε => rfl⟩⟩
  | noise hd' K S hS =>
    obtain ⟨S₀, h0, hS₀⟩ := Jsh.exists_hasJointSharpField K (S10Can.noiseLaw_isWhiteNoise S)
    refine ⟨Noise d, inferInstance, S10Lim.noiseLaw S, ncut S₀ o, S₀.hp .sphere, mdl_noise hd' hD S₀ hS₀ o, fun {Ω} _ P _ W hW => ?_⟩
    cases W with
    | field h hh => exact absurd hW (by simp [Skel.World.ker])
    | noise hd'' K' S' hS' =>
      obtain rfl : K' = K := Option.some.inj hW
      have hT := S10Lim.measurable_noise S'
      have hl : P.map (fun ω v => S'.W v ω) = S10Lim.noiseLaw S := S10Scl.noiseLaw_eq S S'
      refine ⟨_, hT.aemeasurable, hl, ?_⟩
      generalize S10Lim.noiseLaw S = μ at hl S₀
      subst hl
      filter_upwards [ae_pull hT S' hS' S₀ hS₀ fun f => ae_of_all _ fun ω => by rw [h0]] with ω hω
      refine ⟨hω.1, fun ε => (hω.2 o ε).trans ?_⟩
      cases o <;> rfl

/-- **almost sure convergence passes from one world to every other world with the same kernel** (all real `ε`, any positive normalizer) -/
theorem world_conv (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] (W : Skel.World (d := d) P) (W' : Skel.World (d := d) P')
    (hW : W'.ker = W.ker) (o : Option (Mollifier d)) (ho : W.ker = none → o ≠ none) {a : Scale → ℝ≥0∞} (h0 : ∀ ε, a ε ≠ 0) (h1 : ∀ ε, a ε ≠ ∞)
    (h : ∀ᵐ ω ∂P, LscConverges (fun ε p => (a ε)⁻¹ * lfppDist ψ (W.cut o ε ω) p) (D (W.h ω))) : ∀ᵐ ω ∂P', LscConverges (fun ε p => (a ε)⁻¹ * lfppDist ψ (W'.cut o ε ω) p) (D (W'.h ω)) := by
  obtain ⟨E, _, μ, Φ, H, M, hM⟩ := exists_model hd hD W o ho
  obtain ⟨T, hT, hμ, he⟩ := hM P W rfl
  obtain ⟨T', hT', hμ', he'⟩ := hM P' W' hW
  have h2 := conv_map M hT hμ ψ h0 h1 (by filter_upwards [h, he] with ω h3 h4; simp only [h4.1, h4.2]; exact h3)
  rw [← hμ'] at h2
  filter_upwards [ae_of_ae_map hT' h2, he'] with ω h3 h4
  simpa only [h4.1, h4.2] using h3

/-- the same along a sequence `ε_n` -/
theorem world_epi (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] (W : Skel.World (d := d) P) (W' : Skel.World (d := d) P')
    (hW : W'.ker = W.ker) (o : Option (Mollifier d)) (ho : W.ker = none → o ≠ none) {a : ℕ → ℝ≥0∞} (h0 : ∀ n, a n ≠ 0) (h1 : ∀ n, a n ≠ ∞) (s : ℕ → Scale)
    (h : ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => (a n)⁻¹ * lfppDist ψ (W.cut o (s n) ω) p) (D (W.h ω))) : ∀ᵐ ω ∂P', Assembly.EpiConverges (fun n p => (a n)⁻¹ * lfppDist ψ (W'.cut o (s n) ω) p) (D (W'.h ω)) := by
  obtain ⟨E, _, μ, Φ, H, M, hM⟩ := exists_model hd hD W o ho
  obtain ⟨T, hT, hμ, he⟩ := hM P W rfl
  obtain ⟨T', hT', hμ', he'⟩ := hM P' W' hW
  have h2 := epi_map M hT hμ ψ h0 h1 s (by filter_upwards [h, he] with ω h3 h4; simp only [h4.1, h4.2]; exact h3)
  rw [← hμ'] at h2
  filter_upwards [ae_of_ae_map hT' h2, he'] with ω h3 h4
  simpa only [h4.1, h4.2] using h3

end Metric

end AlmostSureLFPP.Dir
