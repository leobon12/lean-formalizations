import NonposCharge.Proofs.S10NorA
import PositiveQMetric.S09.BridgedCellClauses

/-!
# Lemma 10.8 (`lem:normalize`), second part: laws

The measurable equivalence `scE c : (W,D,E) ↦ (W,D,cE)`; setups and `σ`-algebras under it; measurability of `C_*` and of the new laws; `C_*(ω) = (κ'_j/κ_j)(ω) C_*(θ^j ω)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Nor

variable {d : ℕ}

/-! ### Transport by a measurable equivalence -/

section Equiv

variable {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {μ : Measure Ω} (e : Ω ≃ᵐ Ω')

theorem indepFun_map {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {f : Ω' → β} {g : Ω' → γ}
    (h : IndepFun (f ∘ e) (g ∘ e) μ) : IndepFun f g (μ.map e) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [e.map_apply, e.map_apply, e.map_apply]
  exact h s t hs ht

theorem iIndep_map {ι : Type*} {m : ι → MeasurableSpace Ω} {m' : ι → MeasurableSpace Ω'} (hm : ∀ i, (m' i).comap e ≤ m i)
    (h : iIndep m μ) : iIndep m' (μ.map e) := by
  rw [iIndep_iff] at h ⊢
  intro s f hf
  have h1 := h s (f := fun i => e ⁻¹' f i) fun i hi => hm i _ ⟨f i, hf i hi, rfl⟩
  simp only [e.map_apply, preimage_iInter]
  exact h1

theorem noiseBlockSigma_comap (W : WhiteNoiseIndex d → Ω' → ℝ) (A : Set (ℝ × Space d)) :
    (noiseBlockSigma (μ.map e) W A).comap e ≤ noiseBlockSigma μ (fun v p => W v (e p)) A := by
  rintro _ ⟨s, ⟨hs, B, ⟨B', hB', rfl⟩, hsB⟩, rfl⟩
  refine ⟨e.measurable hs, e ⁻¹' (fullNoiseRestriction W A ⁻¹' B'), ⟨B', hB', rfl⟩, ?_⟩
  exact (e.measurable.quasiMeasurePreserving μ).preimage_ae_eq hsB

/-- A setup for the image measure gives one for the measure itself. -/
def pull [NeZero d] {K : NoiseKernel d} (S : Setup K (μ.map e)) : Setup K μ where
  W v p := S.W v (e p)
  H s t x p := S.H s t x (e p)
  Hfine p := S.Hfine (e p)
  g p := S.g (e p)
  whiteNoise := isWhiteNoise_comp S.whiteNoise ⟨e.measurable, rfl⟩
  band s t hst := ⟨fun p => (S.band s t hst).continuous (e p), fun x => ((S.band s t hst).measurable x).comp e.measurable,
    fun x => ae_eq_comp e.measurable.aemeasurable ((S.band s t hst).ae_eq x)⟩
  band_self s x p := S.band_self s x (e p)
  fine := ⟨S.fine.measurable.comp e.measurable, fun φ => ae_eq_comp e.measurable.aemeasurable (S.fine.ae_pairing φ)⟩
  coarse := ⟨fun p => S.coarse.continuous (e p), fun x => (S.coarse.measurable x).comp e.measurable,
    fun x => ae_eq_comp e.measurable.aemeasurable (S.coarse.ae_eq x)⟩

end Equiv

/-! ### The map `(W,D,E) ↦ (W,D,cE)` -/

theorem measurable_smulMet_const (c : PosReal) : Measurable (smulMet c : ExtMetric (Space d) → ExtMetric (Space d)) :=
  measurable_smulMet.comp (measurable_const.prodMk measurable_id)

/-- `(X,D,E) ↦ (X,D,cE)`. -/
def scT {α : Type*} (c : PosReal) (p : α × ExtMetric (Space d) × ExtMetric (Space d)) : α × ExtMetric (Space d) × ExtMetric (Space d) :=
  (p.1, p.2.1, smulMet c p.2.2)

theorem measurable_scT {α : Type*} [MeasurableSpace α] (c : PosReal) : Measurable (scT (d := d) (α := α) c) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((measurable_smulMet_const c).comp (measurable_snd.comp measurable_snd)))

/-- `(W,D,E) ↦ (W,D,cE)`. -/
def scE (d : ℕ) (c : PosReal) : Triple d ≃ᵐ Triple d where
  toFun := scT c
  invFun := scT c⁻¹
  left_inv p := by simp only [scT, smulMet_smulMet, inv_mul_cancel, smulMet_one]
  right_inv p := by simp only [scT, smulMet_smulMet, mul_inv_cancel, smulMet_one]
  measurable_toFun := measurable_scT c
  measurable_invFun := measurable_scT c⁻¹

theorem scE_apply (c : PosReal) (p : Triple d) : scE d c p = (p.1, p.2.1, smulMet c p.2.2) := rfl

variable {O : Type*}

/-- `C_*(ω)` as a positive number. -/
def cst (A : ScaleData d O) (ω : O) : PosReal := toPos (A.Cstar ω).toReal

theorem normalize_law (A : ScaleData d O) {O' : Set O} (h : MapsTo A.shift O' O') (ω : O') :
    (A.normalize O' h).law ω = (A.law ω).map (scE d (cst A ω)⁻¹) := rfl

theorem coe_iterate (A : ScaleData d O) {O' : Set O} (h : MapsTo A.shift O' O') (j : ℕ) (ω : O') :
    (((A.normalize O' h).shift^[j] ω : O') : O) = A.shift^[j] ω := by
  induction j generalizing ω with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

theorem ofReal_cst {A : ScaleData d O} {ω : O} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h : A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) : ENNReal.ofReal (cst A ω) = A.Cstar ω := by
  have h0 : 0 < A.Cstar ω := (ENNReal.ofReal_pos.2 (inv_pos.2 hC₁)).trans_le h.1
  have h1 : A.Cstar ω ≠ ∞ := (h.2.trans_lt ENNReal.ofReal_lt_top).ne
  rw [cst, coe_toPos (ENNReal.toReal_pos h0.ne' h1), ENNReal.ofReal_toReal h1]

theorem cst_mem {A : ScaleData d O} {ω : O} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h : A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) : (cst A ω : ℝ) ∈ Icc C₁⁻¹ C₁ := by
  rw [← ofReal_cst hC₁ h] at h
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (cst A ω).2.le).1 h.1, (ENNReal.ofReal_le_ofReal_iff hC₁.le).1 h.2⟩

/-- `E ≤ c D` almost surely if and only if `C_* ≤ c`. -/
theorem ae_leMul_iff {A : ScaleData d O} {ω : O} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h : A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) (c : PosReal) :
    (∀ᵐ p ∂A.law ω, LeMul c p) ↔ (cst A ω : ℝ) ≤ c := by
  have h0 : 0 < A.Cstar ω := (ENNReal.ofReal_pos.2 (inv_pos.2 hC₁)).trans_le h.1
  have h1 : A.Cstar ω ≠ ∞ := (h.2.trans_lt ENNReal.ofReal_lt_top).ne
  constructor
  · intro hc
    by_contra hlt
    refine A.not_ae_of_lt_Cstar ω (c := c) ?_ hc
    rw [← ofReal_cst hC₁ h]
    exact (ENNReal.ofReal_lt_ofReal_iff (cst A ω).2).2 (not_le.1 hlt)
  · intro hc
    filter_upwards [A.ae_le_Cstar ω h0.ne' h1] with p hp
    refine hp.mono ?_
    rwa [cst, coe_toPos (ENNReal.toReal_pos h0.ne' h1)] at hc

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-! ### Measurability -/

theorem ae_leMul_iff_leSet {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (c : PosReal) :
    (∀ᵐ p ∂A.law ω, LeMul c p) ↔ ∀ᵐ p ∂A.law ω, p.2 ∈ leSet d c := by
  refine eventually_congr ?_
  filter_upwards [hA.regular ω] with p hp
  exact (mem_leSet_iff hp.1 hp.2).symm

theorem measurable_Cstar [MeasurableSpace O] {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (hm : Measurable A.law) :
    Measurable A.Cstar := by
  unfold ScaleData.Cstar
  refine Measurable.iInf fun c => ?_
  by_cases hc : 0 < c
  · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hs : MeasurableSet {ω | ∀ᵐ p ∂A.law ω, LeMul c p} := by
      have h1 : {ω | ∀ᵐ p ∂A.law ω, LeMul c p} = (fun ω => A.law ω (Prod.snd ⁻¹' (leSet d ⟨c, hc'⟩)ᶜ)) ⁻¹' {0} := by
        ext ω
        exact ae_leMul_iff_leSet hA ω ⟨c, hc'⟩
      rw [h1]
      exact (Measure.measurable_coe (measurable_snd (measurableSet_leSet _).compl)).comp hm (measurableSet_singleton 0)
    classical
    have h2 : (fun ω => ⨅ (_ : 0 < c) (_ : ∀ᵐ p ∂A.law ω, LeMul c p), ENNReal.ofReal c) =
        fun ω => if ω ∈ {ω | ∀ᵐ p ∂A.law ω, LeMul c p} then ENNReal.ofReal c else ∞ := funext fun ω => by
      rw [iInf_pos hc]
      split_ifs with h
      · exact iInf_pos h
      · exact iInf_neg h
    rw [h2]
    exact Measurable.ite hs measurable_const measurable_const
  · simp only [hc, iInf_false]; exact measurable_const

theorem measurable_toPos : Measurable toPos := by
  refine (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))).measurable_comp_iff.1 ?_
  have h : (Subtype.val ∘ toPos : ℝ → ℝ) = fun x => if x ∈ Ioi (0 : ℝ) then x else 1 := funext fun x => by
    by_cases hx : 0 < x
    · rw [ite_eq_left (show x ∈ Ioi (0 : ℝ) from hx)]; exact coe_toPos hx
    · rw [ite_eq_right (show x ∉ Ioi (0 : ℝ) from hx), Function.comp_apply, toPos, dite_eq_right hx]; rfl
  exact h ▸ Measurable.ite measurableSet_Ioi measurable_id measurable_const

omit [NeZero d] in
theorem measurable_map_scE [MeasurableSpace O] {κ : O → Measure (Triple d)} (hκ : Measurable κ) [∀ ω, IsProbabilityMeasure (κ ω)]
    {c : O → PosReal} (hc : Measurable c) : Measurable fun ω => (κ ω).map (scE d (c ω)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let k : Kernel O (Triple d) := ⟨κ, hκ⟩
  have : IsMarkovKernel k := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (κ ω))⟩
  have h1 : Measurable fun q : O × Triple d => (q.2.1, q.2.2.1, smulMet (c q.1) q.2.2.2) := by
    refine (measurable_fst.comp measurable_snd).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk ?_)
    exact measurable_smulMet.comp ((hc.comp measurable_fst).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have h2 := Kernel.measurable_kernel_prodMk_left (κ := k) (h1 hs)
  have h3 : (fun ω => (κ ω).map (scE d (c ω)) s) = fun ω => k ω (Prod.mk ω ⁻¹' ((fun q : O × Triple d =>
      (q.2.1, q.2.2.1, smulMet (c q.1) q.2.2.2)) ⁻¹' s)) := funext fun ω => (scE d (c ω)).map_apply s
  rw [h3]; exact h2

/-! ### The relation for `C_*` -/

/-- The random variable in (S3). -/
def zoomX (ξ : ℝ) (k k' : PosReal) (H : Space d → Triple d → ℝ) (z : Space d) (j : ℕ) (p : Triple d) :
    LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) :=
  (zoomNoise z j p.1, zoomMet ξ k (fun x => H x p) z j p.2.1, zoomMet ξ k' (fun x => H x p) z j p.2.2)

omit [NeZero d] in
theorem measurable_low : Measurable fun p : Triple d => (lowNoise p.1, p.2) :=
  have h : Measurable (lowNoise : Noise d → LowNoise d) := measurable_pi_iff.2 fun v => measurable_pi_apply (v : WhiteNoiseIndex d)
  (h.comp measurable_fst).prodMk measurable_snd

omit [NeZero d] in
/-- `Measure.map` of a function which is not almost everywhere measurable is a Dirac mass. So a function is almost everywhere measurable if its image measure has no atoms in this sense. -/
theorem aemeasurable_of_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω} (hμ : μ ≠ 0) {X : Ω → β}
    (h : ∀ b : β, ∃ s, MeasurableSet s ∧ b ∈ s ∧ μ.map X s = 0) : AEMeasurable X μ := by
  by_contra hX
  have h1 := Measure.map_of_not_aemeasurable_of_ne_zero hX hμ
  obtain ⟨s, -, hbs, hs0⟩ := h (@Classical.ofNonempty β (by by_contra hn; rw [not_nonempty_iff] at hn; exact hX (measurable_of_empty_codomain X).aemeasurable))
  rw [h1, Measure.dirac_apply_of_mem hbs] at hs0
  exact one_ne_zero hs0

omit [NeZero d] in
/-- A vector `u ≠ 0` with support in `{0 < u ≤ 1}`. -/
theorem exists_low_ne_zero (d : ℕ) : ∃ u : WhiteNoiseIndex d, u ∈ supportedNoiseVectors (d := d) (Ioc (0 : ℝ) 1 ×ˢ univ) ∧ u ≠ 0 := by
  let s : Set (ℝ × Space d) := Ioc (0 : ℝ) 1 ×ˢ Metric.ball 0 1
  have hs : MeasurableSet s := measurableSet_Ioc.prod measurableSet_ball
  have hv : volume s = volume (Ioc (0 : ℝ) 1) * volume (Metric.ball (0 : Space d) 1) := Measure.prod_prod _ _
  have h1 : volume s ≠ ∞ := by rw [hv]; exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have h0 : volume s ≠ 0 := by rw [hv]; exact mul_ne_zero (by simp) (Metric.measure_ball_pos _ _ one_pos).ne'
  refine ⟨indicatorConstLp 2 hs h1 (1 : ℝ), ?_, fun h => ?_⟩
  · filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hs) (hμs := h1) (c := (1 : ℝ))] with p hp hn
    exact hp fun hps => hn ⟨hps.1, mem_univ _⟩
  · have h2 := norm_indicatorConstLp (p := 2) (hs := hs) (hμs := h1) (c := (1 : ℝ)) two_ne_zero ENNReal.ofNat_ne_top
    rw [h, norm_zero, norm_one, one_mul] at h2
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos h0 h1) _).ne h2

omit [NeZero d] in
theorem noAtom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {u : WhiteNoiseIndex d} (hu : u ≠ 0) (r : ℝ) : P {p | W u p = r} = 0 := by
  have h1 := hW.hasLaw (ι := Unit) (fun _ => u) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, one_smul] at h1
  have h2 : (P.map (W u)) {r} = 0 := by
    rw [h1.map_eq]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := (‖u‖ ^ 2).toNNReal) (by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; exact pow_pos (norm_pos_iff.2 hu) 2)
    exact measure_singleton r
  rwa [Measure.map_apply (hW.measurable u) (measurableSet_singleton r)] at h2

theorem aemeasurable_zoomX {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (j : ℕ) {z : Space d}
    (hz : IsDyadic z) : AEMeasurable (zoomX ξ (A.kD j ω) (A.kE j ω) (V.1.H 0 j) z j) (A.law ω) := by
  have h : (A.law ω).map (zoomX ξ (A.kD j ω) (A.kE j ω) (V.1.H 0 j) z j) = _ := (hA.scaling ω V j z hz).2
  have := hA.isProbabilityMeasure ω
  obtain ⟨u, hu, hu0⟩ := exists_low_ne_zero d
  have hm : Measurable fun q : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) => q.1 ⟨u, hu⟩ :=
    (measurable_pi_apply _).comp measurable_fst
  refine aemeasurable_of_map (IsProbabilityMeasure.ne_zero _) fun b => ⟨_, hm (measurableSet_singleton (b.1 ⟨u, hu⟩)), rfl, ?_⟩
  rw [h, Measure.map_apply measurable_low (hm (measurableSet_singleton _))]
  exact noAtom (hA.noise (A.shift^[j] ω)) hu0 _

omit [NeZero d] in
theorem isDyadic_zero : IsDyadic (0 : Space d) := ⟨0, 0, by ext i; simp [HigherDimLFPP.DGZ.latPt_apply]⟩

theorem ae_leMul_shift {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (j : ℕ) (c : PosReal) :
    (∀ᵐ p ∂A.law ω, LeMul ((c * (A.kE j ω * (A.kD j ω)⁻¹) : PosReal) : ℝ) p) ↔ ∀ᵐ p ∂A.law (A.shift^[j] ω), LeMul c p := by
  obtain ⟨V⟩ := hA.nonempty_field ω
  have h : (A.law ω).map (zoomX ξ (A.kD j ω) (A.kE j ω) (V.1.H 0 j) 0 j) = _ := (hA.scaling ω V j 0 isDyadic_zero).2
  have hs : MeasurableSet {q : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) | q.2 ∈ leSet d c} :=
    measurable_snd (measurableSet_leSet c)
  have h1 := ae_map_iff (aemeasurable_zoomX hA ω V j isDyadic_zero) hs
  rw [h, ae_map_iff measurable_low.aemeasurable hs] at h1
  rw [ae_leMul_iff_leSet hA (A.shift^[j] ω)]
  refine Iff.trans ?_ h1.symm
  refine eventually_congr ?_
  filter_upwards [hA.regular ω] with p hp
  have hf : Continuous fun x => V.1.H 0 j x p := V.1.continuous_H (Nat.cast_nonneg j) p
  refine (zoomMet_le_mul_iff ξ _ _ c hf 0 j hp.1 hp.2).symm.trans ?_
  exact (mem_leSet_iff (zoomMet_isLocallyRegular ξ _ hf 0 j hp.1) (zoomMet_isLocallyRegular ξ _ hf 0 j hp.2)).symm

/-- `C_*(ω)^{-1} κ'_j(ω) κ_j(ω)^{-1} = C_*(θ^j ω)^{-1}`. -/
theorem cst_shift {A : ScaleData d O} (hA : IsScaleFamily K ξ A) {C₁ : ℝ} (hC₁ : 0 < C₁) {ω : O} {j : ℕ}
    (h : A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁))
    (h' : A.Cstar (A.shift^[j] ω) ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) :
    (cst A ω)⁻¹ * (A.kD j ω)⁻¹ = (cst A (A.shift^[j] ω))⁻¹ * (A.kE j ω)⁻¹ := by
  have key : ∀ c : PosReal, cst A ω ≤ c * (A.kE j ω * (A.kD j ω)⁻¹) ↔ cst A (A.shift^[j] ω) ≤ c := fun c =>
    (ae_leMul_iff hC₁ h _).symm.trans ((ae_leMul_shift hA ω j c).trans (ae_leMul_iff hC₁ h' c))
  have h1 : cst A ω = cst A (A.shift^[j] ω) * (A.kE j ω * (A.kD j ω)⁻¹) := by
    refine le_antisymm ((key _).2 le_rfl) ?_
    have h2 := (key (cst A ω * (A.kE j ω * (A.kD j ω)⁻¹)⁻¹)).1 (by rw [inv_mul_cancel_right])
    have h3 := mul_le_mul_left h2 (A.kE j ω * (A.kD j ω)⁻¹)
    rwa [inv_mul_cancel_right] at h3
  rw [h1, mul_inv, mul_inv, inv_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]

end NonposCharge.Proofs.Nor
