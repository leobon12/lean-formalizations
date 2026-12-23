import NonposCharge.Defs.S15
import NonposCharge.Proofs.S10NorA

/-!
# Lemma 15.9 (`lem:scalar`): scalar multiples

(a) `weyl_scale`; (b) `IsStrongExpMetric.exists_scale`; (c) `tendstoInProb_scale_lsc`, `tendstoInProb_scale`.
For `lem:pin`: `scaleE c D` is `c D` in `LSC`, and `(c,D) ↦ c D` is continuous at every `(c₀,D₀)` with `c₀ > 0` (`continuousAt_scaleE`, `tendsto_scaleE`, `continuousOn_scaleE`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-! ### (a) Weights -/

theorem len_smulMet (c : PosReal) (D : ExtMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) :
    (smulMet c D).len P a b = ENNReal.ofReal c * D.len P a b := by
  change eVariationOn _ _ = _ * eVariationOn _ _
  simp only [eVariationOn, ENNReal.mul_iSup, Finset.mul_sum]
  exact iSup_congr fun p => Finset.sum_congr rfl fun i _ => smulMet_apply c D _ _

theorem curveArclengthClock_eq {X : Type*} [EMetricSpace X] (R : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hR : ContinuousOn R (Icc a b)) (hl : curveLength R a b ≠ ⊤) (t : ℝ) :
    curveArclengthClock R hab hR hl t = (curveLength R a (projIcc a b hab t)).toReal := by
  rw [← curveArclengthClock_on_interval R hab hR hl (projIcc a b hab t).2]
  change variationOnFromTo R (Icc a b) a _ = variationOnFromTo R (Icc a b) a _
  rw [projIcc_val]

/-- The arclength measure of `c D` is `c` times the one of `D`. -/
theorem arclengthMeasure_smulMet (c : PosReal) (D : ExtMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b)
    (hL : D.len P a b ≠ ∞) (hP' : (smulMet c D).IsCurve P a b) (hL' : (smulMet c D).len P a b ≠ ∞) :
    curveArclengthMeasure ((smulMet c D).pt ∘ P) hP'.1 hP'.2 hL' =
      (c : ℝ).toNNReal • curveArclengthMeasure (D.pt ∘ P) hP.1 hP.2 hL := by
  have key : curveArclengthClock ((smulMet c D).pt ∘ P) hP'.1 hP'.2 hL' =
      (c : ℝ).toNNReal • curveArclengthClock (D.pt ∘ P) hP.1 hP.2 hL := by
    refine StieltjesFunction.ext fun t => ?_
    have h2 : curveLength ((smulMet c D).pt ∘ P) a (projIcc a b hP.1 t) = ENNReal.ofReal c * curveLength (D.pt ∘ P) a (projIcc a b hP.1 t) :=
      len_smulMet c D P _ _
    refine (curveArclengthClock_eq _ hP'.1 hP'.2 hL' t).trans ?_
    rw [h2, ENNReal.toReal_mul]
    exact congrArg (((c : ℝ).toNNReal : ℝ) * ·) (curveArclengthClock_eq _ hP.1 hP.2 hL t).symm
  unfold curveArclengthMeasure
  rw [key, StieltjesFunction.measure_smul, Measure.restrict_smul]

theorem weyl_smulMet_le (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) (p : Space d × Space d) :
    weyl (smulMet c D) w p ≤ ENNReal.ofReal c * weyl D w p := by
  conv_rhs => unfold weyl
  simp only [ENNReal.mul_iInf_of_ne (Nor.ofReal_ne_zero c) ENNReal.ofReal_ne_top]
  refine le_iInf fun P => le_iInf fun a => le_iInf fun b => le_iInf fun hP => le_iInf fun hL => le_iInf fun ha => le_iInf fun hb => ?_
  have hP' : (smulMet c D).IsCurve P a b := ⟨hP.1, (Nor.continuous_to_smulMet c D).comp_continuousOn hP.2⟩
  have hL' : (smulMet c D).len P a b ≠ ∞ := by rw [len_smulMet]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL
  have h := weyl_le (smulMet c D) w hP' hL'
  rw [ha, hb] at h
  refine h.trans (le_of_eq ?_)
  rw [arcIntegral, arcIntegral, arclengthMeasure_smulMet c D hP hL hP' hL', lintegral_smul_measure]
  rfl

theorem weyl_smulMet (c : PosReal) (D : ExtMetric (Space d)) (w : Space d → ℝ) (p : Space d × Space d) :
    weyl (smulMet c D) w p = ENNReal.ofReal c * weyl D w p := by
  refine le_antisymm (weyl_smulMet_le c D w p) ?_
  have h := mul_le_mul' (le_refl (ENNReal.ofReal c)) (weyl_smulMet_le c⁻¹ (smulMet c D) w p)
  rwa [Nor.smulMet_smulMet, inv_mul_cancel, Nor.smulMet_one, ← mul_assoc, ← Nor.ofReal_mul, mul_inv_cancel, Positive.val_one,
    ENNReal.ofReal_one, one_mul] at h

/-- **Lemma 15.9(a)**: `w · (cD) = c (w · D)`. -/
theorem weyl_scale {D E : ExtMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ p, E p = ENNReal.ofReal c * D p) (w : Space d → ℝ) (p : Space d × Space d) :
    weyl E w p = ENNReal.ofReal c * weyl D w p := by
  obtain rfl : E = smulMet ⟨c, hc⟩ D := ExtMetric.ext fun q => (h q).trans (smulMet_apply ⟨c, hc⟩ D q.1 q.2).symm
  exact weyl_smulMet ⟨c, hc⟩ D w p

/-! ### Multiplication by a scalar in `LSC` -/

/-- `c D` for `D ∈ LSC`; for `c ≤ 0` it is `0 · D = 0`. -/
def scaleE (c : ℝ) (D : LSC d) : LSC d :=
  ⟨fun p => ENNReal.ofReal c * D p,
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous D.2 fun _ _ h => mul_le_mul' le_rfl h⟩

@[simp] theorem scaleE_apply (c : ℝ) (D : LSC d) (p : Space d × Space d) : scaleE c D p = ENNReal.ofReal c * D p := rfl

/-- **Joint continuity** of `(c,D) ↦ c D` on `(0,∞) × LSC`. -/
theorem continuousAt_scaleE {c₀ : ℝ} (hc₀ : 0 < c₀) (D₀ : LSC d) :
    ContinuousAt (fun q : ℝ × LSC d => scaleE q.1 q.2) (c₀, D₀) := by
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  refine tendsto_nhds_iff_seq_tendsto.2 fun u hu => ?_
  have hc : Tendsto (fun n => ENNReal.ofReal (u n).1) atTop (𝓝 (ENNReal.ofReal c₀)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_fst.tendsto _).comp hu)
  obtain ⟨h1, h2⟩ := (lsc_tendsto_iff (fun n => (u n).2) D₀).1 ((continuous_snd.tendsto _).comp hu)
  refine (lsc_tendsto_iff _ _).2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · refine le_trans ?_ ENNReal.le_liminf_mul
    rw [hc.liminf_eq]
    exact mul_le_mul' le_rfl (h1 p q hp)
  · obtain ⟨p, hp, h⟩ := h2 q
    exact ⟨p, hp, ENNReal.Tendsto.mul hc (Or.inl (ENNReal.ofReal_pos.2 hc₀).ne') h (Or.inr ENNReal.ofReal_ne_top)⟩

theorem continuousOn_scaleE : ContinuousOn (fun q : ℝ × LSC d => scaleE q.1 q.2) (Ioi 0 ×ˢ univ) :=
  fun q hq => (continuousAt_scaleE hq.1 q.2).continuousWithinAt

theorem tendsto_scaleE {ι : Type*} {l : Filter ι} {c : ι → ℝ} {c₀ : ℝ} {D : ι → LSC d} {D₀ : LSC d} (hc₀ : 0 < c₀)
    (hc : Tendsto c l (𝓝 c₀)) (hD : Tendsto D l (𝓝 D₀)) : Tendsto (fun i => scaleE (c i) (D i)) l (𝓝 (scaleE c₀ D₀)) :=
  (continuousAt_scaleE hc₀ D₀).tendsto.comp (hc.prodMk_nhds hD)

/-! ### (b) Strong exponential metrics -/

/-- `c D` for an lsc extended metric `D` and `c > 0`. -/
def smulLSCMet (c : PosReal) (D : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨fun p => ENNReal.ofReal c * D p, by
    have h := (smulMet c D.toExtMetric).isExtMetric
    rwa [show (smulMet c D.toExtMetric).dist = fun p => ENNReal.ofReal c * D p from funext fun p => smulMet_apply c D.toExtMetric p.1 p.2] at h,
    (scaleE c D.toEpigraph).2⟩

theorem smulLSCMet_toExtMetric (c : PosReal) (D : LSCMetric (Space d)) : (smulLSCMet c D).toExtMetric = smulMet c D.toExtMetric :=
  ExtMetric.ext fun p => (smulMet_apply c D.toExtMetric p.1 p.2).symm

theorem continuous_smulLSCMet (c : PosReal) : Continuous (smulLSCMet (d := d) c) := by
  refine LSCMetric.isEmbedding_toEpigraph.continuous_iff.2 (continuous_iff_continuousAt.2 fun D => ?_)
  exact tendsto_scaleE c.2 tendsto_const_nhds (LSCMetric.isEmbedding_toEpigraph.continuous.tendsto D)

/-- Internal distances of `c D`, for all points and all sets. -/
theorem internalEDist_smulMet (c : PosReal) (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    internalEDist ((smulMet c D).pt '' U) ((smulMet c D).pt x) ((smulMet c D).pt y) =
      ENNReal.ofReal c * internalEDist (D.pt '' U) (D.pt x) (D.pt y) := by
  let e : D.Space ≃ (smulMet c D).Space := Equiv.refl (Space d)
  have h := internalEDist_image_of_edist_eq e (c := ENNReal.ofReal c) (Nor.ofReal_ne_zero c) ENNReal.ofReal_ne_top
    (fun a b => smulMet_apply c D a b) (D.pt '' U) (D.pt x) (D.pt y)
  rw [← image_comp] at h
  exact h

theorem isLength_smulMet {D : ExtMetric (Space d)} (hD : D.IsLength) (c : PosReal) : (smulMet c D).IsLength := fun x y => by
  have h := internalEDist_smulMet c D univ x y
  have h1 : ∀ D' : ExtMetric (Space d), D'.pt '' univ = univ := fun D' => image_univ_of_surjective fun z => ⟨z, rfl⟩
  rw [h1, h1, hD x y] at h
  exact h.trans (smulMet_apply c D x y).symm

/-- **Lemma 15.9(b)**: `η ↦ c D_η` is a strong exponential metric with the same parameters. -/
theorem IsStrongExpMetric.exists_scale {ξ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongExpMetric ξ q D) {c : ℝ} (hc : 0 < c) :
    ∃ E : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ q E ∧ ∀ g p, E g p = ENNReal.ofReal c * D g p := by
  let k : PosReal := ⟨c, hc⟩
  refine ⟨fun g => smulLSCMet k (D g), ⟨(continuous_smulLSCMet k).measurable.comp hD.measurable, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro Ω _ P _ η hη
    filter_upwards [hD.length P η hη] with ω h
    rw [smulLSCMet_toExtMetric]
    exact isLength_smulMet h k
  · intro Ω _ P _ η hη U
    obtain ⟨F, hF, h⟩ := hD.locality P η hη U
    refine ⟨fun g p => ENNReal.ofReal c * F g p, measurable_pi_iff.2 fun p => (measurable_pi_iff.1 hF p).const_mul _, ?_⟩
    filter_upwards [h] with ω h p
    rw [smulLSCMet_toExtMetric, ← h p]
    exact internalEDist_smulMet k _ _ _ _
  · intro Ω _ P _ η hη
    filter_upwards [hD.weyl P η hη] with ω h f x y
    rw [smulLSCMet_toExtMetric, weyl_smulMet, ← h f x y]
    rfl
  · intro Ω _ P _ η hη r hr z
    filter_upwards [hD.covariance P η hη r hr z] with ω h u v
    exact congrArg (ENNReal.ofReal c * ·) (h u v)
  · intro Ω _ P _ η hη U hU z₁ z₂ r₁ r₂ h₁ h₂ hs₁ hs₂ hdisj
    filter_upwards [hD.ball_finite P η hη U hU z₁ z₂ r₁ r₂ h₁ h₂ hs₁ hs₂ hdisj] with ω h
    simp only [iInf_lt_iff] at h ⊢
    obtain ⟨x, hx, y, hy, h⟩ := h
    refine ⟨x, hx, y, hy, ?_⟩
    rw [smulLSCMet_toExtMetric, internalEDist_smulMet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-! ### (c) Convergence in probability -/

/-- Convergence in probability is stable under maps `F (c_i) (·)` with `c_i → c₀` deterministic, if `F` is continuous at all points of `{c₀} × E`, `E` compact. Any filter; the `X_i` need not be measurable. -/
theorem tendstoInProb_map_param {ι Ω T E E' : Type*} [TopologicalSpace T] [TopologicalSpace E] [CompactSpace E] [TopologicalSpace E'] [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {X : ι → Ω → E} {X₀ : Ω → E} (h : TendstoInProb P X l X₀) {F : T → E → E'} {c : ι → T} {c₀ : T}
    (hF : ∀ e, ContinuousAt (fun q : T × E => F q.1 q.2) (c₀, e)) (hc : Tendsto c l (𝓝 c₀)) {Y : ι → Ω → E'} {Y₀ : Ω → E'}
    (hY : ∀ i ω, Y i ω = F (c i) (X i ω)) (hY₀ : ∀ᵐ ω ∂P, Y₀ ω = F c₀ (X₀ ω)) : TendstoInProb P Y l Y₀ := by
  intro U hU hdiag
  let G : T × (E × E) → E' × E' := fun q => (F q.1 q.2.1, F c₀ q.2.2)
  have hG : ∀ e : E, ContinuousAt G (c₀, (e, e)) := fun e => by
    refine ContinuousAt.prodMk ?_ ?_
    · exact ContinuousAt.comp (f := fun q : T × (E × E) => (q.1, q.2.1)) (x := (c₀, (e, e))) (hF e) (by fun_prop)
    · exact ContinuousAt.comp (f := fun q : T × (E × E) => (c₀, q.2.2)) (x := (c₀, (e, e))) (hF e) (by fun_prop)
  -- tube lemma on the compact diagonal
  have hW : ({c₀} : Set T) ×ˢ (diagonal E) ⊆ interior (G ⁻¹' U) := by
    rintro ⟨a, x, y⟩ ⟨ha, hxy⟩
    obtain rfl : a = c₀ := ha
    obtain rfl : x = y := hxy
    exact mem_interior_iff_mem_nhds.2 ((hG x).preimage_mem_nhds (hU.mem_nhds (hdiag _)))
  obtain ⟨A, V, hA, hV, hA1, hV1, hAV⟩ := generalized_tube_lemma isCompact_singleton isCompact_diagonal isOpen_interior hW
  have h1 := h V hV fun e => hV1 (mem_diagonal e)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc (hA.mem_nhds (hA1 rfl))] with i hi
  refine measure_mono_ae ?_
  filter_upwards [hY₀] with ω hω hn hmem
  refine hn ?_
  have h2 := interior_subset (hAV (mk_mem_prod hi hmem))
  simpa only [G, mem_preimage, ← hY, ← hω] using h2

/-- **Lemma 15.9(c)** in `LSC`. -/
theorem tendstoInProb_scale_lsc {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι} {X Y : ι → Ω → LSC d} {X₀ Y₀ : Ω → LSC d} (h : TendstoInProb P X l X₀)
    {c : ι → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : Tendsto c l (𝓝 c₀)) (hY : ∀ i ω p, Y i ω p = ENNReal.ofReal (c i) * X i ω p)
    (hY₀ : ∀ᵐ ω ∂P, ∀ p, Y₀ ω p = ENNReal.ofReal c₀ * X₀ ω p) : TendstoInProb P Y l Y₀ := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  exact tendstoInProb_map_param h (F := scaleE) (continuousAt_scaleE hc₀) hc (fun i ω => Appendix.EpigraphFun.ext (hY i ω))
    (hY₀.mono fun ω hω => Appendix.EpigraphFun.ext hω)

/-- **Lemma 15.9(c)** in `[0,∞]`. -/
theorem tendstoInProb_scale {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι} {X Y : ι → Ω → ℝ≥0∞} {X₀ Y₀ : Ω → ℝ≥0∞} (h : TendstoInProb P X l X₀)
    {c : ι → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : Tendsto c l (𝓝 c₀)) (hY : ∀ i ω, Y i ω = ENNReal.ofReal (c i) * X i ω)
    (hY₀ : ∀ᵐ ω ∂P, Y₀ ω = ENNReal.ofReal c₀ * X₀ ω) : TendstoInProb P Y l Y₀ :=
  tendstoInProb_map_param h (F := fun a x => ENNReal.ofReal a * x) (fun _ => ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.comp continuousAt_fst)
    (Or.inl (ENNReal.ofReal_pos.2 hc₀).ne') continuousAt_snd (Or.inr ENNReal.ofReal_ne_top)) hc hY hY₀

end NonposCharge.Proofs
