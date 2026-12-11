import GMCTilings.Cone.Measurable

/-!
# The Palm law (2.2): Lemma 2.K and Lemma T2C.2

`RecordLaw P κ` lists what the record calculus uses of the law `P` of `S`: it is a probability law on paths with `S_0 = 0`, its increments
are stationary, its paths are sublinear, `S_t` is integrable and centred, and the drawdown `D_0` is integrable. From these:
`E ν((s,t]) = κ (t - s)`, the formula (2.2) defines a probability law, and (2C.a) holds for every Borel window (by uniqueness of Haar measure).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

/-- The drawdown `D_t = X_t - I_t = X_t + J_t`. -/
noncomputable def drawdown (κ : ℝ) (S : C(ℝ, ℝ)) (t : ℝ) : ℝ := drift κ S t + recordLevel κ S t

theorem drawdown_nonneg {κ : ℝ} {S : C(ℝ, ℝ)} (hκ : 0 < κ) (hS : IsSublinear S) (t : ℝ) : 0 ≤ drawdown κ S t := by
  have := neg_drift_le_recordLevel hκ hS (le_refl t)
  unfold drawdown
  linarith

/-- Lemma 2.J(a): `D_t(θ_r ω) = D_{t+r}(ω)`. -/
theorem drawdown_pathShift {κ : ℝ} {S : C(ℝ, ℝ)} (hκ : 0 < κ) (hS : IsSublinear S) (r u : ℝ) :
    drawdown κ (pathShift r S) u = drawdown κ S (r + u) := by
  unfold drawdown
  rw [drift_pathShift, recordLevel_pathShift hκ hS]
  ring

theorem measurable_drawdown (κ t : ℝ) : Measurable fun S : C(ℝ, ℝ) => drawdown κ S t :=
  ((measurable_eval_real t).sub measurable_const).add (measurable_recordLevel κ t)

/-- What the record calculus uses of the law `P` of `S`. -/
structure RecordLaw (P : Measure C(ℝ, ℝ)) (κ : ℝ) : Prop where
  pos : 0 < κ
  prob : IsProbabilityMeasure P
  zero : ∀ᵐ S ∂P, S 0 = 0
  shift : ∀ t, P.map (pathShift t) = P
  sublinear : ∀ᵐ S ∂P, IsSublinear S
  integrable_eval : ∀ t, Integrable (fun S : C(ℝ, ℝ) => S t) P
  mean_zero : ∀ t, ∫ S, S t ∂P = 0
  integrable_drawdown : Integrable (fun S => drawdown κ S 0) P

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

/-- Lemma 2.K: `(D_t)` is stationary. -/
theorem integrable_drawdown_at (hP : RecordLaw P κ) (t : ℝ) : Integrable (fun S => drawdown κ S t) P := by
  have h : Integrable (fun S => drawdown κ S 0) (P.map (pathShift t)) := by
    rw [hP.shift t]; exact hP.integrable_drawdown
  have h' := (integrable_map_measure h.aestronglyMeasurable (measurable_pathShift t).aemeasurable).1 h
  refine h'.congr ?_
  filter_upwards [hP.sublinear] with S hS
  simp [drawdown_pathShift hP.pos hS]

theorem integral_drawdown_at (hP : RecordLaw P κ) (t : ℝ) :
    ∫ S, drawdown κ S t ∂P = ∫ S, drawdown κ S 0 ∂P := by
  have h1 : ∫ S, drawdown κ S 0 ∂(P.map (pathShift t)) = ∫ S, drawdown κ (pathShift t S) 0 ∂P :=
    integral_map (measurable_pathShift t).aemeasurable (measurable_drawdown κ 0).aestronglyMeasurable
  rw [hP.shift t] at h1
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hP.sublinear] with S hS
  simp [drawdown_pathShift hP.pos hS]

theorem integrable_recordLevel (hP : RecordLaw P κ) (t : ℝ) : Integrable (fun S => recordLevel κ S t) P := by
  have := hP.prob
  have h := (hP.integrable_drawdown_at t).sub ((hP.integrable_eval t).sub (integrable_const (κ * t)))
  refine h.congr (ae_of_all _ fun S => ?_)
  simp only [Pi.sub_apply, drawdown, drift]
  ring

theorem integral_recordLevel (hP : RecordLaw P κ) (t : ℝ) :
    ∫ S, recordLevel κ S t ∂P = ∫ S, drawdown κ S 0 ∂P + κ * t := by
  have := hP.prob
  have h1 : ∀ S : C(ℝ, ℝ), recordLevel κ S t = drawdown κ S t - (S t - κ * t) := fun S => by
    simp only [drawdown, drift]; ring
  simp_rw [h1]
  have hi2 : Integrable (fun S : C(ℝ, ℝ) => S t - κ * t) P := (hP.integrable_eval t).sub (integrable_const _)
  rw [integral_sub (hP.integrable_drawdown_at t) hi2,
    integral_sub (hP.integrable_eval t) (integrable_const _), hP.mean_zero t, hP.integral_drawdown_at t]
  simp

/-- Lemma 2.K: `E ν((s,t]) = κ (t - s)`, for real `s ≤ t`. -/
theorem lintegral_recordMeasure_Ioc (hP : RecordLaw P κ) {s t : ℝ} (hst : s ≤ t) :
    ∫⁻ S, recordMeasure κ S (Ioc s t) ∂P = ENNReal.ofReal (κ * (t - s)) := by
  have hae : ∀ᵐ S ∂P, recordMeasure κ S (Ioc s t) = ENNReal.ofReal (recordLevel κ S t - recordLevel κ S s) := by
    filter_upwards [hP.sublinear] with S hS
    exact recordMeasure_Ioc hP.pos hS s t
  have hi : Integrable (fun S => recordLevel κ S t - recordLevel κ S s) P :=
    (hP.integrable_recordLevel t).sub (hP.integrable_recordLevel s)
  have hnn : 0 ≤ᵐ[P] fun S => recordLevel κ S t - recordLevel κ S s := by
    filter_upwards [hP.sublinear] with S hS
    have := monotone_recordLevel hP.pos hS hst
    simp only [Pi.zero_apply]
    linarith
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hi hnn,
    integral_sub (hP.integrable_recordLevel t) (hP.integrable_recordLevel s), hP.integral_recordLevel,
    hP.integral_recordLevel]
  congr 1
  ring

end RecordLaw

theorem isLocallyFinite_smul_volume {c : ℝ≥0∞} (hc : c ≠ ⊤) : IsLocallyFiniteMeasure (c • (volume : Measure ℝ)) := by
  refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) ENNReal.ofReal_lt_top

/-- The Borel measure `A ↦ E ∫_A 1_B(θ_t S) ν(dt)` of (2C.a). -/
noncomputable def palmIntensity (P : Measure C(ℝ, ℝ)) (κ : ℝ) (B : Set C(ℝ, ℝ)) : Measure ℝ :=
  (((volume : Measure ℝ).prod P).restrict (recenterM κ ⁻¹' B)).map (fpM κ)

theorem palmIntensity_apply {P : Measure C(ℝ, ℝ)} [SFinite P] {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} {B : Set C(ℝ, ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : palmIntensity P κ B A = ∫⁻ S, palmMass κ A B S ∂P := by
  rw [palmIntensity, Measure.map_apply (measurable_fpM hκ) hA, Measure.restrict_apply (measurable_fpM hκ hA),
    Measure.prod_apply_symm ((measurable_fpM hκ hA).inter (measurable_recenterM hκ hB))]
  rfl

theorem palmMass_pathShift {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) {A : Set ℝ} {B : Set C(ℝ, ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (r : ℝ) :
    palmMass κ A B (pathShift r S) = palmMass κ ((fun t => t - r) ⁻¹' A) B S := by
  have hmA : MeasurableSet ((fun t : ℝ => t - r) ⁻¹' A) := (measurable_sub_const r) hA
  have hm : MeasurableSet (A ∩ (fun t => pathShift t (pathShift r S)) ⁻¹' B) :=
    hA.inter ((continuous_pathShift_time _).measurable hB)
  rw [palmMass_eq hκ (hS.pathShift r) hA hB, palmMass_eq hκ hS hmA hB, recordMeasure_pathShift hκ hS r,
    Measure.map_apply (measurable_sub_const r) hm]
  congr 1
  ext t
  simp [pathShift_pathShift]

theorem palmMass_mono {κ : ℝ} {A : Set ℝ} {B B' : Set C(ℝ, ℝ)} (h : B ⊆ B') (S : C(ℝ, ℝ)) :
    palmMass κ A B S ≤ palmMass κ A B' S :=
  measure_mono fun _ hy => ⟨hy.1, h hy.2⟩

theorem palmMass_univ {κ : ℝ} (hκ : 0 < κ) {A : Set ℝ} {S : C(ℝ, ℝ)} (hS : IsSublinear S) (hA : MeasurableSet A) :
    palmMass κ A univ S = recordMeasure κ S A := by
  rw [palmMass_eq hκ hS hA MeasurableSet.univ]
  simp

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

theorem lintegral_palmMass_Ioc_univ (hP : RecordLaw P κ) {s t : ℝ} (hst : s ≤ t) :
    ∫⁻ S, palmMass κ (Ioc s t) univ S ∂P = ENNReal.ofReal (κ * (t - s)) := by
  rw [← hP.lintegral_recordMeasure_Ioc hst]
  refine lintegral_congr_ae ?_
  filter_upwards [hP.sublinear] with S hS
  exact palmMass_univ hP.pos hS measurableSet_Ioc

/-- `A ↦ E ν(A)` is `κ` times Lebesgue measure. -/
theorem palmIntensity_univ (hP : RecordLaw P κ) : palmIntensity P κ univ = ENNReal.ofReal κ • (volume : Measure ℝ) := by
  have := hP.prob
  have hfin : IsLocallyFiniteMeasure (ENNReal.ofReal κ • (volume : Measure ℝ)) :=
    isLocallyFinite_smul_volume ENNReal.ofReal_ne_top
  symm
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [palmIntensity_apply hP.pos measurableSet_Ioc MeasurableSet.univ, hP.lintegral_palmMass_Ioc_univ hab.le,
    Measure.smul_apply, smul_eq_mul, Real.volume_Ioc, ENNReal.ofReal_mul hP.pos.le]

theorem palmIntensity_le (hP : RecordLaw P κ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    palmIntensity P κ B ≤ ENNReal.ofReal κ • (volume : Measure ℝ) := by
  have := hP.prob
  rw [← hP.palmIntensity_univ, Measure.le_iff]
  intro A hA
  rw [palmIntensity_apply hP.pos hA hB, palmIntensity_apply hP.pos hA MeasurableSet.univ]
  exact lintegral_mono fun S => palmMass_mono (subset_univ _) S

/-- Translation invariance of the intensity (the proof of T2C.2(b)). -/
theorem isAddLeftInvariant_palmIntensity (hP : RecordLaw P κ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    (palmIntensity P κ B).IsAddLeftInvariant := by
  have := hP.prob
  refine ⟨fun g => Measure.ext fun A hA => ?_⟩
  have hmA : MeasurableSet ((fun t : ℝ => g + t) ⁻¹' A) := (measurable_const_add g) hA
  rw [Measure.map_apply (measurable_const_add g) hA, palmIntensity_apply hP.pos hmA hB,
    palmIntensity_apply hP.pos hA hB]
  have hset : (fun t : ℝ => g + t) ⁻¹' A = (fun t => t - (-g)) ⁻¹' A := by
    ext t; simp [add_comm]
  calc ∫⁻ S, palmMass κ ((fun t : ℝ => g + t) ⁻¹' A) B S ∂P
      = ∫⁻ S, palmMass κ A B (pathShift (-g) S) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hP.sublinear] with S hS
        rw [palmMass_pathShift hP.pos hS hA hB, hset]
    _ = ∫⁻ S, palmMass κ A B S ∂(P.map (pathShift (-g))) :=
        (lintegral_map (measurable_palmMass hP.pos hA hB) (measurable_pathShift _)).symm
    _ = _ := by rw [hP.shift]

/-- `palmIntensity` is a multiple of Lebesgue measure, with factor its mass on `(0,1]`. -/
theorem palmIntensity_eq (hP : RecordLaw P κ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    palmIntensity P κ B = palmIntensity P κ B (Ioc 0 1) • (volume : Measure ℝ) := by
  have := hP.prob
  have hinv := hP.isAddLeftInvariant_palmIntensity hB
  have hle := hP.palmIntensity_le hB
  have hcomp : IsFiniteMeasureOnCompacts (palmIntensity P κ B) := ⟨fun K hK => by
    refine (hle K).trans_lt ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  have hfin : IsLocallyFiniteMeasure (palmIntensity P κ B) := by
    refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    exact (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)
  set c := Measure.addHaarScalarFactor (palmIntensity P κ B) (volume : Measure ℝ) with hc
  have hHaar : ∀ s : Set ℝ, IsCompact (closure s) → palmIntensity P κ B s = c • volume s := fun s hs =>
    Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure _ _ hs
  have h01 : palmIntensity P κ B (Ioc 0 1) = (c : ℝ≥0∞) := by
    rw [hHaar _ (by rw [closure_Ioc (by norm_num)]; exact isCompact_Icc), Real.volume_Ioc]
    simp [ENNReal.smul_def]
  have hfin2 : IsLocallyFiniteMeasure ((palmIntensity P κ B (Ioc 0 1)) • (volume : Measure ℝ)) := by
    rw [h01]
    exact isLocallyFinite_smul_volume ENNReal.coe_ne_top
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  rw [hHaar _ (by rw [closure_Ioc hab.ne]; exact isCompact_Icc), Measure.smul_apply, h01]
  simp [ENNReal.smul_def]

/-- (2C.a), for every Borel window: `E ∫_A 1_B(θ_t S) ν(dt) = κ |A| P^rec(B)`. -/
theorem lintegral_palmMass (hP : RecordLaw P κ) {A : Set ℝ} {B : Set C(ℝ, ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ S, palmMass κ A B S ∂P = ENNReal.ofReal κ * palmLaw P κ B * volume A := by
  have := hP.prob
  have hκ : ENNReal.ofReal κ ≠ 0 := by simpa using hP.pos
  have h1 := hP.palmIntensity_eq hB
  rw [← palmIntensity_apply hP.pos hA hB, h1, palmLaw_apply hP.pos hP.sublinear hB,
    ← palmIntensity_apply hP.pos measurableSet_Ioc hB, ← mul_assoc, ENNReal.mul_inv_cancel hκ ENNReal.ofReal_ne_top,
    one_mul, Measure.smul_apply, smul_eq_mul, palmIntensity_apply hP.pos measurableSet_Ioc hB,
    ← palmIntensity_apply hP.pos measurableSet_Ioc hB]

/-- T2C.2(a), Lemma 2.K: (2.2) is a probability law. -/
theorem isProbabilityMeasure_palmLaw (hP : RecordLaw P κ) : IsProbabilityMeasure (palmLaw P κ) := by
  have := hP.prob
  refine ⟨?_⟩
  rw [palmLaw_apply hP.pos hP.sublinear MeasurableSet.univ, hP.lintegral_palmMass_Ioc_univ zero_le_one]
  have hκ : ENNReal.ofReal κ ≠ 0 := by simpa using hP.pos
  simp only [sub_zero, mul_one]
  exact ENNReal.inv_mul_cancel hκ ENNReal.ofReal_ne_top

end RecordLaw

/-- Lemma 2.J(c), for functions: `∫_A G dν = ∫_{σ⁻¹ A} G(σ_y) dy`. -/
theorem lintegral_recordMeasure {κ : ℝ} (hκ : 0 < κ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ t in A, G t ∂recordMeasure κ S = ∫⁻ y in firstPassage κ S ⁻¹' A, G (firstPassage κ S y) := by
  rw [recordMeasure_eq_map hκ hS, setLIntegral_map hA hG (measurable_firstPassage_level hκ hS)]

/-- (2.2) for functions: `E F(S⋆) = κ⁻¹ E ∫_{(0,1]} F(θ_t S) ν(dt)`. This is the path-level Palm transfer that T2C.7 uses. -/
theorem lintegral_palmLaw {κ : ℝ} (hκ : 0 < κ) {P : Measure C(ℝ, ℝ)} (hP : ∀ᵐ S ∂P, IsSublinear S) {F : C(ℝ, ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ S, F S ∂palmLaw P κ =
      (ENNReal.ofReal κ)⁻¹ * ∫⁻ S, ∫⁻ t in Ioc 0 1, F (pathShift t S) ∂recordMeasure κ S ∂P := by
  rw [palmLaw, lintegral_smul_measure, Measure.lintegral_bind (aemeasurable_recKernel hκ hP) hF.aemeasurable, smul_eq_mul]
  congr 1
  refine lintegral_congr fun S => ?_
  rw [recKernel, lintegral_map hF (continuous_pathShift_time S).measurable]

end Cone
end GMCTilings
