import StrongConfluence.NoiPair

/-!
# The noise set-up: the shift of the noise by `u ∈ L²` with bounded support, scales in `[a,b] ⊆ (0,∞)`

* `fTest`: `f_u = bump K (Ioi 0) u` is in `C_c^∞(ℝ^d)`; `contDiff_bump_below`: so is the change of `X_r` (smooth)
* `shift_field`: `h` changes by `f_u - const`; `shift_pinned`: the `ρ`-pinned field by `f_u - (f_u,ρ)`
* `shift_X`, `shift_H`: the changes of `X_r` and `H_r`
* `bump_below_eq_zero`: the change of `X_r` is `0` AT `x` if `u = 0` on `{(t,y) : 0 < t < r, |x-y| ≤ ct}`; `bump_below_eq_zero_of_region`: at all points of `F` if `u = 0` on `region c F r`
* `IsShift.ae`: what holds almost surely, holds almost surely after the shift; `IsShift.ac'`: the converse
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP (scaleKernel bandVec bandKernel coeFn_bandVec ae_fst_ne)
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ} {K : NoiseKernel d} {u : WhiteNoiseIndex d} {a b R r c : ℝ}

/-! ### The functions `bump` -/

theorem IsBoxed.mono (h : IsBoxed u a b R) {a' b' R' : ℝ} (h0 : 0 < a') (ha : a' ≤ a) (hb : b ≤ b') (hR : R ≤ R') : IsBoxed u a' b' R' :=
  ⟨h0, h.supp.mono fun _ hp hn => hp fun h1 => hn ⟨⟨ha.trans h1.1.1, h1.1.2.trans hb⟩, h1.2.trans hR⟩⟩

theorem bump_eq (K : NoiseKernel d) {I : Set ℝ} (hI : MeasurableSet I) (u : WhiteNoiseIndex d) (x : Space d) :
    bump K I u x = ∫ p : ℝ × Space d, I.indicator (fun t => scaleKernel K.1 t (x - p.2)) p.1 * u p := by
  rw [bump, ← integral_indicator (hI.prod MeasurableSet.univ)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases h : p.1 ∈ I <;> simp [indicator, h]

theorem inner_eq_integral (f g : WhiteNoiseIndex d) : ⟪f, g⟫ = ∫ p, f p * g p := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)

theorem inner_bandVec_eq_bump (K : NoiseKernel d) {I : Set ℝ} (hI : MeasurableSet I) {a' b' : ℝ} (ha : 0 < a')
    (h : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), u p ≠ 0 → (p.1 ∈ Ioo a' b' ↔ p.1 ∈ I)) (x : Space d) : bump K I u x = ⟪bandVec K.1 a' b' x, u⟫ := by
  rw [bump_eq K hI, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [h, coeFn_bandVec K.2 ha b' x] with p h1 h2
  rw [h2, bandKernel]
  by_cases h0 : u p = 0
  · rw [h0, mul_zero, mul_zero]
  · by_cases h3 : p.1 ∈ I
    · rw [indicator_of_mem h3, indicator_of_mem ((h1 h0).2 h3)]
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 => h3 ((h1 h0).1 h4)]

theorem integrable_bump (K : NoiseKernel d) (h : IsBoxed u a b R) {I : Set ℝ} (hI : MeasurableSet I) (x : Space d) :
    Integrable fun p : ℝ × Space d => I.indicator (fun t => scaleKernel K.1 t (x - p.2)) p.1 * u p := by
  have h1 : Integrable fun p => bandVec K.1 (a / 2) (b + 1) x p * u p := (Lp.memLp _).integrable_mul (Lp.memLp _)
  refine (h1.indicator (measurable_fst hI)).congr ?_
  filter_upwards [h.supp, coeFn_bandVec K.2 (half_pos h.pos) (b + 1) x] with p h2 h3
  by_cases h4 : p.1 ∈ Icc a b ∧ ‖p.2‖ ≤ R
  · have : p.1 ∈ Ioo (a / 2) (b + 1) := ⟨(half_lt_self h.pos).trans_le h4.1.1, h4.1.2.trans_lt (lt_add_one b)⟩
    by_cases h5 : p.1 ∈ I
    · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' I from h5), h3, bandKernel, indicator_of_mem this, indicator_of_mem h5]
    · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' I from h5), indicator_of_notMem h5, zero_mul]
  · rw [h2 h4, mul_zero]; exact indicator_apply_eq_zero.2 fun _ => by rw [h2 h4, mul_zero]

theorem bump_Ioi_zero (K : NoiseKernel d) (h : IsBoxed u a b R) (hr : 0 < r) (x : Space d) : bump K (Ioi 0) u x = bump K (Ioo 0 r) u x + bump K (Ici r) u x := by
  rw [bump_eq K measurableSet_Ioi, bump_eq K measurableSet_Ioo, bump_eq K measurableSet_Ici, ← integral_add (integrable_bump K h measurableSet_Ioo x) (integrable_bump K h measurableSet_Ici x)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [indicator_apply, mem_Ioi, mem_Ioo, mem_Ici]
  rcases lt_or_ge p.1 r with h1 | h1
  · simp [h1, h1.not_ge]
  · simp [h1, h1.not_gt, hr.trans_le h1]

theorem bump_Ioi_eq (K : NoiseKernel d) (h : IsBoxed u a b R) (x : Space d) : bump K (Ioi 0) u x = ⟪bandVec K.1 a (b + 1) x, u⟫ := by
  refine inner_bandVec_eq_bump K measurableSet_Ioi h.pos ?_ x
  filter_upwards [h.supp, ae_fst_ne (d := d) a] with p h1 h2 h3
  have h4 := (not_imp_comm.1 h1 h3).1
  exact ⟨fun h5 => h.pos.trans h5.1, fun _ => ⟨lt_of_le_of_ne h4.1 (Ne.symm h2), h4.2.trans_lt (lt_add_one b)⟩⟩

theorem bump_below_eq (K : NoiseKernel d) (h : IsBoxed u a b R) (r : ℝ) (x : Space d) : bump K (Ioo 0 r) u x = ⟪bandVec K.1 a r x, u⟫ := by
  refine inner_bandVec_eq_bump K measurableSet_Ioo h.pos ?_ x
  filter_upwards [h.supp, ae_fst_ne (d := d) a] with p h1 h2 h3
  have h4 := (not_imp_comm.1 h1 h3).1
  exact ⟨fun h5 => ⟨h.pos.trans h5.1, h5.2⟩, fun h5 => ⟨lt_of_le_of_ne h4.1 (Ne.symm h2), h5.2⟩⟩

theorem bump_above_eq (K : NoiseKernel d) (h : IsBoxed u a b R) (hr : 0 < r) (x : Space d) : bump K (Ici r) u x = ⟪bandVec K.1 r (b + 1) x, u⟫ := by
  refine inner_bandVec_eq_bump K measurableSet_Ici hr ?_ x
  filter_upwards [h.supp, ae_fst_ne (d := d) r] with p h1 h2 h3
  have h4 := (not_imp_comm.1 h1 h3).1
  exact ⟨fun h5 => h5.1.le, fun h5 => ⟨lt_of_le_of_ne h5 (Ne.symm h2), h4.2.trans_lt (lt_add_one b)⟩⟩

theorem contDiff_bandVec (K : NoiseKernel d) (ha : 0 < a) (b : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bandVec K.1 a b) := by
  rcases lt_or_ge 0 b with hb | hb
  · have h := contDiff_bandKer K (lev b) (lev a)
    have e : bandKer K (lev b) (lev a) = bandVec K.1 ((2 : ℝ) ^ (-lev a)) ((2 : ℝ) ^ (-lev b)) := rfl
    rwa [e, two_rpow_lev ha, two_rpow_lev hb] at h
  · rw [show bandVec K.1 a b = fun _ => 0 from funext (bandVec_of_le K ha (hb.trans ha.le))]
    exact contDiff_const

theorem contDiff_inner_bandVec (K : NoiseKernel d) (ha : 0 < a) (b : ℝ) (u : WhiteNoiseIndex d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => ⟪bandVec K.1 a b x, u⟫ := (contDiff_bandVec K ha b).inner ℝ contDiff_const

theorem contDiff_bump (K : NoiseKernel d) (h : IsBoxed u a b R) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump K (Ioi 0) u) := by
  rw [funext (bump_Ioi_eq K h)]; exact contDiff_inner_bandVec K h.pos _ u

theorem contDiff_bump_below (K : NoiseKernel d) (h : IsBoxed u a b R) (r : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump K (Ioo 0 r) u) := by
  rw [funext (bump_below_eq K h r)]; exact contDiff_inner_bandVec K h.pos _ u

theorem contDiff_bump_above (K : NoiseKernel d) (h : IsBoxed u a b R) (hr : 0 < r) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump K (Ici r) u) := by
  rw [funext (bump_above_eq K h hr)]; exact contDiff_inner_bandVec K hr _ u

theorem scaleKernel_eq_zero (hc : IsKernelRadius K c) {t : ℝ} (ht : 0 < t) {v : Space d} (h : c * t < ‖v‖) : scaleKernel K.1 t v = 0 := by
  have : c < ‖t⁻¹ • v‖ := by rwa [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div, lt_div_iff₀ ht]
  rw [scaleKernel, hc.2 _ this, mul_zero]

/-- `bump` vanishes far from the support of `u`. -/
theorem bump_eq_zero_of_far (hc : IsKernelRadius K c) (h : IsBoxed u a b R) (I : Set ℝ) {x : Space d} (hx : R + c * b < ‖x‖) : bump K I u x = 0 := by
  refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.supp] with p hp
  by_cases h4 : p.1 ∈ Icc a b ∧ ‖p.2‖ ≤ R
  · rw [scaleKernel_eq_zero hc (h.pos.trans_le h4.1.1), zero_mul]; · rfl
    have h1 := norm_sub_norm_le x p.2
    have h2 := mul_le_mul_of_nonneg_left h4.1.2 (one_pos.trans_le hc.1).le
    linarith [h4.2]
  · rw [hp h4, mul_zero]; rfl

theorem exists_kernelRadius (K : NoiseKernel d) : ∃ c, IsKernelRadius K c := by
  obtain ⟨c, hc⟩ := K.2.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max c 1, le_max_right _ _, fun v hv => ?_⟩
  by_contra h
  exact ((mem_closedBall_zero_iff.1 (hc (subset_tsupport _ h))).trans (le_max_left _ _)).not_gt hv

theorem hasCompactSupport_bump (K : NoiseKernel d) (h : IsBoxed u a b R) (I : Set ℝ) : HasCompactSupport (bump K I u) := by
  obtain ⟨c, hc⟩ := exists_kernelRadius K
  exact HasCompactSupport.intro (isCompact_closedBall 0 (R + c * b)) fun x hx => bump_eq_zero_of_far hc h I (by simpa using hx)

/-- **Locality.** The change of `X_r` vanishes at `x` if `u` vanishes on the cone below `x`. -/
theorem bump_below_eq_zero (hc : IsKernelRadius K c) {x : Space d} (h : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ region c {x} r → u p = 0) : bump K (Ioo 0 r) u x = 0 := by
  rw [bump]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h] with p hp hI
  by_cases h1 : ‖x - p.2‖ ≤ c * p.1
  · rw [hp ⟨hI.1, x, rfl, h1⟩, mul_zero]
  · rw [scaleKernel_eq_zero hc hI.1.1 (not_le.1 h1), zero_mul]

theorem bump_below_eq_zero_of_region (hc : IsKernelRadius K c) {F : Set (Space d)} (h : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ region c F r → u p = 0) :
    ∀ x ∈ F, bump K (Ioo 0 r) u x = 0 := fun _ hx =>
  bump_below_eq_zero hc (h.mono fun _ hp h1 => hp (region_mono le_rfl (singleton_subset_iff.2 hx) le_rfl h1))

/-- `f_u` as a test function -/
def fTest (K : NoiseKernel d) (h : IsBoxed u a b R) : Test d := ⟨bump K (Ioi 0) u, contDiff_bump K h, hasCompactSupport_bump K h _, subset_univ _⟩

@[simp] theorem fTest_apply (K : NoiseKernel d) (h : IsBoxed u a b R) (x : Space d) : fTest K h x = bump K (Ioi 0) u x := rfl

/-! ### The inner products with the vectors of `X_r` and `H_r` -/

theorem inner_hvec (K : NoiseKernel d) (h : IsBoxed u a b R) (hr : 0 < r) (x : Space d) : ⟪hvec K r x, u⟫ = bump K (Ici r) u x - bump K (Ici 1) u 0 := by
  rw [bump_eq K measurableSet_Ici, bump_eq K measurableSet_Ici, ← integral_sub (integrable_bump K h measurableSet_Ici x) (integrable_bump K h measurableSet_Ici 0), inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hvec K hr x] with p hp
  rw [hp, sub_mul]

theorem inner_fineVector [NeZero d] (K : NoiseKernel d) (h : IsBoxed u a b R) (r : Scale) (φ : Test d) : ⟪fineVector K r φ, u⟫ = ∫ x, φ x * bump K (Ioo 0 r.1) u x := by
  have h' := h.mono (lt_min h.pos r.2) (min_le_left _ _) le_rfl le_rfl
  have h1 := integral_mul_inner_bandVec K (a := ⟨min a r.1, h'.pos⟩) (b := r) (min_le_right _ _) φ u
  have h2 : ⟪fineVector K ⟨min a r.1, h'.pos⟩ φ, u⟫ = 0 := by
    rw [inner_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h'.supp, coeFn_fineVector K ⟨min a r.1, h'.pos⟩ φ] with p h3 h4
    by_cases h5 : p.1 ∈ Ioo 0 (min a r.1)
    · rw [h3 fun h6 => h5.2.not_ge h6.1.1, mul_zero]; rfl
    · rw [h4, KernelBand.wnsFn, indicator_of_notMem h5, zero_mul]; rfl
  rw [inner_sub_left, h2, sub_zero] at h1
  simp only [← h1, bump_below_eq K h']

/-! ### The shift -/

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {θ : Ω → Ω}

theorem IsShift.ae (h : IsShift S u θ) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂P, p (θ ω) := by
  refine ae_of_ae_map h.measurable.aemeasurable ?_
  rw [h.law]; exact (withDensity_absolutelyContinuous _ _).ae_le hp

/-- An event which has positive probability has positive probability after the shift; `P ≪ P ∘ θ⁻¹`. -/
theorem IsShift.ac (h : IsShift S u θ) : P ≪ P.map θ := by
  rw [h.law]
  refine withDensity_absolutelyContinuous' (((Real.measurable_exp.comp ((S.whiteNoise.measurable u).sub_const _)).ennreal_ofReal).aemeasurable) (ae_of_all _ fun ω => ?_)
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- `H_r` changes by `∫_{t ≥ r} K_t(x-y) u - const`. -/
theorem shift_H (h : IsShift S u θ) (hu : IsBoxed u a b R) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ x, H S r (θ ω) x = H S r ω x + (bump K (Ici r) u x - bump K (Ici 1) u 0) := by
  refine ae_forall_eq_of_continuous (X := fun x ω => H S r (θ ω) x) (fun ω => (H S r (θ ω)).continuous)
    (fun ω => (H S r ω).continuous.add ((contDiff_bump_above K hu hr).continuous.sub continuous_const)) fun x => ?_
  filter_upwards [h.ae (H_ae S hr x), H_ae S hr x, h.noise (hvec K r x)] with ω h1 h2 h3
  rw [h1, h3, h2, inner_hvec K hu hr]

/-- `X_r` changes by the continuous function `∫_{t < r} K_t(x-y) u`. -/
theorem shift_X (h : IsShift S u θ) (hu : IsBoxed u a b R) (hr : 0 < r) : ∀ᵐ ω ∂P, X S r (θ ω) = addF (X S r ω) (bump K (Ioo 0 r) u) := by
  let F : C(Space d, ℝ) := ⟨bump K (Ioo 0 r) u, (contDiff_bump_below K hu r).continuous⟩
  refine ae_eq_distribution (F := fun ω => X S r (θ ω)) (G := fun ω => X S r ω + ofCont F) fun φ => ?_
  filter_upwards [h.ae (X_ae S ⟨r, hr⟩ φ), X_ae S ⟨r, hr⟩ φ, h.noise (fineVector K ⟨r, hr⟩ φ)] with ω h1 h2 h3
  change _ = X S r ω φ + ofCont F φ
  rw [h1, h3, h2, inner_fineVector K hu, ofCont_apply]; rfl

/-- `h` changes by `f_u - const`. -/
theorem shift_field (h : IsShift S u θ) (hu : IsBoxed u a b R) :
    ∀ᵐ ω ∂P, field S (θ ω) = addF (addF (field S ω) (bump K (Ioi 0) u)) fun _ => -bump K (Ici 1) u 0 := by
  let F : C(Space d, ℝ) := ⟨bump K (Ioo 0 1) u, (contDiff_bump_below K hu 1).continuous⟩
  let G : C(Space d, ℝ) := ⟨bump K (Ici 1) u, (contDiff_bump_above K hu one_pos).continuous⟩
  let F' : C(Space d, ℝ) := ⟨bump K (Ioi 0) u, (contDiff_bump K hu).continuous⟩
  let C : C(Space d, ℝ) := ContinuousMap.const _ (-bump K (Ici 1) u 0)
  filter_upwards [shift_H h hu one_pos, shift_X h hu one_pos] with ω h1 h2
  have h3 : H S 1 (θ ω) = H S 1 ω + (G + C) := ContinuousMap.ext fun x => (h1 x).trans (by rw [sub_eq_add_neg]; rfl)
  have h4 : F' = F + G := ContinuousMap.ext fun x => bump_Ioi_zero K hu one_pos x
  rw [field_eq S 1 (θ ω), h2, h3, field_eq S 1 ω]
  change X S 1 ω + ofCont F + ofCont (H S 1 ω + (G + C)) = X S 1 ω + ofCont (H S 1 ω) + ofCont F' + ofCont C
  rw [h4, ofCont_add, ofCont_add, ofCont_add]; abel

/-- The `ρ`-pinned field changes by `f_u - (f_u,ρ)`. -/
theorem shift_pinned (h : IsShift S u θ) (hu : IsBoxed u a b R) (ρ : PinDensity (Space d)) :
    ∀ᵐ ω ∂P, pinned S ρ (θ ω) = addF (addF (pinned S ρ ω) (fTest K hu)) fun _ => -∫ x, ρ.toFun x * fTest K hu x := by
  let F' : C(Space d, ℝ) := ⟨bump K (Ioi 0) u, (contDiff_bump K hu).continuous⟩
  filter_upwards [shift_field h hu] with ω h1
  have h2 : field S (θ ω) = addConst (field S ω + ofCont F') (-bump K (Ici 1) u 0) := h1
  have h3 : field S (θ ω) ρ.toFun = field S ω ρ.toFun + (∫ x, ρ.toFun x * F' x) + -bump K (Ici 1) u 0 := by
    rw [h2, addConst_apply, ρ.mass, mul_one]
    change field S ω ρ.toFun + ofCont F' ρ.toFun + _ = _
    rw [ofCont_apply]
  change addConst (field S (θ ω)) (-(field S (θ ω) ρ.toFun)) = addConst (addConst (field S ω) (-(field S ω ρ.toFun)) + ofCont F') (-∫ x, ρ.toFun x * F' x)
  rw [h3, h2]
  ext φ
  simp only [addConst_apply, add_apply]
  ring

end StrongConfluence.Noi
