import GMCTilings.GMC.Moll
import HigherDimLQGMetric.Field.Affine

/-!
# The deterministic identities of Definition 4.B: (D1), (D2), locality

`gmcDens β h δ x` is the density of `gmcApprox β h δ` and `gmcInt β h δ f = ∫ f dμ^δ_{h,β}`.

* (D1), (1.6): `gmcInt_coneMove`, `IsGMCLimit.coneMove`, `IsGMCLimitOn.coneMove`. Simultaneous in `(z, r, b)`, for every `h`, with no
  exceptional set: this is `GMCInput.coneMove`.
* (D2): `IsGMCLimitOn.addFun`. Here `f` is a measurable locally integrable function, continuous on the open set `U`.
* Locality: `IsGMCLimitOn.congr_of_eqOn`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `e^{β²(κ_σ - κ_ρ)/2}`. -/
noncomputable def gmcConst (d : ℕ) (β : ℝ) : ℝ := Real.exp (β ^ 2 * (kappaSphere d - kappaMoll d) / 2)

/-- The density of `μ^δ_{h,β}`. -/
noncomputable def gmcDens (β : ℝ) (h : DistRd d) (δ : ℝ) (x : Rd d) : ℝ :=
  gmcConst d β * δ ^ (β ^ 2 / 2) * Real.exp (β * mollField h δ x)

/-- `μ^δ_{h,β}(f)`. -/
noncomputable def gmcInt (β : ℝ) (h : DistRd d) (δ : ℝ) (f : Rd d → ℝ) : ℝ := ∫ x, f x * gmcDens β h δ x

theorem gmcConst_pos (d : ℕ) (β : ℝ) : 0 < gmcConst d β := Real.exp_pos _

theorem gmcDens_pos (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) : 0 < gmcDens β h δ x := by
  unfold gmcDens
  have := gmcConst_pos d β
  have := Real.rpow_pos_of_pos hδ (β ^ 2 / 2)
  positivity

theorem continuous_gmcDens (β : ℝ) (h : DistRd d) {δ : ℝ} (_hδ : 0 < δ) : Continuous (gmcDens β h δ) := by
  unfold gmcDens
  have := continuous_mollField_right h _hδ
  fun_prop

theorem continuousOn_gmcDens (β : ℝ) (h : DistRd d) :
    ContinuousOn (fun p : ℝ × Rd d => gmcDens β h p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold gmcDens
  refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
  · exact ContinuousOn.rpow_const (by fun_prop) fun p hp => Or.inl (ne_of_gt hp.1)
  · exact (continuousOn_const.mul (continuousOn_mollField h)).rexp

theorem gmcApprox_eq (β : ℝ) (h : DistRd d) (δ : ℝ) :
    gmcApprox β h δ = volume.withDensity fun x => ENNReal.ofReal (gmcDens β h δ x) := rfl

/-- `∫ f dμ^δ = ∫ f(x) D(x) dx`. -/
theorem integral_gmcApprox (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (f : Rd d → ℝ) :
    ∫ x, f x ∂(gmcApprox β h δ) = gmcInt β h δ f := by
  rw [gmcApprox_eq, integral_withDensity_eq_integral_toReal_smul
    (continuous_gmcDens β h hδ).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (gmcDens_pos β h hδ x).le, smul_eq_mul]
  ring

/-- For `f ∈ C_c`, `δ ↦ μ^δ(f)` is continuous on `δ > 0`. -/
theorem continuousOn_gmcInt (β : ℝ) (h : DistRd d) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ContinuousOn (fun δ => gmcInt β h δ f) (Ioi 0) := by
  refine continuousOn_integral_of_compact_support (f := fun δ x => f x * gmcDens β h δ x) hfc ?_ ?_
  · exact ContinuousOn.mul (hf.comp continuous_snd).continuousOn (continuousOn_gmcDens β h)
  · intro δ x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- `h ↦ μ^δ(f)` is measurable. -/
theorem measurable_gmcInt (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (f : Rd d → ℝ) (hf : Measurable f) :
    Measurable fun h : DistRd d => gmcInt β h δ f := by
  have hm : Measurable fun p : DistRd d × Rd d => f p.2 * gmcDens β p.1 δ p.2 := by
    unfold gmcDens
    have := measurable_mollField_uncurry (d := d) hδ
    exact (hf.comp measurable_snd).mul (measurable_const.mul (this.const_mul β).exp)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_mul_gmcDens (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable fun x => f x * gmcDens β h δ x :=
  (hf.mul (continuous_gmcDens β h hδ)).integrable_of_hasCompactSupport hfc.mul_right

theorem gmcInt_add (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) {f g : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    gmcInt β h δ (fun x => f x + g x) = gmcInt β h δ f + gmcInt β h δ g := by
  unfold gmcInt
  simp_rw [add_mul]
  exact integral_add (integrable_mul_gmcDens β h hδ hf hfc) (integrable_mul_gmcDens β h hδ hg hgc)

theorem gmcInt_smul (β : ℝ) (h : DistRd d) (δ c : ℝ) (f : Rd d → ℝ) :
    gmcInt β h δ (fun x => c * f x) = c * gmcInt β h δ f := by
  unfold gmcInt
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

theorem gmcInt_mono (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) {f g : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) (hfg : ∀ x, f x ≤ g x) :
    gmcInt β h δ f ≤ gmcInt β h δ g :=
  integral_mono (integrable_mul_gmcDens β h hδ hf hfc) (integrable_mul_gmcDens β h hδ hg hgc) fun x =>
    mul_le_mul_of_nonneg_right (hfg x) (gmcDens_pos β h hδ x).le

theorem gmcInt_nonneg (β : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) {f : Rd d → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ gmcInt β h δ f :=
  integral_nonneg fun x => mul_nonneg (hf x) (gmcDens_pos β h hδ x).le

/-! ### The local limit -/

/-- `μ` is the vague limit of `μ^δ_{h,β}` on the open set `U` (T3 Definition 4.B). -/
structure IsGMCLimitOn (β : ℝ) (h : DistRd d) (U : Set (Rd d)) (μ : Measure (Rd d)) : Prop where
  finite_compact : ∀ K : Set (Rd d), IsCompact K → K ⊆ U → μ K < ⊤
  tendsto : ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
    Tendsto (fun δ => gmcInt β h δ f) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ))

theorem tendsto_gmcInt_iff (β : ℝ) (h : DistRd d) (f : Rd d → ℝ) (L : ℝ) :
    Tendsto (fun δ => ∫ x, f x ∂(gmcApprox β h δ)) (𝓝[>] 0) (𝓝 L) ↔
      Tendsto (fun δ => gmcInt β h δ f) (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact integral_gmcApprox β h hδ f

theorem IsGMCLimit.isGMCLimitOn {β : ℝ} {h : DistRd d} {μ : Measure (Rd d)} (hμ : IsGMCLimit β h μ)
    (U : Set (Rd d)) : IsGMCLimitOn β h U μ := by
  have := hμ.1
  exact ⟨fun K hK _ => hK.measure_lt_top, fun f hf hfc _ => (tendsto_gmcInt_iff β h f _).1 (hμ.2 f hf hfc)⟩

theorem isGMCLimit_of_isGMCLimitOn_univ {β : ℝ} {h : DistRd d} {μ : Measure (Rd d)}
    (hμ : IsGMCLimitOn β h univ μ) : IsGMCLimit β h μ := by
  refine ⟨⟨fun x => ?_⟩, fun f hf hfc => (tendsto_gmcInt_iff β h f _).2 (hμ.tendsto f hf hfc (subset_univ _))⟩
  exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds _ one_pos,
    hμ.finite_compact _ (isCompact_closedBall _ _) (subset_univ _)⟩

theorem isGMCLimit_iff_on_univ {β : ℝ} {h : DistRd d} {μ : Measure (Rd d)} :
    IsGMCLimit β h μ ↔ IsGMCLimitOn β h univ μ :=
  ⟨fun hμ => hμ.isGMCLimitOn _, isGMCLimit_of_isGMCLimitOn_univ⟩

theorem gmc_isGMCLimit {β : ℝ} {h : DistRd d} (hh : ∃ μ, IsGMCLimit β h μ) : IsGMCLimit β h (gmc β h) := by
  obtain ⟨μ, hμ⟩ := hh
  rw [gmc_eq_of_isGMCLimit hμ]
  exact hμ

theorem gmc_of_not_exists {β : ℝ} {h : DistRd d} (hh : ¬∃ μ, IsGMCLimit β h μ) : gmc β h = 0 := by
  unfold gmc
  simp only [hh, ↓reduceDIte]

theorem isLocallyFiniteMeasure_gmc (β : ℝ) (h : DistRd d) : IsLocallyFiniteMeasure (gmc β h) := by
  by_cases hh : ∃ μ, IsGMCLimit β h μ
  · exact (gmc_isGMCLimit hh).1
  · rw [gmc_of_not_exists hh]; infer_instance

/-! ### (D1): the scaling identity -/

theorem testAffinePull_mollTest {r : ℝ} (hr : 0 < r) (z : Rd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    testAffinePull r z (mollTest δ x) = (r ^ d) • mollTest (r * δ) (r • x + z) := by
  ext y
  have hrδ : 0 < r * δ := mul_pos hr hδ
  rw [testAffinePull_apply hr.ne', mollTest_apply_eq hδ]
  have e2 : r⁻¹ • (y - (r • x + z)) = r⁻¹ • (y - z) - x := by
    rw [show y - (r • x + z) = (y - z) - r • x by abel, smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have e : δ⁻¹ • (r⁻¹ • (y - z) - x) = (r * δ)⁻¹ • (y - (r • x + z)) := by
    rw [mul_inv, mul_comm r⁻¹, mul_smul, e2]
  rw [e]
  show _ = r ^ d * mollTest (r * δ) (r • x + z) y
  have e3 : r ^ d * ((r * δ) ^ d)⁻¹ = (δ ^ d)⁻¹ := by
    have h1 : r ^ d ≠ 0 := (pow_pos hr d).ne'
    have h2 : δ ^ d ≠ 0 := (pow_pos hδ d).ne'
    rw [mul_pow]; field_simp
  rw [mollTest_apply_eq hrδ, ← mul_assoc, e3]

/-- `(Th)^{(δ)}(x) = h^{(rδ)}(z + rx) + Q log r + b`. -/
theorem mollField_coneMove (Q : ℝ) (z : Rd d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    mollField (coneMove Q z r b h) δ x = mollField h (r * δ) (r • x + z) + (Q * Real.log r + b) := by
  unfold mollField coneMove
  rw [addConst_apply, affineComp_apply, testAffinePull_mollTest hr z hδ x, map_smul, smul_eq_mul,
    integral_mollTest hδ, mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_pos hr d).ne', one_mul]

theorem gmcDens_coneMove (β Q : ℝ) (z : Rd d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    gmcDens β (coneMove Q z r b h) δ x =
      Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2) * gmcDens β h (r * δ) (r • x + z) := by
  unfold gmcDens
  rw [mollField_coneMove Q z hr b h hδ x, Real.mul_rpow hr.le hδ.le, Real.rpow_sub hr,
    Real.rpow_def_of_pos hr (β * Q)]
  have h1 : (0 : ℝ) < r ^ (β ^ 2 / 2) := Real.rpow_pos_of_pos hr _
  have e : β * (mollField h (r * δ) (r • x + z) + (Q * Real.log r + b)) =
      β * mollField h (r * δ) (r • x + z) + Real.log r * (β * Q) + β * b := by ring
  rw [e, Real.exp_add, Real.exp_add]
  field_simp

/-- (D1) on the level of `μ^δ`. -/
theorem gmcInt_coneMove (β Q : ℝ) (z : Rd d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) (f : Rd d → ℝ) :
    gmcInt β (coneMove Q z r b h) δ f =
      (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d)) * gmcInt β h (r * δ) (fun y => f (r⁻¹ • (y - z))) := by
  unfold gmcInt
  have e : ∀ x : Rd d, f x * gmcDens β (coneMove Q z r b h) δ x =
      (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2)) *
        (fun y : Rd d => f (r⁻¹ • (y - z)) * gmcDens β h (r * δ) y) (r • x + z) := by
    intro x
    simp only [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [gmcDens_coneMove β Q z hr b h hδ x]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul,
    integral_comp_affinePt (fun y : Rd d => f (r⁻¹ • (y - z)) * gmcDens β h (r * δ) y) hr z,
    Real.rpow_sub hr (β * Q - β ^ 2 / 2), Real.rpow_natCast]
  have : (0 : ℝ) < r ^ d := pow_pos hr d
  field_simp

/-- The dilation in (1.6). -/
theorem continuous_dilate (r : ℝ) (z : Rd d) : Continuous fun x : Rd d => r⁻¹ • (x - z) := by fun_prop

/-- The inverse of the dilation of (1.6), as a homeomorphism. -/
noncomputable def dilateHomeo {r : ℝ} (hr : 0 < r) (z : Rd d) : Rd d ≃ₜ Rd d where
  toFun x := r⁻¹ • (x - z)
  invFun x := r • x + z
  left_inv x := by simp [smul_smul, mul_inv_cancel₀ hr.ne']
  right_inv x := by simp [smul_smul, inv_mul_cancel₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- (D1) for local limits. If `μ_{h,β}` exists on `z + rU`, then `μ_{Th,β}` exists on `U`, with (1.6). -/
theorem IsGMCLimitOn.coneMove {β Q : ℝ} (z : Rd d) {r : ℝ} (hr : 0 < r) (b : ℝ) {h : DistRd d} {U : Set (Rd d)}
    {μ : Measure (Rd d)} (hμ : IsGMCLimitOn β h ((fun x => r • x + z) '' U) μ) :
    IsGMCLimitOn β (GMCTilings.coneMove Q z r b h) U
      ((ENNReal.ofReal (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d))) • μ.map (fun x => r⁻¹ • (x - z))) := by
  set c := Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d) with hc
  have hc0 : 0 < c := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)
  have hm : Measurable fun x : Rd d => r⁻¹ • (x - z) := (continuous_dilate r z).measurable
  refine ⟨fun K hK hKU => ?_, fun f hf hfc hfU => ?_⟩
  · rw [Measure.smul_apply, Measure.map_apply hm hK.measurableSet]
    have h1 : (fun x : Rd d => r⁻¹ • (x - z)) ⁻¹' K = (fun x => r • x + z) '' K := by
      ext y
      constructor
      · intro hy
        exact ⟨r⁻¹ • (y - z), hy, by simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
      · rintro ⟨x, hx, rfl⟩
        simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using hx
    rw [h1]
    have h2 := hμ.finite_compact _ (hK.image (by fun_prop)) (image_mono hKU)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2
  · have he : (dilateHomeo hr z : Rd d → Rd d) = fun x => r⁻¹ • (x - z) := rfl
    have hg : Continuous fun y : Rd d => f (r⁻¹ • (y - z)) := hf.comp (continuous_dilate r z)
    have hgc : HasCompactSupport fun y : Rd d => f (r⁻¹ • (y - z)) := hfc.comp_homeomorph (dilateHomeo hr z)
    have hgU : tsupport (fun y : Rd d => f (r⁻¹ • (y - z))) ⊆ (fun x => r • x + z) '' U := by
      intro y hy
      have h1 : tsupport (fun y : Rd d => f (r⁻¹ • (y - z))) = (dilateHomeo hr z) ⁻¹' tsupport f :=
        tsupport_comp_eq_preimage (g := f) (dilateHomeo hr z)
      rw [h1] at hy
      exact ⟨r⁻¹ • (y - z), hfU hy, by simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
    have hlim := hμ.tendsto _ hg hgc hgU
    have hscale : Tendsto (fun δ : ℝ => r * δ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun δ : ℝ => r * δ) (𝓝 0) (𝓝 (r * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact mul_pos hr hδ
    have h3 := (hlim.comp hscale).const_mul c
    have e1 : ∫ x, f x ∂((ENNReal.ofReal c) • μ.map (fun x => r⁻¹ • (x - z))) =
        c * ∫ x, f (r⁻¹ • (x - z)) ∂μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc0.le, smul_eq_mul,
        integral_map hm.aemeasurable hf.aestronglyMeasurable]
    rw [e1]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (gmcInt_coneMove β Q z hr b h hδ f).symm

/-- (D1) on all of `ℝ^d`, and with the value of the total function `gmc`: this is `GMCInput.coneMove`. -/
theorem isGMCLimit_coneMove {β Q : ℝ} (z : Rd d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d)
    (hh : ∃ μ, IsGMCLimit β h μ) :
    IsGMCLimit β (GMCTilings.coneMove Q z r b h)
      ((ENNReal.ofReal (Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d))) •
        (gmc β h).map (fun x => r⁻¹ • (x - z))) :=
  isGMCLimit_of_isGMCLimitOn_univ (IsGMCLimitOn.coneMove z hr b ((gmc_isGMCLimit hh).isGMCLimitOn _))

/-- The dilation of (1.6) is invertible: `coneMove` with `(-z/r, 1/r, -b - Q log r ...)` undoes it, on the level of the mollified field. -/
theorem exists_isGMCLimit_coneMove_iff {β Q : ℝ} (z : Rd d) {r : ℝ} (hr : 0 < r) (b : ℝ) (h : DistRd d) :
    (∃ μ, IsGMCLimit β (GMCTilings.coneMove Q z r b h) μ) ↔ ∃ μ, IsGMCLimit β h μ := by
  constructor
  · rintro ⟨μ, hμ⟩
    -- undo the move: `h^{(δ)}(y) = (Th)^{(δ/r)}((y - z)/r) - Q log r - b`
    have hμ' := hμ.isGMCLimitOn (univ : Set (Rd d))
    set c := Real.exp (β * b) * r ^ (β * Q - β ^ 2 / 2 - d) with hc
    have hc0 : 0 < c := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)
    refine ⟨(ENNReal.ofReal c⁻¹) • μ.map (fun x => r • x + z), isGMCLimit_of_isGMCLimitOn_univ ⟨fun K hK _ => ?_, fun f hf hfc _ => ?_⟩⟩
    · have hm : Measurable fun x : Rd d => r • x + z := by fun_prop
      rw [Measure.smul_apply, Measure.map_apply hm hK.measurableSet]
      have h1 : (fun x : Rd d => r • x + z) ⁻¹' K = (dilateHomeo hr z) '' K := by
        ext y
        constructor
        · intro hy
          exact ⟨r • y + z, hy, by simp [dilateHomeo, smul_smul, inv_mul_cancel₀ hr.ne']⟩
        · rintro ⟨x, hx, rfl⟩
          simpa [dilateHomeo, smul_smul, mul_inv_cancel₀ hr.ne'] using hx
      rw [h1]
      have := hμ'.finite_compact _ (hK.image (dilateHomeo hr z).continuous) (subset_univ _)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top this
    · have hm : Measurable fun x : Rd d => r • x + z := by fun_prop
      have hg : Continuous fun x : Rd d => f (r • x + z) := hf.comp (by fun_prop)
      have hgc : HasCompactSupport fun x : Rd d => f (r • x + z) := hfc.comp_homeomorph (dilateHomeo hr z).symm
      have hlim := (hμ'.tendsto _ hg hgc (subset_univ _)).const_mul c⁻¹
      have hscale : Tendsto (fun δ : ℝ => r⁻¹ * δ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun δ : ℝ => r⁻¹ * δ) (𝓝 0) (𝓝 (r⁻¹ * 0)) := (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact mul_pos (inv_pos.2 hr) hδ
      have h3 := hlim.comp hscale
      have e1 : ∫ x, f x ∂((ENNReal.ofReal c⁻¹) • μ.map (fun x => r • x + z)) = c⁻¹ * ∫ x, f (r • x + z) ∂μ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hc0).le, smul_eq_mul,
          integral_map hm.aemeasurable hf.aestronglyMeasurable]
      rw [e1]
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < r⁻¹ * δ := mul_pos (inv_pos.2 hr) hδ
      simp only [Function.comp_apply]
      rw [gmcInt_coneMove β Q z hr b h hδ' _, ← hc, inv_mul_cancel_left₀ hc0.ne', mul_inv_cancel_left₀ hr.ne']
      congr 1
      funext y
      simp [smul_smul, mul_inv_cancel₀ hr.ne']
  · intro hh
    exact ⟨_, isGMCLimit_coneMove z hr b h hh⟩

/-! ### (D2): continuous additions -/

/-- `f` as a distribution. -/
noncomputable def distOfFun (f : Rd d → ℝ) : DistRd d := Distribution.ofFun ⊤ f volume ⊤

/-- The mollification of a function. -/
noncomputable def mollFun (f : Rd d → ℝ) (δ : ℝ) (x : Rd d) : ℝ := ∫ y, mollTest δ x y * f y

theorem distOfFun_apply {f : Rd d → ℝ} (hf : LocallyIntegrable f) (φ : TestRd d) :
    distOfFun f φ = ∫ y, φ y * f y := by
  unfold distOfFun
  rw [Distribution.ofFun_apply (by simpa using hf.locallyIntegrableOn univ)]
  rfl

theorem mollField_add_distOfFun (h : DistRd d) {f : Rd d → ℝ} (hf : LocallyIntegrable f) (δ : ℝ) (x : Rd d) :
    mollField (h + distOfFun f) δ x = mollField h δ x + mollFun f δ x := by
  unfold mollField mollFun
  rw [add_apply, distOfFun_apply hf]

theorem gmcDens_add_distOfFun (β : ℝ) (h : DistRd d) {f : Rd d → ℝ} (hf : LocallyIntegrable f) (δ : ℝ) (x : Rd d) :
    gmcDens β (h + distOfFun f) δ x = gmcDens β h δ x * Real.exp (β * mollFun f δ x) := by
  unfold gmcDens
  rw [mollField_add_distOfFun h hf, mul_add, Real.exp_add]
  ring

/-- `f^{(δ)} → f` uniformly on compacts of `U` where `f` is continuous. -/
theorem exists_abs_mollFun_sub_le {U K : Set (Rd d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : Rd d → ℝ}
    (hfl : LocallyIntegrable f) (hfc : ContinuousOn f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ K, |mollFun f δ x - f x| ≤ ε := by
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (Metric.cthickening η K) := hK.cthickening
  have hunif := hK'.uniformContinuousOn_of_continuous (hfc.mono hηU)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η', hη', hu⟩ := hunif ε hε
  refine ⟨min η η', lt_min hη hη', fun δ hδ hδ' x hx => ?_⟩
  have hx' : x ∈ Metric.cthickening η K := Metric.self_subset_cthickening K hx
  have hint : Integrable fun y => mollTest δ x y * f y :=
    hfl.integrable_smul_left_of_hasCompactSupport (mollTest δ x).continuous (mollTest δ x).hasCompactSupport
  have hintc : Integrable fun y => mollTest δ x y * f x := (integrable_mollTest δ x).mul_const _
  have e : mollFun f δ x - f x = ∫ y, mollTest δ x y * (f y - f x) := by
    simp_rw [mul_sub]
    rw [integral_sub hint hintc, integral_mul_const, integral_mollTest hδ, one_mul]
    rfl
  rw [e, ← Real.norm_eq_abs]
  have hbound : ∀ y, ‖mollTest δ x y * (f y - f x)‖ ≤ mollTest δ x y * ε := by
    intro y
    rw [norm_mul, Real.norm_of_nonneg (mollTest_nonneg hδ x y)]
    by_cases hy : δ ≤ ‖y - x‖
    · rw [mollTest_eq_zero hδ hy]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (mollTest_nonneg hδ x y)
      have hy' : ‖y - x‖ < δ := not_le.1 hy
      have hyη : y ∈ Metric.cthickening η K := by
        refine Metric.mem_cthickening_of_dist_le y x η K hx ?_
        rw [dist_eq_norm]
        exact hy'.le.trans (hδ'.le.trans (min_le_left _ _))
      have := hu y hyη x hx' (by
        rw [dist_eq_norm]
        exact hy'.trans (hδ'.trans_le (min_le_right _ _)))
      rw [Real.norm_eq_abs]
      rw [Real.dist_eq] at this
      exact this.le
  have := norm_integral_le_of_norm_le ((integrable_mollTest δ x).mul_const ε) (ae_of_all _ hbound)
  rwa [integral_mul_const, integral_mollTest hδ, one_mul] at this

/-- A continuous cutoff: `1` on the compact `K ⊂ U`, supported in `U`, with values in `[0,1]`. -/
theorem exists_cutoff {U K : Set (Rd d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : Rd d → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x ∈ K, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hcl : IsClosed (Metric.thickening η K)ᶜ := Metric.isOpen_thickening.isClosed_compl
  have hd : Disjoint K (Metric.thickening η K)ᶜ :=
    disjoint_compl_right_iff_subset.2 (Metric.self_subset_thickening hη K)
  obtain ⟨χ, h1, h0, hc, hr⟩ := exists_continuous_one_zero_of_isCompact hK hcl hd
  refine ⟨χ, χ.continuous, hc, ?_, fun x hx => h1 hx, fun x => hr x⟩
  have hs : Function.support χ ⊆ Metric.thickening η K := by
    intro x hx
    by_contra hn
    exact hx (h0 hn)
  have : tsupport χ ⊆ closure (Metric.thickening η K) := closure_mono hs
  exact this.trans ((Metric.closure_thickening_subset_cthickening η K).trans hηU)

/-- A limit along uniformly convergent weights. -/
theorem IsGMCLimitOn.tendsto_weight {β : ℝ} {h : DistRd d} {U : Set (Rd d)} {μ : Measure (Rd d)}
    (hμ : IsGMCLimitOn β h U μ) (hU : IsOpen U) {g : Rd d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ U) {w : ℝ → Rd d → ℝ} (hw : ∀ δ, 0 < δ → Continuous (w δ)) {W : Rd d → ℝ}
    (hW : ContinuousOn W U)
    (hunif : ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ tsupport g, |w δ x - W x| ≤ ε) :
    Tendsto (fun δ => gmcInt β h δ (fun x => g x * w δ x)) (𝓝[>] 0) (𝓝 (∫ x, g x * W x ∂μ)) := by
  have hgW : Continuous fun x => g x * W x := by
    refine (ContinuousOn.continuous_of_tsupport_subset (s := U) (hg.continuousOn.mul hW) hU ?_)
    exact (tsupport_mul_subset_left).trans hgU
  have hgWc : HasCompactSupport fun x => g x * W x := hgc.mul_right
  have hgWU : tsupport (fun x => g x * W x) ⊆ U := (tsupport_mul_subset_left).trans hgU
  have hlim := hμ.tendsto _ hgW hgWc hgWU
  obtain ⟨χ, hχ, hχc, hχU, hχ1, hχr⟩ := exists_cutoff hU hgc.isCompact hgU
  have hlimχ := hμ.tendsto χ hχ hχc hχU
  obtain ⟨A, hA⟩ : ∃ A, ∀ x, ‖g x‖ ≤ A := hg.bounded_above_of_compact_support hgc
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  set M := ∫ x, χ x ∂μ + 1 with hM
  have hMpos : 0 < (|M| + 1) * (A + 1) := by positivity
  set ε₁ := ε / 2 / ((|M| + 1) * (A + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ₀, hδ₀, hu⟩ := hunif ε₁ hε₁0
  have hevχ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), gmcInt β h δ χ < M :=
    hlimχ.eventually (gt_mem_nhds (by rw [hM]; linarith))
  have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ₀ := by
    have : Iio δ₀ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδ₀
    exact mem_nhdsWithin_of_mem_nhds this
  filter_upwards [hlim (ε / 2) (half_pos hε), hevχ, hevδ, self_mem_nhdsWithin] with δ h1 h2 h3 h4
  have h4' : 0 < δ := h4
  have hcont : Continuous fun x => g x * w δ x := hg.mul (hw δ h4')
  have hdiff : gmcInt β h δ (fun x => g x * w δ x) - gmcInt β h δ (fun x => g x * W x) =
      ∫ x, (g x * w δ x - g x * W x) * gmcDens β h δ x := by
    unfold gmcInt
    rw [← integral_sub (integrable_mul_gmcDens β h h4' hcont hgc.mul_right)
      (integrable_mul_gmcDens β h h4' hgW hgWc)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    ring
  have hbd : ∀ x, ‖(g x * w δ x - g x * W x) * gmcDens β h δ x‖ ≤ (A * ε₁) * (χ x * gmcDens β h δ x) := by
    intro x
    have hD := gmcDens_pos β h h4' x
    rw [norm_mul, Real.norm_of_nonneg hD.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hD.le
    by_cases hx : x ∈ tsupport g
    · rw [hχ1 x hx, ← mul_sub, norm_mul, mul_one]
      exact mul_le_mul (hA x) (hu δ h4' h3 x hx) (norm_nonneg _) hA0
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [zero_mul, sub_self, norm_zero]
      have := (hχr x).1
      positivity
  have hle := norm_integral_le_of_norm_le ((integrable_mul_gmcDens β h h4' hχ hχc).const_mul (A * ε₁)) (ae_of_all _ hbd)
  rw [integral_const_mul] at hle
  rw [Real.dist_eq]
  have h1' : |gmcInt β h δ (fun x => g x * W x) - ∫ x, g x * W x ∂μ| < ε / 2 := by
    rw [Real.dist_eq] at h1; exact h1
  have hχ0 : 0 ≤ gmcInt β h δ χ := gmcInt_nonneg β h h4' fun x => (hχr x).1
  have h5 : |gmcInt β h δ (fun x => g x * w δ x) - gmcInt β h δ (fun x => g x * W x)| ≤ ε / 2 := by
    rw [hdiff, ← Real.norm_eq_abs]
    refine hle.trans ?_
    change A * ε₁ * gmcInt β h δ χ ≤ ε / 2
    have h6 : gmcInt β h δ χ ≤ |M| + 1 := by linarith [le_abs_self M]
    have h7 : A ≤ A + 1 := by linarith
    have h8 : (A + 1) * (|M| + 1) * ε₁ = ε / 2 := by
      rw [hε₁]; field_simp
    calc A * ε₁ * gmcInt β h δ χ ≤ (A + 1) * ε₁ * (|M| + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h7 hε₁0.le) h6 hχ0 (by positivity)
      _ = ε / 2 := by rw [← h8]; ring
  calc |gmcInt β h δ (fun x => g x * w δ x) - ∫ x, g x * W x ∂μ|
      ≤ |gmcInt β h δ (fun x => g x * w δ x) - gmcInt β h δ (fun x => g x * W x)| +
        |gmcInt β h δ (fun x => g x * W x) - ∫ x, g x * W x ∂μ| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- **(D2).** If `μ_{h,β}` exists on `U` and `f` is continuous on `U`, then `μ_{h+f,β}` exists on `U`, and it is `e^{βf} μ_{h,β}`. -/
theorem IsGMCLimitOn.addFun {β : ℝ} {h : DistRd d} {U : Set (Rd d)} {μ : Measure (Rd d)}
    (hμ : IsGMCLimitOn β h U μ) (hU : IsOpen U) {f : Rd d → ℝ} (hfm : Measurable f) (hfl : LocallyIntegrable f)
    (hfc : ContinuousOn f U) :
    IsGMCLimitOn β (h + distOfFun f) U (μ.withDensity fun x => ENNReal.ofReal (Real.exp (β * f x))) := by
  have hE : ContinuousOn (fun x => Real.exp (β * f x)) U := (continuousOn_const.mul hfc).rexp
  have hEm : Measurable fun x => ENNReal.ofReal (Real.exp (β * f x)) := by fun_prop
  refine ⟨fun K hK hKU => ?_, fun g hg hgc hgU => ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hE.mono hKU)
    rw [withDensity_apply _ hK.measurableSet]
    have hle : ∫⁻ x in K, ENNReal.ofReal (Real.exp (β * f x)) ∂μ ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂μ := by
      refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
      simpa [abs_of_pos (Real.exp_pos _)] using hC x hx
    refine hle.trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.finite_compact K hK hKU)
  · have hmc : ∀ δ, 0 < δ → Continuous (mollFun f δ) := by
      intro δ hδ
      have h1 := continuous_mollField_right (distOfFun f) hδ
      refine h1.congr fun x => ?_
      unfold mollField mollFun
      rw [distOfFun_apply hfl]
    have hlim := hμ.tendsto_weight hU hg hgc hgU (w := fun δ x => Real.exp (β * mollFun f δ x))
      (fun δ hδ => (continuous_const.mul (hmc δ hδ)).rexp) hE ?_
    · have e1 : ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (Real.exp (β * f x))) =
          ∫ x, g x * Real.exp (β * f x) ∂μ := by
        rw [integral_withDensity_eq_integral_toReal_smul hEm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
        ring
      rw [e1]
      refine hlim.congr fun δ => ?_
      unfold gmcInt
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [gmcDens_add_distOfFun β h hfl]
      ring
    · intro ε hε
      have hK := hgc.isCompact
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hE.mono hgU)
      set B' := |B| + 1 with hB'def
      have hB' : 0 < B' := by positivity
      set ε₁ := min (1 / (|β| + 1)) (ε / (2 * B' * (|β| + 1))) with hε₁def
      have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
      obtain ⟨δ₀, hδ₀, hu⟩ := exists_abs_mollFun_sub_le hU hK hgU hfl hfc hε₁
      refine ⟨δ₀, hδ₀, fun δ hδ hδ' x hx => ?_⟩
      have h1 := hu δ hδ hδ' x hx
      have hβ1 : 0 < |β| + 1 := by positivity
      have hu0 : |β * (mollFun f δ x - f x)| ≤ |β| * ε₁ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have hu1 : |β * (mollFun f δ x - f x)| ≤ 1 := by
        refine hu0.trans ?_
        have h4 : ε₁ ≤ 1 / (|β| + 1) := min_le_left _ _
        calc |β| * ε₁ ≤ (|β| + 1) * (1 / (|β| + 1)) :=
              mul_le_mul (by linarith) h4 hε₁.le hβ1.le
          _ = 1 := by field_simp
      have e : Real.exp (β * mollFun f δ x) - Real.exp (β * f x) =
          Real.exp (β * f x) * (Real.exp (β * (mollFun f δ x - f x)) - 1) := by
        rw [mul_sub, ← Real.exp_add]
        congr 2
        ring
        ring
      rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 := Real.abs_exp_sub_one_le hu1
      have h3 : Real.exp (β * f x) ≤ B' := by
        have := hB x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
        have := le_abs_self B
        linarith
      have h5 : ε₁ ≤ ε / (2 * B' * (|β| + 1)) := min_le_right _ _
      calc Real.exp (β * f x) * |Real.exp (β * (mollFun f δ x - f x)) - 1|
          ≤ B' * (2 * (|β| * ε₁)) := mul_le_mul h3 (h2.trans (by linarith)) (abs_nonneg _) hB'.le
        _ ≤ B' * (2 * ((|β| + 1) * (ε / (2 * B' * (|β| + 1))))) := by
            have h6 : |β| * ε₁ ≤ (|β| + 1) * (ε / (2 * B' * (|β| + 1))) :=
              mul_le_mul (by linarith) h5 hε₁.le hβ1.le
            have : 0 ≤ B' := hB'.le
            nlinarith
        _ = ε := by field_simp

theorem distOfFun_neg {f : Rd d → ℝ} (hf : LocallyIntegrable f) : distOfFun (fun x => -f x) = -distOfFun f := by
  ext φ
  have hn : LocallyIntegrable (fun x => -f x) := hf.neg
  rw [neg_apply, distOfFun_apply hf, distOfFun_apply hn]
  simp only [mul_neg, integral_neg]

/-- (D2) as an equivalence for the existence on `U`. -/
theorem exists_isGMCLimitOn_addFun_iff {β : ℝ} {h : DistRd d} {U : Set (Rd d)} (hU : IsOpen U) {f : Rd d → ℝ}
    (hfm : Measurable f) (hfl : LocallyIntegrable f) (hfc : ContinuousOn f U) :
    (∃ μ, IsGMCLimitOn β (h + distOfFun f) U μ) ↔ ∃ μ, IsGMCLimitOn β h U μ := by
  constructor
  · rintro ⟨μ, hμ⟩
    have := hμ.addFun hU (f := fun x => -f x) hfm.neg hfl.neg hfc.neg
    rw [distOfFun_neg hfl, add_neg_cancel_right] at this
    exact ⟨_, this⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨_, hμ.addFun hU hfm hfl hfc⟩

/-! ### Locality -/

theorem tsupport_mollTest_subset {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    tsupport (mollTest δ x) ⊆ Metric.closedBall x δ := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  by_contra hn
  refine hy (mollTest_eq_zero hδ ?_)
  rw [Metric.mem_closedBall, dist_eq_norm] at hn
  exact (not_le.1 hn).le

/-- (Locality, T1 Lemma 1.H(c).) If `h` and `h'` agree on test functions supported in `V`, and `U + B(0, δ₀) ⊂ V`, then the limit on `U` for `h`
is the limit on `U` for `h'`. -/
theorem IsGMCLimitOn.congr_of_eqOn {β : ℝ} {h h' : DistRd d} {U V : Set (Rd d)} {μ : Measure (Rd d)}
    (hμ : IsGMCLimitOn β h U μ) (hVeq : ∀ φ : TestRd d, tsupport φ ⊆ V → h φ = h' φ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hUV : ∀ x ∈ U, Metric.ball x δ₀ ⊆ V) : IsGMCLimitOn β h' U μ := by
  refine ⟨hμ.finite_compact, fun f hf hfc hfU => ?_⟩
  refine (hμ.tendsto f hf hfc hfU).congr' ?_
  have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₀)
  filter_upwards [hevδ, self_mem_nhdsWithin] with δ h1 h2
  have h2' : 0 < δ := h2
  unfold gmcInt
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport f
  · have hx' := hfU hx
    have hsub : tsupport (mollTest δ x) ⊆ V :=
      (tsupport_mollTest_subset h2' x).trans ((Metric.closedBall_subset_ball h1).trans (hUV x hx'))
    simp only [gmcDens, mollField, hVeq _ hsub]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end GMCTilings
