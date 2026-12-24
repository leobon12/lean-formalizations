import ChargeContinuity.A4Core
import ChargeContinuity.A2Field
import AllChargeCovariance.GluScale

/-!
# `StA4`, part 2: the pin, and the forms for the users

The step itself, `main`, is in `A4.lean`.

* `restr_pinned`: for a density pin moved to `(z,r)` with support in `U`, the restriction to `U` of `g - m_{z,r}(g)` is a function of `g|_U` modulo constants. `restr_pinF`: the same for the zoomed field `Skel.pinF`.
* `intDist_pinned`: `D_{g - m}(x,y;F) = e^{-tm}D_g(x,y;F)`, the Weyl rule for constants.
* `Xk_local` (a), `pinned_local` (b), `pinF_local` (b in the coordinates of `(z,r)`).
* `LocF.*` (functions, countable products, events) and the forms with values, `Xk_values`, `pinned_values`, `pinned_metric_values`, `pinF_values`, for countably many `(D_i, F_i)` at once. This is the form of the hypotheses of `A5.arcTest_local_codes`, `A5.hTestAt_local`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible cylinder restr)
open NonposCharge (Setup intDist weylMet LSCOn IsKernelRadius)
open HigherDimLQGMetric (testAffinePull TestRd0)
open scoped Distributions ENNReal

namespace ChargeContinuity.A4
open Skel (LocF Xk msh nearSigma pinM pinF)

/-! ### Random elements which are functions of a part of the field -/

section LocF
variable {Ω β γ : Type*} {m m' : MeasurableSpace Ω} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} {f : Ω → β}

theorem LocF.comp (h : LocF P m f) {u : β → γ} (hu : Measurable u) : LocF P m fun ω => u (f ω) := let ⟨f', h1, h2⟩ := h; ⟨fun ω => u (f' ω), hu.comp h1, h2.fun_comp u⟩

theorem LocF.congr (h : LocF P m f) {f₁ : Ω → β} (e : f₁ =ᵐ[P] f) : LocF P m f₁ := let ⟨f', h1, h2⟩ := h; ⟨f', h1, e.trans h2⟩

theorem LocF.mono (h : LocF P m f) (hm : m ≤ m') : LocF P m' f := let ⟨f', h1, h2⟩ := h; ⟨f', h1.mono hm le_rfl, h2⟩

/-- countably many at once -/
theorem LocF.pi {ι : Type*} [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i} (h : ∀ i, LocF P m (f i)) : LocF P m fun ω i => f i ω := by
  choose f' h1 h2 using h
  exact ⟨fun ω i => f' i ω, (@measurable_pi_iff _ _ _ m _ _).2 h1, (ae_all_iff.2 h2).mono fun ω hω => funext hω⟩

/-- events -/
theorem LocF.loc (h : LocF P m f) {B : Set β} (hB : MeasurableSet B) : Sep.Loc P m {ω | f ω ∈ B} := by
  obtain ⟨f', h1, h2⟩ := h
  exact ⟨f' ⁻¹' B, h1 hB, eventuallyEqSet_iff.2 (h2.mono fun ω hω => by rw [mem_ofPred_eq, hω, mem_preimage])⟩

end LocF

variable {d : ℕ}

/-! ### The pin -/

/-- the density `η` moved to `(z,r)`, as a test function: `m_{z,r}(g) = g(ρ)` -/
def pinT (η : PinDensity (Space d)) (z : Space d) (r : ℝ) : 𝓓((⊤ : Opens (Space d)), ℝ) := (r ^ d)⁻¹ • testAffinePull r z η.toFun

theorem pinM_eq (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (r : ℝ) : pinM η g z r = g (pinT η z r) := by
  rw [pinT, map_smul, smul_eq_mul]; rfl

theorem integral_pinT (η : PinDensity (Space d)) (z : Space d) {r : ℝ} (hr : 0 < r) : ∫ x, pinT η z r x = 1 := by
  change ∫ x, (r ^ d)⁻¹ * testAffinePull r z η.toFun x = 1
  rw [integral_const_mul, HigherDimLQGMetric.integral_testAffinePull _ hr, η.mass, mul_one, inv_mul_cancel₀ (pow_pos hr d).ne']

theorem tsupport_pinT {η : PinDensity (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) {U : Set (Space d)} (h : (fun x => z + r • x) '' tsupport η.toFun ⊆ U) : tsupport (pinT η z r : Space d → ℝ) ⊆ U := by
  refine (closure_mono (Function.support_const_smul_subset ((r ^ d)⁻¹) (testAffinePull r z η.toFun : Space d → ℝ))).trans ?_
  change tsupport (testAffinePull r z η.toFun : Space d → ℝ) ⊆ U
  rw [HigherDimLQGMetric.tsupport_testAffinePull hr.ne']
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, hx, add_comm _ _⟩

/-- the field pinned at `(z,r)`, without zoom: `g - m_{z,r}(g)` -/
def pinned (η : PinDensity (Space d)) (z : Space d) (r : ℝ) (g : Distr d) : Distr d := addF g (ContinuousMap.const (Space d) (-pinM η g z r))

theorem pinned_apply (η : PinDensity (Space d)) (z : Space d) (r : ℝ) (g : Distr d) (ψ : 𝓓((⊤ : Opens (Space d)), ℝ)) : pinned η z r g ψ = g (AllChargeCovariance.Adm.cen (pinT η z r) ψ) := by
  rw [pinned, Rec.addF_apply, AllChargeCovariance.Adm.cen, map_sub, map_smul, pinM_eq, smul_eq_mul]
  simp only [ContinuousMap.const_apply]
  rw [integral_const_mul]; ring

theorem measurable_pinM (η : PinDensity (Space d)) (z : Space d) (r : ℝ) : Measurable fun g : Distr d => pinM η g z r := by
  simp only [pinM_eq]; exact HigherDimLQGMetric.measurable_distOn_apply _

theorem isAdmissible_pinned (η : PinDensity (Space d)) (z : Space d) (r : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsAdmissible g P) : IsAdmissible (fun ω => pinned η z r (g ω)) P :=
  AllChargeCovariance.ST.IsAdmissible.add_cont hg (f := fun ω => ContinuousMap.const (Space d) (-pinM η (g ω) z r))
    (HigherDimLQGMetric.measurable_const_continuousMap.comp ((measurable_pinM η z r).comp hg.1).neg)

/-- **`(g - m_{z,r}(g))|_U` is a function of `g|_U` modulo constants**, if the pin has its support in `U`. -/
theorem restr_pinned {η : PinDensity (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) {U : Opens (Space d)} (h : (fun x => z + r • x) '' tsupport η.toFun ⊆ U) {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Distr d) :
    Measurable[restrictionSigma g U, cylinder U] fun ω => restr U (pinned η z r (g ω)) := by
  refine (@AllChargeCovariance.ST.measurable_cylinder_iff (Space d) _ _ U Ω (restrictionSigma g U) _).2 fun ψ => ?_
  let ψ' := AllChargeCovariance.Adm.ext U ψ
  let c : TestRd0 d := ⟨AllChargeCovariance.Adm.cen (pinT η z r) ψ', AllChargeCovariance.Adm.integral_cen (integral_pinT η z hr) ψ'⟩
  have hs : tsupport (c.1 : Space d → ℝ) ⊆ U := by
    have h1 : tsupport (ψ' : Space d → ℝ) ⊆ U := by rw [AllChargeCovariance.Adm.ext_coe]; exact ψ.tsupport_subset
    have h2 : tsupport (fun x => (∫ y, ψ' y) • pinT η z r x) ⊆ U := (closure_mono (Function.support_const_smul_subset (∫ y, ψ' y) (pinT η z r : Space d → ℝ))).trans (tsupport_pinT hr h)
    exact (tsupport_sub (ψ' : Space d → ℝ) fun x => (∫ y, ψ' y) • pinT η z r x).trans (union_subset h1 h2)
  have e : (fun ω => restr U (pinned η z r (g ω)) ψ) = fun ω => g ω c.1 := funext fun ω => pinned_apply η z r (g ω) ψ'
  rw [e]
  have hgen : Measurable[restrictionSigma g U] fun ω (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => g ω φ.1.1 := Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨c, hs⟩ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U})).comp hgen

variable [NeZero d] {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)}

/-- **`D_{g-m}(x,y;F) = e^{-tm} D_g(x,y;F)`**, almost surely for all pins, all sets `F` and all points at once. -/
theorem intDist_pinned (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, ∀ (η : PinDensity (Space d)) (z : Space d) (r : ℝ) (F : Set (Space d)) (x y : Space d),
      intDist (D (pinned η z r (g ω))).toExtMetric F x y = ENNReal.ofReal (Real.exp (-t * pinM η (g ω) z r)) * intDist (D (g ω)).toExtMetric F x y := by
  filter_upwards [A7.ae_reg hD P g hg, hD.weyl P g hg] with ω h hw η z r F x y
  have hc : 0 < Real.exp (-t * pinM η (g ω) z r) := Real.exp_pos _
  have e : (D (pinned η z r (g ω))).toExtMetric = (D (g ω)).toExtMetric.scale _ hc := ExtMetric.ext fun p => by
    refine (hw (ContinuousMap.const (Space d) (-pinM η (g ω) z r)) p.1 p.2).trans ?_
    have e1 : (fun z' : Space d => Real.exp (t * ContinuousMap.const (Space d) (-pinM η (g ω) z r) z')) = fun _ => Real.exp (-t * pinM η (g ω) z r) := funext fun _ => by
      rw [ContinuousMap.const_apply, mul_neg, neg_mul]
    rw [e1]; exact NonposCharge.weyl_const _ h.isLength hc p.1 p.2
  rw [e]; exact AllChargeCovariance.Glu.intDist_scale _ hc F x y

/-- **Clause (b)** -/
theorem pinned_local (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P)
    {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {U : Opens (Space d)} (hFU : (F : Set (Space d)) ⊆ U) (η : PinDensity (Space d)) (z : Space d) {r : ℝ} (hr : 0 < r) (hη : (fun x => z + r • x) '' tsupport η.toFun ⊆ U) :
    LocF P (restrictionSigma g U) fun ω => NonposCharge.epiOn F fun p => ENNReal.ofReal (Real.exp (-t * pinM η (g ω) z r)) * intDist (D (g ω)).toExtMetric F p.1 p.2 := by
  refine LocF.congr (code_local hD (restrictionSigma g U) P (isAdmissible_pinned η z r hg) hF hFU (restr_pinned hr hη g)) ?_
  filter_upwards [intDist_pinned hD P hg] with ω h
  rw [Lem.code]; congr 1; funext p; exact (h η z r F p.1 p.2).symm

/-- **Clause (a)** -/
theorem Xk_local (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {c : ℝ} (hc : IsKernelRadius K c) (k : ℕ)
    {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {U : Opens (Space d)} (hFU : (F : Set (Space d)) ⊆ U) : LocF P (nearSigma S c U (msh k)) fun ω => Lem.code F (D (Xk S k ω)).toExtMetric := by
  have := Lem.isProb S
  exact code_local hD (nearSigma S c U (msh k)) P (A2.isAdmissible_Xk S k) hF hFU (A2.measurable_restr_Xk S hc U k)

/-! ### For the users: countably many `(t_i, F_i)` at once, with the values -/

/-- **(a) with values**, `t_i`, `D_i = D_{t_i}`, `F_i ⊆ U` for `i` in a countable set. -/
theorem Xk_values {ι : Type*} [Countable ι] {τ X : ι → ℝ} {E : ι → Distr d → LSCMetric (Space d)} (hE : ∀ i, IsMetricAssignment K (τ i) (X i) (E i)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {c : ℝ} (hc : IsKernelRadius K c) (k : ℕ) {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {U : Opens (Space d)} (hFU : ∀ i, (F i : Set (Space d)) ⊆ U) :
    ∃ e : Ω → ∀ i, LSCOn (F i), Measurable[nearSigma S c U (msh k)] e ∧ ∀ᵐ ω ∂P, ∀ i, ∀ p : F i × F i, e ω i p = intDist (E i (Xk S k ω)).toExtMetric (F i) p.1 p.2 := by
  have := Lem.isProb S
  obtain ⟨e, h1, h2⟩ := LocF.pi fun i => Xk_local (hE i) S hc k (hF i) (hFU i)
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2, ae_all_iff.2 fun i => ae_code_apply (hE i) P (A2.isAdmissible_Xk S k)] with ω a1 a2 i p
  rw [← a1]; exact a2 i (F i) (hF i) p.1 p.2

/-- **(b) with values**, for every admissible `g`, `t_i`, `D_i = D_{t_i}`, `F_i ⊆ U` and pins `(η_i,z_i,r_i)` in `U`, `i` in a countable set. -/
theorem pinned_values {ι : Type*} [Countable ι] {τ X : ι → ℝ} {E : ι → Distr d → LSCMetric (Space d)} (hE : ∀ i, IsMetricAssignment K (τ i) (X i) (E i)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → Distr d} (hg : IsAdmissible g P) {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {U : Opens (Space d)} (hFU : ∀ i, (F i : Set (Space d)) ⊆ U)
    (η : ι → PinDensity (Space d)) (z : ι → Space d) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hη : ∀ i, (fun x => z i + r i • x) '' tsupport (η i).toFun ⊆ U) :
    ∃ e : Ω → ∀ i, LSCOn (F i), Measurable[restrictionSigma g U] e ∧
      ∀ᵐ ω ∂P, ∀ i, ∀ p : F i × F i, e ω i p = ENNReal.ofReal (Real.exp (-τ i * pinM (η i) (g ω) (z i) (r i))) * intDist (E i (g ω)).toExtMetric (F i) p.1 p.2 := by
  obtain ⟨e, h1, h2⟩ := LocF.pi fun i => pinned_local (hE i) P hg (hF i) (hFU i) (η i) (z i) (hr i) (hη i)
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2, ae_all_iff.2 fun i => ae_code_apply (hE i) P (isAdmissible_pinned (η i) (z i) (r i) hg), ae_all_iff.2 fun i => intDist_pinned (hE i) P hg] with ω a1 a2 a3 i p
  rw [← a1, ← a3 i (η i) (z i) (r i) (F i) p.1 p.2, ← a2 i (F i) (hF i) p.1 p.2, Lem.code]
  exact congrArg (fun φ => NonposCharge.epiOn (F i) φ p) (funext fun q => (a3 i (η i) (z i) (r i) (F i) q.1 q.2).symm)

/-- **(b) for the metric of the pinned field**: the random elements `D_i(g - m_i)(·,·;F_i)` are functions of `g|_U` modulo constants. This is the form of the hypotheses `hDm`, `hEm` of `A5.hTestAt_local`. -/
theorem pinned_metric_values {ι : Type*} [Countable ι] {τ X : ι → ℝ} {E : ι → Distr d → LSCMetric (Space d)} (hE : ∀ i, IsMetricAssignment K (τ i) (X i) (E i)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → Distr d} (hg : IsAdmissible g P) {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {U : Opens (Space d)} (hFU : ∀ i, (F i : Set (Space d)) ⊆ U)
    (η : ι → PinDensity (Space d)) (z : ι → Space d) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hη : ∀ i, (fun x => z i + r i • x) '' tsupport (η i).toFun ⊆ U) :
    ∃ e : Ω → ∀ i, LSCOn (F i), Measurable[restrictionSigma g U] e ∧ ∀ᵐ ω ∂P, ∀ i, ∀ p : F i × F i, e ω i p = intDist (E i (pinned (η i) (z i) (r i) (g ω))).toExtMetric (F i) p.1 p.2 := by
  obtain ⟨e, h1, h2⟩ := pinned_values hE P hg hF hFU η z hr hη
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2, ae_all_iff.2 fun i => intDist_pinned (hE i) P hg] with ω a1 a2 i p
  rw [a1, a2]

/-! ### The field pinned at `(z,r)` in the coordinates of `(z,r)` -/

omit [NeZero d] in
theorem pinF_apply (η : PinDensity (Space d)) (z : Space d) (r : ℝ) (g : Distr d) (ψ : 𝓓((⊤ : Opens (Space d)), ℝ)) :
    pinF η g z r ψ = (r ^ d)⁻¹ * g (testAffinePull r z (AllChargeCovariance.Adm.cen η.toFun ψ)) := by
  rw [← HigherDimLQGMetric.affineComp_apply, AllChargeCovariance.Adm.cen, map_sub, map_smul, smul_eq_mul]
  refine (Rec.addF_apply _ (ContinuousMap.const (Space d) (-(HigherDimLQGMetric.affineComp r z g η.toFun))) ψ).trans ?_
  simp only [ContinuousMap.const_apply]
  rw [integral_const_mul]; ring

omit [NeZero d] in
theorem isAdmissible_pinF (η : PinDensity (Space d)) (z : Space d) {r : ℝ} (hr : 0 < r) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Distr d} (hg : IsAdmissible g P) : IsAdmissible (fun ω => pinF η (g ω) z r) P := by
  have h1 : IsAdmissible (fun ω => HigherDimLQGMetric.affineComp r z (g ω)) P := by
    refine (AllChargeCovariance.ST.isAdmissible_iff_LGF _ P).2 ?_
    have h2 := ((AllChargeCovariance.ST.isAdmissible_iff_LGF _ P).1 hg).affine hr z 0
    simpa only [HigherDimLQGMetric.addConst_zero] using h2
  exact AllChargeCovariance.ST.IsAdmissible.add_cont h1 (f := fun ω => ContinuousMap.const (Space d) (-(HigherDimLQGMetric.affineComp r z (g ω) η.toFun)))
    (HigherDimLQGMetric.measurable_const_continuousMap.comp ((HigherDimLQGMetric.measurable_distOn_apply η.toFun).comp h1.1).neg)

omit [NeZero d] in
/-- the restriction to `V` of the field pinned at `(z,r)` is a function of `g` in `z + rV` modulo constants -/
theorem restr_pinF {η : PinDensity (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) {V : Opens (Space d)} {U : Set (Space d)} (hη : tsupport η.toFun ⊆ V) (hVU : (fun x => z + r • x) '' (V : Set (Space d)) ⊆ U)
    {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Distr d) : Measurable[restrictionSigma g U, cylinder V] fun ω => restr V (pinF η (g ω) z r) := by
  refine (@AllChargeCovariance.ST.measurable_cylinder_iff (Space d) _ _ V Ω (restrictionSigma g U) _).2 fun ψ => ?_
  let ψ' := AllChargeCovariance.Adm.ext V ψ
  let c₀ : TestRd0 d := ⟨AllChargeCovariance.Adm.cen η.toFun ψ', AllChargeCovariance.Adm.integral_cen η.mass ψ'⟩
  let c : TestRd0 d := HigherDimLQGMetric.testAffinePull0 r z c₀
  have hs₀ : tsupport (c₀.1 : Space d → ℝ) ⊆ V := by
    have h1 : tsupport (ψ' : Space d → ℝ) ⊆ V := by rw [AllChargeCovariance.Adm.ext_coe]; exact ψ.tsupport_subset
    have h2 : tsupport (fun x => (∫ y, ψ' y) • η.toFun x) ⊆ V := (closure_mono (Function.support_const_smul_subset (∫ y, ψ' y) (η.toFun : Space d → ℝ))).trans hη
    exact (tsupport_sub (ψ' : Space d → ℝ) fun x => (∫ y, ψ' y) • η.toFun x).trans (union_subset h1 h2)
  have hs : tsupport (c.1 : Space d → ℝ) ⊆ U := by
    change tsupport (testAffinePull r z c₀.1 : Space d → ℝ) ⊆ U
    rw [HigherDimLQGMetric.tsupport_testAffinePull hr.ne']
    rintro _ ⟨x, hx, rfl⟩
    exact hVU ⟨x, hs₀ hx, add_comm _ _⟩
  have e : (fun ω => restr V (pinF η (g ω) z r) ψ) = fun ω => (r ^ d)⁻¹ * g ω c.1 := funext fun ω => pinF_apply η z r (g ω) ψ'
  rw [e]
  have hgen : Measurable[restrictionSigma g U] fun ω (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U}) => g ω φ.1.1 := Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply (⟨c, hs⟩ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ U})).comp hgen).const_mul _

/-- **(b) in the coordinates of `(z,r)`**: `D(·,·;F)` of the field pinned at `(z,r)`, `F ⊆ V`, is a function of `g` in `z + rV` modulo constants. -/
theorem pinF_local (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → Distr d} (hg : IsAdmissible g P)
    {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {V : Opens (Space d)} (hFV : (F : Set (Space d)) ⊆ V) {η : PinDensity (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) (hη : tsupport η.toFun ⊆ V)
    {U : Set (Space d)} (hVU : (fun x => z + r • x) '' (V : Set (Space d)) ⊆ U) : LocF P (restrictionSigma g U) fun ω => Lem.code F (D (pinF η (g ω) z r)).toExtMetric :=
  code_local hD (restrictionSigma g U) P (isAdmissible_pinF η z hr hg) hF hFV (restr_pinF hr hη hVU g)

/-- **the same with values**, countably many `(t_i, F_i)` at once -/
theorem pinF_values {ι : Type*} [Countable ι] {τ X : ι → ℝ} {E : ι → Distr d → LSCMetric (Space d)} (hE : ∀ i, IsMetricAssignment K (τ i) (X i) (E i)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → Distr d} (hg : IsAdmissible g P) {F : ι → Closeds (Space d)} (hF : ∀ i, IsCompact (F i : Set (Space d))) {V : Opens (Space d)} (hFV : ∀ i, (F i : Set (Space d)) ⊆ V)
    {η : PinDensity (Space d)} {z : Space d} {r : ℝ} (hr : 0 < r) (hη : tsupport η.toFun ⊆ V) {U : Set (Space d)} (hVU : (fun x => z + r • x) '' (V : Set (Space d)) ⊆ U) :
    ∃ e : Ω → ∀ i, LSCOn (F i), Measurable[restrictionSigma g U] e ∧ ∀ᵐ ω ∂P, ∀ i, ∀ p : F i × F i, e ω i p = intDist (E i (pinF η (g ω) z r)).toExtMetric (F i) p.1 p.2 := by
  obtain ⟨e, h1, h2⟩ := LocF.pi fun i => pinF_local (hE i) P hg (hF i) (hFV i) hr hη hVU
  refine ⟨e, h1, ?_⟩
  filter_upwards [h2, ae_all_iff.2 fun i => ae_code_apply (hE i) P (isAdmissible_pinF η z hr hg)] with ω a1 a2 i p
  rw [← a1]; exact a2 i (F i) (hF i) p.1 p.2

end ChargeContinuity.A4
