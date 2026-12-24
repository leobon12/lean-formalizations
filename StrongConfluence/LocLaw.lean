import StrongConfluence.LemCond
import StrongConfluence.RecZeroOne

/-!
# The conditional zero-one law for the field

`event_local`: let `K ⊆ U`, `K` compact, `U` open, and let `B` be an event of the field modulo constants which almost surely does not change under the shift by any fixed test function `f` which vanishes near `K`. Then `B` is almost surely an event of the field
on `U` modulo constants.

Proof. `V` is the closed span of the field in `L²`, `N ⊆ V` the space of the Cameron–Martin variables of these shifts. They are maps of the space of distributions (`moves`), and they fix the variables which are orthogonal to `N` (`fix_shift`: the shift by `f` adds `E[v ξ_f]` to `v`).
So `Lem.IsGauss.exists_local_event` applies to `V₀ = N^⊥`, `V₁ = N`, and `B` is an event of the variables in `N^⊥`. By the closure in the Cameron–Martin space (`Cma.mem_fieldSpan_of_vanish`), `N^⊥` is contained in the closed span of the field on `U`.
A shift by `f` which is not zero on `U` does change the field on `U`; this is why `N^⊥`, and not the span of the field on `U`, is the space `V₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric hiding Test
open AllChargeCovariance
open StrongConfluence.Nrm StrongConfluence.Lfp
open QuantumZipper.CameronMartin
open HigherDimLQGMetric (TestRd0 IsWholeSpaceLGF)
open scoped ENNReal RealInnerProductSpace Distributions

namespace StrongConfluence.Loc

variable {d : ℕ}

/-! ### The closed span of the field as a Gaussian family -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Dist (Space d)}

/-- the closed span of the field in `L²` -/
abbrev Vf (hh : IsWholeSpaceLGF h P) : Submodule ℝ (Lp ℝ 2 P) := Cma.fieldSpan hh univ

/-- its elements as functions -/
def Wf (hh : IsWholeSpaceLGF h P) (v : Vf hh) (ω : Ω) : ℝ := (v : Lp ℝ 2 P) ω

theorem isGauss (hh : IsWholeSpaceLGF h P) : Lem.IsGauss P (Wf hh) where
  measurable v := (Lp.stronglyMeasurable (v : Lp ℝ 2 P)).measurable
  law v := by
    have hv : (v : Lp ℝ 2 P) ∈ LQGMetric.MarkovGauss.gaussSpace (fun (φ : TestRd0 d) (ω : Ω) => h ω φ.1) (Cma.memLp_pair hh) := by
      rw [← Cma.fieldSpan_univ]; exact v.2
    obtain ⟨h1, h2⟩ := LQGMetric.MarkovGauss.isCGauss_of_mem_gaussSpace hh.gaussian hh.centered (Cma.memLp_pair hh) hv
    have h3 : Var[((v : Lp ℝ 2 P) : Ω → ℝ); P] = ‖(v : Lp ℝ 2 P)‖ ^ 2 := by
      rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable _).aemeasurable h2, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
    have h4 := h1.map_eq_gaussianReal
    rw [h2, h3, show ‖(v : Lp ℝ 2 P)‖ = ‖v‖ from rfl] at h4
    exact h4
  lin a b v w := by
    filter_upwards [Lp.coeFn_add (a • (v : Lp ℝ 2 P)) (b • (w : Lp ℝ 2 P)), Lp.coeFn_smul a (v : Lp ℝ 2 P), Lp.coeFn_smul b (w : Lp ℝ 2 P)] with ω h1 h2 h3
    change (a • (v : Lp ℝ 2 P) + b • (w : Lp ℝ 2 P) : Lp ℝ 2 P) ω = _
    rw [h1, Pi.add_apply, h2, h3]; rfl

/-- the Cameron–Martin variable of the shift by `f`, in the closed span -/
def sv (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : Test d) : Vf hh := ⟨Cma.shiftVar hd hh f, Cma.shiftVar_mem hd hh f⟩

theorem eq_sv (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (f : Test d) {u : Vf hh} (hu : ∀ φ : TestRd0 d, ⟪(u : Lp ℝ 2 P), Cma.pair hh φ⟫ = ∫ x, f x * φ.1 x) : u = sv hd hh f := by
  have h1 := Cma.inner_eq_shiftVar hd hh f hu (Submodule.sub_mem _ u.2 (sv hd hh f).2)
  rw [← sub_eq_zero, ← inner_sub_right] at h1
  exact Subtype.ext (sub_eq_zero.1 (inner_self_eq_zero.1 h1))

theorem integrable_mul (f : Test d) (φ : TestRd0 d) : Integrable fun x : Space d => f x * φ.1 x :=
  (f.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

/-- the variables of the shifts which vanish near `K` -/
def shifts (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) (K : Set (Space d)) : Submodule ℝ (Vf hh) where
  carrier := {u | ∃ f : Test d, (∀ᶠ x in 𝓝ˢ K, f x = 0) ∧ sv hd hh f = u}
  zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl, (eq_sv hd hh 0 fun φ => by
    refine (inner_zero_left _).trans (Eq.symm ?_)
    exact (integral_congr_ae (ae_of_all _ fun x => zero_mul (φ.1 x))).trans (integral_zero _ _)).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, (hf.and hg).mono fun x hx => by change f x + g x = 0; rw [hx.1, hx.2, add_zero], (eq_sv hd hh _ fun φ => ?_).symm⟩
    change ⟪Cma.shiftVar hd hh f + Cma.shiftVar hd hh g, _⟫ = _
    rw [inner_add_left, Cma.inner_shiftVar, Cma.inner_shiftVar]
    exact (integral_add (integrable_mul f φ) (integrable_mul g φ)).symm.trans (integral_congr_ae (ae_of_all _ fun x => (add_mul (f x) (g x) (φ.1 x)).symm))
  smul_mem' := by
    rintro a _ ⟨f, hf, rfl⟩
    refine ⟨a • f, hf.mono fun x hx => by change a * f x = 0; rw [hx, mul_zero], (eq_sv hd hh _ fun φ => ?_).symm⟩
    change ⟪a • Cma.shiftVar hd hh f, _⟫ = _
    rw [real_inner_smul_left, Cma.inner_shiftVar]
    exact (integral_const_mul a _).symm.trans (integral_congr_ae (ae_of_all _ fun x => (mul_assoc a (f x) (φ.1 x)).symm))

/-- The closure in the Cameron–Martin space: the variables which are orthogonal to the shifts vanishing near `K` belong to the field on `U` -/
theorem mem_of_orth (hd : 1 ≤ d) (hh : IsWholeSpaceLGF h P) {K U : Set (Space d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {v : Vf hh} (hv : v ∈ (shifts hd hh K)ᗮ) :
    (v : Lp ℝ 2 P) ∈ Cma.fieldSpan hh U :=
  Cma.mem_fieldSpan_of_vanish hd hh hK hU hKU v.2 fun f hf => (Submodule.mem_orthogonal' _ _).1 hv (sv hd hh f) ⟨f, hf, rfl⟩

omit [IsProbabilityMeasure P] in
/-- an event of variables of the field on `U` is almost surely an event of the restriction -/
theorem restriction_of_sig (hh : IsWholeSpaceLGF h P) {U : Set (Space d)} {S : Set (Vf hh)} (hS : ∀ v ∈ S, (v : Lp ℝ 2 P) ∈ Cma.fieldSpan hh U) {B : Set Ω} (hB : MeasurableSet[Lem.sig (Wf hh) S] B) :
    ∃ B', MeasurableSet[restrictionSigma h U] B' ∧ B =ᵐ[P] B' := by
  have h1 : @Measurable _ _ (eventuallyMeasurableSpace (restrictionSigma h U) (ae P)) _ (Lem.rest (Wf hh) S) := by
    refine (@measurable_pi_iff _ _ _ (eventuallyMeasurableSpace (restrictionSigma h U) (ae P)) _ _).2 fun v => ?_
    obtain ⟨Y, hY, hY'⟩ := Cma.aestronglyMeasurable_of_mem hh (hS v v.2)
    exact Measurable.eventuallyMeasurable_of_eventuallyEq hY.measurable hY'
  obtain ⟨A, hA, rfl⟩ := hB
  exact h1 hA

end

/-! ### The shifts as maps of the space of distributions -/

section
variable (ρ : PinDensity (Space d))

/-- `h ↦ h + f - (h + f, ρ)` -/
def shf (f : Test d) (g : Dist (Space d)) : Dist (Space d) := repin ρ (addF g f)

theorem measurable_shf (f : Test d) : Measurable (shf ρ f) :=
  (measurable_repin ρ).comp (HigherDimLQGMetric.measurable_addFun.comp (measurable_id.prodMk (measurable_const (a := (⟨f, f.continuous⟩ : C(Space d, ℝ))))))

variable {ρ}

/-- pairings with integral zero do not see the pin -/
theorem repin_test0 (g : Dist (Space d)) (φ : TestRd0 d) : repin ρ g φ.1 = g φ.1 := by
  have h := Rec.addF_apply g (ContinuousMap.const _ (-(g ρ.toFun))) φ.1
  refine h.trans ?_
  simp only [ContinuousMap.const_apply, integral_const_mul]
  rw [show ∫ x, φ.1 x = 0 from φ.2, mul_zero, add_zero]

theorem shf_test0 (f : Test d) (g : Dist (Space d)) (φ : TestRd0 d) : shf ρ f g φ.1 = g φ.1 + ∫ x, f x * φ.1 x :=
  (repin_test0 _ φ).trans (Rec.addF_apply g ⟨f, f.continuous⟩ φ.1)

variable (hd : 1 ≤ d) [IsProbabilityMeasure (law ρ)]
include hd

/-- **Cameron–Martin**, with the density written with the variable `ξ_f` of the closed span -/
theorem map_shf (f : Test d) :
    (law ρ).map (shf ρ f) = (law ρ).withDensity fun g => ENNReal.ofReal (Real.exp (Wf (Rec.lgf_law ρ hd) (sv hd (Rec.lgf_law ρ hd) f) g - ‖sv hd (Rec.lgf_law ρ hd) f‖ ^ 2 / 2)) := by
  have hh := Rec.lgf_law ρ hd
  refine Measure.ext fun B hB => ?_
  obtain ⟨B', hB', hBB⟩ := Rec.exists_res hB ρ
  have hrep : ∀ᵐ g ∂law ρ, repin ρ g = g := ((as_iff hd).1 (AS.pinned ρ)).mono fun g h => by unfold repin; rw [h, neg_zero, addF_zero]
  have hiff : ∀ g, Rec.res g ∈ B' ↔ repin ρ g ∈ B := fun g => by
    change g ∈ Rec.res ⁻¹' B' ↔ g ∈ repin ρ ⁻¹' B
    rw [hBB]
  let Φ : (Test d ⊕ TestRd0 d → ℝ) → ℝ≥0∞ := fun a => B'.indicator 1 fun φ => a (Sum.inr φ)
  have hΦ : Measurable Φ := (measurable_one.indicator hB').comp (measurable_pi_iff.2 fun φ => measurable_pi_apply _)
  have key := QuantumZipper.PalmNorm.lintegral_mul_tiltDensity (Rec.gauss_Z ρ hd) (Rec.measurable_Z ρ hd) (Rec.cent_Z ρ hd) (Finsupp.single (Sum.inl f) 1) Φ hΦ
  have hnorm : covNorm (Rec.Z ρ hd) (law ρ) (Finsupp.single (Sum.inl f) 1) = ‖sv hd hh f‖ ^ 2 := by
    simp only [covNorm, covShift, covK, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    change cov[Rec.X ρ hd f, Rec.X ρ hd f; law ρ] = _
    rw [covariance_self (Rec.measurable_X ρ hd f).aemeasurable, variance_congr (Rec.X_ae ρ hd f)]
    have h1 := (isGauss hh).law (sv hd hh f)
    have h2 : HasLaw (Wf hh (sv hd hh f)) (gaussianReal 0 (‖sv hd hh f‖ ^ 2).toNNReal) (law ρ) := ⟨((isGauss hh).measurable _).aemeasurable, h1⟩
    refine h2.variance_eq.trans ?_
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  have hR : ∀ g, Φ (fun j => Rec.Z ρ hd j g + covShift (Rec.Z ρ hd) (law ρ) (Finsupp.single (Sum.inl f) 1) j) = (shf ρ f ⁻¹' B).indicator 1 g := fun g => by
    have e : (fun φ : TestRd0 d => Rec.Z ρ hd (Sum.inr φ) g + covShift (Rec.Z ρ hd) (law ρ) (Finsupp.single (Sum.inl f) 1) (Sum.inr φ)) = Rec.res (addF g f) := funext fun φ => by
      simp only [covShift, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul, Rec.cov_Z]
      exact (Rec.addF_apply g ⟨f, f.continuous⟩ φ.1).symm
    change B'.indicator 1 (fun φ : TestRd0 d => Rec.Z ρ hd (Sum.inr φ) g + covShift (Rec.Z ρ hd) (law ρ) (Finsupp.single (Sum.inl f) 1) (Sum.inr φ)) = _
    rw [e]
    by_cases hg : Rec.res (addF g f) ∈ B'
    · rw [indicator_of_mem hg, indicator_of_mem (show g ∈ shf ρ f ⁻¹' B from (hiff _).1 hg)]; rfl
    · rw [indicator_of_notMem hg, indicator_of_notMem (show g ∉ shf ρ f ⁻¹' B from fun h => hg ((hiff _).2 h))]
  rw [Measure.map_apply (measurable_shf ρ f) hB, ← lintegral_indicator_one (measurable_shf ρ f hB), ← lintegral_congr hR, ← key, withDensity_apply _ hB, ← lintegral_indicator hB]
  refine lintegral_congr_ae ?_
  filter_upwards [hrep, Rec.X_ae ρ hd f] with g h1 h2
  have h3 : tiltDensity (Rec.Z ρ hd) (law ρ) (Finsupp.single (Sum.inl f) 1) g = Real.exp (Wf hh (sv hd hh f) g - ‖sv hd hh f‖ ^ 2 / 2) := by
    rw [tiltDensity, hnorm]
    simp only [comb, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    change Real.exp (Rec.X ρ hd f g - _) = _
    rw [h2]; rfl
  rw [h3]
  change B'.indicator 1 (Rec.res g) * _ = _
  have h4 : Rec.res g ∈ B' ↔ g ∈ B := by rw [hiff, h1]
  by_cases hg : g ∈ B
  · rw [indicator_of_mem hg, indicator_of_mem (h4.2 hg), Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hg, indicator_of_notMem fun h => hg (h4.1 h), zero_mul]

theorem quasi_shf (f : Test d) : Measure.QuasiMeasurePreserving (shf ρ f) (law ρ) (law ρ) :=
  ⟨measurable_shf ρ f, by rw [map_shf hd f]; exact withDensity_absolutelyContinuous _ _⟩

/-- the shift by `f` fixes the variables which are orthogonal to `ξ_f` -/
theorem fix_shift (f : Test d) {v : Vf (Rec.lgf_law ρ hd)} (hv : ⟪(v : Lp ℝ 2 (law ρ)), Cma.shiftVar hd (Rec.lgf_law ρ hd) f⟫ = 0) :
    ∀ᵐ g ∂law ρ, Wf (Rec.lgf_law ρ hd) v (shf ρ f g) = Wf (Rec.lgf_law ρ hd) v g := by
  have hh := Rec.lgf_law ρ hd
  obtain ⟨ψ, hψ⟩ := Cma.exists_seq hh v.2
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hψ).exists_seq_tendsto_ae
  have h1 : ∀ᵐ g ∂law ρ, Tendsto (fun k => g (ψ (ns k)).1) atTop (𝓝 (Wf hh v g)) := by
    filter_upwards [hae, ae_all_iff.2 fun k => (Cma.memLp_pair hh (ψ (ns k))).coeFn_toLp] with g h2 h3
    exact h2.congr h3
  have h2 : Tendsto (fun k => ∫ x, f x * (ψ (ns k)).1 x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ⟪Cma.pair hh (ψ n), Cma.shiftVar hd hh f⟫) atTop (𝓝 0) := hv ▸ hψ.inner tendsto_const_nhds
    exact (h3.comp hns.tendsto_atTop).congr fun k => by rw [Function.comp_apply, real_inner_comm, Cma.inner_shiftVar]
  filter_upwards [h1, (quasi_shf hd f).ae h1] with g h3 h4
  refine tendsto_nhds_unique h4 ?_
  simp only [shf_test0]
  simpa using h3.add h2

theorem moves (f : Test d) {V₀ : Submodule ℝ (Vf (Rec.lgf_law ρ hd))} (hV : ∀ v ∈ V₀, ⟪(v : Lp ℝ 2 (law ρ)), Cma.shiftVar hd (Rec.lgf_law ρ hd) f⟫ = 0) :
    Lem.Moves (law ρ) (Wf (Rec.lgf_law ρ hd)) V₀ (sv hd (Rec.lgf_law ρ hd) f) (shf ρ f) :=
  ⟨measurable_shf ρ f, map_shf hd f, fun v hv => fix_shift hd f (hV v hv)⟩

omit [IsProbabilityMeasure (law ρ)] in
/-- every event of the space of distributions is almost surely an event of the closed span -/
theorem event_span {B : Set (Dist (Space d))} (hB : MeasurableSet B) : ∃ B', MeasurableSet[Lem.sig (Wf (Rec.lgf_law ρ hd)) univ] B' ∧ B =ᵐ[law ρ] B' := by
  have hh := Rec.lgf_law ρ hd
  obtain ⟨B₁, hB₁, hBB⟩ := Rec.exists_res hB ρ
  have hrep : ∀ᵐ g ∂law ρ, repin ρ g = g := ((as_iff hd).1 (AS.pinned ρ)).mono fun g h => by unfold repin; rw [h, neg_zero, addF_zero]
  have h0 : B =ᵐ[law ρ] Rec.res ⁻¹' B₁ := by
    rw [hBB]
    exact eventuallyEqSet_iff.2 (hrep.mono fun g hg => by rw [mem_preimage, hg])
  have h1 : @Measurable _ _ (eventuallyMeasurableSpace (Lem.sig (Wf hh) univ) (ae (law ρ))) _ (Rec.res : Dist (Space d) → TestRd0 d → ℝ) := by
    refine (@measurable_pi_iff _ _ _ (eventuallyMeasurableSpace (Lem.sig (Wf hh) univ) (ae (law ρ))) _ _).2 fun φ => ?_
    let v : Vf hh := ⟨Cma.pair hh φ, Cma.pair_mem hh (subset_univ _)⟩
    have hv : Measurable[Lem.sig (Wf hh) univ] (Wf hh v) := (measurable_pi_apply (⟨v, mem_univ _⟩ : (univ : Set (Vf hh)))).comp (comap_measurable (Lem.rest (Wf hh) univ))
    exact Measurable.eventuallyMeasurable_of_eventuallyEq hv (Cma.memLp_pair hh φ).coeFn_toLp.symm
  obtain ⟨B', h2, h3⟩ := h1 hB₁
  exact ⟨B', h2, h0.trans h3⟩

/-- **The conditional zero-one law for the field.** -/
theorem event_local {K U : Set (Space d)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {B : Set (Dist (Space d))} (hB : MeasurableSet B)
    (hinv : ∀ f : Test d, (∀ᶠ x in 𝓝ˢ K, f x = 0) → ∀ᵐ g ∂law ρ, (shf ρ f g ∈ B ↔ g ∈ B)) :
    ∃ B', MeasurableSet[restrictionSigma (id : Dist (Space d) → Dist (Space d)) U] B' ∧ B =ᵐ[law ρ] B' := by
  have hh := Rec.lgf_law ρ hd
  have : CompleteSpace (Vf hh) := (Cma.isClosed_fieldSpan hh univ).completeSpace_coe
  let N := shifts hd hh K
  have hdense : (univ : Set (Vf hh)) ⊆ closure ((Nᗮ ⊔ N : Submodule ℝ (Vf hh)) : Set (Vf hh)) := by
    have h1 : (Nᗮ ⊔ N).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, ← Submodule.inf_orthogonal, Submodule.eq_bot_iff]
      rintro x ⟨h1, h2⟩
      exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h1 x h2)
    rw [← Submodule.topologicalClosure_coe, h1]; exact subset_univ _
  obtain ⟨B', h1, h2⟩ := (isGauss hh).exists_local_event hdense hB (event_span hd hB) fun u hu => by
    obtain ⟨f, hf, rfl⟩ := hu
    refine ⟨shf ρ f, moves hd f fun v hv => (Submodule.mem_orthogonal' _ _).1 hv (sv hd hh f) ⟨f, hf, rfl⟩, eventuallyEqSet_iff.2 ?_⟩
    exact hinv f hf
  obtain ⟨B'', h3, h4⟩ := restriction_of_sig hh (fun v hv => mem_of_orth hd hh hK hU hKU hv) h1
  exact ⟨B'', h3, h2.trans h4⟩

end

end StrongConfluence.Loc
