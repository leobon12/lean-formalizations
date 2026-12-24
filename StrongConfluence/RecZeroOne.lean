import StrongConfluence.CmaClosure
import StrongConfluence.NrmTransfer
import QuantumZipper.Proofs.LQG.ZeroOneCM

/-!
# The recurrence at large scales, part 1: the zero-one law

`zero_one`: a null-measurable event of the field modulo constants which is invariant, up to null sets, under every fixed shift by `f ∈ C_c^∞` has probability `0` or `1`.

The library has the zero-one law for a Gaussian process `X` and the translations `K(·,i)` by its OWN covariance. We take `X_f = shiftVar f`, the Cameron–Martin variables of the shifts. By the closure in the Cameron–Martin space (`Cma.mem_shiftSpan`, empty compact set) they span the field, so the event is an event of `X`; the translation of `X` by `K(·,f)` comes from the shift of the field by `f`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric hiding Test
open AllChargeCovariance
open StrongConfluence.Nrm StrongConfluence.Lfp
open QuantumZipper.CameronMartin QuantumZipper.ZeroOneCM
open HigherDimLQGMetric (TestRd0 IsWholeSpaceLGF)
open scoped ENNReal RealInnerProductSpace Distributions

namespace StrongConfluence.Rec

variable {d : ℕ} {ρ : PinDensity (Space d)}

/-! ### Pairings -/

theorem addF_apply (g : Dist (Space d)) (f : C(Space d, ℝ)) (φ : Test d) : addF g f φ = g φ + ∫ x, f x * φ x := by
  change g φ + HigherDimLQGMetric.ofCont f φ = _
  rw [HigherDimLQGMetric.ofCont_apply]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- `ψ - (∫ψ) ρ` -/
def proj0 (ρ : PinDensity (Space d)) (ψ : Test d) : TestRd0 d := ⟨ψ - (∫ x, ψ x) • ρ.toFun, by
  change ∫ x, (ψ x - (∫ x, ψ x) * ρ.toFun x) = 0
  rw [integral_sub (Cma.integrable_test _) ((Cma.integrable_test _).const_mul _), integral_const_mul, show ∫ x, ρ.toFun x = 1 from ρ.mass, mul_one, sub_self]⟩

theorem repin_apply (g : Dist (Space d)) (ψ : Test d) : repin ρ g ψ = g (proj0 ρ ψ).1 := by
  have h := addF_apply g (ContinuousMap.const _ (-(g ρ.toFun))) ψ
  change addF g (fun _ => -(g ρ.toFun)) ψ = _
  refine h.trans ?_
  change _ = g (ψ - (∫ x, ψ x) • ρ.toFun)
  rw [map_sub, map_smul]
  simp only [ContinuousMap.const_apply, integral_const_mul, smul_eq_mul]
  ring

/-- the pairings with test functions of integral zero -/
def res (g : Dist (Space d)) (φ : TestRd0 d) : ℝ := g φ.1

theorem measurable_res : Measurable (res : Dist (Space d) → TestRd0 d → ℝ) :=
  measurable_pi_iff.2 fun φ => HigherDimLQGMetric.measurable_distOn_apply φ.1

/-- `h - (h,ρ)` is a function of the pairings with integral zero. -/
theorem exists_res {L : Set (Dist (Space d))} (hL : MeasurableSet L) (ρ : PinDensity (Space d)) :
    ∃ B : Set (TestRd0 d → ℝ), MeasurableSet B ∧ res ⁻¹' B = repin ρ ⁻¹' L := by
  have h : @Measurable _ _ (MeasurableSpace.comap res inferInstance) _ (repin ρ : Dist (Space d) → Dist (Space d)) := by
    refine (@HigherDimLQGMetric.measurable_distOn_iff d ⊤ _ (MeasurableSpace.comap res inferInstance) _).2 fun ψ => ?_
    have e : (fun g : Dist (Space d) => repin ρ g ψ) = (fun x : TestRd0 d → ℝ => x (proj0 ρ ψ)) ∘ res := funext fun g => repin_apply g ψ
    exact e ▸ (measurable_pi_apply _).comp (comap_measurable _)
  exact h hL

/-! ### The process -/

section
variable (ρ) (hd : 1 ≤ d) [IsProbabilityMeasure (law ρ)]
include hd

omit [IsProbabilityMeasure (law ρ)] in
theorem lgf_law : IsWholeSpaceLGF (id : Dist (Space d) → Dist (Space d)) (law ρ) := Pin.field_iff.1 (pinned_law hd ρ).field

/-- a measurable version of the Cameron–Martin variable of the shift by `f` -/
def X (f : Test d) : Dist (Space d) → ℝ := (Lp.aestronglyMeasurable (Cma.shiftVar hd (lgf_law ρ hd) f)).mk _

theorem X_ae (f : Test d) : X ρ hd f =ᵐ[law ρ] Cma.shiftVar hd (lgf_law ρ hd) f := (Lp.aestronglyMeasurable (Cma.shiftVar hd (lgf_law ρ hd) f)).ae_eq_mk.symm
theorem measurable_X (f : Test d) : Measurable (X ρ hd f) := (Lp.aestronglyMeasurable (Cma.shiftVar hd (lgf_law ρ hd) f)).stronglyMeasurable_mk.measurable

/-- the variables of the shifts, together with the pairings -/
def Z : Test d ⊕ TestRd0 d → Dist (Space d) → ℝ := Sum.elim (X ρ hd) fun φ g => g φ.1

theorem measurable_Z (i : Test d ⊕ TestRd0 d) : Measurable (Z ρ hd i) := by
  rcases i with f | φ
  · exact measurable_X ρ hd f
  · exact HigherDimLQGMetric.measurable_distOn_apply φ.1

theorem shiftVar_mem' (f : Test d) : Cma.shiftVar hd (lgf_law ρ hd) f ∈ LQGMetric.MarkovGauss.gaussSpace (fun (φ : TestRd0 d) (g : Dist (Space d)) => g φ.1) (Cma.memLp_pair (lgf_law ρ hd)) := by
  have h := Cma.shiftVar_mem hd (lgf_law ρ hd) f
  rwa [Cma.fieldSpan_univ] at h

theorem gauss_Z : IsGaussianProcess (Z ρ hd) (law ρ) := by
  have := isProb_law hd ρ
  have hh := lgf_law ρ hd
  refine (LQGMetric.MarkovGauss.isGaussianProcess_sumElim hh.gaussian hh.centered (Cma.memLp_pair hh) (Cma.shiftVar hd hh) (shiftVar_mem' ρ hd) id).congr fun i => ?_
  rcases i with f | φ
  · exact (X_ae ρ hd f).symm
  · exact EventuallyEq.rfl

theorem cent_Z (i : Test d ⊕ TestRd0 d) : ∫ g, Z ρ hd i g ∂law ρ = 0 := by
  have := isProb_law hd ρ
  have hh := lgf_law ρ hd
  rcases i with f | φ
  · exact (integral_congr_ae (X_ae ρ hd f)).trans (LQGMetric.MarkovGauss.isCGauss_of_mem_gaussSpace hh.gaussian hh.centered (Cma.memLp_pair hh) (shiftVar_mem' ρ hd f)).2
  · exact hh.centered φ

theorem cov_Z (φ : TestRd0 d) (f : Test d) : covK (Z ρ hd) (law ρ) (Sum.inr φ) (Sum.inl f) = ∫ x, f x * φ.1 x := by
  have := isProb_law hd ρ
  have hh := lgf_law ρ hd
  have h1 : MemLp (X ρ hd f) 2 (law ρ) := (memLp_congr_ae (X_ae ρ hd f)).2 (Lp.memLp _)
  have h2 : h1.toLp _ = Cma.shiftVar hd hh f := Lp.ext (h1.coeFn_toLp.trans (X_ae ρ hd f))
  rw [← Cma.inner_shiftVar hd hh f φ, ← h2, real_inner_comm]
  exact (LQGMetric.MarkovZB.inner_toLp_eq_cov (Cma.memLp_pair hh φ) h1 (hh.centered φ)).symm

/-- the `σ`-algebra of the variables of the shifts -/
@[reducible] def sig : MeasurableSpace (Dist (Space d)) := MeasurableSpace.comap (fun g f => X ρ hd f g) inferInstance

/-- every pairing is a.e. a measurable function of the variables of the shifts -/
theorem pairing_ae (φ : TestRd0 d) : ∃ Y : Dist (Space d) → ℝ, Measurable[sig ρ hd] Y ∧ (fun g : Dist (Space d) => g φ.1) =ᵐ[law ρ] Y := by
  have := isProb_law hd ρ
  have hh := lgf_law ρ hd
  have hle : sig ρ hd ≤ HigherDimLQGMetric.DistOn.measurableSpace ⊤ := (measurable_pi_iff.2 (measurable_X ρ hd)).comap_le
  have h1 : (Submodule.span ℝ (Cma.shiftVar hd hh '' {f | ∀ᶠ x in 𝓝ˢ (∅ : Set (Space d)), f x = 0})).topologicalClosure ≤ lpMeas ℝ ℝ (sig ρ hd) 2 (law ρ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_aestronglyMeasurable hle)
    rintro _ ⟨f, -, rfl⟩
    refine mem_lpMeas_iff_aestronglyMeasurable.2 ⟨X ρ hd f, ?_, (X_ae ρ hd f).symm⟩
    have h : Measurable[sig ρ hd] (X ρ hd f) := (measurable_pi_apply f).comp (comap_measurable fun g f => X ρ hd f g)
    exact h.stronglyMeasurable
  have h2 := h1 (Cma.mem_shiftSpan hd hh isCompact_empty isOpen_empty (empty_subset _) (Cma.pair_mem hh (subset_univ _) : Cma.pair hh φ ∈ _) fun ψ hψ => by
    have h0 : (ψ.1 : Space d → ℝ) = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hψ)
    have h3 : Cma.pair hh ψ = 0 := by
      refine Lp.ext (((Cma.memLp_pair hh ψ).coeFn_toLp).trans (EventuallyEq.trans (ae_of_all _ fun g => ?_) (Lp.coeFn_zero _ _ _).symm))
      have : ψ.1 = 0 := DFunLike.ext _ _ fun x => congrFun h0 x
      change g ψ.1 = 0
      rw [this, map_zero]
    rw [h3, inner_zero_right])
  obtain ⟨Y, hY, hY'⟩ := mem_lpMeas_iff_aestronglyMeasurable.1 h2
  exact ⟨Y, hY.measurable, ((Cma.memLp_pair hh φ).coeFn_toLp).symm.trans hY'⟩

/-- every event of the pairings is a.e. an event of the variables of the shifts -/
theorem event_ae {B : Set (TestRd0 d → ℝ)} (hB : MeasurableSet B) :
    ∃ A : Set (Test d → ℝ), MeasurableSet A ∧ (res ⁻¹' B : Set (Dist (Space d))) =ᵐ[law ρ] (fun g f => X ρ hd f g) ⁻¹' A := by
  have h : @Measurable _ _ (eventuallyMeasurableSpace (sig ρ hd) (ae (law ρ))) _ (res : Dist (Space d) → TestRd0 d → ℝ) := by
    refine (@measurable_pi_iff _ _ _ (eventuallyMeasurableSpace (sig ρ hd) (ae (law ρ))) _ _).2 fun φ => ?_
    obtain ⟨Y, hY, hY'⟩ := pairing_ae ρ hd φ
    exact Measurable.eventuallyMeasurable_of_eventuallyEq hY hY'
  obtain ⟨_, ⟨A, hA, rfl⟩, h2⟩ := h hB
  exact ⟨A, hA, h2⟩

end

/-! ### The zero-one law -/

/-- The law for two jointly Gaussian processes: an event which is an event of `X` and an event of `R`, and which is invariant under the translations of `R` by the covariance with `X_i`. -/
theorem core {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : I → Ω → ℝ} {R : J → Ω → ℝ} (hG : IsGaussianProcess (Sum.elim X R) P) (hm : ∀ i, Measurable (Sum.elim X R i))
    (hc : ∀ i, ∫ ω, Sum.elim X R i ω ∂P = 0) {A : Set (I → ℝ)} {B : Set (J → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : ∀ᵐ ω ∂P, ((fun i => X i ω) ∈ A ↔ (fun j => R j ω) ∈ B))
    (hs : ∀ (i : I) (q : ℚ), ∀ᵐ ω ∂P, ((fun j => R j ω + (q : ℝ) * covK (Sum.elim X R) P (Sum.inr j) (Sum.inl i)) ∈ B ↔ (fun j => R j ω) ∈ B)) :
    P ((fun ω i => X i ω) ⁻¹' A) = 0 ∨ P ((fun ω i => X i ω) ⁻¹' A) = 1 := by
  have hXm : ∀ i, Measurable (X i) := fun i => hm (Sum.inl i)
  have hXm' : Measurable fun ω i => X i ω := measurable_pi_iff.2 hXm
  have hZm : Measurable fun ω i => Sum.elim X R i ω := measurable_pi_iff.2 hm
  refine measure_preimage_eq_zero_or_one_of_ratShift (X := X) (hG.comp_right (Sum.inl : I → _)) hXm (fun i => hc (Sum.inl i)) hA fun i q => ?_
  have hrel : MeasurableSet {z : I ⊕ J → ℝ | (fun i => z (Sum.inl i)) ∈ A ↔ (fun j => z (Sum.inr j)) ∈ B} := by
    have m1 : MeasurableSet {z : I ⊕ J → ℝ | (fun i => z (Sum.inl i)) ∈ A} := (measurable_pi_iff.2 fun f => measurable_pi_apply (Sum.inl f)) hA
    have m2 : MeasurableSet {z : I ⊕ J → ℝ | (fun j => z (Sum.inr j)) ∈ B} := (measurable_pi_iff.2 fun f => measurable_pi_apply (Sum.inr f)) hB
    exact m1.iff m2
  have h0 : ∀ᵐ z ∂P.map fun ω i => Sum.elim X R i ω, ((fun i => z (Sum.inl i)) ∈ A ↔ (fun j => z (Sum.inr j)) ∈ B) :=
    (ae_map_iff hZm.aemeasurable hrel).2 hAB
  have h1 := (zo_map_shift_ac hG hm hc (Finsupp.single (Sum.inl i) (q : ℝ))).ae_le h0
  have h2 := ae_of_ae_map (measurable_pi_iff.2 fun j => (hm j).add_const _).aemeasurable h1
  have hmeas : MeasurableSet {x : I → ℝ | (x + (q : ℝ) • fun j => covK X P j i) ∈ A ↔ x ∈ A} :=
    MeasurableSet.iff ((zo_measurable_add _) hA) hA
  refine ((ae_map_iff hXm'.aemeasurable hmeas).2 ?_).mono fun x h => propext h
  filter_upwards [h2, hs i q, hAB] with ω g2 g3 g4
  simp only [zo_covShift_single] at g2
  exact g2.trans (g3.trans g4.symm)

/-- **Zero-one law.** -/
theorem zero_one (hd : 2 ≤ d) {L : Dist (Space d) → Prop} (hL : NullMeasurableSet {g | L g} (law ρ)) (hinv : Inv L)
    (hf : ∀ f : Test d, AS ρ fun g => (L (addF g f) ↔ L g)) : law ρ {g | L g} = 0 ∨ law ρ {g | L g} = 1 := by
  have hd1 : 1 ≤ d := by omega
  have := isProb_law hd1 ρ
  obtain ⟨L', hL', hLL⟩ := hL
  obtain ⟨B, hB, hBL⟩ := exists_res hL' ρ
  obtain ⟨A, hA, hBA⟩ := event_ae ρ hd1 hB
  have hLL' : AS ρ fun g => (L g ↔ g ∈ L') := (as_iff hd1).2 (hLL.mono fun g h => iff_of_eq h)
  have hrep : AS ρ fun g => repin ρ g = g := (AS.pinned ρ).mono fun g h => by unfold repin; rw [h, neg_zero, addF_zero]
  have hres : ∀ g, res g ∈ B ↔ repin ρ g ∈ L' := fun g => by
    change g ∈ res ⁻¹' B ↔ g ∈ repin ρ ⁻¹' L'
    rw [hBL]
  have hLB : ∀ᵐ g ∂law ρ, (L g ↔ res g ∈ B) := by
    filter_upwards [(as_iff hd1).1 hLL', (as_iff hd1).1 hrep] with g h1 h2
    rw [h1, hres, h2]
  have hBA' : ∀ᵐ g ∂law ρ, (res g ∈ B ↔ (fun f => X ρ hd1 f g) ∈ A) := hBA.mono fun g h => iff_of_eq h
  have hLA' : (law ρ) {g | L g} = law ρ ((fun g f => X ρ hd1 f g) ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hLB, hBA'] with g h1 h2 using propext (h1.trans h2)
  rw [hLA']
  refine core (gauss_Z ρ hd1) (measurable_Z ρ hd1) (cent_Z ρ hd1) hA hB (hBA'.mono fun g h => h.symm) fun f q => ?_
  filter_upwards [(as_iff hd1).1 (hLL'.shift_repin hd ((q : ℝ) • f)), (as_iff hd1).1 (hf ((q : ℝ) • f)), hLB, (as_iff hd1).1 (AS.pinned ρ)] with g g3 g4 g5 g6
  have e1 : (fun φ : TestRd0 d => g φ.1 + (q : ℝ) * covK (Z ρ hd1) (law ρ) (Sum.inr φ) (Sum.inl f)) = res (addF g ((q : ℝ) • f : Test d)) := funext fun φ => by
    rw [cov_Z]
    refine Eq.trans ?_ (addF_apply g ⟨((q : ℝ) • f : Test d), ((q : ℝ) • f : Test d).continuous⟩ φ.1).symm
    change g φ.1 + _ = g φ.1 + ∫ x, ((q : ℝ) * f x) * φ.1 x
    simp only [mul_assoc, integral_const_mul]
  rw [← repin_add_smooth ρ g6] at g3
  have e3 : L (repin ρ (addF g ((q : ℝ) • f : Test d))) ↔ L (addF g ((q : ℝ) • f : Test d)) := hinv.iff _ _
  have e4 : res (addF g ((q : ℝ) • f : Test d)) ∈ B ↔ res g ∈ B := (hres _).trans (g3.symm.trans (e3.trans (g4.trans g5)))
  rw [← e1] at e4
  exact e4

end StrongConfluence.Rec
