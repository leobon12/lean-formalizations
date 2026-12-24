import AllChargeCovariance.StatementDefs
import LQGMetric.Statement.GFF
import HigherDimLQGMetric.Frozen.RestrictTo
import HigherDimLQGMetric.Frozen.IsLGFPlusCont

/-!
# Checks of `StatementField.lean`

* The fields are those of the libraries: `isWholeSpaceField_iff_LGF`, `isAdmissible_iff_LGF` (`ℝ^d`), `isWholeSpaceField_iff_GFF`, `isAdmissible_iff_GFF` (`ℂ`), `cylinder_eq`, `restr_eq`.
* **Nonvacuity**: `isLocallyAdmissible_restr`: the restriction of an admissible field to any open `U` is locally admissible.
* `isLocallyAdmissible_of_forall`: a coupling on EVERY relatively compact open `W ⋐ U` is a stronger condition.
* `isLocallyAdmissible_of_local`: the continuous function may be defined on the chart only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.ST

/-! ## The definitions of the libraries -/

theorem isWholeSpaceField_iff_LGF {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (g : Ω → HigherDimLQGMetric.DistRd d) (P : Measure Ω) :
    IsWholeSpaceField (E := Space d) g P ↔ HigherDimLQGMetric.IsWholeSpaceLGF g P :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem isAdmissible_iff_LGF {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (g : Ω → HigherDimLQGMetric.DistRd d) (P : Measure Ω) :
    IsAdmissible (E := Space d) g P ↔ HigherDimLQGMetric.IsLGFPlusCont g P :=
  ⟨fun ⟨h, f, hf, H⟩ => ⟨h, f, hf, (isWholeSpaceField_iff_LGF _ P).1 H⟩, fun ⟨h, f, hf, H⟩ => ⟨h, f, hf, (isWholeSpaceField_iff_LGF _ P).2 H⟩⟩

theorem isWholeSpaceField_iff_GFF {Ω : Type*} [MeasurableSpace Ω] (g : Ω → LQGMetric.DistC) (P : Measure Ω) :
    IsWholeSpaceField (E := ℂ) g P ↔ LQGMetric.IsWholePlaneGFF g P :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem isAdmissible_iff_GFF {Ω : Type*} [MeasurableSpace Ω] (g : Ω → LQGMetric.DistC) (P : Measure Ω) :
    IsAdmissible (E := ℂ) g P ↔ LQGMetric.IsGFFPlusCont g P :=
  ⟨fun ⟨h, f, hf, H⟩ => ⟨h, f, hf, (isWholeSpaceField_iff_GFF _ P).1 H⟩, fun ⟨h, f, hf, H⟩ => ⟨h, f, hf, (isWholeSpaceField_iff_GFF _ P).2 H⟩⟩

theorem cylinder_eq {d : ℕ} (U : Opens (Space d)) : cylinder U = HigherDimLQGMetric.DistOn.measurableSpace U := rfl

theorem restr_eq {d : ℕ} (U : Opens (Space d)) (h : HigherDimLQGMetric.DistRd d) : restr U h = HigherDimLQGMetric.restrictTo U h := rfl

theorem restr_eq_plane (U : Opens ℂ) (h : LQGMetric.DistC) : restr U h = LQGMetric.restrictTo U h := rfl

/-! ## Local admissibility -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem measurable_cylinder_iff {U : Opens E} {Ω : Type*} [MeasurableSpace Ω] {h : Ω → 𝓓'(U, ℝ)} :
    Measurable[_, cylinder U] h ↔ ∀ ψ : 𝓓(U, ℝ), Measurable fun ω => h ω ψ := by
  rw [measurable_comap_iff, measurable_pi_iff]
  rfl

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem measurable_restr {U : Opens E} (W : Opens E) {Ω : Type*} [MeasurableSpace Ω] {h : Ω → 𝓓'(U, ℝ)}
    (hh : Measurable[_, cylinder U] h) : Measurable[_, cylinder W] fun ω => restr W (h ω) :=
  measurable_cylinder_iff.2 fun ψ => measurable_cylinder_iff.1 hh (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := U) ψ)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem coe_mono {W U : Opens E} (h : W ≤ U) (ψ : 𝓓(W, ℝ)) :
    ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := U) ψ : 𝓓(U, ℝ)) : E → ℝ) = ψ := by
  rw [TestFunction.monoCLM_apply]
  split_ifs with hc
  · rfl
  · exact absurd ⟨le_rfl, h⟩ hc

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
/-- Restricting in two steps. -/
theorem restr_restr {W W' U : Opens E} (h₁ : W' ≤ W) (h₂ : W ≤ U) (h : 𝓓'(U, ℝ)) : restr W' (restr W h) = restr W' h := by
  ext ψ
  change h _ = h _
  congr 1
  ext x
  exact (congrFun (coe_mono h₂ _) x).trans ((congrFun (coe_mono h₁ ψ) x).trans (congrFun (coe_mono (h₁.trans h₂) ψ) x).symm)

omit [FiniteDimensional ℝ E] in
/-- **Nonvacuity**: an admissible field on the whole space, restricted to any open set `U`, is locally admissible on `U`. -/
theorem isLocallyAdmissible_restr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hg : IsAdmissible g P) (U : Opens E) :
    IsLocallyAdmissible P fun ω => restr U (g ω) :=
  ⟨measurable_restr U hg.1, fun _ hx => ⟨U, hx, le_rfl, Ω, inferInstance, P, id, g, MeasurePreserving.id P, hg,
    Filter.Eventually.of_forall fun ω => restr_restr le_rfl le_top (g ω)⟩⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
/-- Balls whose closure is compact and contained in `U`. -/
theorem exists_ball {U : Opens E} {x : E} (hx : x ∈ U) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ (U : Set E) :=
  Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hx)

/-- The reading "on every relatively compact open `W ⋐ U`" is stronger than the one used. -/
theorem isLocallyAdmissible_of_forall {U : Opens E} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → 𝓓'(U, ℝ)} (hm : Measurable[_, cylinder U] h)
    (H : ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ U →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)),
        MeasurePreserving π P' P ∧ IsAdmissible g P' ∧ ∀ᵐ ω' ∂P', restr W (h (π ω')) = restr W (g ω')) : IsLocallyAdmissible P h := by
  refine ⟨hm, fun x hx => ?_⟩
  obtain ⟨r, hr, hrU⟩ := exists_ball hx
  have := FiniteDimensional.proper ℝ E
  have hc : closure (Metric.ball x r) ⊆ Metric.closedBall x r := Metric.closure_ball_subset_closedBall
  exact ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, Metric.ball_subset_closedBall.trans hrU,
    H _ ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure hc) (hc.trans hrU)⟩

/-- `f ∈ C(W)` times a cutoff `χ` supported in `W`, extended by zero. -/
def cutFun {W : Opens E} (χ : C(E, ℝ)) (hχ : tsupport χ ⊆ (W : Set E)) (f : C(W, ℝ)) : C(E, ℝ) where
  toFun x := χ x * Function.extend Subtype.val f 0 x
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · refine χ.continuous.continuousAt.mul ?_
      refine ContinuousOn.continuousAt (s := (W : Set E)) ?_ (W.isOpen.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      exact f.continuous.congr fun y => (Subtype.val_injective.extend_apply f 0 y).symm
    · have h0 : (χ : E → ℝ) =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hχ h)
      exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun y hy => by simp [hy])

omit [MeasureSpace E] [BorelSpace E] in
theorem measurable_cutFun {W : Opens E} (χ : C(E, ℝ)) (hχ : tsupport χ ⊆ (W : Set E)) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → C(W, ℝ)}
    (hf : Measurable f) : Measurable fun ω => cutFun χ hχ (f ω) := by
  have := FiniteDimensional.proper ℝ E
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  by_cases hx : x ∈ W
  · have : (fun ω => cutFun χ hχ (f ω) x) = fun ω => χ x * f ω ⟨x, hx⟩ :=
      funext fun ω => congrArg (χ x * ·) (Subtype.val_injective.extend_apply (f ω) 0 (⟨x, hx⟩ : W))
    exact this ▸ ((ContinuousMap.measurable_eval ⟨x, hx⟩).comp hf).const_mul _
  · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hχ h)
    have : (fun ω => cutFun χ hχ (f ω) x) = fun _ => 0 := funext fun ω => by change χ x * _ = 0; rw [h0, zero_mul]
    exact this ▸ measurable_const

/-- Adding a random continuous function to an admissible field gives an admissible field. -/
theorem IsAdmissible.add_cont [IsLocallyFiniteMeasure (volume : Measure E)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hg : IsAdmissible g P) {f : Ω → C(E, ℝ)} (hf : Measurable f) :
    IsAdmissible (fun ω => g ω + Distribution.ofFun ⊤ (f ω) volume ⊤) P := by
  have := FiniteDimensional.proper ℝ E
  have hl : ∀ u : C(E, ℝ), LocallyIntegrableOn u ((⊤ : Opens E) : Set E) volume := fun u => u.continuous.locallyIntegrable.locallyIntegrableOn _
  obtain ⟨hm, f₀, hf₀, H⟩ := hg
  refine ⟨measurable_cylinder_iff.2 fun ψ => ?_, fun ω => f₀ ω + f ω, hf₀.add hf, ?_⟩
  · refine (measurable_cylinder_iff.1 hm ψ).add ?_
    have h1 : Measurable (Function.uncurry fun (ω : Ω) (x : E) => ψ x * f ω x) := by
      have h2 : Measurable (Function.uncurry fun (x : E) (ω : Ω) => f ω x) :=
        measurable_uncurry_of_continuous_of_measurable (fun ω => (f ω).continuous) fun x => (ContinuousMap.measurable_eval x).comp hf
      exact (ψ.continuous.measurable.comp measurable_snd).mul (h2.comp measurable_swap)
    have h3 : Measurable fun ω => ∫ x, ψ x * f ω x := (h1.stronglyMeasurable.integral_prod_right (ν := (volume : Measure E))).measurable
    have h4 : (fun ω => Distribution.ofFun ⊤ (f ω) volume ⊤ ψ) = fun ω => ∫ x, ψ x * f ω x := funext fun ω => Distribution.ofFun_apply (hl (f ω))
    exact h4 ▸ h3
  · have h5 : ∀ ω, g ω + Distribution.ofFun ⊤ (f ω) volume ⊤ - Distribution.ofFun ⊤ (f₀ ω + f ω : C(E, ℝ)) volume ⊤ = g ω - Distribution.ofFun ⊤ (f₀ ω) volume ⊤ := by
      intro ω
      rw [ContinuousMap.coe_add, Distribution.ofFun_add (hl _) (hl _)]
      abel
    simpa only [h5] using H

/-- **The continuous function may be defined on the chart only**: if near every point `h|_W = g|_W + f` with `g` admissible on the whole space and a random
`f ∈ C(W)` (no bound at the boundary of `W`), then `h` is locally admissible. In particular a field with one GLOBAL realization `g|_U + f`, `f ∈ C(U)`, as in
`SupercriticalConformalCovariance` (`IsDomainRealization`), is locally admissible. -/
theorem isLocallyAdmissible_of_local [IsLocallyFiniteMeasure (volume : Measure E)] {U : Opens E} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → 𝓓'(U, ℝ)}
    (hm : Measurable[_, cylinder U] h)
    (H : ∀ x ∈ U, ∃ W : Opens E, x ∈ W ∧ W ≤ U ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)) (f : Ω' → C(W, ℝ)),
      MeasurePreserving π P' P ∧ IsAdmissible g P' ∧ Measurable f ∧
        ∀ᵐ ω' ∂P', restr W (h (π ω')) = restr W (g ω') + Distribution.ofFun W (Function.extend Subtype.val (f ω') 0) volume ⊤) : IsLocallyAdmissible P h := by
  have := FiniteDimensional.proper ℝ E
  refine ⟨hm, fun x hx => ?_⟩
  obtain ⟨W, hxW, hWU, Ω', _, P', π, g, f, hπ, hg, hf, he⟩ := H x hx
  obtain ⟨r, hr, hrW⟩ := exists_ball hxW
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : C(E, ℝ) := ⟨b, b.continuous⟩
  have hχ : tsupport χ ⊆ (W : Set E) := b.tsupport_eq.trans_subset hrW
  let W' : Opens E := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hW' : W' ≤ W := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hrW
  refine ⟨W', Metric.mem_ball_self (half_pos hr), hW'.trans hWU, Ω', _, P', π, _, hπ, IsAdmissible.add_cont hg (measurable_cutFun χ hχ hf), ?_⟩
  filter_upwards [he] with ω' h1
  rw [← restr_restr hW' hWU, h1]
  have hl1 : LocallyIntegrableOn (Function.extend Subtype.val (f ω') 0) (W : Set E) volume := by
    refine ContinuousOn.locallyIntegrableOn ?_ W.isOpen.measurableSet
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f ω').continuous.congr fun y => (Subtype.val_injective.extend_apply (f ω') 0 y).symm
  have hl2 : LocallyIntegrableOn (cutFun χ hχ (f ω')) ((⊤ : Opens E) : Set E) volume := (cutFun χ hχ (f ω')).continuous.locallyIntegrable.locallyIntegrableOn _
  ext ψ
  have e1 : restr W' (restr W (g ω')) ψ = restr W' (g ω') ψ := by rw [restr_restr hW' le_top]
  change restr W' (restr W (g ω')) ψ + Distribution.ofFun W _ volume ⊤ _ = restr W' (g ω') ψ + Distribution.ofFun ⊤ _ volume ⊤ _
  rw [e1, Distribution.ofFun_apply hl1, Distribution.ofFun_apply hl2]
  congr 2
  funext y
  simp only [ContinuousLinearMap.coe_coe]
  rw [coe_mono hW', coe_mono le_top, smul_eq_mul, smul_eq_mul]
  by_cases hy : ψ y = 0
  · simp [hy]
  · have hyW : y ∈ W' := ψ.tsupport_subset (subset_tsupport _ hy)
    have h2 : χ y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hyW)
    change _ = ψ y * (χ y * _)
    rw [h2, one_mul]

end AllChargeCovariance.ST
