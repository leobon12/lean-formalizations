import ThickPoints.OjMain
import ThickPoints.PhTopology
import ThickPoints.PhBox
import ThickPoints.SkelRT2

/-!
# The theorems on the field and the first formula, from the steps

Each theorem has the text of the statement of the same name; the only added hypotheses are steps proved in other files:
P13 (the package for the field), S1 (the slope exists), S4 (its upper bound), G12 (it is positive for `d ≥ 3`), and for `d = 2` those of P18.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric (normLGFLaw addConst)
open scoped unitInterval NNReal

namespace ThickPoints.Oj

variable {d : ℕ}

/-! ### The slope is `α_c(d)` -/

/-- For `d ≥ 3` every band kernel has the slope `α_c(d)`, which is positive. -/
theorem slope_alphaC (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) (hd : 3 ≤ d) :
    0 < alphaC d ∧ ∀ K : Space d → ℝ, IsBandKernel K → RT4.BandSlope d K (alphaC d) := by
  obtain ⟨a, ha, -⟩ := h1 (by omega) (ballKernel d) ST.isBandKernel_ballKernel
  have h0 : 0 < a := h12 d _ a hd ST.isBandKernel_ballKernel ha
  rw [main_P14 h13 a hd ha h0]
  exact ⟨h0, fun K hK => main_P15 h1 _ K a (by omega) ST.isBandKernel_ballKernel hK ha⟩

/-- **`alphaC_bounds`**. -/
theorem alphaC_bounds (h13 : RT4.StP13) (h1 : X.StS1) (h4 : X.StS4) (h12 : RT2.StG12) (hd : 3 ≤ d) : 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1)) :=
  have h := slope_alphaC h13 h1 h12 hd
  ⟨h.1, h4 (ballKernel d) _ (by omega) ST.isBandKernel_ballKernel (h.2 _ ST.isBandKernel_ballKernel)⟩

/-- **`first_formula_kernel`**, for `d ≥ 2` and every admissible kernel. -/
theorem first_formula_kernel (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) (h18 : RT4.StP18) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ d)
    (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d)) := by
  have hs : RT4.BandSlope d K (alphaC d) := by
    rcases hd.eq_or_lt with rfl | hd'
    · rw [h18.1]
      exact main_P15 h1 _ K 0 le_rfl ST.isBandKernel_ballKernel hK h18.2.1
    · exact (slope_alphaC h13 h1 h12 hd').2 K hK
  exact (bandSlope_univ hs hW hH).mono fun ω h => by simpa only [one_div_mul_eq_div] using h

/-- **`first_formula`**, `d ≥ 2`. -/
theorem first_formula (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) (h18 : RT4.StP18) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ d)
    (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d)) :=
  first_formula_kernel h13 h1 h12 h18 hd _ ST.isBandKernel_ballKernel W hW H hH

/-! ### The package for every field -/

/-- The package does not see the additive constant. -/
theorem package_addConst (ρ : SmoothDensity d) (h : Distribution d) (c a : ℝ) : RT4.Package ρ (addConst h c) a ↔ RT4.Package ρ h a := by
  simp only [RT4.Package, ST.thick_addConst, ST.slope_addConst, ST.curveSlope_addConst]
  exact and_congr_right fun _ => forall₂_congr fun α _ => by rw [ST.thick_addConst]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost surely the package with `a = α_c(d)` holds, for every field on every probability space. All theorems below are consequences for one outcome. -/
theorem package_field (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P, RT4.Package ρ (h ω) (alphaC d) :=
  have hs := slope_alphaC h13 h1 h12 hd
  ST.ae_field (by omega) (Φ := fun g => RT4.Package ρ g (alphaC d)) (fun g c => (package_addConst ρ g c _).1)
    (h13 _ hd (hs.2 _ ST.isBandKernel_ballKernel) hs.1 ρ) hh

/-- **`critical_connectivity`** (Theorem 1.1). -/
theorem critical_connectivity (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ ∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
    (∀ α ≤ alphaC d,
      Dense (thick ρ (h ω) α) ∧ IsPathConnected (thick ρ (h ω) α) ∧ LocallyPathConnectedSpace (thick ρ (h ω) α) ∧
      ∀ x ∈ thick ρ (h ω) α, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ thick ρ (h ω) α) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
    (∀ α > alphaC d,
      IsTotallyDisconnected (thick ρ (h ω) α) ∧ ((thick ρ (h ω) α).Nonempty → coveringDim (thick ρ (h ω) α) = 0)) := by
  filter_upwards [package_field h13 h1 h12 hd h hh ρ] with ω H
  have h7 := Ph.main_P7a (d := d) (by omega)
  refine ⟨h7.1 _ (Pj.approx_thick H le_rfl), fun α hα => ?_, (Pj.main_P10 ρ (h ω) _ (by omega) H).1⟩
  obtain ⟨hD, hS⟩ := h7.2 _ (Pj.approx_thick H hα)
  obtain ⟨hl, hc, hi⟩ := hS _ Subset.rfl
  exact ⟨hD, hc, hl, hi⟩

/-- **`four_suprema`**. -/
theorem four_suprema (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    {α | HasNonsingletonComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasNonconstantPath (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasUnboundedComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasPathToInfinity (thick ρ (h ω) α)} = Iic (alphaC d) :=
  (package_field h13 h1 h12 hd h hh ρ).mono fun _ H => Pj.levels (by omega) H

/-- **`max_uniform_slope`** (display (1.2)). -/
theorem max_uniform_slope (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ γ : Curve d, γ 0 = x → γ 1 = y → (∀ t, γ t ∈ U) →
        curveSlope ρ (h ω) γ ≤ min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y))) ∧
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
        curveSlope ρ (h ω) γ = min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y)) :=
  (package_field h13 h1 h12 hd h hh ρ).mono fun _ H => Pj.max_in_open Ph.main_P7a (by omega) H

/-- **`approximation`**. -/
theorem approximation (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ γ : Curve d, γ 0 ≠ γ 1 → ∀ δ > 0, ∃ γ' : Curve d, γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧ (∀ t, ‖γ' t - γ t‖ < δ) ∧
      (∀ t ∈ Ioo (0 : I) 1, γ' t ∈ thick ρ (h ω) (alphaC d)) ∧
      curveSlope ρ (h ω) γ' = min (alphaC d : EReal) (min (slope ρ (h ω) (γ 0)) (slope ρ (h ω) (γ 1))) :=
  (package_field h13 h1 h12 hd h hh ρ).mono fun ω H => (Pj.main_P10 ρ (h ω) _ (by omega) H).2.2.2

/-- **`box_crossings`**. -/
theorem box_crossings (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ a b : Fin d → ℝ, (∀ j, a j < b j) → ∀ i : Fin d, ∃ γ : Curve d, γ 0 i = a i ∧ γ 1 i = b i ∧
      (∀ t j, γ t j ∈ Icc (a j) (b j)) ∧ ∀ t, γ t ∈ thick ρ (h ω) (alphaC d) :=
  (package_field h13 h1 h12 hd h hh ρ).mono fun _ H => Ph.main_P7b _ (Pj.approx_thick H le_rfl)

/-- **`supersets`**. -/
theorem supersets (h13 : RT4.StP13) (h1 : X.StS1) (h12 : RT2.StG12) [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P)
    (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ S : Set (Space d), thick ρ (h ω) (alphaC d) ⊆ S → LocallyPathConnectedSpace S ∧ IsPathConnected S :=
  (package_field h13 h1 h12 hd h hh ρ).mono fun _ H S hS =>
    have h7 := ((Ph.main_P7a (d := d) (by omega)).2 _ (Pj.approx_thick H le_rfl)).2 S hS
    ⟨h7.1, h7.2.1⟩

/-! ### The plane, for every field -/

/-- The planar endpoint for every field: almost surely every positive level is totally disconnected, of dimension zero if nonempty. -/
theorem planar_field (h18 : RT4.StP18) [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) :
    ∀ᵐ ω ∂P, ∀ α > 0, IsTotallyDisconnected (thick ρ (h ω) α) ∧ coveringDim (thick ρ (h ω) α) ≤ 0 := by
  have h2 := ST.ae_field le_rfl (Φ := fun g => ∀ α > 0, coveringDim (thick ρ g α) ≤ 0) (fun g c hg α hα => by
    have := hg α hα
    rwa [ST.thick_addConst] at this) (h18.2.2 ρ) hh
  exact h2.mono fun ω H α hα => ⟨isTotallyDisconnected_of_coveringDim_le_zero (H α hα), H α hα⟩

end ThickPoints.Oj
