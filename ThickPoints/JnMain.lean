import ThickPoints.JnInputs
import ThickPoints.OhFinal
import ThickPoints.OtKernelMain
import ThickPoints.NkPlane
import ThickPoints.OjTheorems
import ThickPoints.MgFinal
import ThickPoints.OrMain
import ThickPoints.StatementBCheckLogic

/-!
# The main theorems, without hypotheses

Every theorem has the text and the name of a theorem of `Proofs.lean`, where its comment stands. The proofs follow from the steps of `JnInputs.lean`.
Three theorems use the strict comparison (12.1): `strict_comparison`, `alphaC_strictMono`, `critical_dimension_one`. They are at the end, from the step M20.

`StatementBKernels.lean` is imported for the words `insertionK`, `insertedHeightK`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open PositiveQMetric
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Jn

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Theorem 1.1, display (1.2), the first formula -/

theorem alphaC_bounds (hd : 3 ≤ d) : 0 < alphaC d ∧ alphaC d ≤ √(2 * ((d : ℝ) - 1)) :=
  Oj.alphaC_bounds P13 S1 S4 G12 hd

theorem critical_connectivity [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ ∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
    (∀ α ≤ alphaC d,
      Dense (thick ρ (h ω) α) ∧ IsPathConnected (thick ρ (h ω) α) ∧ LocallyPathConnectedSpace (thick ρ (h ω) α) ∧
      ∀ x ∈ thick ρ (h ω) α, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ thick ρ (h ω) α) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
    (∀ α > alphaC d,
      IsTotallyDisconnected (thick ρ (h ω) α) ∧ ((thick ρ (h ω) α).Nonempty → coveringDim (thick ρ (h ω) α) = 0)) :=
  Oj.critical_connectivity P13 S1 G12 hd h hh ρ

theorem four_suprema [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    {α | HasNonsingletonComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasNonconstantPath (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasUnboundedComponent (thick ρ (h ω) α)} = Iic (alphaC d) ∧
    {α | HasPathToInfinity (thick ρ (h ω) α)} = Iic (alphaC d) :=
  Oj.four_suprema P13 S1 G12 hd h hh ρ

theorem max_uniform_slope [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ γ : Curve d, γ 0 = x → γ 1 = y → (∀ t, γ t ∈ U) →
        curveSlope ρ (h ω) γ ≤ min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y))) ∧
      ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ (∀ t ∈ Ioo (0 : I) 1, γ t ∈ thick ρ (h ω) (alphaC d)) ∧
        curveSlope ρ (h ω) γ = min (alphaC d : EReal) (min (slope ρ (h ω) x) (slope ρ (h ω) y)) :=
  Oj.max_uniform_slope P13 S1 G12 hd h hh ρ

theorem approximation [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ γ : Curve d, γ 0 ≠ γ 1 → ∀ δ > 0, ∃ γ' : Curve d, γ' 0 = γ 0 ∧ γ' 1 = γ 1 ∧ (∀ t, ‖γ' t - γ t‖ < δ) ∧
      (∀ t ∈ Ioo (0 : I) 1, γ' t ∈ thick ρ (h ω) (alphaC d)) ∧
      curveSlope ρ (h ω) γ' = min (alphaC d : EReal) (min (slope ρ (h ω) (γ 0)) (slope ρ (h ω) (γ 1))) :=
  Oj.approximation P13 S1 G12 hd h hh ρ

theorem box_crossings [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ a b : Fin d → ℝ, (∀ j, a j < b j) → ∀ i : Fin d, ∃ γ : Curve d, γ 0 i = a i ∧ γ 1 i = b i ∧
      (∀ t j, γ t j ∈ Icc (a j) (b j)) ∧ ∀ t, γ t ∈ thick ρ (h ω) (alphaC d) :=
  Oj.box_crossings P13 S1 G12 hd h hh ρ

theorem supersets [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ S : Set (Space d), thick ρ (h ω) (alphaC d) ⊆ S → LocallyPathConnectedSpace S ∧ IsPathConnected S :=
  Oj.supersets P13 S1 G12 hd h hh ρ

theorem first_formula (hd : 2 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d)) :=
  Oj.first_formula P13 S1 G12 P18 hd W hW H hH

/-! ### The first formula for every kernel -/

theorem first_formula_kernel {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 2 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => 1 / (n * Real.log 2) * annularHeight fun x => H n x ω) atTop (𝓝 (alphaC d)) :=
  Oj.first_formula_kernel P13 S1 G12 P18 hd K hK W hW H hH

/-! ### Theorems 1.2 and 11.1 -/

theorem alphaC_two : alphaC 2 = 0 :=
  P18.1

theorem planar_disconnection [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α > 0, IsTotallyDisconnected (thick ρ (h ω) α) ∧ coveringDim (thick ρ (h ω) α) ≤ 0 :=
  Oj.planar_field P18 h hh ρ

/-- The assertions of Theorem 1.2 (without the monotonicity) and of the remark on disks, for one family of sets `T_α`. -/
def Levels (T : ℝ → Set (Space d)) : Prop :=
  (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty → dimH (T α ∩ U) = ENNReal.ofReal (d - α ^ 2 / 2)) ∧
  (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
    1 ≤ coveringDim ↥(T α ∩ U) ∧ coveringDim ↥(T α ∩ U) ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) ∧
  (∀ α ∈ Ioc (alphaC (d - 1)) (alphaC d), ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(T α ∩ U) = 1) ∧
  coveringDim ↥(⋃ α ∈ Ioi (0 : ℝ), T α) ≤ ((d - 2 : ℕ) : WithBot ℕ∞) ∧
  (∀ U : Set (Space d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ T (alphaC d) ∩ U) ∧
  ∀ α > 0, ¬ ∃ f : C(Metric.closedBall (0 : Space (d - 1)) 1, Space d), Function.Injective f ∧ ∀ v, f v ∈ T α

/-- Theorem 1.2 for almost every field and every representative: (1.3), (1.4), the interval `(α_c(d-1), α_c(d)]`, the union of the positive levels, simple closed curves, embedded disks. -/
theorem ae_levels [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P, Levels (thick ρ (h ω)) := by
  refine ST.ae_field (by omega) (Φ := fun g => Levels (thick ρ g)) (fun g c hg => ?_) ?_ hh
  · rwa [show thick ρ (HigherDimLQGMetric.addConst g c) = thick ρ g from funext (ST.thick_addConst ρ g c)] at hg
  have hs := Oj.slope_alphaC P13 S1 G12 hd
  have hJ : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, ST.Joining (thick ρ g (alphaC d)) :=
    (P13 _ hd (hs.2 _ ST.isBandKernel_ballKernel) hs.1 ρ).mono fun _ H => (P7a (by omega)).1 _ (Pj.approx_thick H le_rfl)
  filter_upwards [Or.ae_outcome D15 hd P18.1 ρ hJ, D14 (by omega) ρ] with g h1 h2
  refine ⟨fun α h0 hα => h2 α h0 ((hα.trans (alphaC_bounds hd).2).trans_lt (Real.sqrt_lt_sqrt ?_ (by linarith))), h1⟩
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem geometry_of_level_sets [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
      dimH (thick ρ (h ω) α ∩ U) = ENNReal.ofReal (d - α ^ 2 / 2) ∧
      1 ≤ coveringDim ↥(thick ρ (h ω) α ∩ U) ∧ coveringDim ↥(thick ρ (h ω) α ∩ U) ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) ∧
    (∀ α ∈ Ioc (alphaC (d - 1)) (alphaC d), ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ (h ω) α ∩ U) = 1) ∧
    coveringDim ↥(⋃ α ∈ Ioi (0 : ℝ), thick ρ (h ω) α) ≤ ((d - 2 : ℕ) : WithBot ℕ∞) ∧
    ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ thick ρ (h ω) (alphaC d) ∩ U :=
  (ae_levels hd h hh ρ).mono fun _ H => ⟨fun α h0 hα U hU hne => ⟨H.1 α h0 hα U hU hne, H.2.1 α h0 hα U hU hne⟩, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1⟩

theorem no_embedded_disk [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ α > 0, ¬ ∃ f : C(Metric.closedBall (0 : Space (d - 1)) 1, Space d), Function.Injective f ∧ ∀ v, f v ∈ thick ρ (h ω) α :=
  (ae_levels hd h hh ρ).mono fun _ H => H.2.2.2.2.2

theorem graphs_in_thick_sets : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < c₁ ∧
    ∀ (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (_ : IsLogField h P) (ρ : SmoothDensity d),
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty →
        ∃ (a : Fin k → ℝ) (r : ℝ) (f : (Fin k → ℝ) → Fin (d - k) → ℝ), 0 < r ∧ ContinuousOn f (Icc a fun i => a i + r) ∧
          ∀ v ∈ Icc a fun i => a i + r, graphPoint v (f v) ∈ thick ρ (h ω) (c₁ * √d) ∩ U) ∧
      (1 ≤ c₀ * d → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → ∀ α, 0 < α → α ≤ c₁ * √d →
        ((⌊c₀ * d⌋₊ : ℕ) : WithBot ℕ∞) ≤ coveringDim ↥(thick ρ (h ω) α ∩ U)) :=
  Mg.graphs_in_thick_sets

theorem alphaC_order : alphaC =Θ[atTop] fun d : ℕ => √d :=
  Mg.alphaC_order fun _ hd => alphaC_bounds hd

/-! ### Negative levels in the plane -/

theorem planar_negative_levels [IsProbabilityMeasure P] (h : Ω → Distribution 2) (hh : IsLogField h P) (ρ : SmoothDensity 2) : ∀ᵐ ω ∂P,
    ∀ α < 0, HasNonsingletonComponent (thick ρ (h ω) α) :=
  Nk.main_planar_negative_levels h hh ρ

/-! ### Theorem 10.1, Corollaries 9.1 and 9.2 -/

theorem lfppExponent_spec (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : IsLFPPExponent d ξ (lfppExponent d ξ) ∧ ∀ Q, IsLFPPExponent d ξ Q → Q = lfppExponent d ξ :=
  Oh.lfppExponent_spec L8a L8c hd hξ

theorem distance_exponents (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ)) :=
  Oh.distance_exponents L8a L8c L8a L8c hd hξ W hW H hH

theorem alphaC_add_lfppExponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) : 0 ≤ alphaC d + lfppExponent d ξ ∧ alphaC d + lfppExponent d ξ ≤ d / ξ := by
  obtain ⟨q, hq⟩ := Oh.exists_isCharge (d := d) (by omega) ξ
  have h := L8b (by omega) hξ hq (ballKernel d) ST.isBandKernel_ballKernel ((Oj.slope_alphaC P13 S1 G12 hd).2 _ ST.isBandKernel_ballKernel)
  rw [(L8d hd hξ hq).2.2.1]
  constructor <;> linarith [h.1, h.2]

theorem second_formula (hd : 3 ≤ d) : Tendsto (fun ξ : ℝ => -lfppExponent d ξ) atTop (𝓝 (alphaC d)) :=
  ST2.second_formula_of_bounds fun _ hξ => alphaC_add_lfppExponent hd hξ

theorem point_to_point (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β)) :=
  Oh.point_to_point L8a L8c L8a L8c hd hξ W hW H hH hU hUc hx hy hxy

theorem point_to_point_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (m : ℕ → ℝ) (hm : ∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) :=
  Oh.point_to_point_exponent L8a L8c L8a L8c hd hξ W hW H hH hU hUc hx hy hxy m hm

theorem endpoint_strengths (hd : 3 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeight β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertion j x y z) γ =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) :=
  Ot.main_endpoint_strengths_kernel hd _ ST.isBandKernel_ballKernel W hW H hH

theorem endpoint_strengths_fixed (hd : 3 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) {x y : Space d} (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
      Tendsto (fun j : ℕ => insertedHeight β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β)) :=
  Ot.main_endpoint_strengths_fixed_kernel hd _ ST.isBandKernel_ballKernel W hW H hH hxy

theorem typical_chaos_points [IsProbabilityMeasure P] (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b < √(2 * d)) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) (M : Ω → Measure (Space d)) (hM : IsChaos P b h M) : ∀ᵐ ω ∂P,
    (Dense (thick ρ (h ω) (min (alphaC d) b)) ∧ IsPathConnected (thick ρ (h ω) (min (alphaC d) b)) ∧ M ω (thick ρ (h ω) (min (alphaC d) b))ᶜ = 0) ∧
    ∃ S : Set (Space d), M ω Sᶜ = 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ ((min (alphaC d) b : ℝ) : EReal) ≤ curveSlope ρ (h ω) γ :=
  D19 hd hb hb' P h M hh hM ρ

theorem exists_field_of_bands (hd : 2 ≤ d) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) x :=
  Ot.main_exists_field_of_bands_kernel hd _ ST.isBandKernel_ballKernel W hW H hH

theorem lfppExponent_eq_setCharge (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : NoiseKernel d) : lfppExponent d ξ = AllChargeCovariance.setCharge K ξ :=
  Oh.lfppExponent_eq_setCharge L8a L8c hd hξ K

/-! ### Theorem 10.1 and Corollary 9.1 for every kernel -/

theorem distance_exponents_kernel (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal) (m n)) →
        Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * lfppExponent d ξ)) :=
  Oh.main_distance_exponents_kernel hd hξ K hK W hW H hH

theorem point_to_point_kernel (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (∀ᵐ ω ∂P, ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertionK K n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β))) ∧
    ∀ m : ℕ → ℝ, (∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) →
      Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) :=
  Oh.main_point_to_point_kernel hd hξ K hK W hW H hH hU hUc hx hy hxy

theorem endpoint_strengths_kernel (hd : 3 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeightK K β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertionK K j x y z) γ =
        min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) :=
  Ot.main_endpoint_strengths_kernel hd K hK W hW H hH

theorem endpoint_strengths_fixed_kernel (hd : 3 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) {x y : Space d} (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
      Tendsto (fun j : ℕ => insertedHeightK K β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β)) :=
  Ot.main_endpoint_strengths_fixed_kernel hd K hK W hW H hH hxy

theorem exists_field_of_bands_kernel (hd : 2 ≤ d) (K : Space d → ℝ) (hK : IsBandKernel K) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W)
    (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W K H) :
    ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ x, slope ρ (h ω) x = bandSlope (fun n z => H n z ω) x :=
  Ot.main_exists_field_of_bands_kernel hd K hK W hW H hH

/-! ### The theorems which use the strict comparison (12.1), from the step M20 -/

theorem alphaC_strictMono : StrictMonoOn alphaC (Ici 2) :=
  M20.2

theorem strict_comparison (hd : 3 ≤ d) : alphaC (d - 1) < alphaC d :=
  M20.1 d hd

theorem critical_dimension_one [IsProbabilityMeasure P] (hd : 3 ≤ d) (h : Ω → Distribution d) (hh : IsLogField h P) (ρ : SmoothDensity d) : ∀ᵐ ω ∂P,
    ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ (h ω) (alphaC d) ∩ U) = 1 :=
  (geometry_of_level_sets hd h hh ρ).mono fun _ H U hU hne => H.2.1 _ ⟨M20.1 d hd, le_rfl⟩ U hU hne

end ThickPoints.Jn
