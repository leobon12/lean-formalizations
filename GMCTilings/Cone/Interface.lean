import GMCTilings.Cone.ConeLaw
import GMCTilings.Cone.FaithfulWeak
import GMCTilings.Interfaces.Inputs

/-!
# Block C's deliverables, against the statement surface

From `FieldLawInput`, the one named input from block A:
* the cone half of `RadialLawInput` (GST-W7, `Interfaces/Inputs.lean`), field by field, and `radialLawInput_of_field`;
* the prototype anchors of ARCHITECTURE §3.3: items 2 (`coneRadialLaw_isProbability'`), 3 (`sphericalLaw_isProbability'`), 4 (`exists_isAlphaQuantumCone'`, `Cone/ConeLaw.lean`),
  5 (`map_eq_of_isAlphaQuantumCone`, `Cone/ConeLaw.lean`), 6 (`tendsto_levelAverage'`, with the rate `tvOn_levelAverage_le`), 7 (`eq_coneRadialLaw_of_isFirstPassageLimit'`);
* T2C.5 (`eq_map_restrict_coneRadialLaw`) and T2C.6 (`isAlphaQuantumCone_of_isFirstPassageCone`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace GMCTilings
namespace Cone

open HigherDimLQGMetric

/-- **The named input from block A:** `lgfRadialLaw d` is a probability law with `S_0 = 0`, stationary increments, sublinear paths, Gaussian marginals of variance at most
`|t| + C`, and a second moment of the supremum over a unit interval. These are T2 Lemmas 2.B, 2.C. -/
def FieldLawInput : Prop := ∀ d : ℕ, 3 ≤ d → RadialInput (lgfRadialLaw d)

section Fields

variable (hA : FieldLawInput)
include hA

theorem cone_prob (d : ℕ) (hd : 3 ≤ d) (κ : ℝ) (hκ : 0 < κ) : IsProbabilityMeasure (coneRadialLaw d κ) ∧
    AEMeasurable (fun S => ((recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t => pathShift t S) (lgfRadialLaw d) :=
  ⟨(hA d hd).isProbabilityMeasure_coneRadialLaw hκ, aemeasurable_recKernel hκ (hA d hd).sublinear⟩

theorem cone_sublinear (d : ℕ) (hd : 3 ≤ d) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᵐ S ∂coneRadialLaw d κ, Tendsto (fun t : ℝ => S t / |t|) (cocompact ℝ) (𝓝 0) := by
  filter_upwards [(hA d hd).ae_sublinear_coneRadialLaw hκ] with S hS
  exact (isSublinear_iff_tendsto S).1 hS

theorem cone_positive (d : ℕ) (hd : 3 ≤ d) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᵐ S ∂coneRadialLaw d κ, ∀ t : ℝ, t < 0 → 0 < S t - κ * t :=
  (hA d hd).ae_pos_coneRadialLaw hκ

theorem level_stationary (d : ℕ) (hd : 3 ≤ d) (κ a : ℝ) (hκ : 0 < κ) :
    (∀ᵐ S ∂coneRadialLaw d κ, {t : ℝ | S t - κ * t = -a}.Nonempty) ∧
      (coneRadialLaw d κ).map (fun S => pathShift (firstPassage κ S a) S) = coneRadialLaw d κ := by
  refine ⟨?_, (hA d hd).map_recenter_coneRadialLaw hκ a⟩
  filter_upwards [(hA d hd).ae_sublinear_coneRadialLaw hκ] with S hS
  exact ⟨_, (isLeast_firstPassage hκ hS a).1⟩

theorem scaling (d : ℕ) (γ : ℝ) (hγ : InRange d γ)
    (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (hP : IsProbabilityMeasure P) (h : Ω → DistRd d)
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) (a : ℝ) :
    ∃ r : DistRd d → ℝ, Measurable r ∧ (∀ f, 0 < r f) ∧
      (∀ᵐ ω ∂P, r (h ω) = Real.exp (-firstPassage (kappa d γ) (conePath (alpha d γ) (h ω)) a)) ∧
      AEMeasurable (fun ω => coneMove (coupling d γ) 0 (r (h ω)) a (h ω)) P ∧
      P.map (fun ω => coneMove (coupling d γ) 0 (r (h ω)) a (h ω)) = P.map h :=
  scaling_cone hγ.three_le (hA d hγ.three_le) hγ.kappa_pos (by simp [kappa]) H a

/-- **`RadialLawInput`**, from block A's fields. -/
theorem radialLawInput_of_field
    (hma : ∀ d : ℕ, 3 ≤ d → ∃ q : ℝ → ℝ, MeasureTheory.IntegrableOn q (Set.Ioi 0) ∧ (∫ u in Set.Ioi (0 : ℝ), q u) = 1 ∧
      (∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → |q u| ≤ C * Real.exp (-2 * u)) ∧
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (B : ℝ → Ω → ℝ), IsTwoSidedBM B P →
        ∀ (n : ℕ) (t : Fin n → ℝ), P.map (fun ω i => ∫ u in Set.Ioi (0 : ℝ), q u * (B (t i - u) ω - B (-u) ω)) =
          (lgfRadialLaw d).map fun S i => S (t i)) : RadialLawInput where
  movingAverage := hma
  aemeasurable_radialPath _ hd := Cone.aemeasurable_radialPath (by omega)
  aemeasurable_sphericalPart _ _ := measurable_sphericalPart.aemeasurable
  lgf_shift d hd := (hA d hd).shift
  lgf_sublinear d hd := by
    filter_upwards [(hA d hd).sublinear] with S hS
    exact (isSublinear_iff_tendsto S).1 hS
  cone_prob := cone_prob hA
  cone_sublinear := cone_sublinear hA
  cone_positive := cone_positive hA
  level_stationary := level_stationary hA
  scaling := scaling hA

/-- ARCHITECTURE §3.3, item 2. -/
theorem coneRadialLaw_isProbability' {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) : IsProbabilityMeasure (coneRadialLaw d κ) :=
  (cone_prob hA d hd κ hκ).1

/-- ARCHITECTURE §3.3, item 4. -/
theorem exists_cone {d : ℕ} (hd : 3 ≤ d) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d α κ h P :=
  exists_isAlphaQuantumCone' hd (hA d hd) α hκ

end Fields

/-- ARCHITECTURE §3.3, item 3; needs no input. -/
theorem sphericalLaw_isProbability' {d : ℕ} (hd : 2 ≤ d) : IsProbabilityMeasure (sphericalLaw d) :=
  isProbabilityMeasure_sphericalLaw hd

/-! ### (2.c) in terms of `tvOn` and `firstPassageLaw` -/

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

/-- (2.c) as a bound on `tvOn`. -/
theorem tvOn_levelAvg_le (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS) (a : ℝ) {N : ℝ}
    (hN : 0 < N) (T : ℝ) :
    tvOn T (levelAvg P κ a N) (palmLaw P κ) ≤ (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + cS) + √(N / κ)) / N := by
  have hc0 : 0 ≤ cS := by
    have h := hc 0 le_rfl
    have h' : 0 ≤ ∫ S, |S 0| ∂P := integral_nonneg fun _ => abs_nonneg _
    simpa using h'.trans h
  have hD : 0 ≤ ∫ S, drawdown κ S 0 ∂P := integral_nonneg_of_ae (by
    filter_upwards [hP.sublinear] with S hS using drawdown_nonneg hP.pos hS 0)
  have hnn : 0 ≤ (|a| + (2 * ∫ S, drawdown κ S 0 ∂P + cS) + √(N / κ)) / N := by positivity
  refine Real.iSup_le (fun A => Real.iSup_le (fun hAm => ?_) hnn) hnn
  rw [Real.norm_eq_abs]
  exact hP.abs_levelAvg_sub_palmLaw_le hc a hN (tailSigma_le_borel T A hAm)

end RecordLaw

theorem levelAverage_eq (d : ℕ) (κ b : ℝ) :
    (ENNReal.ofReal b)⁻¹ • (volume.restrict (Set.Ioc 0 b)).bind (firstPassageLaw d κ) = levelAvg (lgfRadialLaw d) κ 0 b := by
  rw [levelAvg, zero_add]
  rfl

section Faithful

variable {d : ℕ} (hA : RadialInput (lgfRadialLaw d)) {κ : ℝ} (hκ : 0 < κ)
include hA hκ

omit hκ in
/-- The constant `c_S` for `lgfRadialLaw d`, on `T ≥ 0`. -/
theorem exists_abs_bound : ∃ cS : ℝ, ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂(lgfRadialLaw d) ≤ √T + cS := by
  obtain ⟨cS, -, hc⟩ := hA.integral_abs_le
  exact ⟨cS, fun T hT => by simpa [abs_of_nonneg hT] using hc T⟩

/-- **(2.c), at rate `O(b^{-1/2})`,** on `[T, ∞)` for every `T`. -/
theorem tvOn_levelAverage_le : ∃ c₀ : ℝ, ∀ (T b : ℝ), 0 < b →
    tvOn T ((ENNReal.ofReal b)⁻¹ • (volume.restrict (Set.Ioc 0 b)).bind (firstPassageLaw d κ)) (coneRadialLaw d κ) ≤
      (c₀ + √(b / κ)) / b := by
  obtain ⟨cS, hc⟩ := exists_abs_bound hA
  refine ⟨|(0 : ℝ)| + (2 * ∫ S, drawdown κ S 0 ∂(lgfRadialLaw d) + cS), fun T b hb => ?_⟩
  rw [levelAverage_eq, coneRadialLaw_eq_palmLaw]
  exact (hA.recordLaw hκ).tvOn_levelAvg_le hc 0 hb T

/-- ARCHITECTURE §3.3, item 6. -/
theorem tendsto_levelAverage' (T : ℝ) :
    Tendsto (fun b : ℝ => tvOn T
      ((ENNReal.ofReal b)⁻¹ • (volume.restrict (Set.Ioc 0 b)).bind (firstPassageLaw d κ)) (coneRadialLaw d κ))
      atTop (𝓝 0) := by
  obtain ⟨c₀, hc₀⟩ := tvOn_levelAverage_le hA hκ
  refine squeeze_zero' (Eventually.of_forall fun b => ?_) ?_ (tendsto_levelBound c₀ hκ)
  · refine Real.iSup_nonneg fun A => Real.iSup_nonneg fun _ => norm_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb using hc₀ T b hb

/-- **Faithfulness lemma of ruling G10**, ARCHITECTURE §3.3 item 7: a first-passage limit law in the total-variation sense of [1, Thm C], [2, Thm B] equals `P^rec`. -/
theorem eq_coneRadialLaw_of_isFirstPassageLimit' {Q : Measure C(ℝ, ℝ)} [IsProbabilityMeasure Q] (hQ : IsFirstPassageLimit d κ Q) :
    Q = coneRadialLaw d κ := by
  obtain ⟨cS, hc⟩ := exists_abs_bound hA
  exact (hA.recordLaw hκ).eq_palmLaw_of_tvOn hc hQ

/-- **Lemma T2C.5**, the weak form (2C.b). -/
theorem eq_map_restrict_coneRadialLaw {T : ℝ} {μ : Measure C(Ici T, ℝ)} [IsProbabilityMeasure μ]
    (hlim : ∀ F : C(Ici T, ℝ) →ᵇ ℝ, Tendsto (fun y => ∫ S, F (restrictPath T S) ∂firstPassageLaw d κ y) atTop (𝓝 (∫ x, F x ∂μ))) :
    μ = (coneRadialLaw d κ).map (restrictPath T) := by
  obtain ⟨cS, hc⟩ := exists_abs_bound hA
  exact (hA.recordLaw hκ).eq_map_restrict_palmLaw hc hlim

end Faithful

/-- The `α`-quantum cone of the sources [1, Def 2.11], [2, Def 2.1]: the radial part is a first-passage limit `Q`, and the spherical part is as in `IsAlphaQuantumCone`. -/
structure IsFirstPassageCone (d : ℕ) (α κ : ℝ) (Q : Measure C(ℝ, ℝ)) {Ω : Type*} [MeasurableSpace Ω] (h : Ω → DistRd d)
    (P : Measure Ω) : Prop where
  limit : IsFirstPassageLimit d κ Q
  measurable : Measurable h
  continuous_radial : ∀ᵐ ω ∂P, Continuous (radialProfile (h ω))
  radial_law : P.map (fun ω => conePath α (h ω)) = Q
  spherical_law : P.map (fun ω => sphericalPart (h ω)) = sphericalLaw d
  indep : IndepFun (fun ω => conePath α (h ω)) (fun ω => sphericalPart (h ω)) P

/-- **Corollary T2C.6**: the cone of the sources, whenever the limit exists, is the cone here. So every clause of Theorem 1.1, a statement about the law of `h`, is literally
that clause for the sources' cone. -/
theorem isAlphaQuantumCone_of_isFirstPassageCone {d : ℕ} (hA : RadialInput (lgfRadialLaw d)) {α κ : ℝ} (hκ : 0 < κ)
    {Q : Measure C(ℝ, ℝ)} [IsProbabilityMeasure Q] {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} {P : Measure Ω}
    (H : IsFirstPassageCone d α κ Q h P) : IsAlphaQuantumCone d α κ h P := by
  have hQ := eq_coneRadialLaw_of_isFirstPassageLimit' hA hκ H.limit
  exact ⟨H.measurable, H.continuous_radial, H.radial_law.trans hQ, H.spherical_law, H.indep⟩

end Cone
end GMCTilings
