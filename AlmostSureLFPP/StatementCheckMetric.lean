import AlmostSureLFPP.StatementCutoffs
import AllChargeCovariance.StatementCheckField
import AllChargeCovariance.StatementCheckMetric
import PositiveQMetric.Metric.PlanarBridge
import SupercriticalLQGUniqueness.Frozen.ExistsUnique_isLFPPExponent
import SupercriticalLQGUniqueness.Frozen.Exists_strongLQGMetric_lfppLimit
import SupercriticalLQGUniqueness.Frozen.StrongLQGMetric_unique
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests of `IsLQGMetric`, `IsNormalized`, `expWeight`

* `ofPlane_bijective`: every assignment on `ℝ²` is `ofPlane` of exactly one assignment on `ℂ`.
* `isWholePlaneGFF_toPlane`: `h ↦ h ∘ A` carries the field on `ℝ²` to the field on `ℂ`.
* `exists_isLQGMetric`: for every `d ≥ 2`, `ψ > 0` there are a charge `q` and an LQG metric of charge `q`; `isLQGMetric_unique`: it is unique up to a deterministic factor.
* `ae_isLength`: `D_h` is almost surely a length metric; so `isNormalizedBy_shell_iff`: `IsNormalizedBy (shell a)` is `IsNormalized a`.
* `isNormalized_smul`: a deterministic factor gives `Med T = 1`, if the median is in `(0,∞)`.
* `expWeight_const`: `e^{ψc} · D = e^{ψc} D` for a constant `c`; in particular `expWeight ψ 0 D = D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge AllChargeCovariance LQGMetric.MetricGeometry
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open scoped Distributions ENNReal

namespace AlmostSureLFPP.ST

variable {d : ℕ}

/-! ### `ℂ` and `ℝ²` -/

/-- `χ ↦ χ ∘ A` on the test functions supported in `K`. -/
def pullTestOn (K : Compacts (Space 2)) : 𝓓^{⊤}_{K}(Space 2, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K.map planeIso.symm planeIso.symm.continuous}(ℂ, ℝ) where
  toFun f := ⟨fun y => f (planeIso y), f.contDiff.comp planeIso.contDiff, fun y hy => f.zero_on_compl fun h => hy ⟨_, h, planeIso.symm_apply_apply y⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_pullTestOn (K : Compacts (Space 2)) : Continuous (pullTestOn K) := by
  refine (ContDiffMapSupportedIn.withSeminorms ℝ (Space 2) ℝ ⊤ K).continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ _) _ (.of_real fun i => ⟨{i}, 1, fun f => ?_⟩)
  rw [Finset.sup_singleton, one_mul]
  refine ((pullTestOn K f).seminorm_le_iff ℝ (apply_nonneg _ _) i).2 fun _ x _ => ?_
  have h := planeIso.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) (f : Space 2 → ℝ) x i
  exact (le_of_eq h).trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

/-- `χ ↦ χ ∘ A` from the test functions on `ℝ²` to those on `ℂ`. -/
def pullTest : Test 2 →L[ℝ] LQGMetric.TestC :=
  TestFunction.mkCLM ℝ (fun f => ⟨fun y => f (planeIso y), f.contDiff.comp planeIso.contDiff, f.hasCompactSupport.comp_homeomorph planeIso.toHomeomorph, subset_univ _⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun K _ => (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (Ω := (⊤ : Opens ℂ)) (K := K.map planeIso.symm planeIso.symm.continuous) (subset_univ _)).continuous.comp (continuous_pullTestOn K))

theorem pushTest_apply (χ : LQGMetric.TestC) (y : Space 2) : pushTest χ y = χ (planeIso.symm y) := rfl

theorem pushTest_pullTest (χ : Test 2) : pushTest (pullTest χ) = χ := by
  ext y; change χ (planeIso (planeIso.symm y)) = χ y; rw [planeIso.apply_symm_apply]

theorem pullTest_pushTest (χ : LQGMetric.TestC) : pullTest (pushTest χ) = χ := by
  ext y; change χ (planeIso.symm (planeIso y)) = χ y; rw [planeIso.symm_apply_apply]

/-- `h ↦ h ∘ A` is a bijection of the distributions. -/
theorem toPlane_bijective : Function.Bijective toPlane := by
  refine ⟨fun g g' h => ?_, fun g => ⟨g.comp pullTest, ?_⟩⟩
  · ext χ
    have h1 : g (pushTest (pullTest χ)) = g' (pushTest (pullTest χ)) := congrArg (fun k : LQGMetric.DistC => k (pullTest χ)) h
    rwa [pushTest_pullTest] at h1
  · ext χ
    exact congrArg g (pullTest_pushTest χ)

/-- **Every assignment on `ℝ²` comes from exactly one assignment on `ℂ`.** -/
theorem ofPlane_bijective : Function.Bijective ofPlane := by
  constructor
  · intro D D' h
    funext g
    obtain ⟨k, rfl⟩ := toPlane_bijective.2 g
    refine Subtype.ext (funext fun p => ?_)
    have h1 : (ofPlane D k) (planeIso p.1, planeIso p.2) = (ofPlane D' k) (planeIso p.1, planeIso p.2) := by rw [h]
    change (D (toPlane k)).1 (planeIso.symm (planeIso p.1), planeIso.symm (planeIso p.2)) = (D' (toPlane k)).1 (planeIso.symm (planeIso p.1), planeIso.symm (planeIso p.2)) at h1
    simpa only [planeIso.symm_apply_apply] using h1
  · intro D
    let e : LQGMetric.DistC → Distribution 2 := Function.surjInv toPlane_bijective.2
    refine ⟨fun g => ⟨fun p => D (e g) (planeIso p.1, planeIso p.2), ⟨fun _ => (D (e g)).2.1.1 _, fun _ _ h => planeIso.injective ((D (e g)).2.1.2.1 _ _ h), fun _ _ => (D (e g)).2.1.2.2.1 _ _,
      fun _ _ _ => (D (e g)).2.1.2.2.2 _ _ _⟩, (D (e g)).2.2.comp ((planeIso.continuous.comp continuous_fst).prodMk (planeIso.continuous.comp continuous_snd))⟩, ?_⟩
    funext g
    refine Subtype.ext (funext fun p => ?_)
    change (D (e (toPlane g))).1 (planeIso (planeIso.symm p.1), planeIso (planeIso.symm p.2)) = (D g).1 p
    rw [planeIso.apply_symm_apply, planeIso.apply_symm_apply, show e (toPlane g) = g from toPlane_bijective.1 (Function.surjInv_eq toPlane_bijective.2 _)]

theorem ofPlane_surjective : Function.Surjective ofPlane := ofPlane_bijective.2

theorem integral_planeIso (f : Space 2 → ℝ) : ∫ z : ℂ, f (planeIso z) = ∫ x, f x :=
  planeIso.measurePreserving.integral_comp planeIso.toHomeomorph.measurableEmbedding f

/-- **The field on `ℝ²` is carried to the field on `ℂ`.** -/
theorem isWholePlaneGFF_toPlane {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P) :
    LQGMetric.IsWholePlaneGFF (fun ω => toPlane (h ω)) P := by
  have hh' := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh
  refine (AllChargeCovariance.ST.isWholeSpaceField_iff_GFF _ _).1 ?_
  have hi : ∀ χ : LQGMetric.TestC, ∫ y, pushTest χ y = ∫ x, χ x := fun χ => by
    rw [← integral_planeIso]; simp only [pushTest_apply, planeIso.symm_apply_apply]
  let T : {χ : 𝓓((⊤ : Opens ℂ), ℝ) // ∫ z, χ z = 0} → {χ : 𝓓((⊤ : Opens (Space 2)), ℝ) // ∫ z, χ z = 0} := fun χ => ⟨pushTest χ.1, (hi χ.1).trans χ.2⟩
  refine ⟨AllChargeCovariance.ST.measurable_cylinder_iff.2 fun χ => AllChargeCovariance.ST.measurable_cylinder_iff.1 hh'.measurable (pushTest χ), hh'.gaussian.comp_right T, fun χ => hh'.centered (T χ),
    fun χ χ' => (hh'.covariance_eq (T χ) (T χ')).trans ?_⟩
  rw [← integral_planeIso]
  congr 1; funext x
  rw [← integral_planeIso]
  congr 1; funext y
  change χ.1 (planeIso.symm (planeIso x)) * (-Real.log ‖planeIso x - planeIso y‖) * χ'.1 (planeIso.symm (planeIso y)) = _
  rw [planeIso.symm_apply_apply, planeIso.symm_apply_apply, ← map_sub, planeIso.norm_map]

/-! ### Admissible fields -/

theorem isLGFPlusCont_of_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) : HigherDimLQGMetric.IsLGFPlusCont h P := by
  refine ⟨hh.1.measurable, 0, measurable_const, ?_⟩
  have e : (fun ω => h ω - Distribution.ofFun ⊤ (((0 : Ω → C(Space d, ℝ)) ω : C(Space d, ℝ)) : Space d → ℝ) volume ⊤) = h := funext fun ω => by
    change h ω - Distribution.ofFun ⊤ (0 : Space d → ℝ) volume ⊤ = h ω
    rw [Distribution.ofFun_zero, sub_zero]
  exact (congrArg (fun k => HigherDimLQGMetric.IsWholeSpaceLGF k P) e).mpr hh.1

theorem isGFFPlusCont_toPlane {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) : LQGMetric.IsGFFPlusCont (fun ω => toPlane (h ω)) P := by
  have h1 := isWholePlaneGFF_toPlane hh.1
  refine ⟨h1.measurable, 0, measurable_const, ?_⟩
  have e : (fun ω => toPlane (h ω) - Distribution.ofFun ⊤ (((0 : Ω → C(ℂ, ℝ)) ω : C(ℂ, ℝ)) : ℂ → ℝ) volume ⊤) = fun ω => toPlane (h ω) := funext fun ω => by
    change toPlane (h ω) - Distribution.ofFun ⊤ (0 : ℂ → ℝ) volume ⊤ = toPlane (h ω)
    rw [Distribution.ofFun_zero, sub_zero]
  exact (congrArg (fun k => LQGMetric.IsWholePlaneGFF k P) e).mpr h1

/-! ### Existence and uniqueness -/

/-- **The definition is not empty**: for `d ≥ 2` and `ψ > 0` there is an LQG metric, `q` being the exponent of the planar library if `d = 2` and the set-to-set charge if `d ≥ 3`. -/
theorem exists_isLQGMetric (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) : ∃ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsLQGMetric ψ q D := by
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨q, hq, -⟩ := SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ψ, hψ⟩
    obtain ⟨D, hD, -⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ⟨ψ, hψ⟩ q hq
    exact ⟨q, _, .plane hψ hD⟩
  · have : NeZero d := ⟨by omega⟩
    obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl d (by omega)).1
    obtain ⟨D, hD⟩ := AllChargeCovariance.ST.exists_isStrongMetric hd ⟨κ, hκ⟩ hψ
    exact ⟨_, D, .higher hψ hd hD⟩

/-- Uniqueness up to a deterministic factor, `d = 2`. -/
theorem isLQGMetric_unique_two {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q) {D D' : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D)
    (hD' : IsLQGMetric ψ q D') : ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space 2, D' (h ω) (x, y) = ENNReal.ofReal c * D (h ω) (x, y) := by
  cases hD with
  | higher _ h => omega
  | plane _ hD =>
    cases hD' with
    | higher _ h => omega
    | plane _ hD' =>
      obtain ⟨c, hc, h⟩ := SupercriticalLQGUniqueness.strongLQGMetric_unique ⟨ψ, hψ⟩ q hq _ _ hD hD'
      exact ⟨c, hc, fun P _ g hg => (h P _ (isGFFPlusCont_toPlane hg)).mono fun ω hω x y => hω _ _⟩

/-- Uniqueness up to a deterministic factor, `d ≥ 3`. -/
theorem isLQGMetric_unique_higher (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D D' : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ (setCharge K ψ) D)
    (hD' : IsLQGMetric ψ (setCharge K ψ) D') : ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D' (h ω) (x, y) = ENNReal.ofReal c * D (h ω) (x, y) := by
  cases hD with
  | plane _ _ => omega
  | higher _ _ hD =>
    cases hD' with
    | plane _ _ => omega
    | higher _ _ hD' =>
      obtain ⟨c, hc, h⟩ := AllChargeCovariance.ST.isStrongMetric_unique hd K hψ hD hD'
      exact ⟨c, hc, fun P _ g hg => h P g (isLGFPlusCont_of_normalized hg)⟩

/-! ### Length metrics and the normalization -/

/-- `ofPlane D g` is a length metric if `D_{g∘A}` is. -/
theorem isLength_ofPlane {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} {g : Distribution 2} (h : (D (toPlane g)).IsLengthSpace) : (ofPlane D g).toExtMetric.IsLength := by
  have hM := (LSCMetric.ofPlanar_isLength _).2 h
  intro x y
  let e : (ofPlane D g).toExtMetric.Space ≃ (LSCMetric.ofPlanar (D (toPlane g))).toExtMetric.Space := planeIso.symm.toEquiv
  have h1 := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top (fun a b => by rw [one_mul]; rfl) univ ((ofPlane D g).toExtMetric.pt x) ((ofPlane D g).toExtMetric.pt y)
  rw [one_mul, image_univ_of_surjective e.surjective] at h1
  exact h1.symm.trans (hM (planeIso.symm x) (planeIso.symm y))

/-- **`D_h` is almost surely a length metric**, `d ≥ 2`. -/
theorem ae_isLength {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d)
    (hh : IsNormalizedLGF h P) : ∀ᵐ ω ∂P, (D (h ω)).toExtMetric.IsLength := by
  cases hD with
  | plane _ hD => exact (hD.2.1 P _ (isGFFPlusCont_toPlane hh)).mono fun ω hω => isLength_ofPlane hω
  | higher _ _ hD => exact hD.strong.length P h (isLGFPlusCont_of_normalized hh)

/-- For a length metric the internal distance of `ℝ^d` is the distance. -/
theorem intDist_univ {D : ExtMetric (Space d)} (hD : D.IsLength) (x y : Space d) : AllChargeCovariance.intDist D univ x y = D (x, y) := by
  have hi : D.pt '' univ = univ := image_univ_of_surjective fun z => ⟨z, rfl⟩
  change internalEDist (D.pt '' univ) _ _ = _
  rw [hi]; exact hD x y

/-- **`Med N(D_h) = 1` for `N = shell a` is the normalization of page 1.** -/
theorem isNormalizedBy_shell_iff (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (a : ℝ) : IsNormalizedBy (shell a) D ↔ IsNormalized a D := by
  obtain ⟨h1, h2, -⟩ := HigherDimLQGMetric.normLGFLaw_spec d hd
  have h : (fun h => shell a (AllChargeCovariance.intDist (D h).toExtMetric)) =ᵐ[normLGFLaw d] fun h => crossT (D h) a (2 * a) :=
    (ae_isLength hD (normLGFLaw d) id h2).mono fun ω hω => congrArg (fun F => crossT F a (2 * a)) (funext fun p => intDist_univ hω p.1 p.2)
  unfold IsNormalizedBy IsNormalized
  rw [lowerMed_congr h]

/-- `c · D`, `0 < c < ∞`. -/
def smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) : LSCMetric (Space d) :=
  ⟨fun p => ENNReal.ofReal c * D p, ⟨fun x => by simp [D.2.1.1 x], fun x y h => D.2.1.2.1 x y ((mul_eq_zero.1 h).resolve_left (ENNReal.ofReal_pos.2 hc).ne'),
    fun x y => congrArg (ENNReal.ofReal c * ·) (D.2.1.2.2.1 x y), fun x y z => by change _ ≤ ENNReal.ofReal c * D (x, y) + ENNReal.ofReal c * D (y, z); rw [← mul_add]; exact mul_le_mul_right (D.2.1.2.2.2 x y z) _⟩,
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous D.2.2 fun _ _ h => mul_le_mul_right h _⟩

/-- **The normalization is reached by a deterministic factor**, if the median of `T(D_h)` is `m ∈ (0,∞)`. -/
theorem isNormalized_smul {a m : ℝ} (hm : 0 < m) {D : Distribution d → LSCMetric (Space d)} (h : lowerMed (normLGFLaw d) (fun h => crossT (D h) a (2 * a)) = ENNReal.ofReal m) :
    IsNormalized a fun g => smul m⁻¹ (inv_pos.2 hm) (D g) := by
  have h0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hm)).ne'
  have e : ∀ g, crossT (smul m⁻¹ (inv_pos.2 hm) (D g)) a (2 * a) = ENNReal.ofReal m⁻¹ * crossT (D g) a (2 * a) := fun g => setDist_mul _ h0 ENNReal.ofReal_ne_top _ _ _
  unfold IsNormalized
  simp only [e]
  rw [lowerMed_mul h0 ENNReal.ofReal_ne_top, h, ← ENNReal.ofReal_mul (inv_pos.2 hm).le, inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one]

/-- Two proportional normalized metrics are equal: the factor is `1`. -/
theorem factor_eq_one {a c : ℝ} (hc : 0 < c) {D D' : Distribution d → LSCMetric (Space d)} (hD : IsNormalized a D) (hD' : IsNormalized a D')
    (h : ∀ᵐ g ∂(normLGFLaw d), ∀ x y : Space d, D' g (x, y) = ENNReal.ofReal c * D g (x, y)) : c = 1 := by
  have h0 := (ENNReal.ofReal_pos.2 hc).ne'
  have e : (fun g => crossT (D' g) a (2 * a)) =ᵐ[normLGFLaw d] fun g => ENNReal.ofReal c * crossT (D g) a (2 * a) := h.mono fun g hg => by
    have : (D' g : Space d × Space d → ℝ≥0∞) = fun p => ENNReal.ofReal c * D g p := funext fun p => hg p.1 p.2
    change crossT (D' g) a (2 * a) = _
    rw [this]; exact setDist_mul _ h0 ENNReal.ofReal_ne_top _ _ _
  unfold IsNormalized at hD hD'
  rw [lowerMed_congr e, lowerMed_mul h0 ENNReal.ofReal_ne_top, hD, mul_one, ← ENNReal.ofReal_one] at hD'
  exact (ENNReal.ofReal_eq_ofReal_iff hc.le zero_le_one).1 hD'

/-! ### `e^{ψf} · D` -/

/-- For a constant function the weighted metric is the multiple. -/
theorem expWeight_const (ψ c : ℝ) {D : LSCMetric (Space d)} (hD : D.toExtMetric.IsLength) (p : Space d × Space d) : expWeight ψ (fun _ => c) D p = ENNReal.ofReal (Real.exp (ψ * c)) * D p :=
  weyl_const D.toExtMetric hD (Real.exp_pos _) p.1 p.2

/-- For `f = 0` the limit in `ConvergesAlmostSurely.perturbed` is `D_h`. -/
theorem expWeight_zero (ψ : ℝ) {D : LSCMetric (Space d)} (hD : D.toExtMetric.IsLength) : expWeight ψ (fun _ => 0) D = D :=
  funext fun p => by rw [expWeight_const ψ 0 hD, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end AlmostSureLFPP.ST
