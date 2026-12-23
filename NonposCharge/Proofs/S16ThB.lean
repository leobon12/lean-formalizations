import NonposCharge.Proofs.S15ThA
import NonposCharge.Proofs.S16Chn
import NonposCharge.Proofs.S16Cmp
import NonposCharge.Proofs.S16Cnt
import NonposCharge.Proofs.S16CrsBar
import NonposCharge.Proofs.S16CrsZero
import NonposCharge.Proofs.S16Set

/-!
# Theorem B (`thm:B`, Theorem 16.28)

`NonposCharge.Proofs.TheoremB` has all clauses of Theorem B of the paper, in the order of the paper; `D` is any normalized strong assignment (Theorem A: there is exactly one).
The normalization `Med = 1` of `D` is not used.

| clause | from |
|---|---|
| charge of the paper = charge of the text | `S15ThA.charge_eq` (`median_exponents`) |
| one separable dense component | `component` |
| fixed points | `barriers` (a), for all `q ≤ 0` |
| (i) `q = 0` | `charge_zero` |
| (ii) `q < 0` | `charge_negative` |
| (1.5) holds if `q > -√2` | `continua_finite` |
| (1.5) fails if `q ≤ -√2`; segments | `polar_sets`, `sigmaFiniteHausdorff_segment` |
| polar sets | `polar_sets` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

namespace S16ThB

/-- For `q ≤ -√2`, `q²/2 ≥ 1`. -/
theorem one_le_sq_div_two {q : ℝ} (hq : q ≤ -√2) : 1 ≤ q ^ 2 / 2 := by
  have h1 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- There are two disjoint nondegenerate segments. -/
theorem exists_disjoint_segments (hd : 3 ≤ d) :
    ∃ x y x' y' : Space d, x ≠ y ∧ x' ≠ y' ∧ Disjoint (segment ℝ x y) (segment ℝ x' y') := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by simp [i, j] at h
  let e : Space d := EuclideanSpace.single i 1
  let v : Space d := EuclideanSpace.single j 1
  have he : e ≠ 0 := fun h => by simpa [e] using congrArg (fun x : Space d => x i) h
  refine ⟨0, e, v, v + e, he.symm, fun h => he (left_eq_add.1 h), Set.disjoint_left.2 ?_⟩
  rintro z ⟨a, b, -, -, -, rfl⟩ ⟨a', b', -, -, hab', h⟩
  have h1 := congrArg (fun x : Space d => x j) h
  simp [e, v, hij.symm] at h1
  linarith

/-- **Theorem 16.28(e)**, second part: for `q ≤ -√2`, disjoint segments have infinite distance, for every admissible input. -/
theorem segments (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq2 : charge K ξ ≤ -√2) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) (U : Set (Space d)) (x y x' y' : Space d) (hdisj : Disjoint (segment ℝ x y) (segment ℝ x' y'))
    {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) :
    ∀ᵐ ω ∂P₁, distIn (X (η ω)).toExtMetric U (segment ℝ x y) (segment ℝ x' y') = ∞ := by
  have hq : charge K ξ < 0 := hq2.trans_lt (neg_neg_iff_pos.2 (Real.sqrt_pos.2 two_pos))
  filter_upwards [polar_sets hd hξ hq hX (sigmaFiniteHausdorff_segment (one_le_sq_div_two hq2) x y) P₁ η hη] with ω hω
  exact distIn_eq_top_of_singular U hω hdisj

/-- **Theorem 16.28(e)**, first part: condition (1.5) holds precisely when `q > -√2`, for every admissible input. -/
theorem continua_iff (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) : ContinuaFinite P₁ (fun ω => (X (η ω)).toExtMetric) ↔ -√2 < charge K ξ := by
  refine ⟨fun h => ?_, fun h => continua_finite hd hξ hq h hX P₁ η hη⟩
  by_contra hq2
  obtain ⟨x, y, x', y', hxy, hxy', hdisj⟩ := exists_disjoint_segments hd
  have h1 := h ⊤ isConnected_univ _ _ (isContinuum_segment hxy) (isContinuum_segment hxy') (subset_univ _) (subset_univ _) hdisj
  have h2 := segments hd hξ (not_lt.1 hq2) hX ((⊤ : TopologicalSpace.Opens (Space d)) : Set (Space d)) x y x' y' hdisj P₁ η hη
  obtain ⟨ω, h3, h4⟩ := (h1.and h2).exists
  exact h3.ne h4

end S16ThB

/-- **Theorem B** of the paper, all clauses. -/
theorem TheoremB (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) :
    -- the nonsingular points form one separable, Euclidean-dense component
    (∀ᵐ ω ∂P, OneSeparableDenseComponent (D (S.hp pin ω)).toExtMetric) ∧
    -- each fixed deterministic point lies outside it
    (∀ x : Space d, ∀ᵐ ω ∂P, x ∉ nonsing (D (S.hp pin ω)).toExtMetric) ∧
    -- (i)
    (S.charge pin ρ ξ = 0 → ∀ᵐ ω ∂P, ComponentComplete (D (S.hp pin ω)).toExtMetric ∧
      FinitePairsGeodesic (D (S.hp pin ω)).toExtMetric ∧ BoundedSetsBounded (D (S.hp pin ω)).toExtMetric) ∧
    -- (ii)
    (S.charge pin ρ ξ < 0 → ∀ᵐ ω ∂P, HasEscapingCurve (D (S.hp pin ω)).toExtMetric ∧
      ¬ ComponentComplete (D (S.hp pin ω)).toExtMetric) ∧
    -- condition (1.5) holds precisely when `q > -√2`, for every admissible input
    (∀ {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d), IsLGFPlusCont η P₁ →
      (ContinuaFinite P₁ (fun ω => (D (η ω)).toExtMetric) ↔ -√2 < S.charge pin ρ ξ)) ∧
    -- and for `q ≤ -√2` it fails almost surely for all disjoint segments
    (S.charge pin ρ ξ ≤ -√2 → ∀ (U : Set (Space d)) (x y x' y' : Space d), Disjoint (segment ℝ x y) (segment ℝ x' y') →
      ∀ᵐ ω ∂P, distIn (D (S.hp pin ω)).toExtMetric U (segment ℝ x y) (segment ℝ x' y') = ∞) ∧
    -- polarity
    (S.charge pin ρ ξ < 0 → ∀ E : Set (Space d), SigmaFiniteHausdorff (S.charge pin ρ ξ ^ 2 / 2) E →
      ∀ᵐ ω ∂P, ∀ x ∈ E, IsSingular (D (S.hp pin ω)).toExtMetric x) := by
  have := S.isProbabilityMeasure
  have hh := S.isLGFPlusCont_hp pin
  have hX : IsStrongExpMetric ξ (S.charge pin ρ ξ) D := hD.strong
  rw [S15ThA.charge_eq hd S pin hρ hξ] at hq hX ⊢
  exact ⟨component hd hξ hq hX P (S.hp pin) hh, fun x => ((barriers hd hξ hq hX S pin).1 x).mono fun ω hω h => h hω,
    fun h => charge_zero hd hξ h hX S pin, fun h => charge_negative hd hξ h hX S pin,
    fun P₁ _ η hη => S16ThB.continua_iff hd hξ hq hX P₁ η hη,
    fun h U x y x' y' hdisj => S16ThB.segments hd hξ h hX U x y x' y' hdisj P (S.hp pin) hh,
    fun h E hE => polar_sets hd hξ h hX hE P (S.hp pin) hh⟩

end NonposCharge.Proofs
