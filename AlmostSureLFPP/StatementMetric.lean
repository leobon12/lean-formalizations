import AlmostSureLFPP.StatementField
import AllChargeCovariance.StatementDefs

/-!
# The LQG metric of charge `q` (paper.pdf, page 1 and Section 1.2, pages 3 and 4)

"The metric is a measurable assignment `g ↦ D_g` on distributions, with the following properties on admissible inputs." The two parameters are the coupling `ψ > 0` and the charge `q ∈ ℝ`, of any sign.

| dimension | "LQG metric of charge `q`" | source |
|---|---|---|
| `d ≥ 3` | `AllChargeCovariance.IsStrongMetric ψ q D` | (i) to (iv) of Section 1.2: length metric and locality, Weyl scaling for all continuous `f` at once, similarity covariance with `q log r`, finite distance of disjoint balls, and of disjoint continua if `q > 0` |
| `d = 2` | `SupercriticalLQGUniqueness.IsStrongLQGMetric ψ q D` | the same axioms, for all disjoint continua: Definition 1.7 of [DG] |

`LSCMetric (Space d)` is the set of functions `D : ℝ^d × ℝ^d → [0,∞]` which are separating symmetric extended metrics and lower semicontinuous for the Euclidean topology.
The finished planar library lives on `ℂ`. Its metrics are carried to `ℝ²` by the isometry `x + iy ↦ (x,y)`; then one theorem covers all `d ≥ 2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw)
open scoped Distributions ENNReal

namespace AlmostSureLFPP

/-! ### From `ℂ` to `ℝ²` -/

/-- `x + iy ↦ (x, y)`, the isometry `ℂ ≃ ℝ²`. -/
def planeIso : ℂ ≃ₗᵢ[ℝ] Space 2 := Complex.orthonormalBasisOneI.repr

/-- `χ ↦ χ ∘ A⁻¹` on the test functions supported in `K`; `A = planeIso`. -/
def pushTestOn (K : Compacts ℂ) : 𝓓^{⊤}_{K}(ℂ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K.map planeIso planeIso.continuous}(Space 2, ℝ) where
  toFun f := ⟨fun y => f (planeIso.symm y), f.contDiff.comp planeIso.symm.contDiff, fun y hy => f.zero_on_compl fun h => hy ⟨_, h, planeIso.apply_symm_apply y⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_pushTestOn (K : Compacts ℂ) : Continuous (pushTestOn K) := by
  refine (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ K).continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ (Space 2) ℝ ⊤ _) _ (.of_real fun i => ⟨{i}, 1, fun f => ?_⟩)
  rw [Finset.sup_singleton, one_mul]
  refine ((pushTestOn K f).seminorm_le_iff ℝ (apply_nonneg _ _) i).2 fun _ x _ => ?_
  have h := planeIso.symm.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) (f : ℂ → ℝ) x i
  exact (le_of_eq h).trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

/-- `χ ↦ χ ∘ A⁻¹` from the test functions on `ℂ` to those on `ℝ²`; `A = planeIso`. -/
def pushTest : LQGMetric.TestC →L[ℝ] Test 2 :=
  TestFunction.mkCLM ℝ (fun f => ⟨fun y => f (planeIso.symm y), f.contDiff.comp planeIso.symm.contDiff, f.hasCompactSupport.comp_homeomorph planeIso.symm.toHomeomorph, subset_univ _⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun K _ => (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (Ω := (⊤ : Opens (Space 2))) (K := K.map planeIso planeIso.continuous) (subset_univ _)).continuous.comp (continuous_pushTestOn K))

/-- **`g ∘ A`**, the distribution on `ℂ` which corresponds to `g` on `ℝ²` under `A = planeIso`: `⟨g ∘ A, χ⟩ = ⟨g, χ ∘ A⁻¹⟩`. The isometry `A` preserves Lebesgue measure, so for a function `g` this is the composition. -/
def toPlane (g : Distribution 2) : LQGMetric.DistC := g.comp pushTest

/-- **A metric assignment on `ℂ` as one on `ℝ²`**: `D_g(x,y) = D⁰_{g∘A}(A⁻¹x, A⁻¹y)`, `A = planeIso`. -/
def ofPlane (D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric) (g : Distribution 2) : LSCMetric (Space 2) :=
  ⟨fun p => (D (toPlane g)).1 (planeIso.symm p.1, planeIso.symm p.2),
    have h := (D (toPlane g)).2.1
    ⟨fun _ => h.1 _, fun _ _ h0 => planeIso.symm.injective (h.2.1 _ _ h0), fun _ _ => h.2.2.1 _ _, fun _ _ _ => h.2.2.2 _ _ _⟩,
    (D (toPlane g)).2.2.comp ((planeIso.symm.continuous.comp continuous_fst).prodMk (planeIso.symm.continuous.comp continuous_snd))⟩

/-! ### The LQG metric and its normalization -/

/-- **`g ↦ D_g` is an LQG metric with coupling `ψ` and charge `q`**, in dimension `d ≥ 2` (Section 1.2). For `d = 2` every assignment on `ℝ²` is `ofPlane` of exactly one assignment on `ℂ` (`ST.ofPlane_surjective`), so the form of the first case is no restriction.
No relation between `ψ` and `q` is required here; in the theorems `q` is the charge of page 1. No distinguished finite point is part of the definition. The values of `D` are lsc extended metrics for every `g`; an assignment which has this property only almost surely can be
changed on a null set. -/
inductive IsLQGMetric (ψ q : ℝ) : {d : ℕ} → (Distribution d → LSCMetric (Space d)) → Prop
  /-- `d = 2` -/
  | plane (hψ : ψ ∈ Ioi (0 : ℝ)) {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ⟨ψ, hψ⟩ q D) : IsLQGMetric ψ q (ofPlane D)
  /-- `d ≥ 3` -/
  | higher (hψ : 0 < ψ) {d : ℕ} (hd : 3 ≤ d) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) : IsLQGMetric ψ q D

variable {d : ℕ}

/-- **"normalized by `Med T(D_h) = 1`"**, `T(F) = F(C_a, ∂C_{2a})`: the lower median under the law of the pinned field `h`. The value of the median is in `[0,∞]`, and nothing is hidden: an infinite median is not `1`. -/
def IsNormalized (a : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop := lowerMed (normLGFLaw d) (fun h => crossT (D h) a (2 * a)) = 1

/-- **`e^{ψf} · D`** (page 3): the infimum of `∫_P e^{ψ f} ds_D` over the `D`-continuous paths `P` of finite `D`-length from `x` to `y`, `ds_D` the `D`-arclength; `inf ∅ = ∞`. This is the library's `w · D` in the axiom of Weyl scaling. -/
def expWeight (ψ : ℝ) (f : Space d → ℝ) (D : LSCMetric (Space d)) : Space d × Space d → ℝ≥0∞ := NonposCharge.weyl D.toExtMetric fun z => Real.exp (ψ * f z)

end AlmostSureLFPP
