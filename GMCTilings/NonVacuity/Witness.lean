import GMCTilings.Prototype.Statement
import GMCTilings.Spec.Anchors
import GMCTilings.Spec.Held

/-!
# Non-vacuity, part 1: the parameter range, the cone and the Cox processes (worker GST-NV)

The binders of `Theorem11Statement` (`Prototype/Statement.lean`, ruling G20) can be met:
* `InRange d (1 / (4 * d))` for every `d ≥ 3`; in particular `InRange 3 (1 / 12)`;
* for every such `γ`, an `α`-quantum cone `h` with `α = alpha d γ`, `κ = kappa d γ` on a probability space `Ω : Type`
  (`exists_isAlphaQuantumCone_proof`, `Spec/Anchors.lean`);
* on one probability space, the cone together with a family `pts` of Cox processes `IsCoxGiven h (pts ε) (poissonIntensity γ ε) P`
  for all `ε > 0` at once (`exists_isCoxGiven_proof`, `Spec/Held.lean`).

All witnesses are proved; `#print axioms` gives `[propext, Classical.choice, Quot.sound]`. The namespace is `GMCTilings.NV`, distinct
from `GMCTilings.NonVacuity` of GST-FROZEN's `NonVacuity/Theorem11Hypotheses.lean`, which declares some of the same short names.
(`GMCTilings.exists_inRange`, `Prototype/Params.lean`, already gives some admissible `γ` for every `d ≥ 3`; here it is explicit.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GMCTilings.NV

open BouRabeeGwynne HigherDimLQGMetric

/-! ### The range (1.1) -/

/-- `γ_d = 1/(4d)` lies in the range (1.1): `√(2d) - √(2d-1) = 1/(√(2d) + √(2d-1)) > 1/(4d)`, since `√(2d-1) < √(2d) ≤ 2d`. -/
theorem inRange_inv_four_mul {d : ℕ} (hd : 3 ≤ d) : InRange d (1 / (4 * d)) := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hd, by positivity, ?_⟩
  set a := Real.sqrt (2 * d) with ha_def
  set b := Real.sqrt (2 * d - 1) with hb_def
  have ha2 : a ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 2 * d - 1 := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hba : b < a := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have ha_le : a ≤ 2 * d := by nlinarith
  have hprod : (a - b) * (a + b) = 1 := by nlinarith
  have hsum : a + b < 4 * d := by linarith
  have hpos : 0 < a - b := by linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hsum hpos]

/-- The explicit witness at `d = 3`: `γ₀ = 1/12`. -/
theorem inRange_three : InRange 3 (1 / 12) := by
  have h := inRange_inv_four_mul (d := 3) le_rfl
  norm_num at h ⊢
  exact h

/-! ### The cone and the Cox processes -/

/-- An `α`-quantum cone with the parameters of Theorem 1.1, for every admissible `γ`. -/
theorem exists_cone {d : ℕ} {γ : ℝ} (hγ : InRange d γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P :=
  exists_isAlphaQuantumCone_proof hγ.three_le hγ.kappa_pos

/-- The cone with a family of Cox processes `pts ε` of intensity `ε⁻¹ M_h`, for all `ε > 0` at once, on one probability space. -/
theorem exists_cone_cox {d : ℕ} {γ : ℝ} (hγ : InRange d γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d)
      (pts : ℝ → Ω → Config (Euc d)), IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P ∧
        ∀ ε, 0 < ε → IsCoxGiven h (pts ε) (poissonIntensity γ ε) P :=
  exists_isCoxGiven_proof hγ.three_le hγ.kappa_pos

end GMCTilings.NV
