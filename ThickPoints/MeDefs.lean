import ThickPoints.StatementDefs

/-!
# Step H11a: the words

`Close ρ ρ' g`: the smoothings of the distribution `g` with `ρ` and with `ρ'` at comparable radii and nearby points agree up to `o(n)`, locally uniformly.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Me

variable {d : ℕ}

/-- `|(g ∗ ρ_ε)(x) - (g ∗ ρ'_{ε'})(y)| ≤ e(n) = o(n)` for all `n`, `|x| ≤ r`, `|x - y| ≤ C 2^{-n}`, `ε, ε' ∈ [c 2^{-n}, C 2^{-n}]`. -/
def Close (ρ ρ' : SmoothDensity d) (g : Distribution d) : Prop :=
  ∀ r c C : ℝ, 0 < c → ∃ e : ℕ → ℝ, Tendsto (fun n => e n / n) atTop (𝓝 0) ∧
    ∀ (n : ℕ) (ε ε' : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n →
      ε.1 ∈ Icc (c * (2 : ℝ)⁻¹ ^ n) (C * (2 : ℝ)⁻¹ ^ n) → ε'.1 ∈ Icc (c * (2 : ℝ)⁻¹ ^ n) (C * (2 : ℝ)⁻¹ ^ n) →
        |smoothed ρ ε g x - smoothed ρ' ε' g y| ≤ e n

end ThickPoints.Me
