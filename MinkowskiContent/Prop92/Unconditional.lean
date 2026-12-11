import MinkowskiContent.Prop92.BToll
import MinkowskiContent.Toll.Bound

/-!
# Proposition 9.2′ (packet MB-4): B-TOLL without hypotheses (bridge to packet MB-3)

Packet MB-3's `MinkowskiContent.Toll.tollBound` ((9.3) + Lemma 9.1 (b), uniformly over white noises) is, after unfolding
definitions, MB-4's input `TollBoundStatement d D m` (MB-3's `Toll.tollA D m 0 1`, `Toll.tollU D m 0 1`,
`Toll.tollZ D m 0 1` are definitionally MB-4's `tollA m D`, `excessU m D`, `bdryZ m D`). Hence:

* `tollBoundStatement_holds`: the MB-3 input, for the paper's parameters and every base `m ≥ 1`;
* `bTollStatement_unconditional`: **B-TOLL** (`Cube.BTollStatement d ξ γ D m`) for every `d ≥ 2`, `0 < γ < √(2d)`,
  `ξ > 0`, strong metric at `(ξ, d/γ + γ/2)`, `m ≥ 1`;
* **`hToll`**: exactly the hypothesis `hToll` of `MinkowskiContent.Final.theorem11_of_three` (base `m = 2`), and
  `hToll_at` for `Final.theorem11_of_three_at m` (`m ≥ 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric)
open MinkowskiContent.Cube (BTollStatement)

/-- **The MB-3 input** (`TollBoundStatement`) holds: it is MB-3's `Toll.tollBound`. -/
theorem tollBoundStatement_holds {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ)
    (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) {m : ℕ} (hm : 1 ≤ m) : TollBoundStatement d D m :=
  MinkowskiContent.Toll.tollBound hd hγ hγd hξ hD hm

theorem mb3Input_holds {m : ℕ} (hm : 1 ≤ m) : MB3Input m := by
  intro d _ γ ξ hd hγ hγ2 hξ D hD
  have hγd : γ < Real.sqrt (2 * d) := by
    rw [← Real.sqrt_sq hγ.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hγ2
  exact tollBoundStatement_holds hd hγ hγd hξ hD hm

/-- **B-TOLL** (blueprint A §A13.I: Proposition 9.2′ + (9.8) for `φ_ρ`), unconditionally. -/
theorem bTollStatement_unconditional {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ)
    (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) {m : ℕ} (hm : 1 ≤ m) : BTollStatement d ξ γ D m :=
  bTollStatement_of_tollBound hd hγ hγd hξ hD hm (tollBoundStatement_holds hd hγ hγd hξ hD hm)

/-- **`hToll` of `Final.theorem11_of_three_at m`** (any base `m ≥ 1`), unconditionally. -/
theorem hToll_at {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BTollStatement d ξ γ D m :=
  hToll_of_mb3_at hm (mb3Input_holds hm)

/-- **`hToll` of `Final.theorem11_of_three`** (base `m = 2`), unconditionally: exactly the type of that hypothesis. -/
theorem hToll :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ ^ 2 < 2 * (d : ℝ) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      BTollStatement d ξ γ D 2 :=
  hToll_at (by norm_num)

end MinkowskiContent.Prop92
