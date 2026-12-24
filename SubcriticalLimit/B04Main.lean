import SubcriticalLimit.B03Main
import SubcriticalLimit.SkelJoinT1
import SubcriticalLimit.SkelT2
import SubcriticalLimit.SkelMeas
import SubcriticalLimit.A16Join
import SubcriticalLimit.A06Main
import SubcriticalLimit.A09Main

/-!
# The common modulus for the rational parameters near `c`, (9.2) and (1.4)

`main_of : 3 ≤ d → StB03 d → StB04 d` ; `main`: `StB04 d`.

Order of the constants: the kernel `K`; `p₀ = p₀(d, K)` from `A16.ae_family`; `a₀, A` from `StB03` for this `p₀`, the same for all Setups;
`a = min a₀ ((c - 2qθ)/2)`, `q = √(2d)`. Then `c - a ≥ (c + 2qθ)/2 > 2qθ`, so `θ < (c - a)/(2q)`, the range of `StA15`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Skel
open HigherDimLQGMetric (normLGFLaw)
open scoped ENNReal

namespace SubcriticalLimit.B04

variable {d : ℕ}

theorem ratIn_mono {a b : ℝ} (h : a ≤ b) : ratIn d a ⊆ ratIn d b := fun _ hζ => ⟨hζ.1, by linarith [hζ.2.1], hζ.2.2⟩

theorem countable_ratIn (a : ℝ) : (ratIn d a).Countable := (countable_range _).mono inter_subset_left

/-- the rational parameters in `[c - a, c)`, `a < c`, are a family in the sense of `IsFam` -/
theorem isFam {D : ℝ → Distribution d → LSCMetric (Space d)} (hD : EpiFam D) {a : ℝ} (ha : a < zetaC d) : IsFam (ratIn d a) D := by
  have h : ratIn d a ⊆ Ioc 0 (zetaC d) := fun ζ hζ => ⟨by linarith [hζ.2.1], hζ.2.2.le⟩
  exact ⟨countable_ratIn a, h, fun ζ hζ => hD.strong ζ (h hζ)⟩

/-- **The width.** For `θ < c/(2q)` and `0 < a₀ ≤ c/2` there is `0 < a ≤ a₀` with `θ < (c - a)/(2q)`. -/
theorem exists_width {c q θ a₀ : ℝ} (hq : 0 < q) (hθ : θ < c / (2 * q)) (h0 : 0 < a₀) : ∃ a : ℝ, 0 < a ∧ a ≤ a₀ ∧ θ < (c - a) / (2 * q) := by
  have h2q : 0 < 2 * q := by linarith
  rw [lt_div_iff₀ h2q] at hθ
  refine ⟨min a₀ ((c - θ * (2 * q)) / 2), lt_min h0 (by linarith), min_le_left _ _, ?_⟩
  rw [lt_div_iff₀ h2q]
  linarith [min_le_right a₀ ((c - θ * (2 * q)) / 2)]

variable [NeZero d]

/-- `StA15`, the family modulus -/
theorem stA15 (hd : 3 ≤ d) : StA15 d := A15.of_A06_A09 hd (A06.main hd) (A09.main hd)

/-- **`StB04` from `StB03`.** -/
theorem main_of (hd : 3 ≤ d) (h03 : StB03 d) : StB04 d := by
  intro D hD θ hθ
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  obtain ⟨K⟩ : Nonempty (NoiseKernel d) := ⟨⟨_, HigherDimLQGMetric.wns_isLFPPKernel⟩⟩
  obtain ⟨p₀, hp₀, H⟩ := A16.ae_family hd (stA15 hd) K
  obtain ⟨a₀, A, ha₀, ha₀c, hA, hpE⟩ := h03 K D hD p₀ hp₀
  have hq : 0 < √(2 * (d : ℝ)) := Real.sqrt_pos.2 (by have : (3 : ℝ) ≤ d := by exact_mod_cast hd
                                                      linarith)
  obtain ⟨a, ha, haa, hθa⟩ := exists_width hq hθ.2 ha₀
  have hac : a < zetaC d := by linarith
  refine ⟨a, ha, hac, ae_law_of_setup hd K {g | ∀ R : ℕ, ∃ C : ℝ, ∀ ζ ∈ ratIn d a, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
    D ζ g (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))} fun S => ?_⟩
  filter_upwards [H S (ratIn d a) D (isFam hD hac) (zetaC d - a) θ (by linarith) (fun ζ hζ => hζ.2.1) hθ.1 hθa A hA ((pE_mono (ratIn_mono haa)).trans (hpE S))] with ω h R using (h R).1

/-- **`StB04`, common modulus.** -/
theorem main (hd : 3 ≤ d) : StB04 d := main_of hd (B03.main hd)

end SubcriticalLimit.B04
