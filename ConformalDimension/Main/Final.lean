import ConformalDimension.Radial.PB9Main
import ConformalDimension.Radial.PB10Main
import ConformalDimension.Radial.PB11Main
import ConformalDimension.Radial.PB12Main
import ConformalDimension.Main.Prop72Proof
import ConformalDimension.Main.Theorem12Assembly
import ConformalDimension.Main.CorollaryAssembly

/-!
# The final chain: Theorem 1.2 (subcritical) and the corollaries, unconditionally

`RadialSetting.of_lt_sqrt` → `marksBuffered` (Lemma 4.3, PB9) → `envelope` (Proposition 4.4, PB10) → `thinBand`
(Proposition 4.6, PB11) → `prop51Input_of` (Proposition 5.1, PB-12) → `prop72_of_prop51` (Proposition 7.2, PC7) →
`theorem12_of_forall_prop72` (Theorem A + Theorem B + Proposition 6.2 + properness, ASM-pre); the corollaries by
`CorollaryAssembly` (PD1, PD4). No hypothesis beyond those of the frozen statements.
-/

set_option autoImplicit false

namespace ConformalDimension

open HigherDimLQGMetric Radial

/-- Proposition 7.2 (`Prop72Statement`) for every strong subcritical metric: the whole radial chain. -/
theorem prop72_all :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      Prop72Statement d γ ξ D := by
  intro d γ ξ hd hγ hγd hξ D hD
  haveI : NeZero d := ⟨by omega⟩
  have hS := RadialSetting.of_lt_sqrt hd hγ hγd hξ hD
  have hMB := marksBuffered hS
  have hEnv := envelope hS hMB
  have hTB := thinBand hS hMB hEnv
  exact prop72_of_prop51 hd hγ hγd hξ hD fun p hp => prop51Input_of hd hγ hγd hξ hD hEnv hTB hp

/-- **Theorem 1.2** (subcritical case, every `d ≥ 2`), proved: the conclusion of the frozen `theorem12`. -/
theorem theorem12_final :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ MeasureTheory.Measure.hausdorffMeasure p (Set.univ : Set δ.Space) = 0 :=
  theorem12_of_forall_prop72 prop72_all

end ConformalDimension
