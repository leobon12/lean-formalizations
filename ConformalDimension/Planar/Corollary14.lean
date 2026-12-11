import ConformalDimension.Planar.Strong
import ConformalDimension.Frozen.IsQuasisymmetric
import ConformalDimension.Main.PlanarWeakStrong
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Corollaries 1.3 and 1.4 (planar) from Theorem 1.2 at `d = 2` (packet PD4, item (e); blueprint D §5.1)

* `corollary14_planar_of_two`: if Theorem 1.2(a) holds at `d = 2` (for every `0 < γ < 2`, every strong assignment on `ℝ²`
  at `(ξ_γ, 2/γ + γ/2)` and every LGF on `ℝ²`, a.s. `Cdim = 2`), then the statement of the frozen `corollary14_planar`
  holds. *Proof:* `D' = M ∘ D ∘ T⁻¹` is strong (item (b)), `T ∘ h` is an LGF (item (a)), and
  `D'_{T h} = M(D_h)` is isometric to `D_h` (item (c)).
* `corollary14_planar_of_theorem12`: the same, from the full statement of the frozen `theorem12` (instantiated at
  `d = 2`, `ξ = ξ_γ > 0`, `γ < 2 = √(2·2)`), so that the orchestrator seals `corollary14_planar` by
  `corollary14_planar_of_theorem12 theorem12_impl`.
* `corollary13_planar_of_corollary14_planar`, `corollary13_planar_of_theorem12`: Corollary 1.3 at `d = 2` from the
  planar weak ⇒ strong theorem of packet PD1 (`isStrongLQGMetric_of_isWeakLQGMetric`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension.Planar

open HigherDimLQGMetric

/-- **Item (e).** Corollary 1.4 (planar) from Theorem 1.2(a) at `d = 2`, `ξ = ξ_γ`. -/
theorem corollary14_planar_of_two
    (H : ∀ γ : ℝ, 0 < γ → γ < 2 → ∀ D : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (((2 : ℕ) : ℝ) / γ + γ / 2) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd 2),
        IsWholeSpaceLGF h P → ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2) :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ D : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 := by
  intro γ hγ hγ2 D hD Ω _ P _ h hh
  filter_upwards [H γ hγ hγ2 (transport D) (isStrongExpMetric_transport hD) P (fun ω => toR2 (h ω))
    (isWholeSpaceLGF_toR2 hh)] with ω hω
  rwa [transport_toR2, confDim_toR2Metric] at hω

/-- `γ < 2` gives `γ < √(2·2)` (the subcriticality hypothesis of `theorem12` at `d = 2`). -/
theorem lt_sqrt_two_mul_two {γ : ℝ} (hγ2 : γ < 2) : γ < Real.sqrt (2 * ((2 : ℕ) : ℝ)) := by
  have h4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [Nat.cast_ofNat, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4]
  exact hγ2

/-- **Item (e), assembly form.** The statement of the frozen `theorem12` implies that of `corollary14_planar`. -/
theorem corollary14_planar_of_theorem12
    (H : ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ D : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 := by
  refine corollary14_planar_of_two fun γ hγ hγ2 D hD Ω _ P _ h hh => ?_
  filter_upwards [(H 2 γ (LQGMetric.xiGamma γ) le_rfl hγ (lt_sqrt_two_mul_two hγ2)
    (LQGMetric.GM.xiGamma_pos hγ) D hD P h hh).1] with ω hω
  rw [hω, Nat.cast_ofNat]

/-- Corollary 1.3 (`d = 2`) from Corollary 1.4 (planar): weak γ-LQG metrics are strong (packet PD1). -/
theorem corollary13_planar_of_corollary14_planar
    (H : ∀ γ : ℝ, 0 < γ → γ < 2 →
      ∀ D : LQGMetric.DistC → LQGMetric.ContMetric, LQGMetric.IsStrongLQGMetric γ D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
        ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2) :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ (D : LQGMetric.DistC → LQGMetric.ContMetric) (c : ℝ → ℝ), LQGMetric.IsWeakLQGMetric γ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 := by
  intro γ hγ hγ2 D c hD Ω _ P _ h hh
  exact H γ hγ hγ2 D (isStrongLQGMetric_of_isWeakLQGMetric hγ hγ2 hD) P h hh

/-- **Item (e) for Corollary 1.3 (`d = 2`), assembly form.** The statement of the frozen `theorem12` implies that of
`corollary13_planar`. -/
theorem corollary13_planar_of_theorem12
    (H : ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    ∀ γ : ℝ, 0 < γ → γ < 2 →
    ∀ (D : LQGMetric.DistC → LQGMetric.ContMetric) (c : ℝ → ℝ), LQGMetric.IsWeakLQGMetric γ D c →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsWholePlaneGFF h P →
      ∀ᵐ ω ∂P, confDim (D (h ω)).Space = 2 :=
  corollary13_planar_of_corollary14_planar (corollary14_planar_of_theorem12 H)

end ConformalDimension.Planar
