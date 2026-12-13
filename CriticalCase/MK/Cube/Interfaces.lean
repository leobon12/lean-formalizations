import MinkowskiContent.Positivity.Main
import MinkowskiContent.Field.Coupling
import MinkowskiContent.Prop92.BToll
import MinkowskiContent.Scale.Shrink
import MinkowskiContent.Boundary.Cubes
import MinkowskiContent.Chaos.Barrier
import MinkowskiContent.Coarse.Lemma31
import MinkowskiContent.Killed.Sampled
import MinkowskiContent.Filtration.Independence
import MinkowskiContent.Field.MetricScaling
import MinkowskiContent.CoarseOcc.Mellin
import MinkowskiContent.Cube.Interfaces

/-! # Shared interfaces of MK-A (D-5; owner PAR)

The critical-measure and cube-assembly interfaces shared by the CO0, KTH-2, TT-2, P92C, CUBE0, POS0 and FIN packets of
`planning/PACKETS-MK.md` (D-5, decision A20: the harmonic limit `H` is a parameter characterized by CH-DEF's
`IsHarmLimCrit`, no junk definition). The texts are copied verbatim from the compiled `planning/drafts/PLAN-MK/SigsB.lean`.

* `CubeChaosFacts`, `CritMeasureAt` (with `H`), `BOccAt`, `ShrinkAt`, `FracHalfAt`: the inputs of the cube assembly;
* `cRhoCrit`, `cStarCrit`: the constants `c_ρ`, `c_*` at δ = 0 ((13.2), (13.9));
* `crit_params`: the anchor binder `γ = √(2d)` gives `0 < γ`, `γ² = 2d` and `d/γ + γ/2 = γ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube HasContent HasOpenContent IsDyadicUnion)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall ProfChar prof profLaw cPhi refPairLaw)
open MinkowskiContent.Cube (IsLocalMarks BTollStatement markLaw phiRho profR rhoSeq IsRadDensity)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Filtration (height alive occ)
open MinkowskiContent.Field (fieldX couplingF wnScale)
open MinkowskiContent.Coarse (chi)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-- The facts about the critical measure consumed by the cube assembly (one white-noise space). -/
structure CubeChaosFacts {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ : ℝ)
    (M : Ω → Measure (Rd d)) (H : ℝ → (Rd d → ℝ) → Ω → ℝ) : Prop where
  locFin : ∀ ω, IsLocallyFiniteMeasure (M ω)
  barrier_ae : ∀ K : Set (Rd d), IsCompact K → P (⋃ a : ℕ, barrier P W γ a K)ᶜ = 0
  eq105 : ∀ a : ℝ, 0 < a → ∀ K : Set (Rd d), IsCompact K → ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
    tsupport f ⊆ K → ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K → ∫ x, f x ∂(M ω) = Real.exp (γ * a) * H a f ω
  null : ∀ N : Set (Rd d), MeasurableSet N → volume N = 0 → ∀ᵐ ω ∂P, M ω N = 0
  pos : ∀ (g : Rd d → ℝ≥0∞) (K : Set (Rd d)), IsCompact K → Measurable g → (∀ x, g x ≤ 1) →
    (∀ x ∉ K, g x = 0) → 0 < ∫⁻ x, g x → 0 < P {ω | 0 < ∫⁻ x, g x ∂(M ω)}

/-- The full critical-measure interface of the final assembly: the cube facts for `H = harmLimCrit` and the derivative
limit through real `t` of the frozen anchor. -/
structure CritMeasureAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ : ℝ)
    (M : Ω → Measure (Rd d)) (H : ℝ → (Rd d → ℝ) → Ω → ℝ) : Prop extends CubeChaosFacts P W γ M H where
  vague : ∀ᵐ ω ∂P, ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
        Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
      atTop (𝓝 (∫ x, φ x ∂(M ω)))

/-- **B-OCC at δ = 0** (Theorem 12.1, l. 1790–1800) on one white-noise space, with the harmonic limit `H`;
both conclusions on `E_a(K)` (the paper's form; the unkilled sums have infinite mean at δ = 0). -/
def BOccAt [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ ρp : ℝ)
    (H : ℝ → (Rd d → ℝ) → Ω → ℝ) : Prop :=
  ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (ν : Measure 𝒵) [IsProbabilityMeasure ν] (Z : ℕ → Rd d → Ω → 𝒵)
    (R t₀ ℓ : ℝ), 1 ≤ R → 0 ≤ t₀ → 0 < ℓ → IsLocalMarks P W R t₀ ℓ Z ν →
  ∀ (φ : ℝ → C(PBall d ρp, ℝ) → 𝒵 → ℝ) (η κ C p : ℝ), 0 < η → 0 < κ → 0 ≤ C → 1 < p →
    ProfChar ν φ γ η κ C 1 → ProfChar ν φ γ η κ C p →
  ∀ (a b₀ : ℝ), 0 < a → ∀ K : Set (Rd d), IsCompact K →
  ∀ (w : Rd d → ℝ) (ws : ℕ → Rd d → ℝ) (Mw : ℝ), Measurable w → (∀ n, Measurable (ws n)) →
    (∀ x, |w x| ≤ Mw) → (∀ n x, |ws n x| ≤ Mw) → (∀ x ∉ K, w x = 0) → (∀ n, ∀ x ∉ K, ws n x = 0) →
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |ws n x - w x| ≤ ε) →
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      (∀ j : ℕ, ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (d * (t₀ + n * ℓ)) * |ws n x| *
        |φ (height P W γ a (t₀ + n * ℓ) x ω - (Real.sqrt j + b₀)) (prof P W ρp (t₀ + n * ℓ) x ω) (Z n x ω)|) < ⊤) ∧
      Tendsto (fun j : ℕ => Real.exp (-(γ * (Real.sqrt j + b₀))) *
          ∑' n : ℕ, Real.exp (d * (t₀ + n * ℓ)) * ∫ x, ws n x *
            φ (height P W γ a (t₀ + n * ℓ) x ω - (Real.sqrt j + b₀)) (prof P W ρp (t₀ + n * ℓ) x ω) (Z n x ω))
        atTop (𝓝 (cPhi ℓ γ (profLaw d ρp γ) ν φ * H a w ω))

/-- **B-SHRINK at δ = 0** (critical shrinking, l. 796–815, m-adic, l. 834–844) on one white-noise space. -/
def ShrinkAt [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (D : DistRd d → ContMetric d) : Prop :=
  ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 → ∀ m : ℕ, 2 ≤ m →
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ κ : descIdx d m n, diamIn (D (fieldX P W ω))
      (tripleCube (descCorner a s m n κ) (s / m ^ n)) (cube (descCorner a s m n κ) (s / m ^ n))) atTop (𝓝 0)

/-- **B-FRAC at δ = 0** ((7.6) at exponent 1/2, every cube of side ≤ 1) on one white-noise space. -/
def FracHalfAt [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (D : DistRd d → ContMetric d) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a r ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal (C * ε ^ (-p))

/-- `c_ρ` at δ = 0 ((13.2) with `b_γ = 1`). -/
def cRhoCrit [NeZero d] (ξ γ : ℝ) (D : DistRd d → ContMetric d) (ρ : ℝ → ℝ) (m : ℕ) : ℝ :=
  cPhi (Real.log m) γ (profLaw d (profR d) γ) (markLaw D ρ m) (phiRho ξ m)

/-- `c_* = lim_j c_{ρ_j}` at δ = 0 ((13.9)). -/
def cStarCrit [NeZero d] (ξ γ : ℝ) (D : DistRd d → ContMetric d) (m : ℕ) : ℝ :=
  limUnder atTop fun j => cRhoCrit ξ γ D (rhoSeq j) m


/-- Parameter bridge: at `γ = √(2d)`, `d/γ + γ/2 = γ` and `γ² = 2d`. -/
theorem crit_params {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : γ = Real.sqrt (2 * d)) :
    0 < γ ∧ γ ^ 2 = 2 * d ∧ (d : ℝ) / γ + γ / 2 = γ := by
  have hd' : (0 : ℝ) < 2 * d := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                   linarith
  have hpos : 0 < γ := hγ ▸ Real.sqrt_pos.2 hd'
  have hsq : γ ^ 2 = 2 * d := by rw [hγ, Real.sq_sqrt hd'.le]
  refine ⟨hpos, hsq, ?_⟩
  field_simp
  nlinarith [hsq]
end CriticalCase.MK.Crit
