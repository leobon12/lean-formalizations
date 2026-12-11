import MinkowskiContent.Cube.Defs
import MinkowskiContent.Neighbour.Lemma81

/-!
# Proposition 9.2′ (packet MB-4): definitions and the input statement from packet MB-3

Blueprint B §5 (setting), §5.2 ((9.3)) and §5.1 (Lemma 9.1 (b)). For `A = [0,1]^d` (`cube 0 1`, open triple
`U = 3A = tripleCube 0 1`) with its `m`-adic children `A_κ = cube (descCorner 0 1 m 1 κ) (1/m)` and a metric `D`:

* `toll m D r = χ_r = V_r(A) − Σ_κ V_r(A_κ)` (real), `V_r(C) = N_r(C; D^{3C}) − 1` (MA-6's `tcount`);
* `tollA m D ε = A_ε = ∫_1^2 |χ_{uε}| du` (as an `ℝ≥0∞` lower integral);
* `excessU m D ε = U_ε = V_{ε/4}(A) + Σ_κ V_{ε/4}(A_κ)` (MB-1's `cubeExcess`);
* `skel m = S = ⋃_κ ∂A_κ` (MA-4's children union, = MB-1's `Scale.skeleton m 0 1`), `dbl a s = ∂(2C)` for
  `C = cube a s` (MA-4's `frontier_double` convention), and
  `bdryZ m D ε = Z_ε = K_{ε/4}(S; D^{3A}) + Σ_κ K_{ε/4}(∂(2A_κ); D^{3A_κ})` (`K = N − 1`, truncated);
* **`TollBoundStatement d D m`**: the statement consumed from packet MB-3 — blueprint (9.3) (with
  `min{J_ε, ηU_ε} ≤ ηU_ε`) together with Lemma 9.1 (b) for the localization cap `B = 1 + Σ_κ B_{A_κ}` (kept abstract:
  any a.e.-measurable `B` with the moment bound), for the perturbed fine field `D_{X+g}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Cube (tcount)
open MinkowskiContent.Scale (cubeExcess)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-- **The unsmoothed toll** `χ_r = V_r(A) − Σ_κ V_r(A_κ)` of `A = [0,1]^d` and its `m`-adic children, with
`V_r(C) = N_r(C; D^{3C}) − 1` (real numbers; `⊤` counts are sent to `0` by `toReal`). -/
def toll (m : ℕ) (D : ContMetric d) (r : ℝ) : ℝ :=
  ((tcount D 0 1 r : ℝ≥0∞).toReal - 1) -
    ∑ κ ∈ descIdx d m 1, ((tcount D (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) r : ℝ≥0∞).toReal - 1)

/-- **`A_ε = ∫_1^2 |χ_{uε}| du`** (blueprint B §5, the base interval `[1, 2]`). -/
def tollA (m : ℕ) (D : ContMetric d) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc (1 : ℝ) 2, ENNReal.ofReal |toll m D (u * ε)|

/-- **`U_ε = V_{ε/4}(A) + Σ_κ V_{ε/4}(A_κ)`** (blueprint B §5, `c = 1/4`). -/
def excessU (m : ℕ) (D : ContMetric d) (ε : ℝ) : ℝ≥0∞ :=
  cubeExcess D (ε / 4) 0 1 + ∑ κ ∈ descIdx d m 1, cubeExcess D (ε / 4) (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)

/-- The skeleton `S = ⋃_κ ∂A_κ` (the union of the children's boundaries). -/
def skel (d m : ℕ) : Set (Rd d) :=
  ⋃ κ ∈ descIdx d m 1, frontier (cube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1))

/-- `∂(2C)` for `C = cube a s`: the boundary of the closed concentric cube of side `2s`. -/
def dbl (a : Fin d → ℝ) (s : ℝ) : Set (Rd d) := frontier (cube (fun i => a i - s / 2) (2 * s))

/-- **`Z_ε = K_{ε/4}(S; D^{3A}) + Σ_κ K_{ε/4}(∂(2A_κ); D^{3A_κ})`** (blueprint B §5, `K = N − 1`). -/
def bdryZ (m : ℕ) (D : ContMetric d) (ε : ℝ) : ℝ≥0∞ :=
  ((internalCoverNum D (tripleCube 0 1) (ε / 4) (skel d m) : ℝ≥0∞) - 1) +
    ∑ κ ∈ descIdx d m 1, ((internalCoverNum D (tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) (ε / 4)
      (dbl (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)) : ℝ≥0∞) - 1)

/-- The MB-3 input for one white noise `(P, W)` with cap exponent `Pc` and constant `C` (see `TollBoundStatement`). -/
def TollBoundAt {Ω : Type} [MeasurableSpace Ω] [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ)
    (D : DistRd d → ContMetric d) (m : ℕ) (Pc C : ℝ) : Prop :=
  ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) →
    ∃ B : Ω → ℝ≥0∞, AEMeasurable B P ∧ ∫⁻ ω, B ω ^ Pc ∂P ≤ ENNReal.ofReal (C * Real.exp (C * L)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ᵐ ω ∂P,
        tollA m (D (addFun (fieldX P W ω) g)) ε ≤ ENNReal.ofReal C * (B ω +
          ENNReal.ofReal η * excessU m (D (addFun (fieldX P W ω) g)) ε +
            bdryZ m (D (addFun (fieldX P W ω) g)) (η * ε))

/-- **The input from packet MB-3** (blueprint B §5.2 (9.3) and §5.1 Lemma 9.1 (b)), in the form consumed by
Proposition 9.2′: there are `P̂ > 1` and `C ≥ 0` such that for every white noise and every deterministic continuous `g`
with `|g| ≤ L` on `3A`, some a.e.-measurable `B ≥ 0` (the localization cap `1 + Σ_κ B_{A_κ}` of Lemma 9.1) has
`E[B^{P̂}] ≤ C e^{C L}`, and for every `ε > 0`, `0 < η < 1/4`, a.s.
`A_ε(D_{X+g}) ≤ C (B + η U_ε(D_{X+g}) + Z_{ηε}(D_{X+g}))` ((9.3) with `min{J_ε, ηU_ε} ≤ ηU_ε`). -/
def TollBoundStatement (d : ℕ) [NeZero d] (D : DistRd d → ContMetric d) (m : ℕ) : Prop :=
  ∃ Pc C : ℝ, 1 < Pc ∧ 0 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      TollBoundAt P W D m Pc C

end MinkowskiContent.Prop92
