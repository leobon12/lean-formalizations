import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import ParameterizedWalk.Coupling.BrownianStep
import ParameterizedWalk.Coupling.ContinuousConvergence
import ParameterizedWalk.Joint.WindowSequence
import ParameterizedWalk.Discrete.RefGraphBridge
import ParameterizedWalk.Frozen.IsWeakSolution
import ParameterizedWalk.Frozen.IsC1HolderOn

/-!
# The exit functional of a ball, and the inputs (C), (L) of blueprint §6

Blueprint W4 §6, *Continuum inputs (C)* and *The `L^∞` input (L)*. For a ball `W`, the exit law `μ_{W,z}` of
`(B_{T_W}, A_{T_W})` under `P_z` is `(bmLaw z).map (ballVal A W)` (PW-WP9A's `exitLaw`, with the everywhere measurable
clock `clockAt`), and

* `ballExitLaplace A W g λ z = E_z[g(B_{T_W}) e^{-λ A_{T_W}}]`, the function `u` of Paper Lemma 6.6.

The results of other packets that §6 uses are stated here as named hypotheses, with their blueprint labels:

* `FeynmanKacOnBalls`: (C1), Paper Lemma 9.10 on balls (PW-WP6B);
* `ExitLaplaceStability`: (C2), Paper Lemma 9.14 (PW-WP6B);
* `ExitClockBounded`: (C3), Paper Lemmas 9.3, 9.4 (or 9.9) (PW-WP6B);
* `ExitLawContinuous`: (C4), Paper Cor 9.12 (PW-WP6B), in the sequential form of PW-WP9A's `BallExitContinuous`;
* `LInftyOnBalls`: (L), Paper Thms 5.4, 5.5 and Prop 5.2 (PW-WP7B) on balls, for the minimiser on the reference graph of
  the outer set `U₀` (Lemma 6.C(c), PW-WP8A's `IsKilledMinimizer.isCellMinimizer_extend`, gives the cell form).

All of them concern starting points in `D` only: the clock `A` is constrained by `IsRevuzPCAF D μ A` only for starts in `D`.

Helpers: `IsC1HolderOn.mono`, `IsWeakSolution.mono_zero` (restriction to smaller open sets), `exists_smooth_eq_one`
(a smooth cut-off equal to `1` near a bounded set), and the elementary properties of the exit functional
(`ballExitLaplace_eq_integral`, `ae_ballVal_fst_mem`, `ballExitLaplace_congr`, `ballExitLaplace_of_notMem`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-! ## The exit functional -/

/-- `E_z[g(B_{T_W}) e^{-λ A_{T_W}}]`: the integral of `g(x) e^{-λa}` against the exit law `μ_{W,z}` of
`(B_{T_W}, A_{T_W})` (blueprint W4 (C1), the function `u` of Paper Lemma 6.6). -/
noncomputable def ballExitLaplace (A : BrownianPath d → ℝ≥0 → ℝ≥0) (W : Set (Euc d)) (g : Euc d → ℝ) (lam : ℝ)
    (z : Euc d) : ℝ :=
  ∫ q, g q.1 * Real.exp (-lam * q.2) ∂((bmLaw z).map (ballVal A W))

/-! ## The named inputs -/

/-- **Blueprint W4 (C1)** (Paper Lemma 9.10 on balls; PW-WP6B): for a ball `W` with closure in `D`, `g ∈ C_c^∞` and `c ≥ 0`,
`u = E_·[g(B_{T_W}) e^{-c A_{T_W}}]` is `C^{1,α}_loc` on `W` and solves `-Δu + c u μ = 0` weakly on `W` (with
`α = 1 - δ̄`, `δ̄` the decay exponent of `μ`). -/
def FeynmanKacOnBalls (D : Set (Euc d)) (μ : Measure (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (α : ℝ≥0) :
    Prop :=
  ∀ (x₀ : Euc d) (R : ℝ), 0 < R → closure (ball x₀ R) ⊆ D → ∀ g : Euc d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∀ c : ℝ≥0, IsC1HolderOn (ballExitLaplace A (ball x₀ R) g c) (ball x₀ R) α ∧
      IsWeakSolution (ball x₀ R) ((c : ℝ≥0∞) • μ) 0 0 (ballExitLaplace A (ball x₀ R) g c)

/-- **Blueprint W4 (C2)** (Paper Lemma 9.14; PW-WP6B): enlarging the ball by `η` changes the exit functional by at most
`κ(η) → 0`, uniformly on `D`, and outside the ball the functional of the larger ball is close to `g`. -/
def ExitLaplaceStability (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ (x₀ : Euc d) (R : ℝ), 0 < R → closure (ball x₀ R) ⊆ D → ∀ g : Euc d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∀ c : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (∀ x ∈ D, |ballExitLaplace A (ball x₀ (R + η)) g c x - ballExitLaplace A (ball x₀ R) g c x| ≤ ε) ∧
      (∀ x ∈ D, x ∉ ball x₀ R → |ballExitLaplace A (ball x₀ (R + η)) g c x - g x| ≤ ε)

/-- **Blueprint W4 (C3)** (Paper Lemmas 9.3, 9.4, or 9.9; PW-WP6B): `sup_{z ∈ \overline W} E_z[A_{T_W}] < ∞` for a ball
`W` with closure in `D`. -/
def ExitClockBounded (D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ (x₀ : Euc d) (R : ℝ), 0 < R → closure (ball x₀ R) ⊆ D → ∃ C : ℝ,
    ∀ z ∈ closure (ball x₀ R), ∫⁻ f, ((ballVal A (ball x₀ R) f).2 : ℝ≥0∞) ∂bmLaw z ≤ ENNReal.ofReal C

/-- **Blueprint W4 (C4)** (Paper Cor 9.12; PW-WP6B): the exit law of the ball `B_R(x₀)` is weakly continuous on the
closed ball; the sequential form of PW-WP9A's `BallExitContinuous` for one ball. -/
def ExitLawContinuous (A : BrownianPath d → ℝ≥0 → ℝ≥0) (x₀ : Euc d) (R : ℝ) : Prop :=
  ∀ (zs : ℕ → Euc d) (z : Euc d), (∀ᶠ k in atTop, zs k ∈ closedBall x₀ R) → Tendsto zs atTop (𝓝 z) →
    WeakTendsto atTop (fun k => (bmLaw (zs k)).map (ballVal A (ball x₀ R))) ((bmLaw z).map (ballVal A (ball x₀ R)))

/-- **Blueprint W4 (L)** (Paper Thm 5.4 under (A3), (B), Thm 5.5 under (A2), Prop 5.2 under (A1), on the ball `B'` with
`(U, D) = (B', D')` there; PW-WP7B): if `u ∈ C^{1,α}_loc(D')` solves `-Δu + c u μ = 0` weakly in `D'`, with
`\overline{B'} ⊆ D'`, `\overline{D'} ⊆ U₀`, then the minimisers `u_n` of the energy with killing `c μ(P_v)` on the
reference graph `\overline{V_n[U₀]}`, with boundary `∂V_n[B']` and data `u`, converge to `u` uniformly on `V_n[B']`. -/
def LInftyOnBalls (G : ℕ → OrthogonalTiling d) (hfin : ∀ n, GraphLocallyFinite (G n)) (U₀ : Set (Euc d))
    (μ : Measure (Euc d)) (α : ℝ≥0) : Prop :=
  ∀ (x₀ : Euc d) (R : ℝ) (D' : Set (Euc d)), 0 < R → IsOpen D' → closure (ball x₀ R) ⊆ D' → closure D' ⊆ U₀ →
    ∀ (c : ℝ≥0) (u : Euc d → ℝ), IsC1HolderOn u D' α → IsWeakSolution D' ((c : ℝ≥0∞) • μ) 0 0 u →
    ∀ un : ∀ n, closedCellsMeeting (G n) U₀ → ℝ,
      (∀ᶠ n in atTop, IsKilledMinimizer (refGraph (G n) (hfin n) U₀) (fun v => c * refKilling (G n) U₀ μ v)
        (ballBoundary (G n) U₀ (ball x₀ R)) (fun v => u ((G n).pos v)) (un n)) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U₀ (ball x₀ R), |un n v - u ((G n).pos v)| ≤ η

/-! ## Restriction to smaller open sets -/

lemma IsC1HolderOn.mono {u : Euc d → ℝ} {D D' : Set (Euc d)} {α : ℝ≥0} (h : IsC1HolderOn u D α)
    (hD : D' ⊆ D) : IsC1HolderOn u D' α :=
  ⟨h.1.mono hD, fun K hK hKc => h.2 K (hK.trans hD) hKc⟩

/-- The weak form of `-Δu + uμ = 0` on `D` restricts to every measurable `D' ⊆ D`: test functions supported in `D'`
have gradients vanishing off `D'`. -/
lemma IsWeakSolution.mono_zero {D D' : Set (Euc d)} {μ : Measure (Euc d)} {u : Euc d → ℝ}
    (h : IsWeakSolution D μ 0 0 u) (hD : D' ⊆ D) (hDm : MeasurableSet D) : IsWeakSolution D' μ 0 0 u := by
  intro φ hφ hφc hφD
  have h₁ := h φ hφ hφc (hφD.trans hD)
  have hint : ∫ x in D, inner ℝ (gradient u x) (gradient φ x) = ∫ x in D', inner ℝ (gradient u x) (gradient φ x) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hDm.nullMeasurableSet hD (Eventually.of_forall fun x hx => ?_)
    have hxφ : x ∉ tsupport φ := fun hxs => hx.2 (hφD hxs)
    have : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hxφ, map_zero]
    rw [this, inner_zero_right]
  rw [← hint]
  exact h₁

/-! ## A smooth cut-off -/

/-- A smooth function with compact support equal to `1` on the closed `1`-neighbourhood of a bounded set. -/
lemma exists_smooth_eq_one {S : Set (Euc d)} (hS : Bornology.IsBounded S) :
    ∃ g : Euc d → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ cthickening 1 S, g x = 1 := by
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall (0 : Euc d)
  set R : ℝ := max R₀ 0 + 1 with hR
  have hRpos : 0 < R := by positivity
  let b : ContDiffBump (0 : Euc d) := ⟨R, R + 1, hRpos, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall ?_⟩
  have hsub : cthickening 1 S ⊆ closedBall (0 : Euc d) (1 + max R₀ 0) := by
    rw [← cthickening_closedBall zero_le_one (le_max_right _ _)]
    exact cthickening_subset_of_subset 1 (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have := hsub hx
  change x ∈ closedBall (0 : Euc d) R
  rw [hR]
  simpa [add_comm] using this

/-! ## Elementary properties of the exit functional -/

section Exit

variable {A : BrownianPath d → ℝ≥0 → ℝ≥0} {W : Set (Euc d)}

/-- The exit functional as an integral against the Wiener law. -/
lemma ballExitLaplace_eq_integral (hA : ∀ t, Measurable fun f => A f t) (hW : IsOpen W) {g : Euc d → ℝ}
    (hg : Continuous g) (lam : ℝ) (z : Euc d) :
    ballExitLaplace A W g lam z =
      ∫ ζ, g (ballVal A W (startAt z ζ)).1 * Real.exp (-lam * (ballVal A W (startAt z ζ)).2) ∂euclideanWienerLaw d := by
  have hF : Continuous fun q : Euc d × ℝ≥0 => g q.1 * Real.exp (-lam * q.2) := by fun_prop
  have hG : Measurable fun x : BrownianPath d => g (ballVal A W x).1 * Real.exp (-lam * (ballVal A W x).2) :=
    hF.measurable.comp (measurable_ballVal hA hW)
  rw [ballExitLaplace, integral_map (measurable_ballVal hA hW).aemeasurable hF.aestronglyMeasurable, bmLaw,
    integral_map (measurable_startAt z).aemeasurable hG.aestronglyMeasurable]

/-- Off the open set `W`, a path starting outside `W` exits at once. -/
lemma exitNN_eq_zero_of_notMem {f : BrownianPath d} (hf : f 0 ∉ W) : exitNN W f = 0 := by
  have h : pathExitTime W f ≤ ((0 : ℝ≥0) : ℝ≥0∞) := continuousExitTime_le_of_not_mem (by simpa using hf)
  have h0 : pathExitTime W f = 0 := le_antisymm (by simpa using h) zero_le
  simp [exitNN, h0]

/-- The exit position from `W` lies in `\overline W` if the path starts in `W`. -/
lemma ballVal_fst_mem_closure (hW : IsOpen W) {f : BrownianPath d} (hf : f 0 ∈ W) :
    (ballVal A W f).1 ∈ closure W := by
  refine mem_closure_of_le_pathExitTime hW hf ?_
  by_cases htop : pathExitTime W f = ⊤
  · rw [exitNN, htop]
    simp
  · rw [exitNN, ENNReal.coe_toNNReal htop]

/-- Under `P_z`, the exit position from the open set `W` lies in `\overline W ∪ {z}`. -/
lemma ae_ballVal_fst_mem (hW : IsOpen W) (z : Euc d) :
    ∀ᵐ f ∂bmLaw z, (ballVal A W f).1 ∈ closure W ∪ {z} := by
  filter_upwards [ae_bmLaw_zero z] with f hf
  by_cases hz : f 0 ∈ W
  · exact Or.inl (ballVal_fst_mem_closure hW hz)
  · refine Or.inr ?_
    change f (exitNN W f) = z
    rw [exitNN_eq_zero_of_notMem hz, hf]

/-- The exit functional only depends on `g` on `\overline W ∪ {z}`. -/
lemma ballExitLaplace_congr (hA : ∀ t, Measurable fun f => A f t) (hW : IsOpen W) (lam : ℝ) (z : Euc d)
    {g g' : Euc d → ℝ} (hgg : ∀ x ∈ closure W ∪ {z}, g x = g' x) :
    ballExitLaplace A W g lam z = ballExitLaplace A W g' lam z := by
  have hm : MeasurableSet (closure W ∪ {z} : Set (Euc d)) := isClosed_closure.measurableSet.union (measurableSet_singleton z)
  have hae : ∀ᵐ q ∂((bmLaw z).map (ballVal A W)), q.1 ∈ closure W ∪ {z} :=
    (ae_map_iff (measurable_ballVal hA hW).aemeasurable (measurable_fst hm)).2 (ae_ballVal_fst_mem hW z)
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  rw [hgg q.1 hq]

/-- For a start `z ∈ D` outside the open set `W`, the exit functional is `g(z)`: then `T_W = 0` and `A_0 = 0`. -/
lemma ballExitLaplace_of_notMem {D : Set (Euc d)} {μ : Measure (Euc d)} (hA : IsRevuzPCAF D μ A) (hW : IsOpen W)
    {g : Euc d → ℝ} (hg : Continuous g) (lam : ℝ) {z : Euc d} (hzD : z ∈ D) (hzW : z ∉ W) :
    ballExitLaplace A W g lam z = g z := by
  rw [ballExitLaplace_eq_integral hA.measurable hW hg]
  have hae : ∀ᵐ ζ ∂euclideanWienerLaw d,
      g (ballVal A W (startAt z ζ)).1 * Real.exp (-lam * (ballVal A W (startAt z ζ)).2) = g z := by
    filter_upwards [ae_startAt_zero z, hA.pathwise z hzD] with ζ h0 hpw
    obtain ⟨hA0, -, hAc, -⟩ := hpw
    have hnot : startAt z ζ 0 ∉ W := by rw [h0]; exact hzW
    have hex : exitNN W (startAt z ζ) = 0 := exitNN_eq_zero_of_notMem hnot
    simp only [ballVal, hex, h0]
    rw [clockAt_eq_of_continuous hAc, hA0]
    simp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end Exit

end ParameterizedWalk
