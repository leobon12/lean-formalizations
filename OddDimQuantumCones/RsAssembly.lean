import OddDimQuantumCones.RsRational
import OddDimQuantumCones.RsCompare
import OddDimQuantumCones.RsTransfer
import LBMHigherDim.Frozen.CopyQd
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LBMHigherDim.Frozen.CopyIsBMPath
import GMCTilings.Frozen.LgfRadialLaw
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Proposition 7.2: the two parts from their inputs

`partOne`: from (2.5). `partTwo`: from the second moments of the differences of `S` (`DiffLe`, `DiffGe`; proved in `FdMain`) and
the decomposition of the output of a finite linear system (`LtiDecomp`; proved in `LtDecomp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology GMCTilings

namespace OddDimQuantumCones.Rs

/-- Part (i), the spectrum is not rational, from Corollary 4.3. -/
theorem partOne (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 2 < d) (h43 :
    ∀ d m : ℕ, d = 2 * m + 1 → 2 < d →
    (∀ ξ : ℝ, ξ ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 =
        2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) ∧
    Tendsto (fun ξ : ℝ => 2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((0 : ℂ) * t * Complex.I))‖ ^ 2)))
    :
    ¬ ∃ p q : Polynomial ℝ, q ≠ 0 ∧ ∀ ξ : ℝ,
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 *
          q.eval ξ = p.eval ξ := by
  have hG : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                                                                      positivity)
  exact not_rational_of_formula m (c := 2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2) (by positivity) _
    (h43 d m hdm hd).1

/-- Upper bound: `E |Δ_r^j S_0|² ≤ C r^{2j} log (1/r)` for `1 ≤ j ≤ m`. -/
def DiffLe (m : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ m → ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
  ∫ f : C(ℝ, ℝ), dif j r (Sd (2 * m + 1) f) ^ 2 ∂twoSidedWienerLaw ≤ C * (r ^ (2 * j) * Real.log (1 / r))

/-- Lower bound: `E |Δ_r^m S_0|² ≥ c r^{2m} log (1/r)`. -/
def DiffGe (m : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
  c * (r ^ (2 * m) * Real.log (1 / r)) ≤ ∫ f : C(ℝ, ℝ), dif m r (Sd (2 * m + 1) f) ^ 2 ∂twoSidedWienerLaw

/-- The integrated output of a finite linear system is `D + N`, with the bounds which the
comparison uses. -/
def LtiDecomp (m : ℕ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (W : Ω → C(ℝ, ℝ)) (Y : Ω → C(ℝ, Fin n → ℝ)),
    LBMHigherDim.Copy.IsBMPath W P → Measurable Y →
    IsGaussianProcess (fun (p : ℝ × Fin n) (ω : Ω) => Y ω p.1 p.2) P →
    (∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
      Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) →
    ∃ D N : Ω → ℝ → ℝ,
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u = D ω t + N ω t) ∧
      (∀ j r, 0 < r → Integrable (fun ω => dif j r (D ω) ^ 2) P) ∧
      (∀ j r, 0 < r → Integrable (fun ω => dif j r (N ω) ^ 2) P) ∧
      (∀ j, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, dif j r (D ω) ^ 2 ∂P ≤ C * r ^ (2 * j)) ∧
      ((∃ l, l + 2 ≤ m ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
          c * r ^ (2 * l + 3) ≤ ∫ ω, dif (l + 2) r (N ω) ^ 2 ∂P) ∨
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, dif m r (N ω) ^ 2 ∂P ≤ C * r ^ (2 * m + 1))

lemma measurable_dif_sq (j : ℕ) (r : ℝ) : Measurable fun x : ℝ → ℝ => dif j r x ^ 2 := by
  simp only [dif_eq_sum]
  fun_prop

/-- Part (ii), no finite linear state, by comparison of the second moments. -/
theorem partTwo (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 2 < d) (hle : DiffLe m) (hge : DiffGe m) (hlti : LtiDecomp m) :
    ¬ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (W : Ω → C(ℝ, ℝ)) (Y : Ω → C(ℝ, Fin n → ℝ)),
      LBMHigherDim.Copy.IsBMPath W P ∧ Measurable Y ∧
      IsGaussianProcess (fun (p : ℝ × Fin n) (ω : Ω) => Y ω p.1 p.2) P ∧
      (∀ r : ℝ, P.map (fun ω (t : ℝ) => Y ω (t + r)) = P.map (fun ω (t : ℝ) => Y ω t)) ∧
      (∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
        Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) ∧
      P.map (fun ω (t : ℝ) => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u) =
        (GMCTilings.lgfRadialLaw d).map (fun S (t : ℝ) => S t) := by
  rintro ⟨n, A, b, c, Ω, mΩ, P, hP, W, Y, hW, hYm, hYG, -, hsde, hlaw⟩
  subst hdm
  obtain ⟨D, N, hUDN, hDi, hNi, hD, hN⟩ := hlti n A b c Ω mΩ P hP W Y hW hYm hYG hsde
  have hU := (measurable_output c hYm).aemeasurable (μ := P)
  have ht : ∀ j r, ∫ ω, dif j r (fun t => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u) ^ 2 ∂P =
      ∫ f : C(ℝ, ℝ), dif j r (Sd (2 * m + 1) f) ^ 2 ∂twoSidedWienerLaw := fun j r =>
    integral_transfer (by omega) hU hlaw (measurable_dif_sq j r)
  refine compare_false (P := P) (m := m) (U := fun ω t => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u) hUDN
    (fun j r => ?_) hDi hNi (fun j h1 h2 => ?_) ?_ hD hN
  · simp only [dif_eq_sum]
    exact integrable_transfer (by omega) hU hlaw _ fun i => (i : ℝ) * r
  · simp only [ht]; exact hle j h1 h2
  · simp only [ht]; exact hge

/-- **Proposition 7.2** from its inputs. -/
theorem proposition72_of (h43 :
    ∀ d m : ℕ, d = 2 * m + 1 → 2 < d →
    (∀ ξ : ℝ, ξ ≠ 0 →
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 =
        2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) ∧
    Tendsto (fun ξ : ℝ => 2 ^ (d - 2) * Real.Gamma ((d : ℝ) / 2) ^ 2 *
            (ξ * Real.cosh (Real.pi * ξ / 2) / Real.sinh (Real.pi * ξ / 2)) /
          ∏ j ∈ Finset.range m, (ξ ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((0 : ℂ) * t * Complex.I))‖ ^ 2)))
    (hle : ∀ m, 1 ≤ m → DiffLe m)
    (hge : ∀ m, 1 ≤ m → DiffGe m) (hlti : ∀ m, 1 ≤ m → LtiDecomp m) :
    ∀ d m : ℕ, d = 2 * m + 1 → 2 < d →
    (¬ ∃ p q : Polynomial ℝ, q ≠ 0 ∧ ∀ ξ : ℝ,
      ‖∫ t in Set.Ioi (0 : ℝ), (LBMHigherDim.Copy.qd d t : ℂ) * Complex.exp (-((ξ : ℂ) * t * Complex.I))‖ ^ 2 *
          q.eval ξ = p.eval ξ) ∧
    ¬ ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (W : Ω → C(ℝ, ℝ)) (Y : Ω → C(ℝ, Fin n → ℝ)),
      LBMHigherDim.Copy.IsBMPath W P ∧ Measurable Y ∧
      IsGaussianProcess (fun (p : ℝ × Fin n) (ω : Ω) => Y ω p.1 p.2) P ∧
      (∀ r : ℝ, P.map (fun ω (t : ℝ) => Y ω (t + r)) = P.map (fun ω (t : ℝ) => Y ω t)) ∧
      (∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t →
        Y ω t - Y ω s = (∫ u in s..t, A.mulVec (Y ω u)) + (W ω t - W ω s) • b) ∧
      P.map (fun ω (t : ℝ) => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u) =
        (GMCTilings.lgfRadialLaw d).map (fun S (t : ℝ) => S t) :=
  fun d m hdm hd => ⟨partOne d m hdm hd h43,
    partTwo d m hdm hd (hle m (by omega)) (hge m (by omega)) (hlti m (by omega))⟩

end OddDimQuantumCones.Rs
