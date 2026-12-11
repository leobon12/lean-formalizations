import PositiveQMetric.S06.Objective
import PositiveQMetric.S09.ObjectiveIncrement
import Mathlib.Tactic

/-!
# The actual marked-network objective increment

SV-09.19, paper Proposition 9.3, (9.14), text lines 1934–1947.
The two objectives below use the shared `networkF`, Hausdorff union mass,
and literal section penalties of §6. The hypotheses are the mass and
penalty bounds on the particular surgery competitor, together with the
old approximate-minimum inequality. This theorem retains its finite error.
-/

noncomputable section

open MeasureTheory

namespace PositiveQMetric

/-- SV-09.19 for the actual source objective and a particular surgery competitor. -/
theorem log_network_refresh_posPart_le_nearMin
    {d : ℕ} {T : NetworkGeometry d}
    (G G' : MarkedPolygonalNetwork T) (w w' : NetworkDensity d)
    (Z Z' : Fin 2 → NetworkBarrier d) (C : Scale) (lam : NetworkPenaltyParameter)
    {Δ d₀ d₁ ε : ℝ} (hΔ : 0 ≤ Δ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hε : 0 ≤ ε)
    (hnear : G.objective w Z C lam ≤ networkF T w Z C lam + ε)
    (hmass : (G'.graph.mass (fun x => ENNReal.ofReal (w'.val x))).toReal ≤
      (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal + Δ)
    (hpen₀ : G'.penalty (Z' 0) 0 ≤ G.penalty (Z 0) 0 + d₀)
    (hpen₁ : G'.penalty (Z' 1) 1 ≤ G.penalty (Z 1) 1 + d₁) :
    max (Real.log (networkF T w' Z' C lam) -
        Real.log (networkF T w Z C lam)) 0 ≤
      Real.log (1 + Δ / networkF T w Z C lam) +
        lam.val * (d₀ + d₁) + Real.log (1 + ε / (2 * C.val)) := by
  let M := (G.graph.mass (fun x => ENNReal.ofReal (w.val x))).toReal
  let A₀ := C.val * Real.exp (lam.val * G.penalty (Z 0) 0)
  let A₁ := C.val * Real.exp (lam.val * G.penalty (Z 1) 1)
  have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
  have hpen (i : Fin 2) (di : ℝ)
      (hpi : G'.penalty (Z' i) i ≤ G.penalty (Z i) i + di) :
      C.val * Real.exp (lam.val * G'.penalty (Z' i) i) ≤
        (C.val * Real.exp (lam.val * G.penalty (Z i) i)) *
          Real.exp (lam.val * di) := by
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpi hlam)
    rw [mul_add, Real.exp_add] at hexp
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hexp C.property.le
  have hnew : networkF T w' Z' C lam ≤ M + Δ +
      A₀ * Real.exp (lam.val * d₀) + A₁ * Real.exp (lam.val * d₁) := by
    have hF := networkF_le_objective T w' Z' C lam G'
    have hp₀ := hpen 0 d₀ hpen₀
    have hp₁ := hpen 1 d₁ hpen₁
    dsimp [MarkedPolygonalNetwork.objective] at hF
    dsimp [M, A₀, A₁]
    linarith
  exact log_objective_refresh_posPart_le_nearMin
    (M := M) (A₀ := A₀) (A₁ := A₁)
    ENNReal.toReal_nonneg
    (mul_nonneg C.property.le (Real.exp_nonneg _))
    (mul_nonneg C.property.le (Real.exp_nonneg _))
    hΔ hd₀ hd₁ hlam C.property (networkF_ge_two T w Z C lam)
    (networkF_pos T w' Z' C lam) hε hnear hnew

end PositiveQMetric

#print axioms PositiveQMetric.log_network_refresh_posPart_le_nearMin
