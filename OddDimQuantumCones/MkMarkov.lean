import OddDimQuantumCones.MkFlow

/-!
# The Markov property of the memory and of the pair

The Markov property in Theorem 7.3, for the version `M ω t = memVer d (B ω) t` and the kernels `memKernel d`, `pairKernel d`,
with respect to `G_t = σ(B_v - B_s : s, v ≤ t)`. The σ-algebra and the process `S` are written out as in the statement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal
open OddDimQuantumCones.Mm

namespace OddDimQuantumCones.Mk

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}

/-- **The Markov property of the memory** for the noise filtration: `P[M_{t+u} ∈ A | G_t] = κ_u(M_t, A)` a.s., `t ∈ ℝ`, `u ≥ 0`.
-/
theorem condExp_indicator_memVer (hd : 3 ≤ d) (hB : GMCTilings.IsBMPath B P) (t : ℝ) (u : ℝ≥0) (A : Set C(ℝ≥0, ℝ))
    (hA : MeasurableSet A) :
    condExp (MeasurableSpace.comap (fun ω (p : Set.Iic t × Set.Iic t) => B ω p.1 - B ω p.2) MeasurableSpace.pi) P
        (fun ω => A.indicator (fun _ => (1 : ℝ)) (memVer d (B ω) (t + u)))
      =ᵐ[P] fun ω => (memKernel d u (memVer d (B ω) t)).real A := by
  refine condExp_flow hB t (Φ := fun p => memFlow d u p.1 p.2) (measurable_memFlow d u) (memKernel_apply d u)
    (X := fun ω => memVer d (B ω) t) (X₀ := fun ω => memState d (B ω) t) (X' := fun ω => memVer d (B ω) (t + u))
    (measurable_memState d B t) ?_ ?_ hA
  · filter_upwards [ae_memVer_eq_memState d hB] with ω h using h t
  · filter_upwards [ae_memVer_eq_memState d hB, ae_memVer_add hd hB] with ω h h'
    rw [h' t u, h t]

/-- **The Markov property of the pair `(S, M)`** for the noise filtration, `t, u ≥ 0`. -/
theorem condExp_indicator_pair (hd : 3 ≤ d) (hB : GMCTilings.IsBMPath B P) (t u : ℝ≥0) (A : Set (ℝ × C(ℝ≥0, ℝ)))
    (hA : MeasurableSet A) :
    condExp (MeasurableSpace.comap (fun ω (p : Set.Iic (t : ℝ) × Set.Iic (t : ℝ)) => B ω p.1 - B ω p.2)
        MeasurableSpace.pi) P
        (fun ω => A.indicator (fun _ => (1 : ℝ))
          (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t + u - x) - B ω (-x)), memVer d (B ω) (t + u)))
      =ᵐ[P] fun ω => (pairKernel d u (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x)),
          memVer d (B ω) t)).real A := by
  refine condExp_flow hB t (Φ := fun p => pairFlow d u p.1 p.2) (measurable_pairFlow d u) (pairKernel_apply d u)
    (X := fun ω => (GMCTilings.Sd d (B ω) t, memVer d (B ω) t))
    (X₀ := fun ω => (GMCTilings.Sd d (B ω) t, memState d (B ω) t))
    (X' := fun ω => (GMCTilings.Sd d (B ω) (t + u), memVer d (B ω) (t + u)))
    (measurable_pairState d B t.coe_nonneg) ?_ ?_ hA
  · filter_upwards [ae_memVer_eq_memState d hB] with ω h
    rw [h t]
  · filter_upwards [ae_memVer_eq_memState d hB, ae_pair_add hd hB] with ω h h'
    rw [h' t u, h t]

end OddDimQuantumCones.Mk
