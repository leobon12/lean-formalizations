import OddDimQuantumCones.MkFlow
import OddDimQuantumCones.MkCocycle

/-!
# The semigroup property of the kernels of Theorem 7.3

`memFlow_cocycle`, `pairFlow_cocycle`: the evolution over `[0, u + v]` is the evolution over `[0, u]` followed by the evolution
driven by the increments after `u`. `memKernel_add`, `pairKernel_add`: the Chapman–Kolmogorov identities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal
open GMCTilings.Forgetting (stopAt futAt)
open OddDimQuantumCones.Mm

namespace OddDimQuantumCones.Mk

variable {d : ℕ}

/-- **The cocycle identity of the memory flow.** -/
theorem memFlow_cocycle (hd : 3 ≤ d) (u v : ℝ≥0) (m : C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) :
    memFlow d (u + v) m w = memFlow d v (memFlow d u m w) (futAt u w) := by
  ext r
  rw [memFlow_apply hd, memFlow_apply hd, memFlow_apply hd, NNReal.coe_add,
    pwzH_cocycle hd r.coe_nonneg u.coe_nonneg v.coe_nonneg, NNReal.coe_add, show r + (u + v) = r + v + u by ring]
  ring

/-- **The cocycle identity of the flow of the pair.** -/
theorem pairFlow_cocycle (hd : 3 ≤ d) (u v : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) :
    pairFlow d (u + v) p w = pairFlow d v (pairFlow d u p w) (futAt u w) := by
  refine Prod.ext ?_ (memFlow_cocycle hd u v p.2 w)
  rw [pairFlow_fst, pairFlow_fst, pairFlow_fst, pairFlow_snd, memFlow_apply hd, memFlow_apply hd, NNReal.coe_add,
    Lam_cocycle hd u.coe_nonneg v.coe_nonneg, zero_add, NNReal.coe_zero, add_comm v u]
  ring

lemma stopAt_eq_of_mem {u v : ℝ} (w : C(ℝ, ℝ)) (hv : v ∈ Set.Icc 0 u) : w v = stopAt u w v := by
  show w v = w (min v u)
  rw [min_eq_left hv.2]

/-- **Chapman–Kolmogorov for the memory**: `κ_{u+v} = κ_v ∘ₖ κ_u`. -/
theorem memKernel_add (hd : 3 ≤ d) (u v : ℝ≥0) : memKernel d (u + v) = Kernel.comp (memKernel d v) (memKernel d u) :=
  flow_semigroup u.coe_nonneg (Φu := fun p => memFlow d u p.1 p.2) (Φv := fun p => memFlow d v p.1 p.2)
    (Φuv := fun p => memFlow d (u + v) p.1 p.2) (measurable_memFlow d u) (measurable_memFlow d v)
    (fun m w => memFlow_cocycle hd u v m w) (fun m w => memFlow_congr (fun _ hs => stopAt_eq_of_mem w hs) m)
    (memKernel_apply d u) (memKernel_apply d v) (memKernel_apply d (u + v))

/-- **Chapman–Kolmogorov for the pair**: `κ'_{u+v} = κ'_v ∘ₖ κ'_u`. -/
theorem pairKernel_add (hd : 3 ≤ d) (u v : ℝ≥0) :
    pairKernel d (u + v) = Kernel.comp (pairKernel d v) (pairKernel d u) :=
  flow_semigroup u.coe_nonneg (Φu := fun p => pairFlow d u p.1 p.2) (Φv := fun p => pairFlow d v p.1 p.2)
    (Φuv := fun p => pairFlow d (u + v) p.1 p.2) (measurable_pairFlow d u) (measurable_pairFlow d v)
    (fun p w => pairFlow_cocycle hd u v p w) (fun p w => pairFlow_congr (fun _ hs => stopAt_eq_of_mem w hs) p)
    (pairKernel_apply d u) (pairKernel_apply d v) (pairKernel_apply d (u + v))

end OddDimQuantumCones.Mk
