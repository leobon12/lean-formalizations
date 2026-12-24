import SubcriticalLimit.SkelDef
import SubcriticalLimit.A04Main
import PositiveQMetric.S03.FilledHoles

/-!
# `A04Main` for the sets `Td`, `Tp` of `SkelDef.lean`

* `skel_step`: the truncated sets of one configuration satisfy the hypothesis of `main`.
* `skel_main`: the statement of `A04Main` for one configuration.
* `skel_route`: one step of the chain in `StA06`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf)
open HigherDimLQGMetric.DGZ
open SubcriticalLimit.Skel

namespace SubcriticalLimit.A04

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (n : ℕ) (z : Space d) (l : ℕ) (ω : Ω)

theorem msh_eq_two_mul (l : ℕ) : msh l = 2 * msh (l + 1) := mesh_halved l

theorem Td_eq_trunc : Td S D Λ A n z l ω = Trunc (fun v => ω ∈ Gd S D Λ A l v) (5 * Real.exp (-n)) z (msh l) := rfl

theorem Tp_eq_trunc : Tp S D Λ A n z l ω = Trunc (Plus (fun l v => ω ∈ Gd S D Λ A l v) l) (5 * Real.exp (-n)) z (msh l) := rfl

theorem Td_compl_finite : (Td S D Λ A n z l ω)ᶜ.Finite := trunc_compl_finite _ _ z (msh_pos l)

theorem Tp_compl_finite : (Tp S D Λ A n z l ω)ᶜ.Finite := trunc_compl_finite _ _ z (msh_pos l)

/-- The truncated sets of one configuration satisfy the hypothesis of `main`. -/
theorem skel_step : ∀ v ∈ Tp S D Λ A n z l ω, ∀ u, WithinInf 2 u (2 • v) → u ∈ Td S D Λ A n z (l + 1) ω :=
  trunc_step (fun l v => ω ∈ Gd S D Λ A l v) l (5 * Real.exp (-n)) z (msh_pos (l + 1)) (msh_eq_two_mul l)

/-- **`A04Main`** for the configuration `(n, z)`: `2 · infCluster (Tp l) ⊆ infCluster (Td (l+1))` and `infCluster (Tp (l+1)) ⊆ infCluster (Td (l+1))`, for every `ω` and every level;
`infCluster (Td (l+1))` is the only infinite cluster. -/
theorem skel_main (hd : 3 ≤ d) :
    (∀ v ∈ infCluster (Tp S D Λ A n z l ω), 2 • v ∈ infCluster (Td S D Λ A n z (l + 1) ω)) ∧
      infCluster (Tp S D Λ A n z (l + 1) ω) ⊆ infCluster (Td S D Λ A n z (l + 1) ω) ∧
      ∀ C, IsOpenCluster (Td S D Λ A n z (l + 1) ω) C → C.Infinite → C = infCluster (Td S D Λ A n z (l + 1) ω) :=
  trunc_main hd (fun l v => ω ∈ Gd S D Λ A l v) (5 * Real.exp (-n)) z msh_pos msh_eq_two_mul l

/-- **One step of the chain in `StA06`**: from a cluster vertex `v` of level `l` to a cluster vertex `w` of level `l+1`, along vertices of `Td (l+1)`, near a given open set `V`
which joins the two points. -/
theorem skel_route (hd : 3 ≤ d) {L : ℝ} (hL : 0 ≤ L) (hholes : SmallHoles (Tp S D Λ A n z (l + 1) ω) L) {V : Set (Space d)} (hV : IsOpen V) {v w : Zd d}
    (hv : v ∈ infCluster (Tp S D Λ A n z l ω)) (hw : w ∈ infCluster (Tp S D Λ A n z (l + 1) ω)) (hj : JoinedIn V (latPt (msh l) v) (latPt (msh (l + 1)) w)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some (2 • v) ∧ γ.getLast? = some w ∧
      ∀ y ∈ γ, y ∈ Td S D Λ A n z (l + 1) ω ∧ ∃ x ∈ V, latPt (msh (l + 1)) y ∈ obox x ((L + 2) * msh (l + 1)) := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := route_down hd (Td_compl_finite S D Λ A n z (l + 1) ω) (Tp_subset_Td (l + 1)) (skel_step S D Λ A n z l ω)
    (smallClusters_floor_of_bad_diameter (Tp_compl_finite S D Λ A n z (l + 1) ω) hL hholes) (msh_pos (l + 1)) (msh_eq_two_mul l) hV hv hw hj
  refine ⟨γ, h1, h2, h3, h4, fun y hy => ⟨(h5 y hy).1, ?_⟩⟩
  obtain ⟨x, hx, hyx⟩ := (h5 y hy).2
  refine ⟨x, hx, fun i => (hyx i).trans_le (mul_le_mul_of_nonneg_right ?_ (msh_pos (l + 1)).le)⟩
  linarith [Nat.floor_le hL]

end SubcriticalLimit.A04
