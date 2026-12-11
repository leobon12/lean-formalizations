import PositiveQMetric.Prelim.E23ReflectedSites
import PositiveQMetric.S03.NiceGeometry
import Mathlib.Tactic

/-!+# Compatible inward meshes at clipped faces

SV-08.11, Proposition 8.2, paper text lines 1736–1754. Integer
coordinates encode physical sites at mesh `h`; doubling the coordinates
encodes the same site at mesh `h/2`. Reflected labels use the already
proved folding estimate from §2, rather than an independence assertion
about reflected copies.
-/

noncomputable section
open Set HigherDimLFPP.Perc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- A signed inward grid in mesh units. Unclipped coordinates have no condition. -/
def inwardArmGrid {d : ℕ} (a : ℤ) (clipped : Finset (Fin d))
    (sign : Fin d → ℤ) : Set (Zd d) := {z | ∀ i ∈ clipped, a ≤ sign i * z i}

/-- Every permitted coarse site is a permitted finer site. -/
theorem inwardGrid_coarse_subset_fine {d : ℕ} {a : ℤ} (ha : 0 ≤ a)
    (clipped : Finset (Fin d)) (sign : Fin d → ℤ) {z : Zd d}
    (hz : z ∈ inwardArmGrid a clipped sign) :
    2 • z ∈ inwardArmGrid a clipped sign := by
  intro i hi
  have h := hz i hi
  simp only [two_smul_apply]
  nlinarith

/-- The fine sites queried by a coarse nice label remain in the finer inward
grid. Six fine units are three coarse units; the hypothesis `a≥8` has slack. -/
theorem near_coarse_mem_fine_inward {d : ℕ} {a : ℤ} (ha : 8 ≤ a)
    (clipped : Finset (Fin d)) (sign : Fin d → ℤ)
    (hsign : ∀ i ∈ clipped, sign i = 1 ∨ sign i = -1) {z w : Zd d}
    (hz : z ∈ inwardArmGrid a clipped sign) (hnear : WithinInf 6 w (2 • z)) :
    w ∈ inwardArmGrid a clipped sign := by
  intro i hi
  have h := hz i hi
  have hdiff := hnear i
  simp only [two_smul_apply] at hdiff
  rw [abs_le] at hdiff
  rcases hsign i hi with hs | hs <;> rw [hs] at h ⊢ <;> omega

/-- Subdividing an inward coarse edge also respects the finer inward constraint. -/
theorem inwardGrid_midpoint_mem_fine {d : ℕ} {a : ℤ} (ha : 0 ≤ a)
    (clipped : Finset (Fin d)) (sign : Fin d → ℤ) {z w : Zd d}
    (hz : z ∈ inwardArmGrid a clipped sign) (hw : w ∈ inwardArmGrid a clipped sign) :
    z + w ∈ inwardArmGrid a clipped sign := by
  intro i hi
  have hz' := hz i hi
  have hw' := hw i hi
  simp only [Pi.add_apply]
  nlinarith

/-- The deterministic factor-two diameter comparison. Connectivity is retained
explicitly; omitting it would make the assertion false. -/
theorem fold_badComponent_diameter {d : ℕ} {S : Set (Zd d)}
    (hS : ConnIn S SAdj) {D : ℤ} (hD : 0 ≤ D)
    (hfold : ∀ x ∈ S, ∀ y ∈ S,
      WithinInf D (fun i => |x i|) (fun i => |y i|)) :
    ∀ x ∈ S, ∀ y ∈ S, WithinInf (2 * D) x y :=
  e23_orthant_diameter hS hD hfold

end PositiveQMetric

#print axioms PositiveQMetric.near_coarse_mem_fine_inward
#print axioms PositiveQMetric.fold_badComponent_diameter
