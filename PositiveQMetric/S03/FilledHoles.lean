import PositiveQMetric.S03.Routing
import PositiveQMetric.S03.ThinBoundary

/-!
# The filled-hole diameter consequence

Paper, Lemma 3.2, and its later use in
Lemma 7.3. This adapter reuses the existing free-site lemma: any connected
subset avoiding the infinite good component has diameter no larger than
the bad-star-cluster bound. Integer rounding preserves the exact real `L`.
-/

set_option autoImplicit false
noncomputable section
open Set Relation
open HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
namespace PositiveQMetric

/-- Integer-valued coordinate spans allow rounding a real diameter down. -/
theorem smallClusters_floor_of_bad_diameter {d : ℕ} {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L) :
    SmallClusters Good ⌊L⌋₊ := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  intro C hC
  refine ⟨⟨R, fun x hx => hR x (hC.2.1 hx)⟩, fun x hx y hy i => ?_⟩
  have hh : ((x i - y i).natAbs : ℝ) ≤ L := by
    have he : ((x i - y i).natAbs : ℝ) = |(x i : ℝ) - (y i : ℝ)| := by
      calc _ = (((x i - y i).natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    rw [he]
    exact hdiam C hC x hx y hy i
  have hn : (x i - y i).natAbs ≤ ⌊L⌋₊ := (Nat.le_floor_iff hL).mpr hh
  simpa only [Int.natCast_natAbs] using
    (show ((x i - y i).natAbs : ℤ) ≤ (⌊L⌋₊ : ℤ) by exact_mod_cast hn)

/-- Every connected set in the complement of the infinite good component
has the exact real diameter bound. In particular this applies to every
finite nearest-neighbor component, as required by the filled-hole argument. -/
theorem filled_hole_diameter_le {d : ℕ} (hd : 3 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L)
    {H : Set (Zd d)} (hH : ConnIn H LAdj) (havoid : H ⊆ (infCluster Good)ᶜ) :
    ∀ x ∈ H, ∀ y ∈ H, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L := by
  have hs := smallClusters_floor_of_bad_diameter hf hL hdiam
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  have he := infCluster_eq_freeSite (by omega) hR hs
  have hHstar : ConnIn H SAdj := by
    intro x hx y hy
    apply ReflTransGen.mono (r := StepIn H LAdj) (p := StepIn H SAdj) (fun a b hab =>
      ⟨hab.1, hab.2.1, hab.2.2.sAdj⟩) x y
    exact hH x hx y hy
  have hspan : ∀ x ∈ H, ∀ y ∈ H, WithinInf (⌊L⌋₊ : ℤ) x y := by
    intro x hx y hy
    by_contra hxy
    obtain ⟨z, hz, hzfree⟩ := freeSiteLemma d (by omega) Good ⌊L⌋₊ hs H hHstar
      ⟨x, hx, y, hy, hxy⟩
    exact havoid hz (he.symm ▸ hzfree)
  intro x hx y hy i
  have hh : |(x i : ℝ) - (y i : ℝ)| ≤ (⌊L⌋₊ : ℝ) := by
    exact_mod_cast hspan x hx y hy i
  exact hh.trans (Nat.floor_le hL)

end PositiveQMetric

#print axioms PositiveQMetric.smallClusters_floor_of_bad_diameter
#print axioms PositiveQMetric.filled_hole_diameter_le
