import StrongConfluence.RecMetric
import StrongConfluence.TktShell

/-!
# The recurrence at large scales, part 4: two events

* `succ_frequently`: if `Succ(A(a,b),C)` has positive probability for the field pinned by `ρ₀`, then almost surely the shells `2^n A(a,b)` are successful with the constant `C` for infinitely many `n`.
* `dependsOn_shCross`: the crossing cost of `A(a,b)` depends on the internal metric of the closed shell only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric hiding Test
open AllChargeCovariance NonposCharge.Proofs
open StrongConfluence.Nrm StrongConfluence.Lfp StrongConfluence.Tkt
open scoped ENNReal Distributions

namespace StrongConfluence.Rec

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

theorem shl_sub_cshl (z : Space d) (r a b : ℝ) : shl z r a b ⊆ cshl z r a b := fun _ hx => ⟨fun i => (hx.1 i).le, fun h => hx.2 fun i => (h i).le⟩

theorem dependsOn_shSucc (a b C : ℝ) : DependsOn (fun M : LSCMetric (Space d) => ShSucc M.toExtMetric 0 1 a b C) (cshl 0 1 a b) := fun M M' _ _ e h => by
  have h1 := (succ_inMet_iff (D := M.toExtMetric) (C := C) (Subset.rfl : cshl 0 1 a b ⊆ cshl 0 1 a b) (shl_sub_cshl 0 1 a b)).2 h
  rw [e] at h1
  exact (succ_inMet_iff Subset.rfl (shl_sub_cshl 0 1 a b)).1 h1

/-- any property of the crossing cost of the closed shell -/
theorem dependsOn_shCross (a b : ℝ) (p : ℝ≥0∞ → Prop) : DependsOn (fun M : LSCMetric (Space d) => p (shCross M.toExtMetric 0 1 a b)) (cshl 0 1 a b) := fun M M' _ _ e h => by
  have h1 : shCross M.toExtMetric 0 1 a b = shCross M'.toExtMetric 0 1 a b := by
    have h2 := intSetDist_inMet (D := M.toExtMetric) (Subset.rfl : cshl 0 1 a b ⊆ cshl 0 1 a b) (HigherDimLQGMetric.DGZ.lsph 0 (1 * a)) (HigherDimLQGMetric.DGZ.lsph 0 (1 * b))
    rw [e] at h2
    exact h2.symm.trans (intSetDist_inMet Subset.rfl _ _)
  change p _
  rw [← h1]; exact h

/-- **Infinitely many successful shells**. -/
theorem succ_frequently (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {a b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hm : NullMeasurableSet {g | ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b C} (law (rho0 d))) (hpos : law (rho0 d) {g | ShSucc (nrm ξ ρ D g).toExtMetric 0 1 a b C} ≠ 0) (ρ' : PinDensity (Space d)) :
    AS ρ' fun g => ∃ᶠ n : ℕ in atTop, ShSucc (nrm ξ ρ D g).toExtMetric 0 (2 ^ n) a b C :=
  (recurrence_dyadic hd hD ha (fun _ hx => le_supD_of_mem_cshl ha hb hx) (dependsOn_shSucc a b C) hm hpos ρ').mono fun g hg => hg.2.mono fun n hn =>
    ((Tkt.shell_scaling (r := ⟨2 ^ n, by positivity⟩) (σ := ⟨_, unit_pos (by positivity) ξ q g 0⟩) (fun u v => hg.1 n u v) a b C).1).2 hn

end StrongConfluence.Rec
