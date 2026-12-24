import ThickPoints.SkelRT5
import ThickPoints.StatementBCheck
import ThickPoints.StatementCheckField
import ThickPoints.DeFinal
import ThickPoints.DaMain

/-!
# D17: Theorem 1.2 for one outcome

Loops from D4, the lower bound from the loops, the upper bounds from D15, no embedded disks from Lebesgue's covering theorem.
-/

set_option autoImplicit false
open Set Filter Topology
open PositiveQMetric

namespace ThickPoints.Or

variable {d : ℕ}

/-- D4 in the words of Theorem 1.1. -/
theorem exists_loop (hd : 2 ≤ d) {T : Set (Space d)} (hT : ST.Joining T) {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ T ∩ U := by
  obtain ⟨γ, h1, h2⟩ := De.main_D4 d hd T (fun V hV hc x hx y hy => by
    obtain ⟨P, h0, h1, h2, h3⟩ := hT V hV hc x hx y hy
    exact ⟨P, h0, h1, h2, fun t ht ht' => h3 t ⟨lt_of_le_of_ne t.2.1 fun e => ht e.symm, lt_of_le_of_ne t.2.2 fun e => ht' e⟩⟩) U hU hne
  exact ⟨γ, h1, fun s => h2 (mem_range_self s)⟩

/-- A set which contains a continuous injective image of the closed unit ball of `ℝ^k` has dimension at least `k`. -/
theorem le_coveringDim_of_disk {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ} {S : Set X}
    (f : C(Metric.closedBall (0 : Space k) 1, X)) (hf : Function.Injective f) (hS : ∀ v, f v ∈ S) : (k : WithBot ℕ∞) ≤ coveringDim S := by
  have h : (k : WithBot ℕ∞) ≤ coveringDim (Metric.closedBall (0 : Space k) 1) := Da.le_coveringDim_of_interior_nonempty
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
  have : CompactSpace (Metric.closedBall (0 : Space k) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact h.trans (coveringDim_le_of_isClosedEmbedding ((f.continuous.codRestrict hS).isClosedEmbedding fun _ _ e => hf (congrArg Subtype.val e)))

theorem thick_subset_slope (ρ : SmoothDensity d) (g : Distribution d) {a α : ℝ} (h : a < α) : thick ρ g α ⊆ {x | (a : EReal) < slope ρ g x} :=
  fun _ hx => (EReal.coe_lt_coe_iff.2 h).trans_le hx

/-- **D17.** -/
theorem main_D17 : RT5.StD17 := by
  intro d hd h2 ρ g hJ hD
  have hloop := fun (U : Set (Space d)) (hU : IsOpen U) (hne : U.Nonempty) => exists_loop (by omega) hJ hU hne
  have hlow : ∀ α ≤ alphaC d, ∀ U : Set (Space d), IsOpen U → U.Nonempty → 1 ≤ coveringDim ↥(thick ρ g α ∩ U) := by
    intro α hα U hU hne
    obtain ⟨γ, h1, h3⟩ := hloop U hU hne
    exact ST2.one_le_dim_of_loop γ h1 fun s => ⟨ST.thick_antitone ρ g hα (h3 s).1, (h3 s).2⟩
  refine ⟨fun α h0 hα U hU hne => ⟨hlow α hα U hU hne, ?_⟩, fun α hα U hU hne => le_antisymm ?_ (hlow α hα.2 U hU hne), ?_, hloop, ?_⟩
  · obtain ⟨h3, h4, h5⟩ := ST2.sectionDim_mem h2 hd h0
    exact hD _ h3 h4.le _ (inter_subset_left.trans (thick_subset_slope ρ g h5))
  · have h3 := hD (d - 1) (by omega) (by omega) _ (inter_subset_left.trans (thick_subset_slope ρ g hα.1) : thick ρ g α ∩ U ⊆ _)
    rw [show d - (d - 1) = 1 by omega] at h3
    exact_mod_cast h3
  · refine hD 2 le_rfl (by omega) _ (iUnion₂_subset fun α hα => thick_subset_slope ρ g ?_)
    rw [h2]; exact hα
  · rintro α hα ⟨f, hf, hS⟩
    have h3 := (le_coveringDim_of_disk f hf hS).trans (hD 2 le_rfl (by omega) _ (thick_subset_slope ρ g (by rw [h2]; exact hα)))
    have h4 : d - 1 ≤ d - 2 := by exact_mod_cast h3
    omega

end ThickPoints.Or
