import ThickPoints.StatementCheckThreshold

/-!
# Checks of the statements: how the theorems of `Proofs.lean` depend on each other

Deterministic consequences, for one set `T` or one family `T_α`. They show that the later clauses are weaker than, or agree with, the first ones, and that no clause contradicts another.

* `supersets_of_joining`: clause (i) of Theorem 1.1 implies "every superset of `T_{α_c(d)}` is locally path connected and path connected".
* `dense_of_joining`: clause (i) implies that `T_{α_c(d)}` is dense, for `d ≥ 1`.
* `critical_of_le`: hence clause (ii), without the path to infinity, for all `α ≤ α_c(d)`.
* `joinedIn_of_Ioo`: a curve from `x` to `y` whose interior times go to `T`, with `x, y ∈ S ⊇ T`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.ST

variable {d : ℕ}

/-- Clause (i) of Theorem 1.1 for a set `T`. -/
def Joining (T : Set (Space d)) : Prop := ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
  ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ (∀ t, γ t ∈ U) ∧ ∀ t ∈ Ioo (0 : I) 1, γ t ∈ T

theorem joinedIn_of_Ioo {S T U : Set (Space d)} (hTS : T ⊆ S) {γ : Curve d} (h0 : γ 0 ∈ S) (h1 : γ 1 ∈ S) (hU : ∀ t, γ t ∈ U) (hT : ∀ t ∈ Ioo (0 : I) 1, γ t ∈ T) :
    JoinedIn (U ∩ S) (γ 0) (γ 1) := by
  refine ⟨⟨γ, rfl, rfl⟩, fun t => ⟨hU t, ?_⟩⟩
  change γ t ∈ S
  rcases eq_or_ne t 0 with rfl | h
  · exact h0
  rcases eq_or_ne t 1 with rfl | h'
  · exact h1
  exact hTS (hT t ⟨lt_of_le_of_ne t.2.1 (Ne.symm fun e => h e), lt_of_le_of_ne t.2.2 fun e => h' e⟩)

theorem isPathConnected_inter_of_joining {S T : Set (Space d)} (hT : Joining T) (hTS : T ⊆ S) {U : Set (Space d)} (hU : IsOpen U) (hc : IsConnected U) (hne : (U ∩ S).Nonempty) : IsPathConnected (U ∩ S) := by
  refine isPathConnected_iff.2 ⟨hne, fun x hx y hy => ?_⟩
  obtain ⟨γ, h0, h1, h2, h3⟩ := hT U hU hc x hx.1 y hy.1
  rw [← h0, ← h1]
  exact joinedIn_of_Ioo hTS (h0 ▸ hx.2) (h1 ▸ hy.2) h2 h3

theorem isConnected_ball (x : Space d) {r : ℝ} (hr : 0 < r) : IsConnected (Metric.ball x r) := (convex_ball x r).isConnected ⟨x, Metric.mem_ball_self hr⟩

/-- **(i) implies the sentence on supersets**: every `S ⊇ T` is path connected and locally path connected. (Nonempty: `T` contains the interior of a curve.) -/
theorem supersets_of_joining {T : Set (Space d)} (hT : Joining T) {S : Set (Space d)} (hTS : T ⊆ S) : LocallyPathConnectedSpace S ∧ IsPathConnected S := by
  have hne : S.Nonempty := by
    obtain ⟨γ, -, -, -, h⟩ := hT univ isOpen_univ ⟨⟨0, trivial⟩, isPreconnected_univ⟩ 0 trivial 0 trivial
    exact ⟨_, hTS (h ⟨1 / 2, by norm_num, by norm_num⟩ ⟨by rw [← Subtype.coe_lt_coe]; norm_num, by rw [← Subtype.coe_lt_coe]; norm_num⟩)⟩
  constructor
  · refine LocallyPathConnectedSpace.of_bases (p := fun _ (r : ℝ) => 0 < r) (s := fun (x : S) r => Subtype.val ⁻¹' Metric.ball (x : Space d) r) (fun x => ?_) fun x r hr => ?_
    · rw [nhds_subtype_eq_comap]; exact Metric.nhds_basis_ball.comap _
    · have h := isPathConnected_inter_of_joining hT hTS Metric.isOpen_ball (isConnected_ball (x : Space d) hr) ⟨x, Metric.mem_ball_self hr, x.2⟩
      rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe, inter_comm]
      exact h
  · have h := isPathConnected_inter_of_joining hT hTS isOpen_univ ⟨⟨0, trivial⟩, isPreconnected_univ⟩ (by rwa [univ_inter])
    rwa [univ_inter] at h

theorem dense_of_joining {T : Set (Space d)} (hT : Joining T) : Dense T := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  obtain ⟨γ, -, -, h1, h2⟩ := hT _ Metric.isOpen_ball (isConnected_ball x hr) x (Metric.mem_ball_self hr) x (Metric.mem_ball_self hr)
  exact ⟨_, h1 _, h2 ⟨1 / 2, by norm_num, by norm_num⟩ ⟨by rw [← Subtype.coe_lt_coe]; norm_num, by rw [← Subtype.coe_lt_coe]; norm_num⟩⟩

/-- **(i) at the level `a` implies the first three assertions of (ii) for every `α ≤ a`**, also for `α ≤ 0`. -/
theorem critical_of_le (ρ : SmoothDensity d) (h : Distribution d) {a : ℝ} (hT : Joining (thick ρ h a)) {α : ℝ} (hα : α ≤ a) :
    Dense (thick ρ h α) ∧ IsPathConnected (thick ρ h α) ∧ LocallyPathConnectedSpace (thick ρ h α) := by
  have h1 := supersets_of_joining hT (thick_antitone ρ h hα)
  exact ⟨(dense_of_joining hT).mono (thick_antitone ρ h hα), h1.2, h1.1⟩

/-- `ℝ^d` itself has the property (i), the empty set has not. -/
theorem joining_univ : Joining (univ : Set (Space d)) := by
  intro U hU hc x hx y hy
  obtain ⟨p, hp⟩ := (hU.isConnected_iff_isPathConnected.1 hc).joinedIn x hx y hy
  exact ⟨p.toContinuousMap, p.source, p.target, hp, fun _ _ => trivial⟩

theorem not_joining_empty : ¬ Joining (∅ : Set (Space d)) := fun h => (supersets_of_joining h subset_rfl).2.nonempty.ne_empty rfl

end ThickPoints.ST
