import LBMHigherDim.Prototype.GMC

/-!
# The Gram–Schmidt seed exists (blueprint L1, Definition L1.10b, (eq:L1GSdense))

For each `k`, the test functions supported in `B(0,k)` embed (by restriction) into the separable space `C(B̄(0,k), ℝ)`, so they
have a countable sup-norm-dense subset; enumerating the union over `k` gives a seed (`exists_isGSSeed'`, the prototype lemma
`exists_isGSSeed`). Consequently `gsSeed d` is a seed (`isGSSeed_gsSeed`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- For each `k`: a countable family of test functions supported in `B(0,k)`, sup-dense among them. -/
theorem exists_countable_dense_test (d k : ℕ) :
    ∃ T : Set (TestRd d), T.Countable ∧ (∀ φ ∈ T, tsupport φ ⊆ ball (0 : Rd d) k) ∧
      ∀ φ : TestRd d, tsupport φ ⊆ ball (0 : Rd d) k → ∀ ε > 0, ∃ ψ ∈ T, ∀ x, |ψ x - φ x| < ε := by
  let K : Set (Rd d) := closedBall (0 : Rd d) k
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let res : TestRd d → C(K, ℝ) := fun φ => ⟨fun x => φ x, φ.continuous.comp continuous_subtype_val⟩
  let S : Set (TestRd d) := {φ | tsupport φ ⊆ ball (0 : Rd d) k}
  have hs : TopologicalSpace.IsSeparable (res '' S) :=
    (TopologicalSpace.isSeparable_univ_iff.2 inferInstance).mono (subset_univ _)
  obtain ⟨t, hts, htc, hst⟩ := hs.exists_countable_dense_subset
  have hpre : ∀ c ∈ t, ∃ φ ∈ S, res φ = c := fun c hc => hts hc
  choose! g hgS hgres using hpre
  refine ⟨g '' t, htc.image g, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hgS c hc
  · intro φ hφ ε hε
    have hmem : res φ ∈ closure t := hst ⟨φ, hφ, rfl⟩
    obtain ⟨c, hc, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
    refine ⟨g c, ⟨c, hc, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have h1 := ContinuousMap.dist_apply_le_dist (f := res (g c)) (g := res φ) ⟨x, hx⟩
      rw [hgres c hc, dist_comm c] at h1
      have h2 : dist ((res (g c)) ⟨x, hx⟩) ((res φ) ⟨x, hx⟩) = |g c x - φ x| := Real.dist_eq _ _
      rw [hgres c hc] at h2
      linarith
    · have hb : x ∉ ball (0 : Rd d) k := fun h => hx (ball_subset_closedBall h)
      have h1 : g c x = 0 := image_eq_zero_of_notMem_tsupport fun h => hb (hgS c hc h)
      have h2 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hb (hφ h)
      rw [h1, h2, sub_zero, abs_zero]
      exact hε

/-- **A seed exists** (prototype lemma `exists_isGSSeed`; Definition L1.10b). -/
theorem exists_isGSSeed' (d : ℕ) : ∃ φs : ℕ → TestRd d, IsGSSeed φs := by
  choose T hTc hTs hTd using exists_countable_dense_test d
  have hU : (insert (0 : TestRd d) (⋃ k, T k)).Countable := (countable_iUnion hTc).insert 0
  obtain ⟨φs, hφs⟩ := hU.exists_eq_range (insert_nonempty _ _)
  refine ⟨φs, fun k φ hφ ε hε => ?_⟩
  obtain ⟨ψ, hψT, hψ⟩ := hTd k φ hφ ε hε
  have : ψ ∈ range φs := hφs ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨k, hψT⟩)
  obtain ⟨j, rfl⟩ := this
  exact ⟨j, hTs k _ hψT, hψ⟩

/-- The fixed seed `gsSeed d` is a seed. -/
theorem isGSSeed_gsSeed (d : ℕ) : IsGSSeed (gsSeed d) := by
  have h := exists_isGSSeed' d
  simp only [gsSeed, dif_pos h]
  exact h.choose_spec

end LBMHigherDim
