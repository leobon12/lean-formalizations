import BouRabeeGwynne.ExcursionTrajectory
import BouRabeeGwynne.SkeletonCoupling
import BouRabeeGwynne.CoupledCurveComparison

/-! From the actual coupled Markov excursion paths to their pasted curve laws.
The exceptional probability is controlled before the first failed coupling;
incompatible finite prefixes have measure zero by the transition support. -/

open MeasureTheory ProbabilityTheory Set Preorder
open scoped unitInterval ENNReal NNReal

namespace BouRabeeGwynne
namespace ExcursionTrajectory

/-- Segment control under an actual joint excursion-path law bounds the laws
of the explicitly pasted continuous curves. -/
theorem levyProkhorov_concatenated_le {n d : ℕ} (P Q : TimePartition n)
    (μ ν : Measure (ℕ → Excursion d))
    (ρ : Measure ((ℕ → Excursion d) × (ℕ → Excursion d)))
    (hfst : ρ.fst = μ) (hsnd : ρ.snd = ν)
    (hμ : ∀ᵐ ω ∂μ, ω ∈ compatiblePaths n d)
    (hν : ∀ᵐ ω ∂ν, ω ∈ compatiblePaths n d)
    (B : ℕ → Set (Excursion d × Excursion d))
    (α β γ : ℝ) (r : ℝ≥0)
    (hr : ENNReal.ofReal (α + β + γ) < (r : ℝ≥0∞))
    (hbad : ρ {p | ∃ i ≤ n, (p.1 i, p.2 i) ∈ B i} ≤ (r : ℝ≥0∞))
    (hcontrol : ∀ i ≤ n, ∀ c e, (c, e) ∉ B i →
      (∀ t, dist (c t) (c 0) ≤ α) ∧ dist (c 0) (e 0) ≤ β ∧
        (∀ t, dist (e t) (e 0) ≤ γ)) :
    levyProkhorovEDist (μ.map (concatenatedCurve P))
      (ν.map (concatenatedCurve Q)) ≤ r := by
  have hleft : ∀ᵐ p ∂ρ, p.1 ∈ compatiblePaths n d := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    change ∀ᵐ ω ∂ρ.fst, ω ∈ compatiblePaths n d
    rwa [hfst]
  have hright : ∀ᵐ p ∂ρ, p.2 ∈ compatiblePaths n d := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    change ∀ᵐ ω ∂ρ.snd, ω ∈ compatiblePaths n d
    rwa [hsnd]
  have hnullLeft : ρ {p | p.1 ∉ compatiblePaths n d} = 0 := hleft
  have hnullRight : ρ {p | p.2 ∉ compatiblePaths n d} = 0 := hright
  let E : Set ((ℕ → Excursion d) × (ℕ → Excursion d)) :=
    ({p | ∃ i ≤ n, (p.1 i, p.2 i) ∈ B i} ∪
      {p | p.1 ∉ compatiblePaths n d}) ∪ {p | p.2 ∉ compatiblePaths n d}
  have hE : ρ E ≤ (r : ℝ≥0∞) := by
    apply (measure_union_le _ _).trans
    apply (add_le_add (measure_union_le _ _) le_rfl).trans
    simpa only [hnullLeft, hnullRight, add_zero] using hbad
  have hgood (p : (ℕ → Excursion d) × (ℕ → Excursion d)) (hp : p ∉ E)
      (i : Fin (n + 1)) :
      p.1 ∈ compatiblePaths n d ∧ p.2 ∈ compatiblePaths n d ∧
      (∀ t, dist (p.1 i.val t) (p.1 i.val 0) ≤ α) ∧
      dist (p.1 i.val 0) (p.2 i.val 0) ≤ β ∧
      (∀ t, dist (p.2 i.val t) (p.2 i.val 0) ≤ γ) := by
    have hl : p.1 ∈ compatiblePaths n d := by
      by_contra h
      exact hp (Or.inl (Or.inr h))
    have hr' : p.2 ∈ compatiblePaths n d := by
      by_contra h
      exact hp (Or.inr h)
    have hi : i.val ≤ n := by omega
    have hb : (p.1 i.val, p.2 i.val) ∉ B i.val :=
      fun h => hp (Or.inl (Or.inl ⟨i.val, hi, h⟩))
    exact ⟨hl, hr', hcontrol i.val hi _ _ hb⟩
  apply levyProkhorov_curveLaws_le_of_skeleton μ ν ρ hfst hsnd
    (fun ω => ⟨P.concatenate (prefixChain n d ω)⟩)
    (fun ω => ⟨Q.concatenate (prefixChain n d ω)⟩)
    (measurable_concatenatedCurve P).aemeasurable
    (measurable_concatenatedCurve Q).aemeasurable
    (fun _ => P) (fun _ => Q) E α β γ r hr hE
  · intro p hp i t ht
    obtain ⟨hl, _, hc, _, _⟩ := hgood p hp i
    change dist (P.concatenate (prefixChain n d p.1) t)
      (P.concatenate (prefixChain n d p.1) (P.left i)) ≤ α
    rw [P.concatenate_apply _ i ht, P.concatenate_left, prefixChain_apply hl]
    exact hc _
  · intro p hp i
    obtain ⟨hl, hr', _, hv, _⟩ := hgood p hp i
    change dist (P.concatenate (prefixChain n d p.1) (P.left i))
      (Q.concatenate (prefixChain n d p.2) (Q.left i)) ≤ β
    rw [P.concatenate_left, Q.concatenate_left, prefixChain_apply hl, prefixChain_apply hr']
    exact hv
  · intro p hp i t ht
    obtain ⟨_, hr', _, _, he⟩ := hgood p hp i
    change dist (Q.concatenate (prefixChain n d p.2) t)
      (Q.concatenate (prefixChain n d p.2) (Q.left i)) ≤ γ
    rw [Q.concatenate_apply _ i ht, Q.concatenate_left, prefixChain_apply hr']
    exact he _

/-- Finite Markov excursion coupling, including its actual full-path
marginals, gives a quantitative bound on the genuine pasted-curve laws. -/
theorem levyProkhorov_markov_concatenated_le {n d : ℕ} (P Q : TimePartition n)
    (μ₀ ν₀ : Measure (Excursion d)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (ρ₀ : Measure (Excursion d × Excursion d)) [IsProbabilityMeasure ρ₀]
    (K L : (k : ℕ) → Kernel (Finset.Iic k → Excursion d) (Excursion d))
    [∀ k, IsMarkovKernel (K k)] [∀ k, IsMarkovKernel (L k)]
    (C : (k : ℕ) → Kernel (Finset.Iic k → Excursion d × Excursion d)
      (Excursion d × Excursion d)) [∀ k, IsMarkovKernel (C k)]
    (hinitLeft : ρ₀.fst = μ₀) (hinitRight : ρ₀.snd = ν₀)
    (hstepLeft : ∀ k h, (C k h).fst = K k (TrajectoryCoupling.prefixMap Prod.fst k h))
    (hstepRight : ∀ k h, (C k h).snd = L k (TrajectoryCoupling.prefixMap Prod.snd k h))
    (hstartK : ∀ k h, ∀ᵐ c ∂K k h, c 0 = h ⟨k, by simp⟩ 1)
    (hstartL : ∀ k h, ∀ᵐ c ∂L k h, c 0 = h ⟨k, by simp⟩ 1)
    (B : ℕ → Set (Excursion d × Excursion d)) (hB : ∀ k, MeasurableSet (B k))
    (ε : ℕ → ℝ≥0∞)
    (hstep : ∀ k h, h ∈ SkeletonCoupling.goodHistory B k → C k h (B (k + 1)) ≤ ε k)
    (α β γ : ℝ) (r : ℝ≥0)
    (hr : ENNReal.ofReal (α + β + γ) < (r : ℝ≥0∞))
    (hbudget : ρ₀ (B 0) + ∑ i ∈ Finset.range n, ε i ≤ (r : ℝ≥0∞))
    (hcontrol : ∀ i ≤ n, ∀ c e, (c, e) ∉ B i →
      (∀ t, dist (c t) (c 0) ≤ α) ∧ dist (c 0) (e 0) ≤ β ∧
        (∀ t, dist (e t) (e 0) ≤ γ)) :
    levyProkhorovEDist
      ((Kernel.trajMeasure (X := fun _ => Excursion d) μ₀ K).map (concatenatedCurve P))
      ((Kernel.trajMeasure (X := fun _ => Excursion d) ν₀ L).map (concatenatedCurve Q)) ≤ r := by
  apply levyProkhorov_concatenated_le P Q _ _ (SkeletonCoupling.jointPathLaw ρ₀ C)
    (SkeletonCoupling.jointPathLaw_fst ρ₀ C μ₀ K hinitLeft hstepLeft)
    (SkeletonCoupling.jointPathLaw_snd ρ₀ C ν₀ L hinitRight hstepRight)
    (ae_compatiblePaths μ₀ K hstartK n) (ae_compatiblePaths ν₀ L hstartL n)
    B α β γ r hr _ hcontrol
  exact (SkeletonCoupling.jointPathLaw_bad_le ρ₀ C B hB ε hstep n).trans hbudget

end ExcursionTrajectory
end BouRabeeGwynne
