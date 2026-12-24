import StrongConfluence.NoiShift
import StrongConfluence.NoiZoom
import StrongConfluence.NoiLaw
import StrongConfluence.NoiCanon

/-!
# The noise set-up, all clauses together for every `d ≥ 1`

`noise_setup` puts the clauses of the noise set-up in one statement. For use take the single theorems of the files `Noi*`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ} [NeZero d]

/-- **The noise set-up.** -/
theorem noise_setup (K : NoiseKernel d) {c : ℝ} (hc : IsKernelRadius K c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (S : Setup K P),
      -- the field, for every pin; its pairings are integrals of the noise
      (∀ ρ : PinDensity (Space d), IsPinnedField ρ (pinned S ρ) P) ∧
      (∀ ψ : ZeroMeanTest d, (fun ω => field S ω ψ.1) =ᵐ[P] S.W (testNoiseVector K ψ)) ∧
      -- `h = X_r + H_r`, `H_r` is smooth, `X_r` and `H_r` are the integrals over the scales below and above `r`
      (∀ (r : ℝ) (ω : Ω), field S ω = X S r ω + ofCont (H S r ω)) ∧
      (∀ r : ℝ, ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H S r ω)) ∧
      (∀ (r : Scale) (φ : Test d), (fun ω => X S r.1 ω φ) =ᵐ[P] S.W (fineVector K r φ)) ∧
      (∀ (r : Scale) (x : Space d), (fun ω => H S r.1 ω x) =ᵐ[P] S.W (hvec K r.1 x)) ∧
      -- disjoint regions are independent; `X_r` on `U` uses the noise in the cones below `U`
      (∀ {ι : Type} (E : ι → Set (ℝ × Space d)), (Pairwise fun i j => Disjoint (E i) (E j)) → iIndep (fun i => noiseBlockSigma P S.W (E i)) P) ∧
      (∀ (U : TopologicalSpace.Opens (Space d)) (r : Scale), Measurable[noiseBlockSigma P S.W (region c U r.1)] fun ω => restrictTo U (X S r.1 ω)) ∧
      -- the shift
      (∀ (u : WhiteNoiseIndex d) (a b R : ℝ), IsBoxed u a b R → ∃ θ : Ω → Ω, IsShift S u θ ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump K (Ioi 0) u) ∧ HasCompactSupport (bump K (Ioi 0) u) ∧
        (∀ᵐ ω ∂P, field S (θ ω) = addF (addF (field S ω) (bump K (Ioi 0) u)) fun _ => -bump K (Ici 1) u 0) ∧
        ∀ r : ℝ, 0 < r → (∀ᵐ ω ∂P, X S r (θ ω) = addF (X S r ω) (bump K (Ioo 0 r) u)) ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump K (Ioo 0 r) u) ∧
          ∀ x : Space d, (∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∈ region c {x} r → u p = 0) → bump K (Ioo 0 r) u x = 0) ∧
      -- the coordinates `z + r·`
      ∀ (z : Space d) (r : ℝ), 0 < r → ∃ S' : Setup K P,
        (∀ s : ℝ, 0 < s → (∀ᵐ ω ∂P, X S' s ω = affineComp r z (X S (r * s) ω)) ∧ ∀ᵐ ω ∂P, ∀ x, H S' s ω x = H S (r * s) ω (z + r • x) - H S r ω z) ∧
        ∀ (F : Set (Space d)) (s : ℝ), noiseBlockSigma P S'.W (region c F s) = noiseBlockSigma P S.W (region c ((fun x => z + r • x) '' F) (r * s)) := by
  refine ⟨Ω₀, inferInstance, inferInstance, P₀ d, inferInstance, canon K, isPinnedField _, field_pairing _, field_eq _, ae_contDiff_H _, X_ae _, fun r x => H_ae _ r.2 x, fun E hE => iIndep_noise _ E hE,
    fun U r => measurable_X_restrict _ hc U r, fun u a b R hu => ⟨shiftMap u, canon_shift K u, contDiff_bump K hu, hasCompactSupport_bump K hu _, shift_field (canon_shift K u) hu,
      fun r hr => ⟨shift_X (canon_shift K u) hu hr, contDiff_bump_below K hu r, fun x h => bump_below_eq_zero hc h⟩⟩,
    fun z r hr => ⟨zoom (canon K) z hr, fun s hs => ⟨X_zoom _ z hr hs, H_zoom _ z hr hs⟩, noiseBlockSigma_zoom _ z hr c⟩⟩

/-- Kernels exist in every dimension. -/
theorem exists_kernel (d : ℕ) [NeZero d] : ∃ (K : NoiseKernel d) (c : ℝ), IsKernelRadius K c :=
  ⟨⟨_, HigherDimLFPP.isLFPPKernel_bumpKernel d⟩, exists_kernelRadius _⟩

end StrongConfluence.Noi
