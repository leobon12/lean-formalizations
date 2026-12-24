import AlmostSureLFPP.SkelC7
import AlmostSureLFPP.SkelChB2

/-!
# The steps of Part C at the charge

`StXXc` is `StXX` with the hypothesis `IsCh d ψ q` ("`q` is the charge") directly before `IsLQGMetric ψ q D`; nothing else is changed. All users have this hypothesis. `StXX.c : StXX → StXXc`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel

/-- `StC0u` with `IsCh`; see there -/
def StC0uc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → ∀ p Λ : ℝ, 0 < p → p ≤ p₀ → 1 ≤ Λ → ∃ Λ' : ℝ, 1 ≤ Λ' ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), W.Seq o ψ a D Λ p ρ v → ∃ ρ' : ℕ → ℝ, W.Seq o ψ (fun n => W.med (o n) ψ s) D Λ' p ρ' v
theorem StC0u.c {d : ℕ} [NeZero d] : StC0u d → StC0uc d := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D s hψ _ hD => h ψ q D s hψ hD⟩

/-- `StCUb` with `IsCh`; see there -/
def StCUbc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ (p₁ : ℝ) (m₀ : ℕ), 0 < p₁ ∧ ∀ ψ Λ : ℝ, 0 < ψ → 1 ≤ Λ → ∃ C : ℝ, 0 < C ∧ ∀ ρ₀ R : ℝ, 1 ≤ ρ₀ → 1 ≤ R → ∃ C' : ℝ, 0 < C' ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o o' : Option (Mollifier d)) (a : Scale → ℝ) (v : ℝ), 0 ≤ v →
    W.Fam o ψ a D ρ₀ Λ p₁ v → W.Adm o' ρ₀ → (∀ y : Space d, P {ω | ∃ x ∈ cbox y ((2 : ℝ) ^ (-v)), 1 / 2 < |W.cut o' (dep v) ω x - W.cut o (dep v) ω x|} ≤ ENNReal.ofReal (p₁ * ρ₀⁻¹ ^ m₀)) →
    P {ω | ¬ ∀ M : ℝ, AllPart (W.T o ψ a v ω) (W.T o' ψ a v ω) R M C (10 * gap v) ∧ AllPart (W.T o' ψ a v ω) (W.T o ψ a v ω) R M C (10 * gap v)} ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-v))
theorem StCUb.c {d : ℕ} [NeZero d] : StCUb d → StCUbc d := fun H hd k => let ⟨p, m, hp, h⟩ := H hd k; ⟨p, m, hp, fun ψ Λ h1 h2 => let ⟨C, hC, h⟩ := h ψ Λ h1 h2; ⟨C, hC, fun ρ₀ R h1 h2 => let ⟨C', hC', h⟩ := h ρ₀ R h1 h2; ⟨C', hC', fun q D _ hD => h q D hD⟩⟩⟩

/-- `StC4a` with `IsCh`; see there -/
def StC4ac (d : ℕ) [NeZero d] : Prop := 3 ≤ d → ∀ (K : NoiseKernel d) (ϱ : Mollifier d) (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ (k : ℕ) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := d) P'),
  W'.ker = some K → ConvP P' ψ (W'.med (some (resc k ϱ)) ψ s) (W'.cut (some (resc k ϱ))) (fun ω => D (W'.h ω)) → UpRow ψ s D ϱ W' (some (resc k ϱ)) k
theorem StC4a.c {d : ℕ} [NeZero d] : StC4a d → StC4ac d := fun H hd K ϱ ψ q D s hψ _ hD => H hd K ϱ ψ q D s hψ hD

/-- `StC4b` with `IsCh`; see there -/
def StC4bc : Prop := ∀ (ϱ κ : Mollifier 2) (k : ℕ), (∀ t : Space 2, |cosT κ.1 ((2 : ℝ) ^ k • t)| ≤ |cosT ϱ.1 t|) → ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsCh 2 ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := 2) P'),
  W'.ker = none → ConvP P' ψ (W'.med (some κ) ψ s) (W'.cut (some κ)) (fun ω => D (W'.h ω)) → UpRow ψ s D ϱ W' (some κ) k
theorem StC4b.c : StC4b → StC4bc := fun H ϱ κ k hk ψ q D s hψ _ hD => H ϱ κ k hk ψ q D s hψ hD

/-- **C5 (LOWER), `d ≥ 3`**, `q` the charge: for every `ϱ` there are a noise kernel `K` (J9) and `L` such that `h ∗ ϱ_ε + N = Z + S` in law up to constants, `Z` the sharp cutoff for `K` at the depth `v + L`, `N` independent of `h ∗ ϱ_ε` with bounded variance and covariance `≤ σ²g(2^v|x-y|) + O(4^{-v})`, `sup_{Q_R}|S| → 0`.
A near-minimal curve for `h ∗ ϱ_ε` is cut (J11(a)), the pieces have `Z`-length `≤ C` times their length (J10), and tend to `D`-curves; consecutive ends have the same limit. Curves which leave every cube are cut at one shell with contact for `D` (B11). -/
def StC5ac (d : ℕ) [NeZero d] : Prop := 3 ≤ d → ∀ ϱ : Mollifier d, ∃ (K : NoiseKernel d) (L : ℕ), ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := d) P'),
  W'.ker = some K → ConvP P' ψ (W'.med none ψ s) (W'.cut none) (fun ω => D (W'.h ω)) → LowRow ψ s D ϱ W' none L

/-- `StC5b` with `IsCh`; see there -/
def StC5bc : Prop := ∀ (ϱ κ : Mollifier 2) (L : ℕ), (∀ t : Space 2, |cosT ϱ.1 t| ≤ cosT κ.1 (((2 : ℝ) ^ L)⁻¹ • t)) → ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)) (s : ℝ), 0 < ψ → IsCh 2 ψ q → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √(2 : ℕ)) → IsNormalized s D → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := 2) P'),
  W'.ker = none → ConvP P' ψ (W'.med (some κ) ψ s) (W'.cut (some κ)) (fun ω => D (W'.h ω)) → LowRow ψ s D ϱ W' (some κ) L
theorem StC5b.c : StC5b → StC5bc := fun H ϱ κ k hk ψ q D s hψ _ hD => H ϱ κ k hk ψ q D s hψ hD

/-- **C10a (comparison of geodesics ⇒ convergence)**, every `d ≥ 2`, `q` the charge: `W.Seq`, and for every `u > 0` geodesics have partners with the factor `1+u` in both directions, errors `δ_n → 0`, with probability `→ 1`. Then the normalized metrics tend to `D` in probability.
(Along a subsequence and on one event limits `E` exist and are comparable with `D`: B6b; `E`-geodesics in `Q_R` are limits of geodesics of the cutoffs, so `D ≤ (1+u)E`, and conversely; curves which leave every cube: B11 for `D`.) -/
def StC10ac (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ), W.Seq o ψ a D Λ p₀ ρ v →
    (∀ u : ℝ, 0 < u → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → Tendsto (fun n => P (W.badGeo (o n) ψ (a n) D (v n) R M u (δ n))) atTop (𝓝 0)) →
      ConvSeq P ψ (fun n => W.φ (o n) ψ (a n) (v n)) fun ω => D (W.h ω)

/-- `StC10b` with `IsCh`; see there -/
def StC10bc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (W : World (d := d) P) (W' : World (d := d) P'), W.ker = W'.ker →
  ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ v : ℝ, 0 ≤ v → (∀ s : ℝ, W.med o ψ s (dep v) = W'.med o ψ s (dep v)) ∧ ∀ a a' : Scale → ℝ, 0 < a (dep v) → a (dep v) = a' (dep v) →
    (∀ Λ p : ℝ, W.Pkg o ψ a D Λ p v → W'.Pkg o ψ a' D Λ p v) ∧ ∀ (t : Tst) (B : ℝ), P (W.badHyp o ψ a D t B v) = P' (W'.badHyp o ψ a' D t B v)
theorem StC10b.c {d : ℕ} [NeZero d] : StC10b d → StC10bc d := fun H hd ψ q D hψ _ hD => H hd ψ q D hψ hD

/-- `StC12` with `IsCh`; see there -/
def StC12c : Prop := ∀ (ψ q C : ℝ) (D E : Distribution 2 → LSCMetric (Space 2)), 0 < ψ → IsCh 2 ψ q → IsLQGMetric ψ q D → Measurable E → 1 ≤ C → ∀ (κ : ℕ → Mollifier 2) (ρ v b : ℕ → ℝ), (∀ n, tsupport (κ n).1 ⊆ Metric.closedBall 0 (ρ n)) → Tendsto v atTop atTop → Tendsto (fun n => ρ n * (2 : ℝ) ^ (-v n)) atTop (𝓝 0) → (∀ n, 0 < b n) →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → (∀ᵐ ω ∂P, LimAll ψ C (D (h ω)) (E (h ω)) fun n => nfld ψ (b n) (mollifiedField (κ n) (dep (v n)) (h ω))) →
    ∃ 𝓔 : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric, WeakCore ψ 𝓔 ∧ ∀ᵐ ω ∂P, ofPlane 𝓔 (h ω) = E (h ω)
theorem StC12.c : StC12 → StC12c := fun H ψ q C D E hψ _ hD => H ψ q C D E hψ hD

end AlmostSureLFPP.Skel
