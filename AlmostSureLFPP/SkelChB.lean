import AlmostSureLFPP.SkelB5

/-!
# The steps of Part B and D1 at the charge

`StXXc` is `StXX` with the hypothesis `IsCh d ψ q` ("`q` is the charge") directly before `IsLQGMetric ψ q D`; nothing else is changed. All users have this hypothesis. `StXX.c : StXX → StXXc`.
For `d ≥ 3` the steps B2, B3, B3b, B11 (contact of the limit metric in infinitely many shells) and what rests on them are proved at the charge only: there `StXXc` is the right form. In the plane they are proved for every `q`, so `StXX 2` is used too.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel

/-- `StJ20` with `IsCh`; see there -/
def StJ20c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (f : ℕ → C(Space d, ℝ)), GirsDir d k f →
  ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  (ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) → ∀ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales → ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ᵐ ω ∂P, ∀ i, Assembly.EpiConverges (fun n p => lfppDist ψ (nfld ψ (a (ε (s n))) (W.cut o (ε (s n)) ω) + f i) p) (expWeight ψ (f i) (D (W.h ω)))) ∧
  (ConvAS P ψ (fun ε ω => nfld ψ (a ε) (W.cut o ε ω)) (fun ω => D (W.h ω)) →
    ∀ᵐ ω ∂P, ∀ i, LscConverges (fun ε p => lfppDist ψ (nfld ψ (a ε) (W.cut o ε ω) + f i) p) (expWeight ψ (f i) (D (W.h ω))))
theorem StJ20.c {d : ℕ} [NeZero d] : StJ20 d → StJ20c d := fun H hd k f hf ψ q D _ hD => H hd k f hf ψ q D hD

/-- `StJ20h` with `IsCh`; see there -/
def StJ20hc : Prop := ∃ f : ℕ → C(Space 2, ℝ), IsDir f ∧ ∀ (ψ q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsCh 2 ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P →
  ∀ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvAS P ψ (fun ε ω => nfld ψ (a ε) (X ε ω)) (fun ω => D (h ω)) →
    ∀ᵐ ω ∂P, ∀ i, LscConverges (fun ε p => lfppDist ψ (nfld ψ (a ε) (X ε ω) + f i) p) (expWeight ψ (f i) (D (h ω)))
theorem StJ20h.c : StJ20h → StJ20hc := fun ⟨f, hf, H⟩ => ⟨f, hf, fun ψ q D _ hD => H ψ q D hD⟩

/-- `StMANY` with `IsCh`; see there -/
def StMANYc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (δ cs A : ℝ), 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ t : Tst, t.Ok → ∃ v₀ C : ℝ, 1 ≤ v₀ ∧ 0 < C ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ (v R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ v - j ∧ P (W.badHyp o ψ a D t B (v - j)) ≤ ENNReal.ofReal p₀) → cs * m ≤ J.card →
    P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (t.loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))
theorem StMANY.c {d : ℕ} [NeZero d] : StMANY d → StMANYc d := fun H hd k δ cs A h1 h2 => let ⟨p, hp, h⟩ := H hd k δ cs A h1 h2; ⟨p, hp, fun ψ hψ => let ⟨B, b, hB, hb, h⟩ := h ψ hψ; ⟨B, b, hB, hb, fun t ht => let ⟨v, C, hv, hC, h⟩ := h t ht; ⟨v, C, hv, hC, fun q D _ hD => h q D hD⟩⟩⟩

/-- `StB2` with `IsCh`; see there -/
def StB2c (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ CE p' : ℝ, 1 ≤ CE → 0 < p' → ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ CE f (fun ω => D (h ω)) φ →
    ∀ᶠ n in atTop, P {ω | ¬ NearPkg (D (h ω)).toExtMetric (pathMet ψ (φ n ω)) C₁ δ} ≤ ENNReal.ofReal p'

/-- `StKap` with `IsCh`; see there -/
def StKapc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ CE : ℝ, 1 ≤ CE →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ) (j : ℕ), (∀ n, W.Adm (o n) (ρ n)) → (∀ n ε, 0 < a n ε) → Tendsto v atTop atTop → Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) →
  Near P ψ CE f (fun ω => D (W.h ω)) (fun n => W.φ (o n) ψ (a n) (v n)) → Near P ψ CE f (fun ω => D (W.h ω)) (fun n => W.φ (o n) ψ (a n) (v n - j)) → ∀ᶠ n in atTop, |Real.log (kap ψ q (a n) (v n) j)| ≤ 2 * Real.log CE + 1
theorem StKap.c {d : ℕ} [NeZero d] : StKap d → StKapc d := fun H hd ψ q D _ hD => H hd ψ q D hD

/-- `StB3s` with `IsCh`; see there -/
def StB3sc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ p C₁ B : ℝ, 0 < p → p ≤ p₀ → 1 ≤ C₁ → 0 ≤ B → ∃ (J : ℕ) (δ₁ Λ₀ v₀ : ℝ), 1 ≤ J ∧ 0 < δ₁ ∧ 1 ≤ Λ₀ ∧ 1 ≤ v₀ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ∀ Λ v : ℝ, Λ₀ ≤ Λ → v₀ * vk ρ₀ ≤ v → RatB ψ q a B J v →
    P {ω | ¬ NearPkg (W.M D ω) (W.T o ψ a v ω) C₁ δ₁} ≤ ENNReal.ofReal (p / 8) → (∀ j : ℕ, 1 ≤ j → j ≤ J → W.Pkg o ψ a D (2 * Λ) (2 * p) (v - j)) → W.Pkg o ψ a D (Λ / 2) (p / 2) v
theorem StB3s.c {d : ℕ} [NeZero d] : StB3s d → StB3sc d := fun H hd k => let ⟨p, hp, hp1, h⟩ := H hd k; ⟨p, hp, hp1, fun ψ q D _ hD => h ψ q D hD⟩

/-- `StB3b` with `IsCh`; see there -/
def StB3bc (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ V₀ V p : ℝ, 0 ≤ V₀ → NrmOn a V₀ → 0 < p → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v ∈ Icc V₀ V, W.Pkg o ψ a D Λ p v

/-- `StB3` with `IsCh`; see there -/
def StB3c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ p CE : ℝ, 0 < p → p ≤ p₀ → 1 ≤ CE →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → NrmOn a (vk ρ₀) →
  (∀ v : ℕ → ℝ, Tendsto v atTop atTop → Near P ψ CE f (fun ω => D (W.h ω)) fun n => W.φ o ψ a (v n)) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ v, W.Fam o ψ a D ρ₀ Λ p v

/-- `StB7` with `IsCh`; see there -/
def StB7c (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ 1 f (fun ω => D (h ω)) φ → ∀ B cap η ζ : ℝ, 0 ≤ B → 0 < cap → 0 < η → 0 < ζ → Tendsto (fun n => P {ω | ¬ (Tst.lm cap η ζ).Hyp ψ B 0 (D (h ω)).toExtMetric (φ n ω)}) atTop (𝓝 0)
theorem StB7.c {d : ℕ} : StB7 d → StB7c d := fun H hd ψ q D _ hD => H hd ψ q D hD

/-- `StB9a` with `IsCh`; see there -/
def StB9ac (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ (f : ℕ → C(Space d, ℝ)), IsDir f → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ φ : ℕ → Ω → C(Space d, ℝ), Near P ψ 1 f (fun ω => D (h ω)) φ → NoGain P (fun ω => D (h ω)) fun n ω => pathMet ψ (φ n ω)
theorem StB9a.c {d : ℕ} : StB9a d → StB9ac d := fun H hd ψ q D _ hD => H hd ψ q D hD

/-- **B10 (local comparison of all curves)**, `q` the charge: almost surely for all `R, M, ρ > 0` and all real `ε ≤ ε_*(ω,R,M,ρ)`, in both directions. -/
def StB10c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) →
    ∀ᵐ ω ∂P, ∀ R M ρ : ℝ, 0 < ρ → ∀ᶠ ε in Assembly.smallScales, LCon (pathMet ψ (nfld ψ (a ε) (W.cut o ε ω))) (W.M D ω) R M ρ ∧ LCon (W.M D ω) (pathMet ψ (nfld ψ (a ε) (W.cut o ε ω))) R M ρ

/-- `StB11` with `IsCh`; see there -/
def StB11c (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P → ∀ᵐ ω ∂P, SInf (D (h ω)).toExtMetric

/-- **B12 (almost sure convergence)**, `q` the charge: convergence in probability implies almost sure convergence through all real `ε ↓ 0`. -/
def StB12c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) → ConvAS P ψ (fun ε ω => nfld ψ (a ε) (W.cut o ε ω)) fun ω => D (W.h ω)

/-- **B13 (all bounded weights at once)**, `q` the charge: on one event of probability one, for every family of continuous weights `g ε` with a common bound and `g ε → g₀` locally uniformly, `e^{ψ g_ε} T_ε/a_ε → e^{ψ g₀}·D_h`. -/
def StB13c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvAS P ψ (fun ε ω => nfld ψ (a ε) (W.cut o ε ω)) (fun ω => D (W.h ω)) →
    ∀ᵐ ω ∂P, ∀ (g : Scale → C(Space d, ℝ)) (g₀ : C(Space d, ℝ)) (B : ℝ), (∀ ε x, |g ε x| ≤ B) → Tendsto g Assembly.smallScales (𝓝 g₀) →
      LscConverges (fun ε p => lfppDist ψ (nfld ψ (a ε) (W.cut o ε ω) + g ε) p) (expWeight ψ g₀ (D (W.h ω)))

/-- **D1 (levels)**, `d ≥ 2`, `q` the charge: for fixed `0 < a < b`, almost surely `D(C_{a-δ}, ∂C_{b+δ}) → D(C_a, ∂C_b)` as `δ ↓ 0`. (If the right side is `∞` the statement is monotonicity.) The other direction, `D(C_{a+δ},∂C_{b-δ}) ↑ D(C_a,∂C_b)`, holds for every lsc `D`
and every sample: `tendsto_crossT_inner` in `SkelD1`. -/
def StD1c (d : ℕ) : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
  ∀ a b : ℝ, 0 < a → a < b → ∀ᵐ ω ∂P, Tendsto (fun δ => crossT (D (h ω)) (a - δ) (b + δ)) (𝓝[>] 0) (𝓝 (crossT (D (h ω)) a b))

end AlmostSureLFPP.Skel
