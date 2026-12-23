import NonposCharge.Defs.S10Can

/-!
# Shared definitions of Section 12

| text | Lean |
|---|---|
| contact property, Definition 12.5 | `HasContactProperty D` |
| `𝒦(D)`, (12.6) | `sandwichSet D` |
| `W ↦ D_∞(W)`, Theorem 12.4 | any `Dinf` with `IsLocalLimitMetric K ξ Dinf` |
| `d̃_t = a_t^{-1} D_{h_t}`, (12.4) | `S.dTilde ξ t`; as an element of `LSC` it is `S.approx ξ t` (`dTilde_apply`) |
| `𝖣 = e^{ξG} · D_∞(W)`, (12.4) | `S.metD ξ Dinf` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- **Definition 12.5** (`def:contactprop`). The paths `P`, `P'` are given on arbitrary parameter intervals. The definition is made for all extended metrics; the text uses it for locally regular ones. -/
def HasContactProperty (D : ExtMetric (Space d)) : Prop :=
  ∀ V : Set (Space d), IsCompact V → ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ A : ℝ, ∃ ϱ ∈ Ioo 0 ε, ∀ x ∈ V,
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), D.IsCurve P a b → D.IsCurve P' a' b' →
      D.len P a b ≤ ENNReal.ofReal A → D.len P' a' b' ≤ ENNReal.ofReal A →
      (P '' Icc a b ∩ cbox x ϱ).Nonempty → (P' '' Icc a' b' ∩ cbox x ϱ).Nonempty →
      ¬ P '' Icc a b ⊆ cbox x ε → ¬ P' '' Icc a' b' ⊆ cbox x ε →
      ∃ p ∈ P '' Icc a b ∩ cbox x ε, ∃ p' ∈ P' '' Icc a' b' ∩ cbox x ε, D (p, p') ≤ ENNReal.ofReal ε

/-- `𝒦(D)`, (12.6): the families with `M^F ≥ D(·,·;F)` on `F × F`, and `M^F ≤ D(·,·;F₀)` on `F₀ × F₀` whenever `F₀ ⋐ F`. -/
def sandwichSet (D : ExtMetric (Space d)) : Set (FamLSC d) :=
  {M | (∀ (F : Polycube d) (p : F.1 × F.1), intDist D F p.1 p.2 ≤ M F p) ∧
    ∀ (F F₀ : Polycube d) (h : F₀.Inside F) (p : F₀.1 × F₀.1),
      M F (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩) ≤ intDist D F₀ p.1 p.2}

variable [NeZero d]

/-- The property of `D_∞` in **Theorem 12.4** (`thm:localconv`): `W ↦ D_∞(W)` is a Borel function with values in the locally regular metrics, and for every sequence `t_n → ∞` for which
`(W,(d_{t_n}^F)_F)` converges in law to some `(W,(M^F)_F)` (with law `ν`), `inf_F M^F = D_∞(W)` almost surely. `D_∞` is a variable with this property in all statements which use it. -/
structure IsLocalLimitMetric (K : NoiseKernel d) (ξ : ℝ) (Dinf : Noise d → ExtMetric (Space d)) : Prop where
  measurable : Measurable Dinf
  regular : ∀ w, IsLocallyRegular (Dinf w)
  eq_limit : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℕ → ℝ≥0) (ν : NoiseLaw d (FamLSC d)),
    Tendsto t atTop atTop → Tendsto (fun n => S.lawWith fun ω => (S.dMet ξ (t n) ω).fam) atTop (𝓝 ν) →
      ∀ᵐ p ∂ν.toMeasure, famMet p.2 = Dinf p.1

namespace Setup

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `d̃_t = a_t^{-1} D_{h_t}`, (12.4), as an extended metric. -/
def dTilde (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : ExtMetric (Space d) :=
  smulMet (toPos (S.a ξ t))⁻¹ (pathMet ξ (S.ht t ω))

/-- `d̃_t` has the values of the random element `S.approx ξ t` of `LSC` in the main theorem. -/
theorem dTilde_apply (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) (ω : Ω) (p : Space d × Space d) :
    S.dTilde ξ t ω p = S.approx ξ t ω p := by
  obtain ⟨x, y⟩ := p
  rw [dTilde, smulMet_apply, pathMet_apply, S.approx_apply]
  congr 2
  change ((toPos (S.a ξ t) : PosReal) : ℝ)⁻¹ = _
  rw [coe_toPos (S.a_pos hξ t)]

/-- `𝖣 = e^{ξG} · D_∞(W)`, (12.4). -/
def metD (S : Setup K P) (ξ : ℝ) (Dinf : Noise d → ExtMetric (Space d)) (ω : Ω) : ExtMetric (Space d) :=
  weylMet (Dinf fun v => S.W v ω) fun x => Real.exp (ξ * S.G ω x)

end Setup
end NonposCharge
