import ChargeContinuity.SkelSJoin3
import ChargeContinuity.SkelSJoin6
import ChargeContinuity.CanPlMain
import ChargeContinuity.CanHiMain
import ChargeContinuity.CanNoMain
import ChargeContinuity.StatementCheckAssembly
import ChargeContinuity.StatementCanonical

/-!
# Corollary 9.2 and the assembly of Sections 8, 9: the three results from the steps

* `Open d`: the list of all statements which the assembly uses: steps of Sections 8 and 9, and `StC11`, `StD7`, `StA4` (units), `StB7`. They are proved in `Closing.lean` and `Proofs.lean`.
* `t1`, `t3`: the Main theorem and Corollary 8.3 from `Open d`. `canonical_isMetricAssignment'`, `exists_canonical_normalized'`: proved without `Open d`. `t2`, `t3c`: the canonical metrics (Corollary 9.2).
* `x2_canonical`: `StX2` for the canonical metrics, with the charge `q ξ` in the unit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

/-- **all statements from which the Main theorem and Corollary 8.3 are derived** -/
structure Open (d : ℕ) [NeZero d] : Prop where
  a4 : NdA4 d
  b7 : NdB7 d
  c11 : StC11 d
  d7w : StD7w d
  d7c : StD7c d
  s1 : StS1 d
  s2 : StS2 d
  s4a : StS4a d
  s5 : StS5 d
  s6b : StS6b d
  s6c : StS6c d
  s8 : StS8 d
  s9b : StS9b d
  s10d : StS10d d
  u2 : StU2 d
  u3a : StU3a d

section
variable {d : ℕ} [NeZero d]

theorem Open.cal (hd : 2 ≤ d) (o : Open d) : StCal d := stCal hd o.b7 o.a4 o.c11 o.d7w o.d7c o.s1 o.s2
theorem Open.s9 (hd : 2 ≤ d) (o : Open d) : StS9 d := stS9 hd o.s4a o.s5 o.s6b o.s8 o.s9b
theorem Open.s10 (hd : 2 ≤ d) (o : Open d) : StS10 d := stS10 hd o.b7 o.s4a stS4b o.s5 o.s6b o.s6c o.s8 o.s10d
theorem Open.u3 (hd : 2 ≤ d) (o : Open d) : StU3 d := stU3 hd o.u2 o.u3a

end

/-! ### The Main theorem, Corollary 8.3 -/

theorem t1 (o : ∀ (d : ℕ) [NeZero d], 2 ≤ d → Open d) : 
    ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)),
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat := fun {d _} hd K χ D hD hN =>
  stU4 hd (o d hd).a4 ((o d hd).cal hd) ((o d hd).s9 hd) ((o d hd).u3 hd) K χ D hD hN

theorem t3 (o : ∀ (d : ℕ) [NeZero d], 2 ≤ d → Open d) : 
    ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat)
    (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P),
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((χ t / t : ℝ) : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t := fun {d _} hd K χ D hD hN Dhat hDhat φ hφ {_ _} P _ h hh =>
  stU5 hd (o d hd).a4 ((o d hd).cal hd) ((o d hd).s9 hd) ((o d hd).u3 hd) ((o d hd).s10 hd) K χ D hD hN Dhat hDhat φ hφ P h hh

/-! ### Corollary 9.2 -/

theorem canonical_isMetricAssignment' : 
    ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)} (hD : IsCanonicalMetric ψ d q D),
    IsMetricAssignment K ψ (ψ * q) D := fun {d _} K {ψ q D} hD => by
  have hd : d = 2 ∨ 3 ≤ d := by cases hD with
    | plane => exact Or.inl rfl
    | higher _ h => exact Or.inr h
  rcases hd with rfl | h
  · exact CanPl.canonical_isMetricAssignment_two K hD
  · exact CanHi.canonical_isMetricAssignment_of_three_le h K hD

theorem exists_canonical_normalized' : 
    ∀ {d : ℕ} (hd : 2 ≤ d),
    ∃ (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ) ∧ IsNormalized (D ψ) := fun {_} hd => CanNo.exists_canonical_normalized hd

theorem exists_noiseKernel {d : ℕ} : Nonempty (NoiseKernel d) := let ⟨K, hK⟩ := HigherDimLFPP.exists_isLFPPKernel d; ⟨⟨K, hK⟩⟩

theorem t2 (o : ∀ (d : ℕ) [NeZero d], 2 ≤ d → Open d) : 
    ∀ {d : ℕ} (hd : 2 ≤ d) (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)),
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat := fun {d} hd q D hD hN => by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K⟩ := exists_noiseKernel (d := d)
  exact ST.canonical_of_T1 K (fun χ D h1 h2 => t1 o hd K χ D h1 h2) (fun h => canonical_isMetricAssignment' K h) q D hD hN

theorem t3c (o : ∀ (d : ℕ) [NeZero d], 2 ≤ d → Open d) : 
    ∀ {d : ℕ} (hd : 2 ≤ d) (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d))
    (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat)
    (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P),
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < (q t : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t := fun {d} hd q D hD hN Dhat hDhat φ hφ {_ _} P _ h hh => by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K⟩ := exists_noiseKernel (d := d)
  exact ST.canonicalValues_of_T3 K (fun χ D h1 h2 Dhat h3 φ h4 {_ _} P _ h h5 => t3 o hd K χ D h1 h2 Dhat h3 φ h4 P h h5) (fun h => canonical_isMetricAssignment' K h) q D hD hN Dhat hDhat φ hφ P h hh

/-! ### `StX2` for the canonical metrics -/

theorem x2_canonical {d : ℕ} [NeZero d] (h : StX2 d) (K : NoiseKernel d) (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    {ξ₁ ξ₂ a' a b b' τ p : ℝ} (h₁ : 0 < ξ₁) (ha' : 0 < a') (ha : a' < a) (hab : a < b) (hb : b < b') (hτ : 0 < τ) (hp : p < 1) :
    ∃ H c : ℝ, 0 < H ∧ 0 < c ∧ ∀ ξ ∈ Icc ξ₁ ξ₂, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P → ∀ (z : Space d) (r : ℝ), 0 < r →
      P {ω | ¬ (JoinsIn (D ξ (h ω)).toExtMetric z r a' a b b' τ (ENNReal.ofReal (H * Nrm.unit ξ (q ξ) (h ω) r z)) ∧
        ENNReal.ofReal (c * Nrm.unit ξ (q ξ) (h ω) r z) ≤ Tkt.shCross (D ξ (h ω)).toExtMetric z r a b)} ≤ ENNReal.ofReal (1 - p) := by
  obtain ⟨H, c, hH, hc, h2⟩ := h K (fun ψ => ψ * q ψ) D (fun ψ hψ => canonical_isMetricAssignment' K (hD ψ hψ)) hN (ξ₂ := ξ₂) h₁ ha' ha hab hb hτ hp
  refine ⟨H, c, hH, hc, fun ξ hξ {Ω _} P _ g hg z r hr => ?_⟩
  have h3 := h2 ξ hξ P g hg z r hr
  simp only [mul_div_cancel_left₀ _ (h₁.trans_le hξ.1).ne'] at h3
  exact h3

end ChargeContinuity.SkelS
