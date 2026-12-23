import NonposCharge.Proofs.S10LocJ

/-!
# Theorem 10.1 (`thm:local`): `local_limits`

`Ψ` is `psi`. The first statement is `exists_subseq`, the rest `local_a`, `local_b`, `local_c`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
open S10Loc

variable {d : ℕ} [NeZero d]

/-- **Theorem 10.1** (`thm:local`). -/
theorem local_limits (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Ψ : FamLSC d → FamLSC d, Measurable Ψ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ)
      (t : Fin k → ℕ → ℝ≥0), (∀ i, Tendsto (t i) atTop atTop) →
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : NoiseLaw d (Fin k → FamLSC d),
        Tendsto (fun n => S.lawWith fun ω i => (S.dMet ξ (t i (φ n)) ω).fam) atTop (𝓝 ν)) ∧
      (∀ ν : NoiseLaw d (Fin k → FamLSC d), Tendsto (fun n => S.lawWith fun ω i => (S.dMet ξ (t i n) ω).fam) atTop (𝓝 ν) →
        (∀ᵐ p ∂ν.toMeasure, ∀ i, SupercriticalLQGUniqueness.IsExtMetric (famInf (p.2 i)) ∧
          IsLocallyRegular (famMet (p.2 i)) ∧ IsOuterLimit (famMet (p.2 i)) (p.2 i) ∧ (famMet (p.2 i)).fam = Ψ (p.2 i)) ∧
        ∀ v : TestNoise d,
          ν.toMeasure.map (fun p => (shiftNoise v.toL2 p.1,
              fun i => weylMet (famMet (p.2 i)) fun x => Real.exp (ξ * v.T K x))) =
            (ν.toMeasure.map fun p => (p.1, fun i => famMet (p.2 i))).withDensity fun p => cmDensity v.toL2 p.1) ∧
      ∀ (f : Fin k → ℕ → Ω → C(Space d, ℝ)) (f₀ : Fin k → Ω → C(Space d, ℝ)), (∀ i n, Measurable (f i n)) →
        (∀ i, Measurable (f₀ i)) → (∀ i, ∀ᵐ ω ∂P, Tendsto (fun n => f i n ω) atTop (𝓝 (f₀ i ω))) →
        ∀ ν : NoiseLaw d (Fin k → C(Space d, ℝ) × FamLSC d × FamLSC d),
        Tendsto (fun n => S.lawWith fun ω i => (f i n ω, (S.dMet ξ (t i n) ω).fam,
          (weylMet (S.dMet ξ (t i n) ω) fun x => Real.exp (ξ * f i n ω x)).fam)) atTop (𝓝 ν) →
        ∀ᵐ p ∂ν.toMeasure, ∀ i, SupercriticalLQGUniqueness.IsExtMetric (famInf (p.2 i).2.2) ∧
          famMet (p.2 i).2.2 = weylMet (famMet (p.2 i).2.1) (fun x => Real.exp (ξ * (p.2 i).1 x)) ∧
          IsOuterLimit (famMet (p.2 i).2.2) (p.2 i).2.2 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  refine ⟨psi, measurable_psi, fun S k t ht => ⟨?_, fun ν hν => ⟨?_, fun v => local_c hd hξ hq S ht hν v⟩, ?_⟩⟩
  · obtain ⟨φ, hφ, ν, -, h⟩ := exists_subseq S (f := fun n ω (i : Fin k) => (S.dMet ξ (t i n) ω).fam)
      fun n => measurable_pi_iff.2 fun i => measurable_dMet_fam S hξ.le (t i n)
    exact ⟨φ, hφ, ν, h⟩
  · exact (local_a hd hξ hq S ht hν).mono fun p hp i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2, S10Loc.famMet_fam (hp i).2.1 (hp i).2.2⟩
  · intro f _ hf _ _ ν hν
    exact local_b hd hξ hq S ht hf hν

end NonposCharge.Proofs
