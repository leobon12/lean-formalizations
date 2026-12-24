import NonposCharge.Proofs.S02BandCov

/-!
# The height of the field: statements (paper, Section 2.1; Lemmas 2.1 and 2.2)

The noise is a record `S : NonposCharge.Setup K P` of the library: white noise `S.W` on `ℝ × ℝ^d` (scale first) with continuous
versions `S.H s t` of the bands of scales `(2^{-t}, 2^{-s})`. It exists for every white noise and every kernel (`Setup.exists_setup`).

| paper | Lean |
|---|---|
| `K` smooth, nonnegative, radial, compact support, `∫ K² = 1` | `K : NoiseKernel d` |
| `H_t(x)`, (2.1) | `Ht S t x ω = S.H 0 (t / log 2) x ω`: the scales in `(e^{-t}, 1)` |
| `q = √(2d)`, `V_n(x) = q n - H_n(x)` | `qd d`, `V S n x ω` |
| `𝒢_n(J) = κ e^{-n} ℤ^d ∩ J` | `mesh κ n J` |
| `B̄_r(z)`, sup norm | `cbox z r` |
| `R_n(z)` | `osc S T (R e^{-n}) z`, `T ⊆ [0,n]` the set of times over which the supremum is taken |
| `R_n(z)` given `H_n(z) = a` | `oscGiven S T (R e^{-n}) n z a` |

**The times.** The paper takes the supremum over all real `t ∈ [0,n]`, for a jointly continuous version. In `Setup` each `H_t` is
continuous in `x`, but there is no continuity in `t`. So `T` is any COUNTABLE subset of `[0,n]`, and all constants are
independent of `T`: this contains `T = {0,1,…,n}` (the only times used later) and, for a jointly continuous version, `T = ℚ ∩ [0,n]`,
that is, all times (`OscContStatement`).

**The conditioning.** `P[R_n(z) > u | H_n(z) = a] ≤ C e^{-c u²}` for `|a| ≤ M n` is stated in three ways: `OscStatement` integrates over `a` in a Borel
set `B ⊆ [-Mn, Mn]`; `OscCondStatement` is the same with the regular conditional law of Mathlib, for almost every `a`;
`OscGivenStatement` replaces `H_n(z)` by the number `a` in the decomposition `D = (D - s H_n(z)) + s H_n(z)`, `s = Cov(D, H_n(z)) / n`, for EVERY `a`, and says that
the result is independent of `H_n(z)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace SubcriticalLimit.Mx

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_t(x)` of (2.1), `t ≥ 0`: the part of the noise in the scales `(e^{-t}, 1)`; `2^{-t / log 2} = e^{-t}`. -/
def Ht (S : Setup K P) (t : ℝ) (x : Space d) (ω : Ω) : ℝ := S.H 0 (t / Real.log 2) x ω

/-- `q = √(2d)` -/
def qd (d : ℕ) : ℝ := √(2 * d)

/-- `V_n(x) = q n - H_n(x)` -/
def V (S : Setup K P) (n : ℝ) (x : Space d) (ω : Ω) : ℝ := qd d * n - Ht S n x ω

omit [NeZero d] in
/-- `κ e^{-n} ℤ^d ∩ J` -/
def mesh (κ : ℝ) (n : ℕ) (J : Set (Space d)) : Set (Space d) := {z | z ∈ J ∧ ∃ m : Fin d → ℤ, ∀ i, z i = κ * Real.exp (-n) * m i}

/-- `sup_{t ∈ T} sup_{|w - z|_∞ ≤ r} |H_t(w) - H_t(z)|` -/
def osc (S : Setup K P) (T : Set ℝ) (r : ℝ) (z : Space d) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ T, ⨆ w ∈ cbox z r, ENNReal.ofReal |Ht S t w ω - Ht S t z ω|

/-- `Cov(H_t(w) - H_t(z), H_n(z)) / n`, the coefficient of the projection to `H_n(z)`; `Var H_n(z) = n` -/
def slope (S : Setup K P) (n t : ℝ) (z w : Space d) : ℝ := cov[fun ω => Ht S t w ω - Ht S t z ω, Ht S n z; P] / n

/-- The oscillation when the value of `H_n(z)` is replaced by the number `a`: each difference `D` becomes `D - s H_n(z) + s a`. -/
def oscGiven (S : Setup K P) (T : Set ℝ) (r n : ℝ) (z : Space d) (a : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ T, ⨆ w ∈ cbox z r, ENNReal.ofReal |Ht S t w ω - Ht S t z ω - slope S n t z w * Ht S n z ω + slope S n t z w * a|

/-! ### Statements -/

/-- **Lemma 2.2, first assertion.** -/
def HeightStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (κ : ℝ), 0 < κ →
  ∀ J : Set (Space d), Bornology.IsBounded J → ∀ a₀ : ℝ, a₀ < 1 / (2 * qd d) →
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J, a₀ * Real.log n ≤ V S n z ω

/-- **Lemma 2.2, second assertion.** -/
def HeightAbsStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (κ : ℝ), 0 < κ →
  ∀ J : Set (Space d), Bornology.IsBounded J → ∀ M : ℝ, qd d < M →
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J, |Ht S n z ω| ≤ M * n

/-- The bound behind the first assertion, with a constant which does not depend on the probability space:
`P[∃ z ∈ 𝒢_n(J), V_n(z) < a₀ log n] ≤ C (log n)⁴ n^{-(3/2 - q a₀)} + C n^{-2}`. -/
def HeightProbStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (κ : ℝ), 0 < κ → ∀ J : Set (Space d), Bornology.IsBounded J → ∀ a₀ : ℝ, 0 ≤ a₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ), 3 ≤ n →
    P {ω | ∃ z ∈ mesh κ n J, V S n z ω < a₀ * Real.log n} ≤
      ENNReal.ofReal (C * Real.log n ^ 4 * (n : ℝ) ^ (-(3 / 2 - qd d * a₀)) + C * (n : ℝ) ^ (-2 : ℝ))

/-- **Lemma 2.1**, integrated over the values `a ∈ B ⊆ [-Mn, Mn]` of `H_n(z)`. -/
def OscStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (R M : ℝ), 0 < R → 0 ≤ M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℝ), 1 ≤ n → ∀ (z : Space d) (T : Set ℝ), T.Countable → T ⊆ Icc 0 n →
    ∀ u : ℝ, C ≤ u → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Icc (-(M * n)) (M * n) →
      P {ω | ENNReal.ofReal u < osc S T (R * Real.exp (-n)) z ω ∧ Ht S n z ω ∈ B} ≤
        ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) * P {ω | Ht S n z ω ∈ B}

/-- **Lemma 2.1** with the regular conditional law of `R_n(z)` given `H_n(z)`. -/
def OscCondStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (R M : ℝ), 0 < R → 0 ≤ M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (S : Setup K P) (n : ℝ), 1 ≤ n → ∀ (z : Space d) (T : Set ℝ), T.Countable → T ⊆ Icc 0 n →
    ∀ u : ℝ, C ≤ u → ∀ᵐ a ∂(P.map (Ht S n z)), |a| ≤ M * n →
      condDistrib (osc S T (R * Real.exp (-n)) z) (Ht S n z) P a (Ioi (ENNReal.ofReal u)) ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))

/-- **Lemma 2.1** for the residual process: every `a`, and independence of `H_n(z)`. -/
def OscGivenStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (R M : ℝ), 0 < R → 0 ≤ M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℝ), 1 ≤ n → ∀ (z : Space d) (T : Set ℝ), T.Countable → T ⊆ Icc 0 n →
    (∀ a, IndepFun (oscGiven S T (R * Real.exp (-n)) n z a) (Ht S n z) P) ∧
    (∀ ω, oscGiven S T (R * Real.exp (-n)) n z (Ht S n z ω) ω = osc S T (R * Real.exp (-n)) z ω) ∧
    ∀ a : ℝ, |a| ≤ M * n → ∀ u : ℝ, C ≤ u → P {ω | ENNReal.ofReal u < oscGiven S T (R * Real.exp (-n)) n z a ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))

/-- **Lemma 2.1** for all real times `0 ≤ t ≤ n`, for a version `G` of the field `(t,x) ↦ H_t(x)` which is continuous in `t`. -/
def OscContStatement (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (R M : ℝ), 0 < R → 0 ≤ M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (G : ℝ → Space d → Ω → ℝ),
    (∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => G t x ω) (Ici 0)) → (∀ t, 0 ≤ t → ∀ᵐ ω ∂P, ∀ x, G t x ω = Ht S t x ω) →
    ∀ (n : ℝ), 1 ≤ n → ∀ (z : Space d) (u : ℝ), C ≤ u → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Icc (-(M * n)) (M * n) →
      P {ω | (∃ t ∈ Icc 0 n, ∃ w ∈ cbox z (R * Real.exp (-n)), u < |G t w ω - G t z ω|) ∧ G n z ω ∈ B} ≤
        ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) * P {ω | G n z ω ∈ B}

end SubcriticalLimit.Mx
