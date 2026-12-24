import SubcriticalLimit.SkelDef

/-!
# The statements `StA01` to `StA16` of the proof of Theorem A: statements

The statement of step `Axx` is the proposition `StAxx d`. Its proof is in the files `Axx*.lean`, in most cases as the theorem `Axx.main`.

| steps | place in the paper |
|---|---|
| `StA01`, `StA02`, `StA03` | percolation estimate in the proof of Proposition 3.2 |
| `A04Main`, `StA05`, `StA06` | lattice chains, in place of the separators and crossings of Section 3 |
| `A07Main`, `StA08` | cost of an edge and of a link, in place of (3.5) and of the gluing |
| `StA09`, `StA10` | tail (3.4), and the second bound of Lemma 3.3 |
| `A11Main`, `StA12` | (3.6), (3.7) and Corollary 4.3 on one event |
| `A13Chain`, `StA15`, `StA16` | proof of Theorem A: the modulus (1.2), for a family of parameters |
| `A17Topology` | proof of Theorem A: finiteness and topology |

Steps without a proposition here: `A04Main` (`A04.skel_main`, `A04.skel_route`), `A07Main` (`A07.ae_edge_height`, `A07.ae_good_edge_er`), `A11Main` (`A11.field_event_near`), `A13Chain` (`A13.two_chains_cbox`), `A17Topology` (`A17.ae_finite_and_topology`), `B05Epigraph` (`B05.epigraph_modulus_uniform_scaled`).

**Constants.** `p₀` depends on `(d, K)` only: it is chosen before the noise `S`, the family `(Λ, D)`, the level `A`, and in `StA09`, `StA10`, `StA15` before every other number. In `StA10` and `StA15` the numbers `N₀`, `m₀`, `C₀` are chosen
before `Λ`, `D`, `A`. `p₀` may be different in different steps; a smaller one is always allowed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AllChargeCovariance (IsStrongMetric)
open HigherDimLQGMetric (IsNormalizedLGF)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj WithinInf)
open HigherDimLQGMetric.DGZ (infCluster)
open scoped NNReal ENNReal

namespace SubcriticalLimit.Skel

/-- the (completed) `σ`-algebra of the noise of the scales in `(0, 2^{-l}]` -/
@[instance_reducible] def fineSigma {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (l : ℕ) : MeasurableSpace Ω :=
  noiseBlockSigma P S.W (Ioc 0 (msh l) ×ˢ (univ : Set (Space d)))

/-- `|H_n(w) - H_n(z)| ≤ o` for `|w - z|_∞ ≤ 6e^{-n}` -/
def OscLe {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) (z : Space d) (o : ℝ) (ω : Ω) : Prop :=
  ∀ w ∈ cbox z (6 * Real.exp (-n)), |Mx.Ht S n w ω - Mx.Ht S n z ω| ≤ o

/-- The two links: from `v_n(x)` to `v_{n+1}(x)`, and from `v_n(x)` to `v_n(x')` with `|x - x'|_∞ ≤ e^{-n}`. -/
def IsLink {d : ℕ} (n n' : ℕ) (x x' : Space d) : Prop := (n' = n + 1 ∧ x' = x) ∨ (n' = n ∧ x' ∈ cbox x (Real.exp (-n)))

variable (d : ℕ) [NeZero d]

/-- **`StA01` Scaling.** The probability to be bad is the same at every level and vertex. -/
def StA01 : Prop := ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D →
  ∀ (A : ℝ) (l : ℕ) (v : Zd d), P (Gd S D Λ A l v)ᶜ = pE S D Λ A ∧ P (Gp S D Λ A l v)ᶜ ≤ (1 + 5 ^ d) * pE S D Λ A

/-- **`StA02` Locality.** At every level the bad⁺ events are, up to null sets, events of the noise of scales `≤ 2^{-l}` with a range `R₀` which depends on `(d, K)` only. -/
def StA02 : Prop := ∀ K : NoiseKernel d, ∃ R₀ : ℝ, 0 ≤ R₀ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ (A : ℝ) (l : ℕ),
    ∃ B : Zd d → Set Ω, (∀ v, MeasurableSet (B v)) ∧ (∀ v, MeasurableSet[fineSigma S l] (B v)) ∧ FiniteRangeLabels P B R₀ ∧ ∀ v, (Gp S D Λ A l v)ᶜ =ᵐ[P] B v

/-- **`StA03` Tail of `Jd`.** `P(Jd > j) ≤ C e^{-c 2^j}`. `¬ Jok j` is `Jd > j` or "there is no `Jd`"; so almost surely `Jd` exists. -/
def StA03 : Prop := ∀ K : NoiseKernel d, ∃ p₀ c C : ℝ, 0 < p₀ ∧ 0 < c ∧ 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ →
    ∀ (n : ℕ) (z : Space d) (j : ℕ), P {ω | ¬ Jok S D Λ A n z j ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * 2 ^ j)))

/-- **`StA05` Two configurations meet** (deterministic, every `ω`). -/
def StA05 : Prop := ∀ {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (ω : Ω)
  (n n' : ℕ) (z z' x : Space d) (j j' l : ℕ), n ≤ n' → n' ≤ n + 1 → x ∈ cbox z (2 * Real.exp (-n')) → x ∈ cbox z' (2 * Real.exp (-n')) →
    Jok S D Λ A n z j ω → Jok S D Λ A n' z' j' ω → lam n + j ≤ l → lam n' + j' ≤ l →
      ∃ w ∈ infCluster (Tp S D Λ A n z l ω) ∩ infCluster (Tp S D Λ A n' z' l ω), latPt (msh l) w ∈ cbox x (Real.exp (-n'))

/-- **`StA06` Link chain** (deterministic, every `ω`). All edges of the chain are paid by one configuration `(m, z_m(y))`, which is one of the two of the link. The levels are at least `λ(m) + 1`, as `A07Main` needs. -/
def StA06 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (Λ : Set ℝ) (A : ℝ) (ω : Ω)
  (n n' : ℕ) (x x' p p' : Space d), IsLink n n' x x' → (∃ j, Jok S D Λ A n (near n x) j ω) → (∃ j, Jok S D Λ A n' (near n' x') j ω) →
    IsRep S D Λ A n x ω p → IsRep S D Λ A n' x' ω p' →
      ∃ (m : ℕ) (y : Space d), (m = n ∧ y = x ∨ m = n' ∧ y = x') ∧ ∃ L : List (Edge d), IsChainFrom L p p' ∧ (L.length : ℝ) ≤ C * (2 ^ d) ^ Jd S D Λ A m (near m y) ω ∧
        ∀ e ∈ L, LAdj e.v e.v' ∧ ω ∈ Gd S D Λ A e.l e.v ∧ lam m + 1 ≤ e.l ∧ e.l ≤ lam m + Jd S D Λ A m (near m y) ω ∧
          e.src ∈ cbox (near m y) (5 * Real.exp (-m)) ∧ e.src ∈ cbox x (3 * Real.exp (-n))

/-- **`StA08` Cost of a link.** `r`, `r'` are bounds for `Er` and the oscillation at the two configurations. -/
def StA08 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D →
  ∀ cm : ℝ, 0 < cm → (∀ ζ ∈ Λ, cm ≤ ζ) → ∀ A : ℝ, 0 ≤ A →
    ∀ᵐ ω ∂P, ∀ ζ ∈ Λ, ∀ (n n' : ℕ) (x x' p p' : Space d) (r r' : ℝ), IsLink n n' x x' → IsRep S D Λ A n x ω p → IsRep S D Λ A n' x' ω p' → 0 ≤ r → 0 ≤ r' →
      Er S D Λ A n (near n x) ω ≤ ENNReal.ofReal r → Er S D Λ A n' (near n' x') ω ≤ ENNReal.ofReal r' → OscLe S n (near n x) r ω → OscLe S n' (near n' x') r' ω →
      0 ≤ Mx.V S n (near n x) ω → 0 ≤ Mx.V S n' (near n' x') ω →
        intDist (D ζ (S.Hfine ω)).toExtMetric (cbox x (4 * Real.exp (-n))) p p' ≤
          ENNReal.ofReal (A * (Real.exp (-(cm * Mx.V S n (near n x) ω) + C * (1 + r)) + Real.exp (-(cm * Mx.V S n' (near n' x') ω) + C * (1 + r'))))

/-- **`StA09` Exponential moments of `Er` of every order**, and independence of the coarse field. -/
def StA09 : Prop := ∀ K : NoiseKernel d, ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ κ K' : ℝ, 0 < κ → 0 < K' → ∃ C : ℝ, 0 < C ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ →
    ∀ (n : ℕ) (z : Space d), (∀ v : ℝ, 0 ≤ v → P {ω | ENNReal.ofReal (κ * v) < Er S D Λ A n z ω} ≤ ENNReal.ofReal (C * Real.exp (-(K' * v)))) ∧
      IndepFun (Er S D Λ A n z) (Mx.Ht S n z) P

/-- **`StA10` `Er` is small against the height.** `N₀` does not depend on `Λ`, `D`, `A`. -/
def StA10 : Prop := ∀ K : NoiseKernel d, ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R κ a ε : ℝ), 0 < κ → 0 < a → 0 < ε → ∃ N₀ : ℕ,
  ∀ (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ →
    P {ω | ∃ n : ℕ, N₀ ≤ n ∧ ∃ z ∈ Mx.mesh 1 n (cbox 0 R), a * Real.log n ≤ Mx.V S n z ω ∧ ENNReal.ofReal (κ * Mx.V S n z ω) < Er S D Λ A n z ω} ≤ ENNReal.ofReal ε

/-- **`StA12` The field event**, with deterministic constants; no metric occurs. -/
def StA12 : Prop := ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R η θ ε : ℝ), 0 < η → 0 < θ → θ < η / (2 * Mx.qd d) → 0 < ε →
  ∃ (a C₀ : ℝ) (m₀ : ℕ) (F : Set Ω), 0 < a ∧ 0 < C₀ ∧ 1 ≤ m₀ ∧ MeasurableSet F ∧ P Fᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ F, ∀ m : ℕ, m₀ ≤ m →
    (∀ x ∈ cbox (0 : Space d) R, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(η * Mx.V S (n + m : ℕ) x ω))) ≤ ENNReal.ofReal (C₀ * (m : ℝ) ^ (-θ))) ∧
    ∀ z ∈ Mx.mesh 1 m (cbox (0 : Space d) (R + 1)), OscLe S m z (Mx.V S m z ω ^ (3 / 4 : ℝ)) ω ∧ a * Real.log m ≤ Mx.V S m z ω

/-- **`StA15` Family modulus**, linear in `A`. `p₀` depends on `(d, K)`; `m₀`, `C₀` do not depend on `Λ`, `D`, `A`. -/
def StA15 : Prop := ∀ K : NoiseKernel d, ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R cm θ ε : ℝ), 0 < cm → 0 < θ → θ < cm / (2 * Mx.qd d) → 0 < ε →
  ∃ (m₀ : ℕ) (C₀ : ℝ), 1 ≤ m₀ ∧ 0 < C₀ ∧ ∀ (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D → (∀ ζ ∈ Λ, cm ≤ ζ) → ∀ A : ℝ, 0 < A → pE S D Λ A ≤ ENNReal.ofReal p₀ →
    ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ ≤ ENNReal.ofReal ε ∧ ∀ ω ∈ E, ∀ ζ ∈ Λ, ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist (D ζ (S.Hfine ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C₀ * A * (m : ℝ) ^ (-θ))

/-- **`StA16` Critical modulus for `h`**, (1.2), with the internal form. -/
def StA16 : Prop := ∀ (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (D : Distribution d → LSCMetric (Space d)), IsStrongMetric (zetaC d) (Q d (zetaC d)) D →
  ∀ θ ∈ Ioo 0 (zetaC d / (2 * √(2 * d))), ∀ R : ℕ, ∀ᵐ ω ∂P,
    (∃ C : ℝ, ∀ x y : Space d, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 → D (S.h ω) (x, y) ≤ ENNReal.ofReal (C * Real.log (1 / ‖x - y‖) ^ (-θ))) ∧
    ∃ (m₀ : ℕ) (C : ℝ), ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, y ∈ cbox x (Real.exp (-m)) →
      intDist (D (S.h ω)).toExtMetric (cbox x (10 * Real.exp (-m))) x y ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-θ))

end SubcriticalLimit.Skel
