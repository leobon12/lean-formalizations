import ChargeContinuity.SkelDSeam2
import ChargeContinuity.SkelDSeam3
import ChargeContinuity.SkelB2

/-!
# Derivations between the steps of Section 4 with the statements `StA4`, `StB7`, `StB9` in their own words

`joins_of_bandGood`: `StB9` with `T = T' = {t}` gives the property `Joins` of a level which `StD6` uses, with `Aη = R'ζ`, `B₀ = R'B`; `joins_same`: the form without the additive term, for `StD4`. `exists_bound`: the number `Λ` of `StD1`, `StD7`, `StD8`, `StD9` from `StB7`(a). `stD7c_of_A4u`: `StD7`(c) from `StD7`(a), (b) and the units of `StA4`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.Skel.DSeam

variable {d : ℕ}

/-- **`StB9` → `StD6`** -/
theorem joins_of_bandGood {E : ℝ → ExtMetric (Space d)} {s : ℝ → ℝ} {cI ζ B b₀ R' : ℝ} {z : Space d} {r t : ℝ} (h : BandGood E s {t} {t} cI ζ B b₀ R' .round z r (11 / 2) 6 7 8) (hc : 0 ≤ cI) (hs : 0 < s t) (hζ : 0 ≤ ζ) (hB : 0 ≤ B) (hR : 0 ≤ R') :
    Joins (E t) z r (R' * ζ) (R' * B * s t) := fun P u v Q u' v' hP hQ => by
  obtain ⟨q, hq, q', hq', h1⟩ := h.join t rfl t rfl (by simpa using hc) P u v Q u' v' hP hQ
  refine ⟨q, hq, q', hq', h1.trans (le_of_eq ?_)⟩
  have hp0 : 0 ≤ ((E t).len P u v).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ((E t).len Q u' v').toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hP.finite, ← ENNReal.ofReal_toReal hQ.finite, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_div_of_pos hs, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hζ, ← ENNReal.ofReal_add (by positivity) hB,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hp0 hq0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp

/-- **`StB9` → `StD4`** -/
theorem joins_same {E : ℝ → ExtMetric (Space d)} {s : ℝ → ℝ} {cI ζ B b₀ R' : ℝ} {z : Space d} {r t : ℝ} (h : BandGood E s {t} {t} cI ζ B b₀ R' .round z r (11 / 2) 6 7 8) (hc : 0 ≤ cI) (hs : 0 < s t) (hζ : 0 ≤ ζ) (hB : 0 ≤ B) (hb : 0 < b₀) (hR : 0 ≤ R') :
    Joins (E t) z r (R' * (ζ + B / b₀)) 0 := fun P u v Q u' v' hP hQ => by
  rw [ENNReal.ofReal_zero, add_zero]
  exact h.same rfl rfl hc hs hζ hB hb hR hP hQ

variable [NeZero d]

/-- **`StB7`(a) → the bound `Λ`** of `StD1`, `StD7`, `StD8`, `StD9`: it depends on `χ(a)`, `a`, `b`, `d` only -/
theorem exists_bound {K : NoiseKernel d} (h7 : StB7 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {a b β θ R p₀ p₁ : ℝ} (h : IsWork K χ D a b β θ R p₀ p₁) : ∀ t ∈ Icc a b, |χ t| ≤ |χ a| + √(2 * d) * (b - a) :=
  fun t ht => ((h.data t ht).isPar h7 hd h.fam h.pos).chi t rfl

/-- **`StD7`(c)** with the invariance of Definition 1.1 from `StA4` (units) -/
theorem stD7c_of_A4u (hd : 2 ≤ d) (h7 : StD7 d) (hA : ∀ K : NoiseKernel d, StA4u d K)
    (hL : ∀ (K : NoiseKernel d) (t χ : ℝ) (D : Distr d → LSCMetric (Space d)), 0 < t → IsMetricAssignment K t χ D → ∀ (w : Space d → ℝ) (Pw : ℝ) (η : PinDensity (Space d)) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P'),
      ∫ ω, Real.log (Zt (D (nf S (.pin η) ω)).toExtMetric w Pw).toReal ∂P = ∫ ω, Real.log (Zt (D (nf S' (.pin η) ω)).toExtMetric w Pw).toReal ∂P') : StD7c d :=
  stD7c_of h7 (fun K t χ D hD c hc => by simpa only [SkelS.scal_eq hc] using (hA K hd).1 t χ D hD c hc) hL

end ChargeContinuity.Skel.DSeam
