import PositiveQMetric.S03.Inputs
import PositiveQMetric.S04.Crossing
import PositiveQMetric.S07.Envelopes
import HigherDimLFPP.Field.OscBlock
import PositiveQMetric.S03.Quantile

/-!+# Exact earlier-section inputs for §8

Packet PR-SV-08. These propositions describe the numbered producing results
of §§2, 5 and 7 only. None postulates records, charged chains, a common core,
an attachment estimate, or an all-outcomes construction from §8.
The field arguments remain the shared continuous-field carrier until the
upstream identification with the regular white-noise realization is supplied.
-/

noncomputable section
open Set MeasureTheory
open HigherDimLFPP.DGZ HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

/-- Producing step SV-05.5, Lemma 5.2 / (5.5), source lines 1223–1233:
for every fixed nondegenerate cubical annulus the inverse crossing tail is
uniform in the terminal cutoff. The center and radii are fixed before the
constants are chosen. This is the actual constrained set-distance of F-0. -/
def S08InverseCrossingTailInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (ξ : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ (z : Space d) (r R : ℝ), 0 < r → r < R →
    ∃ Cₐ cₐ t₀ : ℝ, 0 < Cₐ ∧ 0 < cₐ ∧ 0 ≤ t₀ ∧ ∀ (n : ℕ) (t : ℝ), t₀ ≤ t →
      μ {ω | weightedSetDistanceIn ξ (X n ω) (cbox z R \ obox z r)
        (lsph z r) (lsph z R) < ENNReal.ofReal (Real.exp (-t) * C n)} ≤
          ENNReal.ofReal (Cₐ * Real.exp (-cₐ * t ^ 2 / Real.log (t + 2)))

/-- Producing step SV-07.5, Lemma 7.2 / (7.3), source lines 1528–1548:
the exact deterministic crossing- and combined-envelope ratios. In
applications `C` and `B` are the literal shared §7 envelopes, not the
point-only envelope from §4. No bound on the running ratio is assumed. -/
def S08EnvelopeRatiosInput (B C : ℕ → ℝ) (χ η : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ n k : ℕ, k ≤ n →
    pow2 ((χ - η) * k) ≤ C (n - k) / C n ∧
    C (n - k) / C n ≤ K * pow2 ((χ + δ) * k) ∧
    B (n - k) / B n ≤ K * pow2 ((χ + δ) * k)

/-- Producing step SV-02.6, Lemma 2.5(1), source lines 421–425:
every positive exponential moment of the absolute field supremum on a
fixed bounded cube grows at most exponentially in the cutoff. Applied
separately to the actual sharp field and the actual terminal field. -/
def S08AbsoluteSupMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) : Prop :=
  ∀ u R : ℝ, 0 < u → 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫⁻ ω, ENNReal.ofReal (Real.exp (u *
      (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X n ω z|))) ∂μ) ≤
        ENNReal.ofReal (Real.exp (C * ((n : ℝ) + 1)))

/-- Producing step SV-07.7, Lemma 7.2 / (7.4), source lines 1544–1553, at the order `u = p` and
for the §3 reference geometry `(0, e₁; B₂(0))` (a compact buffered deterministic point geometry):
`E[(D_n(0,e₁;B₂(0))/B_n)^p] ≤ K` uniformly in the cutoff `n`. Used only to compare the §3 quantile
thresholds with the combined envelope (`pointQuantile_le_envelope`). -/
def S08ReferenceUpperMomentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (ξ p : ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
    (∫⁻ ω, ENNReal.ofReal (pointDistance ξ X n ω / B n) ^ p ∂μ) ≤ ENNReal.ofReal K

end PositiveQMetric
