import PositiveQMetric.Metric.Length
import PositiveQMetric.Field.WhiteNoise
import Mathlib.Tactic

/-!
# The conclusion of SV-20.9 on one sample: arbitrarily small protected replacements

SV-20.9 (paper pp. 91–92, text lines 4776–4800). "On one full-probability event, for every
finite canonical geodesic `J`, interior point `x = J(t)`, and prescribed positive spatial,
time and cost tolerances, there is a protected replacement with image in that spatial
neighbourhood, contacts in that time neighbourhood and cost below that tolerance."

`S20SmallReplacements E D c₀` is this conclusion for one realization of the pair `(E, D)`.
A finite canonical geodesic is a simple, Euclidean-continuous, metric-continuous finite
`E` curve on `[c, e]` whose length on every subinterval equals the `E` distance of the
endpoints; the parametrization is arbitrary (time tolerances refer to it). A protected
replacement (SV-20.6) is a simple finite `E` arc `R` on `[0,1]` from `J sm` to `J sp`,
`sm < t < sp`, whose interior misses the whole old trace `J([c,e])`, and which contains a
protected middle `R([u,v])`, `0 < u < v < 1` (two nonempty unprotected end stubs), with
the strict tests `len_E R|[u,v] < c₀ a` and `a < D(R u, R v)`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ENNReal

namespace PositiveQMetric

/-- A finite canonical geodesic piece `J` on `[c, e]`. -/
def S20GeodesicPiece {d : ℕ} (E : ExtMetric (Space d)) (J : ℝ → Space d) (c e : ℝ) : Prop :=
  c < e ∧ E.IsCurve J c e ∧ ContinuousOn J (Icc c e) ∧ InjOn J (Icc c e) ∧
    E.len J c e ≠ ∞ ∧ ∀ a b, c ≤ a → a ≤ b → b ≤ e → E.len J a b = E (J a, J b)

/-- A protected replacement of `J` near the time `t`, with tolerances `εx, εt, εL`. -/
def S20SmallProtectedReplacement {d : ℕ} (E D : ExtMetric (Space d)) (c₀ : ℝ)
    (J : ℝ → Space d) (c e t εx εt εL : ℝ) (R : ℝ → Space d) (sm sp u v a : ℝ) : Prop :=
  sm ∈ Ioo (t - εt) t ∧ sp ∈ Ioo t (t + εt) ∧ c ≤ sm ∧ sp ≤ e ∧
    E.IsCurve R 0 1 ∧ ContinuousOn R (Icc 0 1) ∧ InjOn R (Icc 0 1) ∧
    R 0 = J sm ∧ R 1 = J sp ∧
    (∀ σ ∈ Ioo (0 : ℝ) 1, R σ ∉ J '' Icc c e) ∧
    MapsTo R (Icc 0 1) (ball (J t) εx) ∧
    E.len R 0 1 < ENNReal.ofReal εL ∧
    0 < u ∧ u < v ∧ v < 1 ∧ 0 < a ∧
    E.len R u v < ENNReal.ofReal (c₀ * a) ∧ ENNReal.ofReal a < D (R u, R v)

/-- **SV-20.9, conclusion on one sample.** Every interior point of every finite canonical
geodesic has arbitrarily small protected replacements. -/
def S20SmallReplacements {d : ℕ} (E D : ExtMetric (Space d)) (c₀ : ℝ) : Prop :=
  ∀ (J : ℝ → Space d) (c e : ℝ), S20GeodesicPiece E J c e →
    ∀ t ∈ Ioo c e, ∀ εx εt εL : ℝ, 0 < εx → 0 < εt → 0 < εL →
      ∃ (R : ℝ → Space d) (sm sp u v a : ℝ),
        S20SmallProtectedReplacement E D c₀ J c e t εx εt εL R sm sp u v a

end PositiveQMetric
