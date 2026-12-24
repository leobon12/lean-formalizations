import NonposCharge.Defs.Crossing

/-!
# Tail of one edge at depth `k`, charge `> 0`: the statement (step L3a)

`H_{k,n} = S.H k n`, `r_k = 2^{-k}`, `Q = NonposCharge.charge K ξ`. The distance is the one inside the domain `z + r_k V₀`
between the points `z + r_k u` and `z + r_k v`.

The statement is the one of `SkelRT6.lean`.

Extreme cases. `k = n`: the field is `0`, the distance is at most `r_n ‖u - v‖`, and the bound is `C 2^{-ps}`: true with `C ≥ ‖u-v‖^p`.
`s` very negative: the bound is large. `V₀` is not empty, since it contains `u`; it is convex, so the endpoints are joined and the distance is
finite. `P` is a probability measure by `S.whiteNoise`. The constants `p`, `C` do not depend on `S`, `Ω`, `k`, `n`, `z`, `s`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Lc

/-- L3a: polynomial tail of the edge `z + 2^{-k}u → z + 2^{-k}v` in `z + 2^{-k}V₀` for the band `H_{k,n}`, charge `> 0`. -/
def StL3a : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → 0 < charge K ξ →
    ∀ (V₀ : Set (Space d)) (u v : Space d), IsOpen V₀ → Convex ℝ V₀ → Bornology.IsBounded V₀ → u ∈ V₀ → v ∈ V₀ → u ≠ v →
      ∃ p > 0, ∀ δ > 0, ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k n : ℕ), k ≤ n → ∀ (z : Space d) (s : ℝ),
        P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) + ξ * charge K ξ * (n - k) + s)) <
            weightedDistanceIn ξ (fun w => S.H k n w ω) ((fun w => z + (2 : ℝ)⁻¹ ^ k • w) '' V₀) (z + (2 : ℝ)⁻¹ ^ k • u) (z + (2 : ℝ)⁻¹ ^ k • v)} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-p * (s - δ * (n - k))))

end ThickPoints.Lc
