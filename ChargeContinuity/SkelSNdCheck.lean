import ChargeContinuity.SkelSNd
import ChargeContinuity.SkelA
import ChargeContinuity.SkelB2

/-! # The two sentences of `SkelSNd.lean` follow from the statements `StA4u` and `StB7` -/

set_option autoImplicit false
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel

namespace ChargeContinuity.SkelS

variable {d : ℕ} [NeZero d]

theorem ndB7 (hd : 2 ≤ d) (h : ∀ K : NoiseKernel d, StB7 d K) : NdB7 d := fun K χ D hD =>
  ⟨(h K hd χ D hD).1, fun a b ha hab => let ⟨β, δ, h1, h2, h3, h4, _⟩ := ((h K hd χ D hD).2.2 a b ha hab).1; ⟨β, h1, h2, δ, h3, h4⟩⟩

theorem ndA4 (hd : 2 ≤ d) (h : ∀ K : NoiseKernel d, StA4u d K) : NdA4 d := fun K => h K hd

end ChargeContinuity.SkelS
