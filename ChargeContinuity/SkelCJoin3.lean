import ChargeContinuity.SkelB2
import ChargeContinuity.SkelCJoin
import ChargeContinuity.SkelCJoin2

/-!
# Section 3, derivations, part 3 (the statements of the steps are hypotheses)

Part B gives what Section 3 needs: `needFin_of` (`StB6`(c)), `needLow_of` (`StB2`(b), `StB7`(a)). `c11_all`: Proposition 3.1 from the statements `StC1`, `StC8m`, `StC9`, `StC10`, `StC11t`, `StC11q`, `StB2`, `StB6`, `StB7`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge
open NonposCharge.Proofs.Mean (Fld lev kf hypInt)
open HigherDimLFPP.Perc (Zd)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelC
open Skel Skel.Sec3
variable {d : ℕ} [NeZero d]

/-- `R_t(β) < ∞` is `StB6`(c) -/
theorem needFin_of (h6 : ∀ K, StB6 d K) : NeedFin d := fun hd K => ⟨1, one_pos, fun χ D _ _ β _ p₁ ha _ _ _ h1 _ hD _ hβ hβ' ⟨_, hκ, h⟩ t ht =>
  ((h6 K hd).2 χ D t hD (ha.trans_le ht.1)).2 β hβ.le hβ' (hκ.trans_le (h t ht)) p₁ h1⟩

/-- (3.1) is `StB2`(b) with `T = {t}`, `θ = 1`, `g = X`; the bound `Λ` for `|χ|` on `I` is `StB7`(a) -/
theorem needLow_of (h2 : ∀ K, StB2 d K) (h7 : ∀ K, StB7 d K) : NeedLow d := by
  intro hd K
  obtain ⟨pm, hpm, h2⟩ := h2 K hd
  refine ⟨pm, hpm, fun χ D a b p₀ ha hab _ hp0 hD hU => ?_⟩
  obtain ⟨hχ, -, -⟩ := h7 K hd χ D hD
  obtain ⟨-, b₁, hb₁, h2⟩ := h2 b (|χ a| + √(2 * d) * (b - a))
  obtain ⟨c, C, hc, hC, h2⟩ := h2 (V3c d) Metric.isBounded_closedBall
  refine ⟨b₁, hb₁, c, C, hc, hC, fun t ht {Ω _ P} S n => ?_⟩
  have ht0 := ha.trans_le ht.1
  have hpar : IsPar K χ D b (|χ a| + √(2 * d) * (b - a)) {t} :=
    { fam := hD, countable := countable_singleton t, pos := by simpa using ht0, le := by simpa using ht.2
      chi := by
        intro s hs
        rw [mem_singleton_iff.1 hs]
        have h3 := hχ a t ha ht0
        rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h3
        have h4 : √(2 * d) * (t - a) ≤ √(2 * d) * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Real.sqrt_nonneg _)
        have h5 : |χ t| ≤ |χ a| + |χ t - χ a| := by simpa using abs_add_le (χ a) (χ t - χ a)
        linarith }
  have h3 := h2 χ D {t} 1 hpar one_pos le_rfl (Low.mono (hU.low t ht) Subset.rfl le_rfl hp0) S S.Hfine (Or.inl rfl) n
  rw [show -c * (n : ℝ) = -(c * n) by ring] at h3
  refine h3.mono fun ω hω x hx y hy => ?_
  have h4 := hω t rfl x hx y hy
  rwa [one_mul, show -C * (n : ℝ) = -(C * n) by ring] at h4

/-- **Proposition 3.1 from the steps** -/
theorem c11_all (h1 : StC1 d) (h8 : StC8m d) (h9 : StC9 d) (h10 : StC10 d) (ht : StC11t d) (hq : StC11q d) (h2 : ∀ K, StB2 d K) (h6 : ∀ K, StB6 d K) (h7 : ∀ K, StB7 d K) : StC11 d :=
  c11_of (needFin_of h6) (needLow_of h2 h7) (c11h_of (c8_of h1 h8) h9 h10 ht hq)

end ChargeContinuity.SkelC
