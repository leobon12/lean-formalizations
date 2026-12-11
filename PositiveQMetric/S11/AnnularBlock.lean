import PositiveQMetric.S11.Inputs
import PositiveQMetric.Prelim.E24Lemma

/-!
# SV-11.3 input from the proved Lemma 2.9 (E-24)

SV-11.3, Lemma 12.1, paper p. 40, text lines 2187–2200, using Lemma 2.9 (§2.4, text lines
591–661), proved by packet E-24 as `PositiveQMetric.e24_annular_density_from_fine_blocks`.

The block-failure estimate `S11AnnularBlockInput` consumed by the annular-density proof
(`s11_retained_block_tail`, `s11_annular_density_on_coupling`) is derived here from E-24's
theorem, for success bits that are the `full` labels of an `E24LabelSystem` (the exact
hypotheses of Lemma 2.9: locality/permitted labels, small fine failure, coarse transfer) along
any schedule of allowed cutoffs, at exact rational centres and dyadic radii. The geometric
separation `L` comes from E-24 before the rate `B` (XR-1 row SV-11.3; ruling Q7 E1 for stage
admissibility is internal to E-24's allowed-cutoff types). For each integer rate `k` one pair
`(θ_k, M_k)` is fixed; the success parameter of `S11AnnularBlockInput` is that integer.

What remains for the LFPP success events of Proposition 11.2 is therefore to exhibit them as
the `full` labels of an `E24LabelSystem` (Proposition 11.2's locality and success-probability
clauses, SV-10.14–SV-10.16), not Lemma 2.9 itself.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric

open Classical in
/-- SV-11.3's block input from E-24's proved Lemma 2.9, for the `full` labels of any Lemma 2.9
label system at exact rational centres and dyadic radii, along any allowed-cutoff schedule. -/
theorem s11_annularBlockInput_of_labelSystem {d : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ)
    (hW : HigherDimLFPP.IsWhiteNoise P W) (K : NoiseKernel d) (γ : Scale)
    {R a b δ : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hab : a < b) (hδ : 0 ≤ δ) (hsmall : δ < a / 8)
    (U : Set (Rd d)) (hU : ∀ u ∈ U, a < ‖WithLp.ofLp u‖ ∧ ‖WithLp.ofLp u‖ < b)
    (E : E24LabelSystem (Θ := Θ) P W K γ R U δ)
    (scale : ℕ → Scale) (hscale : ∀ m, (scale m).1 = (1 / 2 : ℝ) ^ m)
    (cut : ℕ → ∀ m, E.Cutoff (scale m)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → Θ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput P L (fun k n z m ω =>
        decide (ω ∈ E.full (θ k) (M k) (scale m) (cut n m) (HigherDimLFPP.ratPt z))) := by
  classical
  obtain ⟨κ, hκ, -, L, hL, hB⟩ := e24_annular_density_from_fine_blocks P W hW K γ hR ha hab
    hδ hsmall U hU E
  choose θ M _ hbound using fun k : ℕ => hB (k : ℝ)
  refine ⟨L, hL, θ, M, fun B _ => ⟨⌈B⌉₊, fun z N m hm => Eventually.of_forall fun n => ?_⟩⟩
  have hgap : ∀ i j : Fin N, i < j →
      (scale (m j)).1 ≤ (1 / 2 : ℝ) ^ L * (scale (m i)).1 := by
    intro i j hij
    rw [hscale, hscale, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hm i j hij; omega)
  have hclose : ∀ i : Fin N, ‖WithLp.ofLp (HigherDimLFPP.ratPt z - HigherDimLFPP.ratPt z)‖ ≤
      κ * (scale (m i)).1 := fun i => by
    rw [sub_self]
    simp only [WithLp.ofLp_zero, norm_zero]
    exact mul_nonneg hκ.le (scale (m i)).2.le
  have h := (hbound ⌈B⌉₊ (fun i => scale (m i)) (fun _ => HigherDimLFPP.ratPt z)
    (fun i => cut n (m i)) (HigherDimLFPP.ratPt z) hgap hclose).2
  simp only [decide_eq_true_eq]
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hBc : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  gcongr

end PositiveQMetric

#print axioms PositiveQMetric.s11_annularBlockInput_of_labelSystem
