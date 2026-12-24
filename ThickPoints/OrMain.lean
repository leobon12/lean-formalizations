import ThickPoints.OrPieces
import ThickPoints.OrOutcome
import ThickPoints.SkelX
import ThickPoints.SkelRT2
import ThickPoints.DcFinal
import ThickPoints.StatementCheckBall

/-!
# D15: the upper bound in (1.4), from the traces on rational coordinate planes

`StAbove`: above the threshold almost surely all level sets are totally disconnected, in every dimension `j ≥ 2`. With D15a (the trace) it gives D15.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory
open PositiveQMetric

namespace ThickPoints.Or

/-- What D15 uses of Theorem 1.1(iii) and of the planar endpoint: for one density in each dimension `j ≥ 2`, a.s. all level sets above the threshold are totally disconnected. -/
def StAbove : Prop := ∀ {j : ℕ}, 2 ≤ j → ∃ ρ : SmoothDensity j, ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw j, ∀ α > alphaC j, IsTotallyDisconnected (thick ρ g α)

/-- **D15** from D15a and `StAbove`. -/
theorem main_D15_of (h15a : RT5.StD15a) (hab : StAbove) : RT5.StD15 := by
  intro d hd ρ
  have key : ∀ j : ℕ, 2 ≤ j → j ≤ d → ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, ∀ (e : Fin j ↪ Fin d) (q : Fin d → ℚ),
      ∃ K : ℕ → Set (Space j), (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧
        Dc.planeMap e q ⁻¹' {x | (alphaC j : EReal) < slope ρ g x} ⊆ ⋃ n, K n := by
    intro j hj hjd
    obtain ⟨ρ', hρ'⟩ := hab hj
    refine ae_all_iff.2 fun e => ae_all_iff.2 fun q => ?_
    exact h15a hj hjd e q ρ ρ' (fun l => ∃ K : ℕ → Set (Space j), (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧
      {u | (alphaC j : EReal) < l u} ⊆ ⋃ n, K n) (hρ'.mono fun g hg => main_D15b ρ' g _ hg)
  have h := ae_all_iff.2 fun j : ℕ => ae_all_iff.2 fun hj : 2 ≤ j => ae_all_iff.2 fun hjd : j ≤ d => key j hj hjd
  filter_upwards [h] with g hg j hj hjd T hT
  exact Dc.coveringDim_le_of_planes hjd (hg j hj hjd) hT

/-- `StAbove` from the steps S1, S5 (Corollary 3.3), G12 (positivity), P14 and P18. -/
theorem stAbove_of (h1 : X.StS1) (h5 : X.StS5) (h12 : RT2.StG12) (h14 : RT4.StP14) (h18 : RT4.StP18) : StAbove := by
  intro j hj
  obtain ⟨ρ⟩ := ST.nonempty_smoothDensity (d := j) (by omega)
  refine ⟨ρ, ?_⟩
  rcases eq_or_lt_of_le hj with rfl | h3
  · obtain ⟨h0, -, h⟩ := h18
    rw [h0]
    exact (h ρ).mono fun g hg α hα => isTotallyDisconnected_of_coveringDim_le_zero (hg α hα)
  · have hK := ST.isBandKernel_ballKernel (d := j)
    obtain ⟨a, ha, -⟩ := h1 hj _ hK
    have hpos : 0 < a := h12 j _ a h3 hK ha
    rw [h14 a h3 ha hpos]
    exact ((h5 _ a hj hK ha).2 ρ).mono fun g hg α hα => isTotallyDisconnected_of_coveringDim_le_zero (hg α hα)

/-- **D15** from D15a, S1, S5, G12, P14, P18. -/
theorem main_D15 (h15a : RT5.StD15a) (h1 : X.StS1) (h5 : X.StS5) (h12 : RT2.StG12) (h14 : RT4.StP14) (h18 : RT4.StP18) : RT5.StD15 :=
  main_D15_of h15a (stAbove_of h1 h5 h12 h14 h18)

/-- **D17 with the upper bounds inserted**: for almost every `g` with clause (i) of Theorem 1.1, the clauses of Theorem 1.2. -/
theorem ae_outcome (h15 : RT5.StD15) {d : ℕ} (hd : 3 ≤ d) (h2 : alphaC 2 = 0) (ρ : SmoothDensity d)
    (hJ : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, ST.Joining (thick ρ g (alphaC d))) :
    ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d,
      (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
        1 ≤ coveringDim ↥(thick ρ g α ∩ U) ∧ coveringDim ↥(thick ρ g α ∩ U) ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) ∧
      (∀ α ∈ Ioc (alphaC (d - 1)) (alphaC d), ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ g α ∩ U) = 1) ∧
      coveringDim ↥(⋃ α ∈ Ioi (0 : ℝ), thick ρ g α) ≤ ((d - 2 : ℕ) : WithBot ℕ∞) ∧
      (∀ U : Set (Space d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ thick ρ g (alphaC d) ∩ U) ∧
      ∀ α > 0, ¬ ∃ f : C(Metric.closedBall (0 : Space (d - 1)) 1, Space d), Function.Injective f ∧ ∀ v, f v ∈ thick ρ g α := by
  filter_upwards [hJ, h15 (by omega) ρ] with g h h'
  exact main_D17 hd h2 ρ g h h'

end ThickPoints.Or
