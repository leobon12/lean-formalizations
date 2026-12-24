import NonposCharge.Proofs.S02PathArm
import NonposCharge.Proofs.S09LocP
import NonposCharge.Proofs.S11BindBasic

/-!
# Step J18 (lower tail by percolation), part 1: a good shell which is crossed

`len_ge_of_cross`: a curve which meets `Q_r(z)` and leaves `Q_{2r}(z)` crosses the shell `A_r(z)`; if the shell has crossing cost `≥ s` for `e^{ψF}` and `G ≥ -u` on `Q_{2r}(z)`, the curve has length `≥ e^{-ψu} s` for `e^{ψ(G+F)}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Bind
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Low
variable {d : ℕ}

/-- A curve of diameter `≥ ℓ`, `ℓ ≥ 4r`, leaves the cube of radius `2r` about any point. -/
theorem leaves {r ℓ : ℝ} (hl : 4 * r ≤ ℓ) {Q : ℝ → Space d} {a b : ℝ} (hW : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, Q t ∉ obox (Q s) ℓ) (z : Space d) : ∃ t ∈ Icc a b, Q t ∉ obox z (2 * r) := by
  obtain ⟨s, hs, t, ht, hst⟩ := hW
  by_contra! h
  refine hst fun i => ?_
  have h1 := h s hs i
  have h2 := h t ht i
  have h3 := abs_sub_le (Q t i) (z i) (Q s i)
  rw [abs_sub_comm (z i)] at h3
  linarith

/-- **A good shell which is crossed.** `F` has crossing cost `≥ s` at `z`, `G ≥ -u` on `Q_{2r}(z)`, and the curve meets `Q_r(z)` and leaves `Q_{2r}(z)`: then its length for `e^{ψ(G+F)}` is `≥ e^{-ψu} s`. -/
theorem len_ge_of_cross {ψ u s r : ℝ} (hψ : 0 < ψ) (hr : 0 < r) {F G : C(Space d, ℝ)} {z : Space d} {Q : ℝ → Space d} {a b : ℝ} (hc : ContinuousOn Q (Icc a b))
    (hF : ENNReal.ofReal s ≤ intSetDist (pathMet ψ F) (cbox z (2 * r) \ obox z r) (lsph z r) (lsph z (2 * r))) (hG : ∀ x ∈ cbox z (2 * r), -u ≤ G x)
    (h₁ : ∃ t ∈ Icc a b, Q t ∈ cbox z r) (h₂ : ∃ t ∈ Icc a b, Q t ∉ obox z (2 * r)) :
    ENNReal.ofReal (Real.exp (-(ψ * u)) * s) ≤ (pathMet ψ (G + F)).len Q a b := by
  obtain ⟨a', ha', b', hb', hab, hin, hends⟩ := exists_arm hc z hr (by linarith : r < 2 * r) h₁ h₂
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'.1 hb'.2
  have hc' := hc.mono hsub
  have hcur : (pathMet ψ F).IsCurve Q a' b' := (pathMet_isCurve_iff ψ F Q a' b').2 ⟨hab.le, hc'⟩
  have hl : a' ∈ Icc a' b' := left_mem_Icc.2 hab.le
  have hr' : b' ∈ Icc a' b' := right_mem_Icc.2 hab.le
  have h3 : intSetDist (pathMet ψ F) (cbox z (2 * r) \ obox z r) (lsph z r) (lsph z (2 * r)) ≤ (pathMet ψ F).len Q a' b' := by
    rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (iInf₂_le_of_le _ h (iInf₂_le _ h')).trans (intDist_le_len_sub hcur (fun t ht => hin t ht) hl hr')
    · exact (iInf₂_le_of_le _ h' (iInf₂_le _ h)).trans (intDist_le_len_sub hcur (fun t ht => hin t ht) hr' hl)
  have h4 : ENNReal.ofReal (Real.exp (-(ψ * u))) * (pathMet ψ F).len Q a' b' ≤ (pathMet ψ (G + F)).len Q a' b' := by
    rw [pathMet_len ψ F hc', pathMet_len ψ (G + F) hc', HigherDimLQGMetric.weightedLength, HigherDimLQGMetric.weightedLength, ← HigherDimLQGMetric.partitionSup_const_mul]
    refine HigherDimLQGMetric.partitionSup_mono fun x y hx _ hy => ?_
    rw [← mul_assoc]
    refine mul_le_mul' (HigherDimLQGMetric.le_infAlong fun t ht' => (mul_le_mul' le_rfl (HigherDimLQGMetric.infAlong_le ht')).trans ?_) le_rfl
    have ht : t ∈ Icc a' b' := ⟨hx.trans ht'.1, ht'.2.trans hy⟩
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [expW, ContinuousMap.add_apply]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (hG _ (hin t ht).1) hψ.le]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (mul_le_mul' le_rfl (hF.trans h3)).trans (h4.trans (len_mono _ Q ha'.1 hb'.2))

end AlmostSureLFPP.Low
