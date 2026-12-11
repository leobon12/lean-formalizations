import PositiveQMetric.S04.PointExponent
import PositiveQMetric.S04.PointEnvelope
import PositiveQMetric.S04.B_17Quantile

/-!
# SV-04.16: the finite moment maximum and the point-only envelope, (4.11)

Lemma 4.5, display (4.11) and the sentences around it, paper p. 22, source
text lines 1121–1132, for the sharp model. `A_n` is the literal finite maximum
`s04PointMomentMaximum` of the `p`-moment roots over a nonempty finite family
of buffered point geometries containing the reference `(0, e₁, B₂)`, and
`B_n^{pt} = pointMomentEnvelope A χ_p η_p n`. All six assertions of SV-04.16
are proved from the SV-04.15 conclusion (4.10) — recorded as the named
hypothesis `SV04PointMomentsInput` — together with the proved finite point
exponent of SV-04.12 (`sharp_point_quantile_tendsto`).

Here `χ_p = 1 - ξ Q_p = -γ_p` with `γ_p` §3's literal `upperPointExponent`.
These are limsup equalities only; §7's later envelope is a different object.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLQGMetric HigherDimLQGMetric.DGZ

namespace PositiveQMetric

universe u

/-- SV-04.16, all assertions of (4.11) for the sharp model, from (4.10). -/
theorem pointMomentEnvelope_source {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hmom : SV04PointMomentsInput P ξ
      ((1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ)
      (sharpPointField Y (dyadicRealization_continuous hY)) G)
    {p : ℝ} (hp : 0 < p)
    (hpQ : p < 2 * ((1 + upperPointExponent P
      (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ) / ξ)
    {η : ℝ} (hη : 0 < η) :
    let X := sharpPointField Y (dyadicRealization_continuous hY)
    let χ := -upperPointExponent P X ξ q
    let A := s04PointMomentMaximum P ξ X p G hG
    (∀ n, 0 < A n) ∧
    (∀ n, (1 - q) ^ (1 / p) * pointQuantile P X ξ q n ≤ A n) ∧
    (∀ n, A n ≤ pointMomentEnvelope A χ η n) ∧
    (∀ n k : ℕ, k ≤ n →
      pointMomentEnvelope A χ η (n - k) / pointMomentEnvelope A χ η n ≤
        (2 : ℝ) ^ ((χ + η) * k)) ∧
    limsup (fun n : ℕ => Real.log (A n) / Real.log 2 / n) atTop = -χ ∧
    limsup (fun n : ℕ => Real.log (pointMomentEnvelope A χ η n) / Real.log 2 / n) atTop = -χ := by
  intro X χ A
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hXm : ∀ n, Measurable (X n) := fun n =>
    measurable_contField (fun ω => (hY.band n).continuous ω) (hY.band n).measurable
  set Qp := (1 + upperPointExponent P X ξ q) / ξ with hQp
  have hA : ∀ n, 0 < A n := fun n =>
    s04_pointMomentMaximum_pos hd P ξ Qp X hXm G hG href hmom hp hpQ n
  have hlow : ∀ n, (1 - q) ^ (1 / p) * pointQuantile P X ξ q n ≤ A n := by
    intro n
    have h := s04_pointQuantile_le_momentMaximum hd P ξ Qp X hXm G hG href hmom hp hpQ
      hq0 hq1 n
    have hc : 0 < (1 - q) ^ (1 / p) := Real.rpow_pos_of_pos (sub_pos.mpr hq1) _
    calc (1 - q) ^ (1 / p) * pointQuantile P X ξ q n
        ≤ (1 - q) ^ (1 / p) * (((1 - q) ^ (1 / p))⁻¹ * A n) :=
          mul_le_mul_of_nonneg_left h hc.le
      _ = A n := by field_simp
  -- the point exponent limit (SV-04.12)
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto.{u} hd K hξ
  obtain ⟨hb, -⟩ := hγ hq0 hq1 hY
  have hup : upperPointExponent P X ξ q = γ := hb.limsup_eq
  have hχ : χ = -γ := by simp only [χ, hup]
  have hupper : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ, A n ≤ C * (2 : ℝ) ^ ((-χ + ε) * n) := by
    intro ε hε
    obtain ⟨C, hC, hbound⟩ := hmom p hp hpQ ε hε
    refine ⟨C, hC, fun n => ?_⟩
    apply Finset.sup'_le
    intro g hg
    have h := (hbound n g hg).2
    have he : -(1 - ξ * Qp - ε) * (n : ℝ) = (-χ + ε) * n := by
      rw [hQp, hχ, hup]; field_simp; ring
    rw [he] at h
    exact h
  have hbpos : ∀ n, 0 < pointQuantile P X ξ q n := fun n =>
    point_quantile_pos hd P X hXm ξ q hq0 hq1 n
  have hlim := pointMomentEnvelope_limsup A (pointQuantile P X ξ q) χ η ((1 - q) ^ (1 / p)) hη
    (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _) hA hbpos hb.isBoundedUnder_le
    hb.isBoundedUnder_ge (by rw [hb.limsup_eq, hχ, neg_neg]) hlow hupper
  exact ⟨hA, hlow, fun n => le_pointMomentEnvelope A χ η n,
    fun n k hk => pointMomentEnvelope_ratio A χ η hA hk, hlim.1, hlim.2⟩

end PositiveQMetric

#print axioms PositiveQMetric.pointMomentEnvelope_source
