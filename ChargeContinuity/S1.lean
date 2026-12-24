import ChargeContinuity.SkelSJoin8
import ChargeContinuity.S1Det
import ChargeContinuity.S1Num

/-!
# Increments of the epigraph (paper, page 39)

`main : Skel.StS1 d` from the statements of `StP6` and `StR9`. The order of the constants is `SkelS.p6_both`; one direction is `yt_le`; the numbers are in `S1Num`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S1
open ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-- **`StS1`, increments of the epigraph** -/
theorem main (hP6 : ∀ K : NoiseKernel d, StP6 K) (hR9 : StR9 d) : StS1 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, H⟩ := SkelS.p6_both hP6 hR9 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ a b => ?_⟩
  obtain ⟨b₀, H⟩ := H χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hcal hcb => ?_⟩
  obtain ⟨b₁, -, H⟩ := H D β θ R hW wB Pw pw η hcal hcb
  refine ⟨b₁ + 1, fun p hp z r w Pl hw f hf => ?_⟩
  obtain ⟨L, hL⟩ := hf.lipschitz
  obtain ⟨Q, hQ, hQU, hs⟩ := hf.support
  obtain ⟨Λ, Φ, Φ', C, c₀, hΛ, hΦ, hΦ', hC, hc₀, H⟩ := H (Metric.ball z r) w p Pl Q ⟨Or.inl ⟨z, r, hw.pos, rfl⟩, hw.weight, hQ, hQU⟩ (by linarith)
  set c := min c₀ 1 with hcdef
  have hc : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc : c ≤ c₀ := min_le_left _ _
  have hL0 : (0 : ℝ) ≤ L := L.2
  set B : ℝ := 8 * (L + 1) with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  set A₀ : ℝ := 2 * B ^ 2 / c ^ 2 with hA₀
  have hA₀p : 0 < A₀ := by positivity
  obtain ⟨Θ, hΨ, hΘ⟩ := exists_growth hΛ hΦ hΦ' (A := A₀ + 2 * C + 1) (by linarith) hB1
  refine ⟨_, hΨ, fun {Ω _ P} S u hu hu4 s hsI t htI hne hst => ?_⟩
  set x : ℝ := 1 / u with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hu]; linarith
  obtain ⟨hΘ1, hΛ1, hΛΘ, hΦΘ, hΦ'Θ⟩ := hΘ x hx1
  have hxx : 1 ≤ x * x := one_le_mul_of_one_le_of_one_le hx1 hx1
  have hX : 1 ≤ x * x * Θ x := one_le_mul_of_one_le_of_one_le hxx hΘ1
  have hΘX : Θ x ≤ x * x * Θ x := le_mul_of_one_le_left (by linarith) hxx
  set X := x * x * Θ x with hXdef
  set Ψ := (A₀ + 2 * C + 1) * X with hΨdef
  have hA₀Ψ : A₀ * X ≤ Ψ := by rw [hΨdef]; gcongr; linarith
  have hXΨ : X ≤ Ψ := le_mul_of_one_le_left (by linarith) (by linarith)
  have hCΨ : 2 * C ≤ Ψ := (by linarith : 2 * C ≤ (A₀ + 2 * C + 1) * 1).trans (by rw [hΨdef]; gcongr)
  have hΨ0 : 0 < Ψ := by linarith
  set δ : ℝ := |s - t| with hδ
  have hδ0 : 0 < δ := abs_pos.2 (sub_ne_zero.2 hne)
  have hΨδ : Ψ ≤ 1 / δ := (le_one_div hδ0 hΨ0).1 hst
  obtain ⟨n, hn, hnδ, hk, hkΨ⟩ := choice hc hc1 hB1 hx1 hδ0 hΛ1 hΛΘ (hA₀Ψ.trans hΨδ)
  have hy1 : 4 < B * x := by
    have h1 : 4 < x := by rw [hx, lt_div_iff₀ hu]; linarith
    nlinarith
  set ε : ℝ := 1 / (B * x) with hε
  have hε0 : 0 < ε := by positivity
  have hε4 : ε < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hy1
  have hε1 : 1 / ε = B * x := by rw [hε, one_div_one_div]
  set k : ℝ := n / Λ (B * x) with hkdef
  have hk0 : 0 ≤ k := by positivity
  have hexp : Real.exp (-(c₀ * k)) ≤ Real.exp (-(c * k)) := Real.exp_le_exp.2 (by nlinarith)
  -- one direction, for both ordered pairs
  have dir : ∀ t' ∈ Icc a b, ∀ s' ∈ Icc a b, |t' - s'| = δ → Off P (C * Real.exp (-(c * k))) fun ω =>
      Yt (Metric.ball z r) f (Mloc D w (Metric.ball z r) (S.h ω) t') ≤ Yt (Metric.ball z r) f (Mloc D w (Metric.ball z r) (S.h ω) s') + u := by
    intro t' ht' s' hs' hd
    have h1 := H t' ht' s' hs' ε hε0 hε4 (by rw [hd, hε1]; exact (le_one_div hδ0 (by linarith [hΦ'.one_le (B * x) (by linarith)])).2 (by linarith))
      n (by rw [hε1]; linarith) (by rw [hd]; exact hnδ.trans (by gcongr)) S
    rw [hε1, ← hkdef] at h1
    refine (h1.mono fun ω h2 => ?_).le (by gcongr)
    refine (yt_le hf hs hL hε0.le (Real.exp_pos (-(c * k))).le (k := k) fun x₁ hx₁ y₁ hy₁ hF => ?_).trans (by linarith [error_le (u := u) hc1 hL0 hu hk0 hk])
    obtain ⟨x', hx', y', hy', h3, h4⟩ := h2 x₁ hx₁ y₁ hy₁ hF
    exact ⟨x', hx', y', hy', h3.trans hexp, h4.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hexp))⟩
  have hp0 : 0 ≤ C * Real.exp (-(c * k)) := by positivity
  have both := (dir s hsI t htI rfl).and (dir t htI s hsI (abs_sub_comm t s)) hp0 hp0
  refine (measure_mono fun ω hω => ?_).trans (both.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ⟨h1, h2⟩
    refine absurd (show ENNReal.ofReal u < edist _ _ from hω) (not_lt.2 ?_)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, by linarith⟩)
  · have h1 : 1 / (Ψ * δ) ≤ c * k := (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hkΨ
    calc C * Real.exp (-(c * k)) + C * Real.exp (-(c * k)) = 2 * C * Real.exp (-(c * k)) := by ring
      _ ≤ Ψ * Real.exp (-(1 / (Ψ * δ))) := by gcongr

end ChargeContinuity.S1
