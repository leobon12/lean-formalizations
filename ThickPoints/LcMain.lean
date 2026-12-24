import ThickPoints.LcGeom
import ThickPoints.LcLaw
import ThickPoints.LcMoment

/-!
# L3a: the tail of one edge at depth `k`, charge `> 0`

`edge_tail` is the stronger form: every `0 < p < 2Q/ξ`, and every real `k` (only the depth `j = n - k` is an integer).
`main_L3a` is the statement of `LcDefs.lean`.
-/

set_option autoImplicit false
open MeasureTheory Set
open PositiveQMetric NonposCharge HigherDimLFPP HigherDimLQGMetric.DGZ

namespace ThickPoints.Lc

/-- **L3a, stronger form**: for every `0 < p < 2Q/ξ` and `δ > 0` there is `C` with
`P(D_{H_{k,k+j}}(z + r_k u, z + r_k v; z + r_k V₀) > 2^{-(k+j) + ξQj + s}) ≤ C 2^{-p(s - δj)}` for all real `k`, `s`, all `z` and integers `j ≥ 0`. -/
theorem edge_tail {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hQ : 0 < charge K ξ) {V₀ : Set (Space d)}
    (hV : IsOpen V₀) (hb : Bornology.IsBounded V₀) (hc : Convex ℝ V₀) {u v : Space d} (hu : u ∈ V₀) (hv : v ∈ V₀) (huv : u ≠ v)
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * charge K ξ / ξ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℝ) (j : ℕ) (z : Space d) (s : ℝ),
      P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(k + j) + ξ * charge K ξ * j + s)) <
          weightedDistanceIn ξ (fun x => S.H k (k + j) x ω) ((fun w => z + (2 : ℝ) ^ (-k) • w) '' V₀)
            (z + (2 : ℝ) ^ (-k) • u) (z + (2 : ℝ) ^ (-k) • v)} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-p * (s - δ * j))) := by
  obtain ⟨Ω₀, _, P₀, W₀, Y, hY, H⟩ := exists_reference_tail hd K hξ hQ
  obtain ⟨C, hC, hCb⟩ := H hV hb hc hu hv huv hp hpQ hδ
  refine ⟨C, hC, fun {Ω} _ {P} S k j z s => ?_⟩
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos two_pos _
  have hB := S.band_le (le_add_of_nonneg_right j.cast_nonneg : k ≤ k + j)
  have hY' : IsBandVersion P₀ W₀ K.1 ((2 : ℝ) ^ (-(k + j)) / (2 : ℝ) ^ (-k)) ((2 : ℝ) ^ (-k) / (2 : ℝ) ^ (-k)) (Y j) := by
    have e1 : (2 : ℝ) ^ (-(k + j)) / (2 : ℝ) ^ (-k) = (2 : ℝ)⁻¹ ^ j := by
      rw [← Real.rpow_sub two_pos, show -(k + j) - -k = -(j : ℝ) by ring, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
    rw [e1, div_self hr.ne']
    exact hY.2 j
  have hexp : (2 : ℝ) ^ (-(k + j) + ξ * charge K ξ * j + s) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (-(j : ℝ) + ξ * charge K ξ * j + s) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hset : {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(k + j) + ξ * charge K ξ * j + s)) <
          weightedDistanceIn ξ (fun x => S.H k (k + j) x ω) ((fun w => z + (2 : ℝ) ^ (-k) • w) '' V₀)
            (z + (2 : ℝ) ^ (-k) • u) (z + (2 : ℝ) ^ (-k) • v)} =
      {ω | (2 : ℝ) ^ (-(j : ℝ) + ξ * charge K ξ * j + s) < lfppDistOn ξ (fun x => S.H k (k + j) (z + (2 : ℝ) ^ (-k) • x) ω) V₀ u v} := by
    ext ω
    change ENNReal.ofReal _ < _ ↔ _
    rw [hexp]
    exact lt_edge_iff ξ (hB.continuous ω) z hr (Real.rpow_nonneg two_pos.le _) hc hu hv
  rw [hset, measure_lt_scaled_eq hB hY' S.whiteNoise hY.1 K.2 z hr (Real.rpow_pos_of_pos two_pos _) hV]
  exact hCb j s

/-- **L3a**, with `p = Q/ξ`. -/
theorem main_L3a : StL3a := by
  intro d _ hd K ξ hξ hQ V₀ u v hV hc hb hu hv huv
  have hQξ : 0 < charge K ξ / ξ := div_pos hQ hξ
  refine ⟨charge K ξ / ξ, hQξ, fun δ hδ => ?_⟩
  obtain ⟨C, -, h⟩ := edge_tail hd K hξ hQ hV hb hc hu hv huv hQξ (by rw [mul_div_assoc]; linarith) hδ
  refine ⟨C, fun {Ω} _ {P} S k n hkn z s => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have h' := h S (k : ℝ) j z s
  have e : (((k + j : ℕ) : ℝ) - k) = j := by push_cast; ring
  have e2 : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  rw [e, e2]
  push_cast
  exact h'

end ThickPoints.Lc
