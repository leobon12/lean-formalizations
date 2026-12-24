import ThickPoints.LcDefs
import PositiveQMetric.S07.Final

/-!
# L3a, first half: the moments and the tail of one distance for a reference field of depth `j`
-/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open PositiveQMetric NonposCharge HigherDimLFPP HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace ThickPoints.Lc

variable {d : ℕ}

/-- One pair of points in a bounded convex open set is a buffered family with one segment. -/
theorem exists_family {V₀ : Set (Space d)} (hV : IsOpen V₀) (hb : Bornology.IsBounded V₀) (hc : Convex ℝ V₀) {u v : Space d}
    (hu : u ∈ V₀) (hv : v ∈ V₀) (huv : u ≠ v) :
    ∃ Γ : E22BufferedFamily d Unit, Γ.x () = u ∧ Γ.y () = v ∧ Γ.domain () = V₀ := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hK : IsCompact ((fun t : ℝ => AffineMap.lineMap u v t) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image AffineMap.lineMap_continuous
  have hKV : (fun t : ℝ => AffineMap.lineMap u v t) '' Icc (0 : ℝ) 1 ⊆ V₀ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hc.lineMap_mem hu hv ht
  obtain ⟨ρ, hρ, hρV⟩ := hK.exists_thickening_subset_open hV hKV
  refine ⟨{ x := fun _ => u, y := fun _ => v, domain := fun _ => V₀, isOpen := fun _ => hV, R := max R 1,
            R_pos := lt_max_of_lt_right one_pos, bounded := fun _ z hz => (hR z hz).trans (le_max_left _ _),
            separation := ‖v - u‖, separation_pos := norm_pos_iff.2 (sub_ne_zero.2 huv.symm), separated := fun _ => le_rfl,
            clearance := ρ, clearance_pos := hρ, segments := 1, segments_pos := one_pos,
            vertex := fun _ j => if j = 0 then u else v, start := fun _ => rfl, finish := fun _ => rfl,
            buffer := ?_ }, rfl, rfl, rfl⟩
  intro _ j hj t ht
  obtain rfl : j = 0 := by omega
  exact (Metric.ball_subset_thickening (mem_image_of_mem _ ht) ρ).trans hρV

/-- **Markov's inequality** in the form used here. -/
theorem markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {L : Ω → ℝ} (h0 : ∀ ω, 0 ≤ L ω) {p M B : ℝ}
    (hp : 0 < p) (hM : 0 ≤ M) (hB : 0 < B) (hi : Integrable (fun ω => L ω ^ p) P) (hm : (∫ ω, L ω ^ p ∂P) ^ (1 / p) ≤ M) :
    P {ω | B < L ω} ≤ ENNReal.ofReal ((M / B) ^ p) := by
  have hI : ∫ ω, L ω ^ p ∂P ≤ M ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (h0 ω) p) _) hm hp.le
    rwa [← Real.rpow_mul (integral_nonneg fun ω => Real.rpow_nonneg (h0 ω) p), one_div_mul_cancel hp.ne', Real.rpow_one] at h
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB p
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => Real.rpow_nonneg (h0 ω) p) hi (B ^ p)
  have h2 : P.real {ω | B ^ p ≤ L ω ^ p} ≤ (M / B) ^ p := by
    rw [Real.div_rpow hM hB.le, le_div_iff₀ hBp, mul_comm]
    exact h1.trans hI
  calc P {ω | B < L ω} ≤ P {ω | B ^ p ≤ L ω ^ p} :=
        measure_mono fun ω (hω : B < L ω) => Real.rpow_le_rpow hB.le hω.le hp.le
    _ = ENNReal.ofReal (P.real {ω | B ^ p ≤ L ω ^ p}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h2

/-- **The tail for one reference field**: there is a dyadic realization on a probability space in `Type`, such that for every `0 < p < 2Q/ξ`
and `δ > 0` the distance `L_j` from `u` to `v` in `V₀` satisfies `P(L_j > 2^{-j + ξQj + s}) ≤ C 2^{-p(s - δj)}`. -/
theorem exists_reference_tail [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hQ : 0 < charge K ξ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (Y : ℕ → Space d → Ω → ℝ),
      IsDyadicRealization K.1 P W Y ∧
      ∀ {V₀ : Set (Space d)}, IsOpen V₀ → Bornology.IsBounded V₀ → Convex ℝ V₀ → ∀ {u v : Space d}, u ∈ V₀ → v ∈ V₀ → u ≠ v →
        ∀ {p : ℝ}, 0 < p → p < 2 * charge K ξ / ξ → ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (s : ℝ),
          P {ω | (2 : ℝ) ^ (-(j : ℝ) + ξ * charge K ξ * j + s) < lfppDistOn ξ (fun x => Y j x ω) V₀ u v} ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (-p * (s - δ * j))) := by
  obtain ⟨Ω, _, P, W, Y₀, hY₀⟩ := exists_dyadicRealization (by omega : 1 ≤ d) K
  have hW : PositiveQMetric.IsWhiteNoise P W := hY₀.1
  have := hW.isProbabilityMeasure
  choose Hs hHs using fun t : ℝ≥0 => exists_isBandVersion K.2 hW (dyadicScale t).2 1
  have hY := sharp_isDyadicRealization hW hHs
  obtain ⟨γ, hγ, hQeq⟩ := s07_annularQ_eq_pointQ hd hW K hHs (s07Mollifier d) hξ hQ
  refine ⟨Ω, _, P, W, _, hY, ?_⟩
  intro V₀ hV hb hc u v hu hv huv p hp hpQ δ hδ
  obtain ⟨Γ, hx, hy, hdom⟩ := exists_family hV hb hc hu hv huv
  change annularQ K ξ = _ at hQeq
  have hQ' : 0 < (1 + γ) / ξ := hQeq ▸ hQ
  have hγ1 : 0 < 1 + γ := by
    have := mul_pos hQ' hξ
    rwa [div_mul_cancel₀ _ hξ.ne'] at this
  change p < 2 * annularQ K ξ / ξ at hpQ
  rw [hQeq] at hpQ
  obtain ⟨hint, hmom⟩ := s04PointMomentUpperInput_sharp hd K (s07Mollifier d) hY hξ Γ hγ hγ1 hp hpQ
  obtain ⟨C, hC, hm⟩ := hmom δ hδ
  refine ⟨C ^ p, Real.rpow_pos_of_pos hC p, fun j s => ?_⟩
  have h1 := hint j ()
  have h2 := hm j ()
  simp only [hx, hy, hdom] at h1 h2
  refine (markov (fun ω => lfppDistOn_nonneg _ _ _ _ _) hp (by positivity) (by positivity) h1 h2).trans (le_of_eq ?_)
  congr 1
  rw [← hQeq, mul_div_assoc, ← Real.rpow_sub two_pos, Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul two_pos.le]
  congr 2
  simp only [charge]
  ring

end ThickPoints.Lc
