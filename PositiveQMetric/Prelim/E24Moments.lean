import HigherDimLFPP.Field.OscBlock

/-! The uniform one-buffer mean bound in Lemma 2.9, proved by the existing
dimension-general Gaussian chaining theorem. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace HigherDimLFPP

namespace PositiveQMetric

/-- Uniform integrability and mean of a continuous centered Gaussian
increment field on a fixed coordinate buffer. The sole quantitative input is
its second-moment increment bound, which the actual coarse kernels supply. -/
theorem e24_gaussian_buffer_mean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Rd d → Ω → ℝ)
    (hY : IsGaussianProcess Y P) (h0 : ∀ z, ∫ ω, Y z ω ∂P = 0)
    (hc : ∀ ω, Continuous (fun z => Y z ω)) (hz : ∀ ω, Y 0 ω = 0)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hinc : ∀ z w, ∫ ω, (Y z ω-Y w ω)^2 ∂P ≤ L * ‖z-w‖^2) :
    Integrable (fun ω => ⨆ z : Osc.box (0 : Rd d) R, |Y z ω|) P ∧
      ∫ ω, (⨆ z : Osc.box (0 : Rd d) R, |Y z ω|) ∂P ≤
        2 * Osc.blockConst d L (Real.sqrt d * R) := by
  let U := Osc.box (0 : Rd d) R
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Osc.isCompact_box _ _)
  have hu0 : (0 : Rd d) ∈ U := by intro i; simpa using hR
  have : Nonempty U := ⟨⟨0, hu0⟩⟩
  let D := Osc.blockConst d L (Real.sqrt d * R)
  have hcU (ω : Ω) : Continuous (fun z : U => Y z ω) :=
    (hc ω).comp continuous_subtype_val
  have hn (z : U) : ‖(z : Rd d)‖ ≤ Real.sqrt d * R := by
    simpa only [sub_zero] using Osc.norm_sub_le_of_mem_box hR z.2
  have hd (z w : U) : ‖(z : Rd d)-w‖ ≤ 2 * (Real.sqrt d * R) :=
    (norm_sub_le _ _).trans (by linarith [hn z, hn w])
  have hfin (Z : Rd d → Ω → ℝ) (hZ : IsGaussianProcess Z P)
      (hZ0 : ∀ z, ∫ ω, Z z ω ∂P = 0)
      (hZi : ∀ z w, ∫ ω, (Z z ω-Z w ω)^2 ∂P ≤ L * ‖z-w‖^2)
      (n : ℕ) (t : Fin (n+1) → U) : ∫ ω, (⨆ i, Z (t i) ω) ∂P ≤ D := by
    have h := LQGMetric.SupTail.integral_iSup_family_le hZ hZ0 (Nat.succ_pos n)
      (fun i => (t i : Rd d)) WithLp.ofLp
      (L := Real.sqrt (2 * (Real.sqrt d * R) * L * Real.sqrt d))
      (a := 2 * (Real.sqrt d * R)) (Real.sqrt_nonneg _)
      (fun i j => (Osc.norm_ofLp_sub_le _ _).trans (hd _ _))
      (fun i j => (hZi _ _).trans ?_)
    · have hid := Osc.chain_identity (d := d) hL
        (by positivity : 0 ≤ Real.sqrt d * R) (by norm_num : (0:ℝ)<1)
      simp only [div_one, mul_one] at hid
      exact h.trans_eq hid
    · simpa only [one_pow, div_one, mul_one] using
        Osc.incr_le_chain hL (r := Real.sqrt d * R) (a := 1) (by positivity) (by norm_num)
          (z := (t i : Rd d)) (w := (t j : Rd d)) (by simpa only [mul_one] using hd _ _)
  obtain ⟨hI, hm⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous
    (hY.comp_right (fun z : U => (z : Rd d))) hcU (hfin Y hY h0 hinc)
  have hneg : IsGaussianProcess (fun z ω => -Y z ω) P := LQGMetric.SupTail.isGaussianProcess_neg hY
  have hneg0 : ∀ z, ∫ ω, -Y z ω ∂P = 0 := by intro z; rw [integral_neg, h0, neg_zero]
  have hnegi : ∀ z w, ∫ ω, (-Y z ω- -Y w ω)^2 ∂P ≤ L * ‖z-w‖^2 := by
    intro z w
    convert hinc z w using 1
    congr 1
    funext ω
    ring
  obtain ⟨hI', hm'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous
    (hneg.comp_right (fun z : U => (z : Rd d))) (fun ω => (hcU ω).neg)
      (hfin _ hneg hneg0 hnegi)
  simp only [Function.comp_apply] at hm hm'
  have hb (ω : Ω) := (isCompact_range (hcU ω)).bddAbove
  have hb' (ω : Ω) := (isCompact_range (hcU ω).neg).bddAbove
  have hba (ω : Ω) := (isCompact_range (hcU ω).abs).bddAbove
  have he (ω : Ω) : (⨆ z : U, |Y z ω|) = max (⨆ z : U, Y z ω) (⨆ z : U, -Y z ω) := by
    apply le_antisymm
    · apply ciSup_le
      intro z
      rw [abs_eq_max_neg]
      exact max_le_max (le_ciSup (hb ω) z) (le_ciSup (hb' ω) z)
    · apply max_le
      · exact ciSup_le fun z => (le_abs_self _).trans (le_ciSup (hba ω) z)
      · exact ciSup_le fun z => (neg_le_abs _).trans (le_ciSup (hba ω) z)
  have hIa : Integrable (fun ω => ⨆ z : U, |Y z ω|) P := by
    simp_rw [he]
    exact hI.sup hI'
  refine ⟨hIa, ?_⟩
  have hbound (ω : Ω) : (⨆ z : U, |Y z ω|) ≤
      (⨆ z : U, Y z ω) + (⨆ z : U, -Y z ω) := by
    rw [he]
    have h1 : 0 ≤ ⨆ z : U, Y z ω := by
      simpa only [hz ω] using le_ciSup (hb ω) (⟨0, hu0⟩ : U)
    have h2 : 0 ≤ ⨆ z : U, -Y z ω := by
      have h := le_ciSup (hb' ω) (⟨0, hu0⟩ : U)
      change -Y 0 ω ≤ ⨆ z : U, -Y z ω at h
      simpa only [hz ω, neg_zero] using h
    exact max_le (by linarith) (by linarith)
  calc
    _ ≤ ∫ ω, (⨆ z : U, Y z ω) + (⨆ z : U, -Y z ω) ∂P := integral_mono hIa (hI.add hI') hbound
    _ = (∫ ω, (⨆ z : U, Y z ω) ∂P) + ∫ ω, (⨆ z : U, -Y z ω) ∂P := integral_add hI hI'
    _ ≤ 2 * D := by linarith

end PositiveQMetric
