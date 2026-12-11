import PositiveQMetric.S08.FallbackLattice
import HigherDimLQGMetric.DGZ.Functionals

/-!
# SV-08.9, assembled: the smooth fallback core and its single-arm attachments

Proposition 8.2, proof, (8.4), paper text lines 1720–1735 (PDF p. 32): "Use the entire axis-aligned
lattice annulus of mesh `h` ... Every point of the middle band is within `Ch` of a vertex. Each old
crossing arm has mass at least `a e^{ξ I_N}`, while its short straight attachment costs at most
`C h e^{ξ S_N}` ... The entire lattice graph has at most `C h^{-d}` edges and total mass at most
`C h^{1-d} e^{ξ S_N}`."

`smoothFallback_core` packages the deterministic construction for one mesh `h` and one density `w`
bounded by `M_w` (`= e^{ξ S}`) on the closed lattice band and on the attachment cubes: the core is
the exact polygonal lattice annulus `fbLattice`, chosen before any arm; it is connected, lies in the
band, has mass at most `2d (2R+1)^d h M_w`, and *every* point `p` of the middle band is joined to a
point of the core by a straight segment inside `cbox p ((K+½)h)` of weighted cost at most
`M_w √d (K+½) h`. With `R ≤ C/h` this is (8.4); the relative bound `C 2^{-bL}` follows from
`fallback_attachment_le` with the arm lower bound `weighted_len_ge_of_subarc`.
-/

noncomputable section
open Set MeasureTheory HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- **SV-08.9** (deterministic smooth fallback, assembled). -/
theorem smoothFallback_core (hd : 2 ≤ d) (c : Space d) {h : ℝ} (hh : 0 < h)
    (lower upper anchor : Zd d) (inner : ℤ) (hinner : 1 ≤ inner)
    (hanchor : ∀ i, lower i ≤ anchor i ∧ anchor i ≤ upper i)
    (houter : ∀ i, inner ≤ |anchor i|) {z₀ : Zd d}
    (hz₀ : z₀ ∈ armAnnularGrid lower upper inner) (hne : z₀ ≠ anchor)
    (R : ℕ) (hR : ∀ i, -(R : ℤ) ≤ lower i ∧ upper i ≤ R) {K : ℝ} (hK : 0 ≤ K)
    (w : Space d → ℝ≥0∞) (Mw : ℝ≥0∞)
    (hwband : ∀ x : Space d, (∀ i, h * lower i ≤ x i - c i ∧ x i - c i ≤ h * upper i) →
      (∃ i, h * inner ≤ |x i - c i|) → w x ≤ Mw)
    (Mid : Set (Space d))
    (hMid : ∀ p ∈ Mid, (∀ i, (lower i : ℝ) - K ≤ (p i - c i) / h ∧ (p i - c i) / h ≤ upper i + K) ∧
      ∃ j, (inner : ℝ) + K + 1 / 2 ≤ |(p j - c j) / h|)
    (hwatt : ∀ p ∈ Mid, ∀ x ∈ cbox p ((K + 1 / 2) * h), w x ≤ Mw) :
    IsConnected (fbLattice c hh lower upper inner).trace ∧
    (∀ x ∈ (fbLattice c hh lower upper inner).trace,
      (∀ i, h * lower i ≤ x i - c i ∧ x i - c i ≤ h * upper i) ∧ ∃ i, h * inner ≤ |x i - c i|) ∧
    (fbLattice c hh lower upper inner).mass w ≤
      ((2 * d * (2 * R + 1) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal h * Mw ∧
    ∀ p ∈ Mid, ∃ v ∈ (fbLattice c hh lower upper inner).trace,
      segment ℝ p v ⊆ cbox p ((K + 1 / 2) * h) ∧
      (∫⁻ x in segment ℝ p v, w x ∂(Measure.hausdorffMeasure 1)) ≤
        Mw * ENNReal.ofReal (Real.sqrt d * ((K + 1 / 2) * h)) := by
  obtain ⟨hvert, hconn⟩ := fbLattice_connected c hh hd lower upper anchor inner hanchor houter
    hz₀ hne
  have hband : ∀ x ∈ (fbLattice c hh lower upper inner).trace,
      (∀ i, h * lower i ≤ x i - c i ∧ x i - c i ≤ h * upper i) ∧
        ∃ i, h * inner ≤ |x i - c i| := by
    intro x hx
    rw [fbLattice_trace] at hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨h1, h2, h12⟩ := mem_fbEdges.mp hp
    exact fbEdge_segment_band c hh hinner h1 h2 h12 hxp
  have hlu : ∀ i, lower i ≤ upper i := fun i => (hanchor i).1.trans (hanchor i).2
  refine ⟨hconn, hband, ?_, fun p hp => ?_⟩
  · refine (fbLattice_mass_le c hh lower upper inner w Mw
      (fun x hx => hwband x (hband x hx).1 (hband x hx).2)).trans ?_
    apply mul_le_mul' (mul_le_mul' _ le_rfl) le_rfl
    exact_mod_cast Nat.mul_le_mul_left _ (card_fbGrid_le lower upper inner R hR)
  · obtain ⟨hbox, hfar⟩ := hMid p hp
    obtain ⟨hmem, hnear, hseg⟩ := fbRound_mem_and_near c hh hK hlu hbox hfar
    refine ⟨_, hvert _ hmem, hseg, ?_⟩
    set v := fbPt c h (fbRound c h lower upper p)
    have hmeas : MeasurableSet (segment ℝ p v) :=
      (segment_isCompact' p v).isClosed.measurableSet
    calc (∫⁻ x in segment ℝ p v, w x ∂(Measure.hausdorffMeasure 1))
        ≤ ∫⁻ _x in segment ℝ p v, Mw ∂(Measure.hausdorffMeasure 1) :=
          setLIntegral_mono' hmeas fun x hx => hwatt p hp x (hseg hx)
      _ = Mw * edist p v := by
          rw [lintegral_const, Measure.restrict_apply_univ, hausdorffMeasure_segment]
      _ ≤ Mw * ENNReal.ofReal (Real.sqrt d * ((K + 1 / 2) * h)) := by
          apply mul_le_mul' le_rfl
          rw [edist_dist, dist_eq_norm]
          apply ENNReal.ofReal_le_ofReal
          apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
          intro i
          rw [abs_sub_comm]
          exact hnear i

end PositiveQMetric

#print axioms PositiveQMetric.smoothFallback_core
