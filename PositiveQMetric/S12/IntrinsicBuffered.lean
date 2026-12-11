import PositiveQMetric.S12.IntrinsicCompact
import PositiveQMetric.S12.RationalPolycube

/-!
# Buffered prelimit reconstruction

SV-12.4, Proposition 12.11 and display (12.7), paper pp. 45–46,
text lines 2410–2446. Only the infimum over compactly contained rational
polycube buffers is identified with the actual intrinsic distance. No
individual raw retained coordinate is identified with an intrinsic metric.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- The actual prelimit internal coordinate in a countable rational buffer. -/
def bufferedIntrinsicCoordinate {d : ℕ} (Dn : ℕ → ExtMetric (Space d))
    (U : Set (Space d)) (p q : Space d) (V : BufferPolycube U p q) (n : ℕ) : ℝ≥0∞ :=
  (Dn n).internal V.1.openSet (⟨p, V.2.2.1⟩, ⟨q, V.2.2.2.1⟩)

/-- Compact lower extraction and open-neighborhood recovery identify both
buffered limits. This generic helper also applies to positive continuous
weightings, once their deterministic predecessors have been proved. -/
theorem intrinsic_eq_buffered_limits_of_recovery {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hforget : Continuous D.val)
    (hextract : CompactPathExtractionInput Dn D)
    (hrecovery : FinitePathRecoveryInput Dn D)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    D.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate Dn U _ _ V) atTop) ∧
    D.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate Dn U _ _ V) atTop) := by
  let x : U := ⟨HigherDimLFPP.ratPt p, hp⟩
  let y : U := ⟨HigherDimLFPP.ratPt q, hq⟩
  have hlower : D.internal U (x, y) ≤
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate Dn U _ _ V) atTop := by
    apply le_iInf
    intro V
    exact intrinsic_le_liminf_of_compact_buffer Dn D hextract V.1.isCompact_closure
      subset_closure V.2.2.2.2 ⟨_, V.2.2.1⟩ ⟨_, V.2.2.2.1⟩
  have horder :
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate Dn U _ _ V) atTop) ≤
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate Dn U _ _ V) atTop :=
    iInf_mono fun V => liminf_le_limsup
  have hupper :
      (⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate Dn U _ _ V) atTop) ≤ D.internal U (x, y) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hfinite
    have hstrict : D.internal U (x, y) < D.internal U (x, y) + ε :=
      ENNReal.lt_add_right hfinite.ne (by exact_mod_cast hε.ne')
    obtain ⟨P, a, b, hP, hPU, hPa, hPb, hlen⟩ :=
      D.exists_curve_of_internal_lt x y hstrict
    have hlenfin : D.len P a b < ⊤ :=
      hlen.trans (ENNReal.add_lt_top.mpr ⟨hfinite, by simp⟩)
    have hPc : ContinuousOn P (Icc a b) := hforget.comp_continuousOn hP.2
    have hK : IsCompact (P '' Icc a b) := isCompact_Icc.image_of_continuousOn hPc
    have hKc : IsConnected (P '' Icc a b) :=
      ⟨⟨P a, a, left_mem_Icc.mpr hP.1, rfl⟩, isPreconnected_Icc.image P hPc⟩
    obtain ⟨V, hVc, hPV, hVU⟩ := exists_rationalPolycube_of_isCompact_isConnected
      hK hKc hU (fun z hz => by obtain ⟨t, ht, rfl⟩ := hz; exact hPU ht)
    have hpV : HigherDimLFPP.ratPt p ∈ V.openSet := by
      rw [← show P a = HigherDimLFPP.ratPt p from hPa]
      exact hPV ⟨a, left_mem_Icc.mpr hP.1, rfl⟩
    have hqV : HigherDimLFPP.ratPt q ∈ V.openSet := by
      rw [← show P b = HigherDimLFPP.ratPt q from hPb]
      exact hPV ⟨b, right_mem_Icc.mpr hP.1, rfl⟩
    let B : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q) :=
      ⟨V, hVc, hpV, hqV, hVU⟩
    obtain ⟨Qn, hQ, _hQconv, hQlen, hQ0, hQ1⟩ := hrecovery P a b hP hlenfin
      V.openSet V.isOpen (fun t ht => hPV ⟨t, ht, rfl⟩)
    have hcost : ∀ n, bufferedIntrinsicCoordinate Dn U _ _ B n ≤ (Dn n).len (Qn n) a b := by
      intro n
      have hleft : Qn n a = HigherDimLFPP.ratPt p := (hQ0 p hPa n).trans hPa
      have hright : Qn n b = HigherDimLFPP.ratPt q := (hQ1 q hPb n).trans hPb
      simpa only [bufferedIntrinsicCoordinate, hleft, hright] using
        (Dn n).internal_le_len V.openSet (hQ n).1 (hQ n).2
    exact (iInf_le _ B).trans
      ((limsup_le_limsup (Eventually.of_forall hcost)).trans
        (hQlen.limsup_eq.le.trans hlen.le))
  exact ⟨le_antisymm hlower (horder.trans hupper),
    le_antisymm (hlower.trans horder) hupper⟩

/-- SV-12.4, (12.7): the buffered liminf formula, with its exact external
compact-extraction and recovery inputs. -/
theorem intrinsic_eq_iInf_liminf_buffer {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput D.toExtMetric)
    (hextract : CompactPathExtractionInput Dn D.toExtMetric)
    (hrecovery : FinitePathRecoveryInput Dn D.toExtMetric)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    D.toExtMetric.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        liminf (bufferedIntrinsicCoordinate Dn U _ _ V) atTop := by
  have hf : Continuous D.toExtMetric.val := D.continuous_val_of_bounded_balls fun x => by
    have h := hbounded x 1 (by simp)
    change Bornology.IsBounded {y : Space d | D.toExtMetric (x, y) ≤ 1} at h
    change Bornology.IsBounded {y : Space d | D.toExtMetric (y, x) ≤ 1}
    simpa only [D.toExtMetric.comm x] using h
  exact (intrinsic_eq_buffered_limits_of_recovery Dn D.toExtMetric hf hextract hrecovery hU p q hp hq).1

/-- SV-12.4, (12.7): the buffered limsup formula. -/
theorem intrinsic_eq_iInf_limsup_buffer {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput D.toExtMetric)
    (hextract : CompactPathExtractionInput Dn D.toExtMetric)
    (hrecovery : FinitePathRecoveryInput Dn D.toExtMetric)
    {U : Set (Space d)} (hU : IsOpen U) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ U) (hq : HigherDimLFPP.ratPt q ∈ U) :
    D.toExtMetric.internal U (⟨HigherDimLFPP.ratPt p, hp⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) =
      ⨅ V : BufferPolycube U (HigherDimLFPP.ratPt p) (HigherDimLFPP.ratPt q),
        limsup (bufferedIntrinsicCoordinate Dn U _ _ V) atTop := by
  have hf : Continuous D.toExtMetric.val := D.continuous_val_of_bounded_balls fun x => by
    have h := hbounded x 1 (by simp)
    change Bornology.IsBounded {y : Space d | D.toExtMetric (x, y) ≤ 1} at h
    change Bornology.IsBounded {y : Space d | D.toExtMetric (y, x) ≤ 1}
    simpa only [D.toExtMetric.comm x] using h
  exact (intrinsic_eq_buffered_limits_of_recovery Dn D.toExtMetric hf hextract hrecovery hU p q hp hq).2

end PositiveQMetric

#print axioms PositiveQMetric.intrinsic_eq_buffered_limits_of_recovery
#print axioms PositiveQMetric.intrinsic_eq_iInf_liminf_buffer
#print axioms PositiveQMetric.intrinsic_eq_iInf_limsup_buffer
