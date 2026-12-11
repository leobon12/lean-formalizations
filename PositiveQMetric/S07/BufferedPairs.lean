import PositiveQMetric.Prelim.E22BufferedFamily
import PositiveQMetric.Field.WhiteNoise
import HigherDimLFPP.Field.OscBlock
import HigherDimLFPP.Exist.Discretize
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
# The separated compact family used for short bridges

SV-07.15, Lemma 7.5/(7.7), paper text lines 1638–1646. Compact
endpoint sets and a fixed positive separation give one genuine buffered
family for the separated-distance application of (7.4).
-/

noncomputable section
open Set

namespace PositiveQMetric

theorem compact_separated_pair_family {d : ℕ} {V0 : Set (Space d)}
    (hcompact : IsCompact V0) (hinside : V0 ⊆ HigherDimLFPP.cube d)
    {s : ℝ} (hs : 0 < s) :
    ∃ Γ : E22BufferedFamily d
      {xy : Space d × Space d // xy.1 ∈ V0 ∧ xy.2 ∈ V0 ∧ s ≤ dist xy.1 xy.2},
      ∀ g, Γ.x g = g.1.1 ∧ Γ.y g = g.1.2 ∧ Γ.domain g = HigherDimLFPP.cube d := by
  let f : (Space d × Space d) × ℝ → Space d :=
    fun p => AffineMap.lineMap p.1.1 p.1.2 p.2
  let K := f '' ((V0 ×ˢ V0) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := ((hcompact.prod hcompact).prod isCompact_Icc).image (by fun_prop)
  have hKsub : K ⊆ HigherDimLFPP.cube d := by
    rintro z ⟨⟨⟨x, y⟩, t⟩, ⟨⟨hx, hy⟩, ht⟩, rfl⟩
    exact (HigherDimLFPP.convex_cube d).lineMap_mem (hinside hx) (hinside hy) ht
  obtain ⟨δ, hδ, hbuffer⟩ := hK.exists_cthickening_subset_open
    (HigherDimLFPP.isOpen_cube d) hKsub
  have hbound : ∀ z ∈ HigherDimLFPP.cube d, ‖z‖ ≤ 2 * Real.sqrt (d : ℝ) + 1 := by
    intro z hz
    have hzbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) 2 := by
      intro i
      simpa only [PiLp.zero_apply, sub_zero] using (hz i).le
    have hn := HigherDimLFPP.Osc.norm_sub_le_of_mem_box (by norm_num : (0 : ℝ) ≤ 2) hzbox
    simp only [sub_zero] at hn
    nlinarith
  let Γ : E22BufferedFamily d
      {xy : Space d × Space d // xy.1 ∈ V0 ∧ xy.2 ∈ V0 ∧ s ≤ dist xy.1 xy.2} :=
    { x := fun g => g.1.1
      y := fun g => g.1.2
      domain := fun _ => HigherDimLFPP.cube d
      isOpen := fun _ => HigherDimLFPP.isOpen_cube d
      R := 2 * Real.sqrt (d : ℝ) + 1
      R_pos := by positivity
      bounded := fun _ => hbound
      separation := s
      separation_pos := hs
      separated := fun g => by simpa only [dist_eq_norm'] using g.2.2.2
      clearance := δ
      clearance_pos := hδ
      segments := 1
      segments_pos := by omega
      vertex := fun g j => if j = 0 then g.1.1 else g.1.2
      start := fun _ => by simp
      finish := fun _ => by simp
      buffer := by
        intro g j hj t ht z hz
        have hj0 : j = 0 := by omega
        subst j
        simp only [ite_true, zero_add, one_ne_zero, ite_false] at hz
        apply hbuffer
        apply Metric.mem_cthickening_of_dist_le z
          (AffineMap.lineMap g.1.1 g.1.2 t) δ K
        · exact ⟨((g.1.1, g.1.2), t), ⟨⟨g.2.1, g.2.2.1⟩, ht⟩, rfl⟩
        · exact (Metric.mem_ball.mp hz).le }
  exact ⟨Γ, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The fixed radial family in SV-07.14 has a common one-unit buffer. -/
theorem radial_buffered_pair_family {d : ℕ} {L : ℝ} (hL : 4 < L) :
    ∃ Γ : E22BufferedFamily d {v : Space d // 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2},
      ∀ v, Γ.x v = 0 ∧ Γ.y v = v.1 ∧
        Γ.domain v = HigherDimLFPP.DGZ.obox 0 L := by
  have hL0 : 0 < L := by linarith
  let Γ : E22BufferedFamily d {v : Space d // 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 2} :=
    { x := fun _ => 0
      y := fun v => v.1
      domain := fun _ => HigherDimLFPP.DGZ.obox 0 L
      isOpen := fun _ => HigherDimLFPP.DGZ.isOpen_obox _ _
      R := L * Real.sqrt (d : ℝ) + 1
      R_pos := by positivity
      bounded := by
        intro _ z hz
        have hzbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) L := fun i => (hz i).le
        have hn := HigherDimLFPP.Osc.norm_sub_le_of_mem_box hL0.le hzbox
        simp only [sub_zero] at hn
        nlinarith
      separation := 1
      separation_pos := zero_lt_one
      separated := fun v => by simpa only [sub_zero] using v.2.1
      clearance := 1
      clearance_pos := zero_lt_one
      segments := 1
      segments_pos := by omega
      vertex := fun v j => if j = 0 then 0 else v.1
      start := fun _ => by simp
      finish := fun _ => by simp
      buffer := by
        intro v j hj t ht z hz
        have hj0 : j = 0 := by omega
        subst j
        simp only [ite_true, zero_add, one_ne_zero, ite_false,
          AffineMap.lineMap_apply_module', sub_zero, add_zero] at hz
        have htnorm : ‖t • (v.1 : Space d)‖ ≤ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v.1)).trans
            (by simpa using v.2.2)
        have hzdist : ‖z - t • (v.1 : Space d)‖ < 1 := by
          simpa only [Metric.mem_ball, dist_eq_norm] using hz
        have hnorm : ‖z‖ < 3 := by
          have hn := norm_add_le (z - t • v.1) (t • v.1)
          rw [sub_add_cancel] at hn
          linarith
        intro i
        have hi := (PiLp.norm_apply_le z i).trans_lt hnorm
        have h3L : (3 : ℝ) < L := by linarith
        simpa only [PiLp.zero_apply, sub_zero, Real.norm_eq_abs] using hi.trans h3L }
  exact ⟨Γ, fun _ => ⟨rfl, rfl, rfl⟩⟩

end PositiveQMetric
