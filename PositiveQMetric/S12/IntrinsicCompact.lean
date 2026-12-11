import PositiveQMetric.S12.Inputs
import PositiveQMetric.S12.IntrinsicPaths
import PositiveQMetric.S12.RationalPolycube

/-!
# Compact extraction for actual intrinsic distances

SV-12.2 and the lower buffered inequality in SV-12.4, Proposition 12.11,
(12.7), paper pp. 45–46, text lines 2410–2446. The limiting curve stays in
the closure of the buffer, which is contained in the larger open domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Compact extraction gives the lower intrinsic inequality in an enlarged
domain. No raw extracted coordinate is identified with the buffer's
actual intrinsic metric. -/
theorem intrinsic_le_liminf_of_compact_buffer {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hextract : CompactPathExtractionInput Dn D)
    {V K U : Set (Space d)} (hK : IsCompact K) (hVK : V ⊆ K) (hKU : K ⊆ U)
    (x y : V) :
    D.internal U (⟨x, hKU (hVK x.2)⟩, ⟨y, hKU (hVK y.2)⟩) ≤
      liminf (fun n => (Dn n).internal V (x, y)) atTop := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hLfin
  let L := liminf (fun n => (Dn n).internal V (x, y)) atTop
  let r : ℝ≥0∞ := L + ε
  have hrfin : r < ⊤ := ENNReal.add_lt_top.mpr ⟨hLfin, by simp⟩
  have hLr : L < r := ENNReal.lt_add_right hLfin.ne (by exact_mod_cast hε.ne')
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hLr)
  choose Pn hPn hPV hP0 hP1 hlen hlip using
    fun n => (Dn (φ n)).exists_lipschitz_curve_of_internal_lt x y hrfin (hφr n)
  obtain ⟨ψ, hψ, P, hP, hPK, hconv, hlenlim⟩ := hextract φ hφ K hK r.toNNReal Pn
    hPn (fun n t ht => hVK (hPV n ht)) hlip
  have hP0' : P 0 = (x : Space d) := by
    have he := hconv.tendsto_at (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    have hc : Tendsto (fun n => Pn (ψ n) 0) atTop (𝓝 (x : Space d)) := by
      simpa only [hP0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (x : Space d)) atTop (𝓝 x))
    exact tendsto_nhds_unique he hc
  have hP1' : P 1 = (y : Space d) := by
    have he := hconv.tendsto_at (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    have hc : Tendsto (fun n => Pn (ψ n) 1) atTop (𝓝 (y : Space d)) := by
      simpa only [hP1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (y : Space d)) atTop (𝓝 y))
    exact tendsto_nhds_unique he hc
  have hactual : D.internal U (⟨x, hKU (hVK x.2)⟩, ⟨y, hKU (hVK y.2)⟩) ≤ D.len P 0 1 := by
    simpa only [hP0', hP1'] using
      D.internal_le_len U hP (fun t ht => hKU (hPK ht))
  exact hactual.trans (hlenlim.trans
    (liminf_le_of_frequently_le (Frequently.of_forall fun n => (hlen (ψ n)).le)))

/-- SV-12.2: the retained finite rational coordinate gives an actual finite
connection in the closed cube, by compact path extraction. -/
theorem intrinsic_closedCube_lt_top {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hcoordinate : FiniteRationalCubeCoordinateInput Dn)
    (hextract : CompactPathExtractionInput Dn D)
    (c : RationalCube d) (p q : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ c.openSet)
    (hq : HigherDimLFPP.ratPt q ∈ c.openSet) :
    D.internal (closure c.openSet)
      (⟨HigherDimLFPP.ratPt p, subset_closure hp⟩,
       ⟨HigherDimLFPP.ratPt q, subset_closure hq⟩) < ⊤ := by
  obtain ⟨L, hL, hconv⟩ := hcoordinate c p q hp hq
  have h := intrinsic_le_liminf_of_compact_buffer Dn D hextract c.isCompact_closure
    subset_closure (Subset.rfl : closure c.openSet ⊆ closure c.openSet)
    ⟨HigherDimLFPP.ratPt p, hp⟩ ⟨HigherDimLFPP.ratPt q, hq⟩
  rw [hconv.liminf_eq] at h
  exact h.trans_lt hL

end PositiveQMetric

#print axioms PositiveQMetric.intrinsic_le_liminf_of_compact_buffer
#print axioms PositiveQMetric.intrinsic_closedCube_lt_top
