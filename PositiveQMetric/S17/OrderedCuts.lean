import PositiveQMetric.S17.WallCrossing
import PositiveQMetric.S17.PathTests
import PositiveQMetric.S16.OrderedCuts
import PositiveQMetric.S16.Insertion
import PositiveQMetric.S17.PathReversal

/-!
# SV-17.14: the order forced by the two cut coordinates

Definition 13.24(2) and Lemma 13.25, paper pp. 73–74, text lines
3880–3895 and 3948–3959. Both compatibility implications are retained.
The resulting contacts are ordered on the actual original parameter interval;
no embedding property of a recovered graph is used.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal

namespace PositiveQMetric.S17

/-- The two compatibility implications force a complete first-cut crossing
strictly before a complete second-cut crossing. Returns literal slab intervals
so that the compact wall tests can be applied to the corresponding subpaths. -/
theorem ordered_cut_traversals {u v : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hu : ContinuousOn u (Icc s t)) (hv : ContinuousOn v (Icc s t))
    (hus : u s = -1) (hvs : v s = -1) (_hut : u t = 1) (hvt : v t = 1)
    (huv : ∀ r ∈ Icc s t, u r < 1 → v r = -1)
    (hvu : ∀ r ∈ Icc s t, -1 < v r → u r = 1) :
    ∃ a0 a1 b0 b1 : ℝ,
      s ≤ a0 ∧ a0 ≤ a1 ∧ a1 < b0 ∧ b0 ≤ b1 ∧ b1 ≤ t ∧
      u a0 = -(1 / 2 : ℝ) ∧ u a1 = (1 / 2 : ℝ) ∧
      v b0 = -(1 / 2 : ℝ) ∧ v b1 = (1 / 2 : ℝ) ∧
      MapsTo u (Icc a0 a1) (Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) ∧
      MapsTo v (Icc b0 b1) (Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) := by
  obtain ⟨a0, a1, b0, b1, ha0, haa, hab, hbb, hb1,
    hua0, hua1, hvb0, hvb1, huint, hvint⟩ :=
    s16_exists_ordered_complete_cut_traversals hst hu hv
      (fun r hr => ⟨huv r hr, hvu r hr⟩) ⟨hus, hvs⟩ ⟨_hut, hvt⟩
  exact ⟨a0, a1, b0, b1, ha0, haa.le, hab, hbb.le, hb1,
    hua0, hua1, hvb0, hvb1, huint, hvint⟩

/-- SV-17.14, the analytic conclusion after the two actual chart contacts
and their explicit shortcut have been constructed. The original lower bound
is a subpath-length bound, so a compact constrained test suffices even when
the unconstrained two-point distance is smaller. -/
theorem active_of_actual_ordered_contact_cost {X : Type*}
    (D E : ExtMetric X) (w : X → ℝ) (U : Set X) (P Q : ℝ → X)
    {s t q0 q1 b c1 cprime lam lowerCost upperCost : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hPU : MapsTo P (Icc s t) U)
    (hlam : 0 < lam) (hlower : 0 < lowerCost)
    (hw : ∀ r ∈ Icc s t, lam ≤ w (P r))
    (hlo : ENNReal.ofReal lowerCost ≤ D.len P s t)
    (hthreshold : b < lam * lowerCost)
    (hcprime : 0 < cprime) (hc1 : cprime < c1)
    (hQ : E.IsCurve Q q0 q1) (hQU : MapsTo Q (Icc q0 q1) U)
    (hQ0 : Q q0 = P s) (hQ1 : Q q1 = P t)
    (hQcost : E.weightedLen w Q q0 q1 ≤ ENNReal.ofReal upperCost)
    (hreserve : upperCost < cprime * lam * lowerCost) :
    ActiveInterval D E w U b c1 P := by
  have hweighted : ENNReal.ofReal (lam * lowerCost) ≤ D.weightedLen w P s t := by
    rw [ENNReal.ofReal_mul hlam.le]
    exact (mul_le_mul' le_rfl hlo).trans
      (HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hst.le hw)
  have hb : ENNReal.ofReal b < D.weightedLen w P s t :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hlam hlower)).mpr hthreshold).trans_le hweighted
  have hshortcut : E.weightedDistOn w U (P s, P t) <
      ENNReal.ofReal c1 * D.weightedLen w P s t := by
    calc
      E.weightedDistOn w U (P s, P t) ≤ E.weightedLen w Q q0 q1 := by
        simpa only [hQ0, hQ1] using E.weightedDistOn_le_weightedLen w U hQ hQU
      _ ≤ ENNReal.ofReal upperCost := hQcost
      _ < ENNReal.ofReal (cprime * lam * lowerCost) :=
        (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos hcprime hlam) hlower)).mpr hreserve
      _ = ENNReal.ofReal cprime * ENNReal.ofReal (lam * lowerCost) := by
        rw [mul_assoc, ENNReal.ofReal_mul hcprime.le]
      _ ≤ ENNReal.ofReal c1 * D.weightedLen w P s t :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hc1.le) hweighted
  exact ⟨s, t, hs, hst, ht, hPU, hb, hshortcut⟩

/-- SV-17.14 with the actual two access paths and the marked upper route.
The original lower test is constrained to `K`, and containment of this very
original subinterval is an explicit premise. -/
theorem active_of_cut_access_paths {X : Type*}
    (D E : ExtMetric X) (w : X → ℝ) (U K : Set X) (P : ℝ → X)
    {s t b c1 cprime lam lowerCost B δ middleCost discount : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hP : D.IsCurve P s t) (hPU : MapsTo P (Icc s t) U)
    (hPK : MapsTo P (Icc s t) K)
    (hlam : 0 < lam) (hlower : 0 < lowerCost)
    (hw : ∀ r ∈ Icc s t, lam ≤ w (P r))
    (hlo : ENNReal.ofReal lowerCost ≤ D.internal K
      (⟨P s, hPK (left_mem_Icc.mpr hst.le)⟩,
       ⟨P t, hPK (right_mem_Icc.mpr hst.le)⟩))
    (hthreshold : b < lam * lowerCost)
    (hcprime : 0 < cprime) (hc1 : cprime < c1)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hmiddle : 0 ≤ middleCost)
    (hdiscount : 0 ≤ discount)
    {u v : X}
    (left : Path (E.pt (P s)) (E.pt u))
    (right : Path (E.pt (P t)) (E.pt v))
    (middle : Path (E.pt u) (E.pt v))
    (hleft : LQGMetric.MetricGeometry.pathLength left ≤ ENNReal.ofReal δ)
    (hright : LQGMetric.MetricGeometry.pathLength right ≤ ENNReal.ofReal δ)
    (hmid : LQGMetric.MetricGeometry.pathLength middle ≤ ENNReal.ofReal middleCost)
    (hwl : ∀ r, w (E.val (left r)) ≤ B)
    (hwr : ∀ r, w (E.val (right r)) ≤ B)
    (hwm : ∀ r, w (E.val (middle r)) ≤ discount)
    (hlU : ∀ r, E.val (left r) ∈ U)
    (hrU : ∀ r, E.val (right r) ∈ U)
    (hmU : ∀ r, E.val (middle r) ∈ U)
    (hreserve : 2 * B * δ + discount * middleCost < cprime * lam * lowerCost) :
    ActiveInterval D E w U b c1 P := by
  let ζ := (left.trans middle).trans right.symm
  let Q : ℝ → X := E.val ∘ ζ.extend
  have hQ : E.IsCurve Q 0 1 := ⟨zero_le_one, ζ.continuous_extend.continuousOn⟩
  have hQU : MapsTo Q (Icc 0 1) U := by
    intro r hr
    change E.val (ζ.extend r) ∈ U
    rw [Path.extend_apply ζ hr]
    have hz : ζ ⟨r, hr⟩ ∈ Set.range ζ := mem_range_self _
    dsimp [ζ] at hz
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hz
    rcases hz with (⟨z, hz⟩ | ⟨z, hz⟩) | ⟨z, hz⟩
    · rw [← hz]; exact hlU z
    · rw [← hz]; exact hmU z
    · rw [← hz]; exact hrU z
  have hcost (x y : X) (γ : Path (E.pt x) (E.pt y)) (M L : ℝ)
      (hM : 0 ≤ M)
      (hweight : ∀ r, w (E.val (γ r)) ≤ M)
      (hlen : LQGMetric.MetricGeometry.pathLength γ ≤ ENNReal.ofReal L) :
      HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) γ ≤ ENNReal.ofReal (M * L) := by
    calc
      _ ≤ ENNReal.ofReal M * LQGMetric.MetricGeometry.pathLength γ := by
        apply HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        intro r hr
        simpa only [Function.comp_apply, Path.extend_apply γ hr] using hweight ⟨r, hr⟩
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal L := mul_le_mul' le_rfl hlen
      _ = _ := (ENNReal.ofReal_mul hM).symm
  have hQcost : E.weightedLen w Q 0 1 ≤
      ENNReal.ofReal (2 * B * δ + discount * middleCost) := by
    change HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) ζ ≤ _
    calc
      _ = HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) left +
          HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) middle +
          HigherDimLQGMetric.pathWeightedLength (w ∘ E.val) right := by
        simp only [ζ, HigherDimLQGMetric.pathWeightedLength_trans,
          pathWeightedLength_symm]
      _ ≤ ENNReal.ofReal (B * δ) + ENNReal.ofReal (discount * middleCost) +
          ENNReal.ofReal (B * δ) := add_le_add
        (add_le_add (hcost _ _ left B δ hB hwl hleft)
          (hcost _ _ middle discount middleCost hdiscount hwm hmid))
        (hcost _ _ right B δ hB hwr hright)
      _ = _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hB hδ) (mul_nonneg hdiscount hmiddle),
          ← ENNReal.ofReal_add
            (add_nonneg (mul_nonneg hB hδ) (mul_nonneg hdiscount hmiddle)) (mul_nonneg hB hδ)]
        congr 1
        ring
  exact active_of_actual_ordered_contact_cost D E w U P Q hs hst ht hPU
    hlam hlower hw (hlo.trans (D.internal_le_len K hP hPK)) hthreshold hcprime hc1
    hQ hQU (by simp [Q, ζ]) (by simp [Q, ζ]) hQcost hreserve

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.ordered_cut_traversals
#print axioms PositiveQMetric.S17.active_of_actual_ordered_contact_cost

#print axioms PositiveQMetric.S17.active_of_cut_access_paths
