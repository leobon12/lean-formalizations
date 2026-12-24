import ChargeContinuity.SkelCDef
import ChargeContinuity.C3
import ChargeContinuity.SkelCTest

/-!
# `StC9`, part 1: weighted distances in a set; trimming to a punctured distance

* `wdist_tri`, `wdist_symm`, `wdist_anti`, `wdist_le_mul` (weight `≤ M` on `F`: weighted distance `≤ M ·` internal distance), `wdist_chain` (finite chains);
* `graph_dist`: two points of a competitor `G` have weighted distance `≤ 𝓜(G)`, coefficient `1`;
* `cutW w B`: the weight `w` outside `B`, `0` in `B`; `punD_le`: the punctured distance of `B̄(z,a')`, `B̄(z',a')` is at most the distance for the weight cut in the two small balls, between any two points of the balls.
  So no value of the weight near the centres is ever used, in particular not Lean's value of `C_X(z,z)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge (intDist)
open NonposCharge.Proofs (isCurve_continuousOn)
open ChargeContinuity.Skel (IsPath wlen wdist wdist_one wlen_one)
open ChargeContinuity.Skel.Sec3 (pathMeas Gr IsGr punD)
open scoped ENNReal

namespace ChargeContinuity.C9
variable {d : ℕ} {D : ExtMetric (Space d)} {w w' : Space d → ℝ} {F F' V : Set (Space d)} {P : ℝ → Space d} {u v : ℝ} {x y z z' : Space d}

theorem wlen_mono (h : IsPath D P u v) (hw : ∀ s ∈ Icc u v, w (P s) ≤ w' (P s)) : wlen D w P u v ≤ wlen D w' P u v := by
  rw [wlen, dite_eq_left h, wlen, dite_eq_left h]
  exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal (hw t (Ioc_subset_Icc_self ht))))

theorem wlen_le_mul {M : ℝ} (h : IsPath D P u v) (hw : ∀ s ∈ Icc u v, w (P s) ≤ M) : wlen D w P u v ≤ ENNReal.ofReal M * D.len P u v := by
  rw [wlen, dite_eq_left h]; exact NonposCharge.Proofs.Bind.arcIntegral_le h.curve h.finite hw

theorem wdist_le (h : IsPath D P u v) (hF : MapsTo P (Icc u v) F) (hx : P u = x) (hy : P v = y) : wdist D w F x y ≤ wlen D w P u v :=
  iInf₂_le_of_le P u <| iInf₂_le_of_le v h <| iInf₂_le_of_le hF hx <| iInf_le_of_le hy le_rfl

theorem wdist_anti (h : F ⊆ F') : wdist D w F' x y ≤ wdist D w F x y :=
  le_iInf₂ fun _ _ => le_iInf₂ fun _ hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => wdist_le hP (hm.mono_right h) h0 h1

theorem wdist_self (hx : x ∈ F) : wdist D w F x x = 0 := by
  refine le_antisymm ((wdist_le (w := w) (SkelC.isPath_pt D x) (fun _ _ => hx) rfl rfl).trans ?_) zero_le
  refine (wlen_le_mul (M := w x) (SkelC.isPath_pt D x) fun _ _ => le_rfl).trans ?_
  rw [SkelC.len_pt, mul_zero]

theorem wdist_tri (hD : Reg D) : wdist D w F x z ≤ wdist D w F x y + wdist D w F y z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have h1 : wdist D w F x y ≠ ∞ := (ENNReal.add_lt_top.1 hfin).1.ne
  have h2 : wdist D w F y z ≠ ∞ := (ENNReal.add_lt_top.1 hfin).2.ne
  have he : ((ε / 2 : NNReal) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨P, a, b, hP, hPF, hx, hy, hl⟩ := C3.exists_path_lt (ENNReal.lt_add_right h1 he)
  obtain ⟨Q, a', b', hQ, hQF, hy', hz, hl'⟩ := C3.exists_path_lt (ENNReal.lt_add_right h2 he)
  obtain ⟨R, e, e', hR, h3, h4, h5, h6⟩ := C3.exists_glue hD w hP hQ (hy.trans hy'.symm)
  have h7 := h6 univ MeasurableSet.univ
  rw [C3.pathMeas_univ hD hR, C3.pathMeas_univ hD hP, C3.pathMeas_univ hD hQ] at h7
  refine (wdist_le hR (fun r hr => ?_) (h3.trans hx) (h4.trans hz)).trans ?_
  · rcases h5 (mem_image_of_mem _ hr) with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
    · rw [← h]; exact hPF hs
    · rw [← h]; exact hQF hs
  · rw [h7]
    refine (add_le_add hl.le hl'.le).trans (le_of_eq ?_)
    rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

theorem wdist_symm_le (hD : Reg D) : wdist D w F y x ≤ wdist D w F x y := by
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  obtain ⟨R, e, e', hR, h2, h3, h4, h5⟩ := C3.exists_within hD w hP (x := y) (y := x) ⟨v, right_mem_Icc.2 hP.curve.1, h1⟩ ⟨u, left_mem_Icc.2 hP.curve.1, h0⟩
  have h6 := h5 univ MeasurableSet.univ
  rw [C3.pathMeas_univ hD hR, C3.pathMeas_univ hD hP] at h6
  refine (wdist_le hR (fun r hr => ?_) h2 h3).trans h6
  obtain ⟨s, hs, h⟩ := h4 (mem_image_of_mem _ hr)
  rw [← h]; exact hm hs

theorem wdist_symm (hD : Reg D) : wdist D w F x y = wdist D w F y x := le_antisymm (wdist_symm_le hD) (wdist_symm_le hD)

/-- a weight `≤ M` on `F` -/
theorem wdist_le_mul {M : ℝ} (hM : 0 < M) (hw : ∀ p ∈ F, w p ≤ M) : wdist D w F x y ≤ ENNReal.ofReal M * intDist D F x y := by
  have h0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
  rw [← wdist_one, ← ENNReal.div_le_iff' h0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm hx => le_iInf fun hy => ?_
  rw [ENNReal.div_le_iff' h0 ENNReal.ofReal_ne_top, wlen_one hP]
  exact (wdist_le hP hm hx hy).trans (wlen_le_mul hP fun s hs => hw _ (hm hs))

theorem wdist_chain (hD : Reg D) {q : ℕ → Space d} (hq : q 0 ∈ F) (n : ℕ) : wdist D w F (q 0) (q n) ≤ ∑ j ∈ Finset.range n, wdist D w F (q j) (q (j + 1)) := by
  induction n with
  | zero => rw [wdist_self hq]; exact zero_le
  | succ n ih => rw [Finset.sum_range_succ]; exact (wdist_tri hD).trans (add_le_add ih le_rfl)

/-- **Two points of a competitor**: weighted distance `≤ 𝓜(G)`. -/
theorem graph_dist (hD : Reg D) {G : Gr d} (hG : IsGr D V G) (hV : V ⊆ F) (hw : ∀ p ∈ V, w' p ≤ w p) (hx : x ∈ G.im) (hy : y ∈ G.im) : wdist D w' F x y ≤ G.mass D w univ := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  have hr : (C3.meetG G.P G.u G.v).Reachable i j := C3.forall_of_closed hG {k | (C3.meetG G.P G.u G.v).Reachable i k} ⟨i, SimpleGraph.Reachable.refl _⟩
    (fun k hk l h => SimpleGraph.Reachable.trans hk (C3.reachable_of_meet h)) j
  obtain ⟨S, e, e', h1, h2, h3, h4, h5⟩ := C3.exists_chain_path hD w hG.path hr hi hj
  have hS : MapsTo S (Icc e e') V := fun r hr => by
    obtain ⟨k, -, hk⟩ := h4 _ (mem_image_of_mem _ hr)
    exact hG.sub (mem_iUnion.2 ⟨k, hk⟩)
  refine (wdist_le h1 (hS.mono_right hV) h2 h3).trans ((wlen_mono h1 fun s hs => hw _ (hS hs)).trans ?_)
  rw [← C3.pathMeas_univ hD h1, C3.mass_apply]
  exact (h5 univ MeasurableSet.univ).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

open Classical in
/-- the weight `w` outside `B`, `0` in `B` -/
def cutW (w : Space d → ℝ) (B : Set (Space d)) (p : Space d) : ℝ := if p ∈ B then 0 else w p

theorem cutW_out {B : Set (Space d)} {p : Space d} (h : p ∉ B) : cutW w B p = w p := by classical exact ite_eq_right h
theorem cutW_le {B : Set (Space d)} {p : Space d} {M : ℝ} (hM : 0 ≤ M) (h : p ∉ B → w p ≤ M) : cutW w B p ≤ M := by
  classical
  unfold cutW; split_ifs with h1
  exacts [hM, h h1]

/-- **Trimming.** From the last visit to `B̄(z,a')` before the first visit to `B̄(z',a')`: this piece avoids the two open balls of half the radius. -/
theorem punD_le (hD : Reg D) {a' : ℝ} (ha : 0 < a') (hsep : 2 * a' < ‖z - z'‖) (hx : x ∈ Metric.closedBall z a') (hy : y ∈ Metric.closedBall z' a') :
    punD D w F z z' a' ≤ wdist D (cutW w (Metric.ball z (a' / 2) ∪ Metric.ball z' (a' / 2))) F x y := by
  set B := Metric.ball z (a' / 2) ∪ Metric.ball z' (a' / 2) with hB
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_
  have hc := isCurve_continuousOn hD hP.curve
  have hdis : Disjoint (Metric.closedBall z a') (Metric.closedBall z' a') := Metric.closedBall_disjoint_closedBall (by rw [dist_eq_norm]; linarith)
  obtain ⟨s, t, hs, hst, ht, -, hsA, h2, h3, h4, h5⟩ := A7.exists_trim hc Metric.isClosed_closedBall Metric.isClosed_closedBall hdis hP.curve.1 (h0 ▸ hx) (h1 ▸ hy)
  have hP' := A7.isPath_sub hP hs hst.le ht
  have h6 : dist (P s) z = a' := by rw [frontier_closedBall _ ha.ne'] at h4; exact h4
  have h7 : dist (P t) z' = a' := by rw [frontier_closedBall _ ha.ne'] at h5; exact h5
  have hsB : P s ∉ Metric.closedBall z' a' := h3 s ⟨le_rfl, hst⟩
  have htA : P t ∉ Metric.closedBall z a' := h2 t ⟨hst, le_rfl⟩
  have hout : ∀ r ∈ Icc s t, P r ∉ B := fun r hr hrB => by
    rcases hrB with h | h <;> rw [Metric.mem_ball] at h
    · rcases hr.1.eq_or_lt with h8 | h8
      · subst h8; linarith
      · exact h2 r ⟨h8, hr.2⟩ (Metric.mem_closedBall.2 (by linarith))
    · rcases hr.2.eq_or_lt with h8 | h8
      · subst h8; linarith
      · exact h3 r ⟨hr.1, h8⟩ (Metric.mem_closedBall.2 (by linarith))
  have hsub : wlen D (cutW w B) P s t ≤ wlen D (cutW w B) P u v := by
    rw [← C3.pathMeas_univ hD hP', ← C3.pathMeas_univ hD hP]; exact C3.pathMeas_sub_le hD hP hs hst.le ht MeasurableSet.univ
  refine le_trans ?_ hsub
  have hs' : P s ∈ Metric.closedBall z a' := Metric.mem_closedBall.2 h6.le
  have ht' : P t ∈ Metric.closedBall z' a' := Metric.mem_closedBall.2 h7.le
  refine iInf₂_le_of_le (P s) hs' <| iInf₂_le_of_le (P t) ht' ?_
  have hmap : MapsTo P (Icc s t) (F \ B) := fun r hr => ⟨hm ⟨hs.trans hr.1, hr.2.trans ht⟩, hout r hr⟩
  refine (wdist_le hP' hmap rfl rfl).trans ?_
  exact wlen_mono hP' fun r hr => (cutW_out (hout r hr)).ge

end ChargeContinuity.C9
