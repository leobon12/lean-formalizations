import ChargeContinuity.C4Pen
import ChargeContinuity.C3
import ChargeContinuity.A6Log

/-!
# `StC4`, part 2: the deterministic part

* `exists_path`: two points of a graph are joined by a path in the graph, of weighted length at most `𝓜(G)`.
* `join_weight`: joining with a weight which varies by a factor `c` at most.
* `exists_band`: one of `N` disjoint bands carries at most the part `1/N` of the mass.
* `det`: near a point `y₀` of the graph where the weight is almost constant, `N` disjoint good bands about `x` give `𝓜(G ∩ B̄(x,ρ)) ≤ (2c²q/N + 2δ + ζ)·objective`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge (intDist)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal NNReal

namespace ChargeContinuity.C4
variable {d : ℕ} {D : ExtMetric (Space d)} {w : Space d → ℝ} {V : Set (Space d)} {G : Gr d}

theorem exists_path (hD : Reg D) (w : Space d → ℝ) (hG : IsGr D V G) {p y : Space d} (hp : p ∈ G.im) (hy : y ∈ G.im) :
    ∃ (S : ℝ → Space d) (e e' : ℝ), IsPath D S e e' ∧ S e = p ∧ S e' = y ∧ MapsTo S (Icc e e') G.im ∧ wlen D w S e e' ≤ G.mass D w univ := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  have hij : (C3.meetG G.P G.u G.v).Reachable i j := C3.forall_of_closed hG {k | (C3.meetG G.P G.u G.v).Reachable i k} ⟨i, SimpleGraph.Reachable.refl _⟩ (fun k hk l hl => SimpleGraph.Reachable.trans hk (C3.reachable_of_meet hl)) j
  obtain ⟨S, e, e', h1, h2, h3, h4, h5⟩ := C3.exists_chain_path hD w hG.path hij hi hj
  refine ⟨S, e, e', h1, h2, h3, fun s hs => ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := h4 _ (mem_image_of_mem S hs)
    exact mem_iUnion.2 ⟨k, hk⟩
  · rw [← C3.pathMeas_univ hD h1, C3.mass_apply]
    exact (h5 univ MeasurableSet.univ).trans (Finset.sum_le_sum_of_subset fun _ _ => Finset.mem_univ _)

theorem wdist_le_mul {B : Set (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ y ∈ B, w y ≤ c) (x y : Space d) : wdist D w B x y ≤ ENNReal.ofReal c * intDist D B x y := by
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h1 : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← wdist_one, wdist, wdist]
  simp only [ENNReal.mul_iInf_of_ne h0 h1]
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm hx => le_iInf fun hy => ?_
  refine iInf₂_le_of_le P u <| iInf₂_le_of_le v hP <| iInf₂_le_of_le hm hx <| iInf_le_of_le hy ?_
  rw [wlen_one hP]
  exact A6.wlen_le hP fun t ht => h _ (hm ht)

/-- **Joining with a weight** which is within a factor `c` of `W` on the arms and in the buffer. -/
theorem join_weight {B : Set (Space d)} {P P' : ℝ → Space d} {u v u' v' W c q : ℝ} (hW : 0 < W) (hc : 0 < c) (hq : 0 ≤ q) (hP : IsPath D P u v) (hP' : IsPath D P' u' v') (hB : ∀ y ∈ B, w y ≤ c * W)
    (h1 : ∀ s ∈ Icc u v, W ≤ c * w (P s)) (h2 : ∀ s ∈ Icc u' v', W ≤ c * w (P' s)) (h : Join D B P u v P' u' v' (ENNReal.ofReal q * (D.len P u v + D.len P' u' v'))) :
    ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', wdist D w B (P s) (P' s') ≤ ENNReal.ofReal (c ^ 2 * q) * (wlen D w P u v + wlen D w P' u' v') := by
  obtain ⟨s, hs, s', hs', h⟩ := h
  refine ⟨s, hs, s', hs', (wdist_le_mul (mul_pos hc hW) hB _ _).trans ?_⟩
  have e : ENNReal.ofReal (c * W) * ENNReal.ofReal q = ENNReal.ofReal (c ^ 2 * q) * ENNReal.ofReal (W / c) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have k1 := A6.le_wlen (w := w) hP (c := W / c) fun s hs => (div_le_iff₀' hc).2 (h1 s hs)
  have k2 := A6.le_wlen (w := w) hP' (c := W / c) fun s hs => (div_le_iff₀' hc).2 (h2 s hs)
  calc _ ≤ ENNReal.ofReal (c * W) * (ENNReal.ofReal q * (D.len P u v + D.len P' u' v')) := by gcongr
    _ = ENNReal.ofReal (c ^ 2 * q) * (ENNReal.ofReal (W / c) * D.len P u v + ENNReal.ofReal (W / c) * D.len P' u' v') := by rw [← mul_assoc, e, mul_assoc, mul_add]
    _ ≤ _ := by gcongr

/-- **One of `N` disjoint sets carries at most `1/N` of the mass.** -/
theorem exists_band {μ : Measure (Space d)} {J : Finset ℤ} (hJ : J.Nonempty) {A : ℤ → Set (Space d)} (hA : ∀ j ∈ J, MeasurableSet (A j)) (hd : (J : Set ℤ).PairwiseDisjoint A) : ∃ j ∈ J, μ (A j) ≤ μ univ / J.card := by
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image (fun j => μ (A j)) hJ
  refine ⟨j, hj, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hJ.ne_empty)) (Or.inl (ENNReal.natCast_ne_top _)) |>.2 ?_⟩
  calc μ (A j) * J.card = ∑ i ∈ J, μ (A j) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ J, μ (A i) := Finset.sum_le_sum hmin
    _ = μ (⋃ i ∈ J, A i) := (measure_biUnion_finset hd hA).symm
    _ ≤ _ := measure_mono (subset_univ _)

/-- **The deterministic part.** `y₀` is a point of `G` in the ball, `J` the scales whose bands are good, `q₀` the relative joining cost, `cw` the variation of the weight near `y₀`. -/
theorem det [NeZero d] {Q : Par d} {x : St d} (hD : Reg (Q.E x)) (hw : ContinuousOn Q.w (V3 d)) (hpos : ∀ y ∈ V3 d, 0 < Q.w y) (hl : 0 ≤ Q.lam) (hG : IsGr (Q.E x) (V3 d) G) (hfin : Q.obj x G ≠ ∞)
    {o y₀ : Space d} {ρ κ₀ cw q₀ δ ζ : ℝ} (hy₀ : y₀ ∈ G.im) (hyo : ‖y₀ - o‖ ≤ ρ) (hcw : 0 < cw) (hq₀ : 0 ≤ q₀) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hcl : ∀ y, ‖y - y₀‖ ≤ κ₀ → y ∈ V3 d ∧ Q.w y ≤ cw * Q.w y₀ ∧ Q.w y₀ ≤ cw * Q.w y) {J : Finset ℤ} (hJ : J.Nonempty) {z : ℤ → Space d} {r : ℤ → ℝ}
    (hr : ∀ j ∈ J, 0 < r j ∧ ‖z j - o‖ ≤ r j / 4 ∧ ρ ≤ r j / 4 ∧ 4 * r j ≤ κ₀ ∧ Q.lam * (Q.m * (4 * d * (2 * r j) / msh Q.m)) ≤ δ) (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → 4 * r j ≤ r i)
    (hjoin : ∀ j ∈ J, ∀ (P : ℝ → Space d) (u v : ℝ) (P' : ℝ → Space d) (u' v' : ℝ), IsArm .round (Q.E x) (z j) (r j) 1 2 P u v → IsArm .round (Q.E x) (z j) (r j) 1 2 P' u' v' →
      Join (Q.E x) (oband .round (z j) (r j) (1 / 2) 3) P u v P' u' v' (ENNReal.ofReal q₀ * ((Q.E x).len P u v + (Q.E x).len P' u' v')))
    (hobj : Q.obj x G ≤ ENNReal.ofReal (1 + ζ) * Q.F x) (hleave : ∀ j ∈ J, ∃ y ∈ G.im, 2 * r j ≤ ‖y - z j‖) :
    G.mass (Q.E x) Q.w (Metric.closedBall o ρ) ≤ ENNReal.ofReal (2 * (cw ^ 2 * q₀) / J.card + 2 * δ + ζ) * Q.obj x G := by
  have hmb : ∀ j ∈ J, MeasurableSet (cband .round (z j) (r j) 1 2) := fun j _ =>
    ((isClosed_le continuous_const (A7.continuous_gau .round (z j))).inter (isClosed_le (A7.continuous_gau .round (z j)) continuous_const)).measurableSet
  have hdisj : ∀ i ∈ J, ∀ j ∈ J, i < j → Disjoint (cband .round (z i) (r i) 1 2) (cband .round (z j) (r j) 1 2) := fun i hi j hj hij => by
    refine disjoint_left.2 fun y hy hy' => ?_
    have h1 : r i * 1 ≤ ‖y - z i‖ := hy.1
    have h2 : ‖y - z j‖ ≤ r j * 2 := hy'.2
    have h3 := norm_sub_le_norm_sub_add_norm_sub y o (z i)
    have h4 := norm_sub_le_norm_sub_add_norm_sub y (z j) o
    rw [norm_sub_rev o] at h3
    linarith [(hr i hi).2.1, (hr j hj).2.1, (hr j hj).1, hsep i hi j hj hij]
  obtain ⟨j, hj, hband⟩ := exists_band (μ := G.mass (Q.E x) Q.w) hJ hmb fun i hi j hj hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj i hi j hj h
    · exact (hdisj j hj i hi h).symm
  obtain ⟨hr0, hzo, hρ, hκ, hloss⟩ := hr j hj
  have hnear : ∀ y, ‖y - z j‖ ≤ 3 * r j → ‖y - y₀‖ ≤ κ₀ := fun y hy => by
    have h3 := norm_sub_le_norm_sub_add_norm_sub y (z j) y₀
    have h4 := norm_sub_le_norm_sub_add_norm_sub (z j) o y₀
    rw [norm_sub_rev o] at h4
    linarith
  have hN : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have hy₀V := hG.sub hy₀
  have hbd : ∀ y ∈ cband .round (z j) (r j) 1 2, ‖y - y₀‖ ≤ κ₀ := fun y hy => hnear y (by have h1 : ‖y - z j‖ ≤ r j * 2 := hy.2; linarith)
  have hbo : ∀ y ∈ oband .round (z j) (r j) (1 / 2) 3, ‖y - y₀‖ ≤ κ₀ := fun y hy => hnear y (by have h1 : ‖y - z j‖ < r j * 3 := hy.2; linarith)
  refine bound_of_cut hfin hG hζ (div_nonneg (by positivity) hN.le) hδ hδ1 hobj fun ε hε => ?_
  obtain ⟨y₂, hy₂, hy₂'⟩ := hleave j hj
  have hy₀z : ‖y₀ - z j‖ < r j := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub y₀ o (z j)
    rw [norm_sub_rev o] at h3; linarith
  obtain ⟨G', k1, k2, -, k4⟩ := C3.cut_graph_inf (B := oband .round (z j) (r j) (1 / 2) 3) hD (hw.mono hG.sub) hG .round (z := z j) (r := r j) (a := 1) (b := 2) (by linarith)
    ⟨y₀, hy₀, by change ‖y₀ - z j‖ < r j * 1; linarith⟩ ⟨y₂, hy₂, by change r j * 2 ≤ ‖y₂ - z j‖; linarith⟩ (ENNReal.ofReal_ne_top (r := cw ^ 2 * q₀)) (fun P u v P' u' v' hP hP' _ _ =>
      join_weight (hpos _ hy₀V) hcw hq₀ hP.toIsPath hP'.toIsPath (fun y hy => (hcl y (hbo y hy)).2.1) (fun s hs => (hcl _ (hbd _ (hP.mapsTo hs))).2.2) (fun s hs => (hcl _ (hbd _ (hP'.mapsTo hs))).2.2) (hjoin j hj P u v P' u' v' hP hP'))
    (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨G', ⟨k1.path, k1.cont, k1.sub.trans (union_subset hG.sub fun y hy => (hcl y (hbo y hy)).1), k1.conn⟩, ?_, fun i => ?_⟩
  · have h5 : Metric.closedBall o ρ ⊆ {y | gau .round (y - z j) < r j * 1} := fun y hy => by
      have h6 : ‖y - o‖ ≤ ρ := by rw [← dist_eq_norm]; exact hy
      have h3 := norm_sub_le_norm_sub_add_norm_sub y o (z j)
      rw [norm_sub_rev o] at h3
      change ‖y - z j‖ < r j * 1; linarith
    refine ((add_le_add le_rfl (measure_mono h5)).trans k4).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
    calc _ ≤ 2 * ENNReal.ofReal (cw ^ 2 * q₀) * (Q.obj x G / J.card) := by gcongr; exact hband.trans (by gcongr; exact mass_le_obj)
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv]; ring
  · have h5 := pen_le_add Q.al Q.m Q.T i x.2 (A := G.im) (A' := G'.im) (z := z j) (ρ := 2 * r j) (by positivity) fun y hy hy' => k2 ⟨hy.1, by change r j * 2 ≤ ‖y - z j‖; linarith⟩
    have h6 := mul_le_mul_of_nonneg_left h5 hl
    rw [mul_add] at h6
    linarith

end ChargeContinuity.C4
