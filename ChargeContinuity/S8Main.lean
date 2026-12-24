import ChargeContinuity.S8Cross
import ChargeContinuity.S8Limit

/-!
# `StS8`, part 3: the limits are separating length metrics; `main`

`Glim_triangle` (N bands about the middle point), `Glim_sep`, `limMet` (the limit as an `LSCMetric`), `isLength` (compactness of near geodesics), `main : StS7 d → StS8 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence ChargeContinuity.Skel LQGMetric.MetricGeometry
open StrongConfluence.Tkt (IsArc)
open scoped ENNReal NNReal

namespace ChargeContinuity.S8
variable {d : ℕ} {S I : Set ℝ} {E : ℝ → LSCMetric (Space d)} {p C : ℝ} {w : ℕ → Space d → ℝ} {t : ℝ} {x y z : Space d}

theorem neBot (hSI : I ⊆ closure S) (ht : t ∈ I) : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hSI ht)

theorem Glim_self (hSI : I ⊆ closure S) (ht : t ∈ I) (x : Space d) : Glim E S t (x, x) = 0 := by
  have := neBot hSI ht
  refine le_antisymm (Glim_le fun η hη A hA => ?_) zero_le
  obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hA
  exact ⟨s, hs, (x, x), by simpa using hη, ((E s).toExtMetric.self x).le⟩

theorem Glim_comm_le (x y : Space d) : Glim E S t (x, y) ≤ Glim E S t (y, x) := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨b, h1, h2⟩ := exists_between hc
  refine lt_of_le_of_lt (Glim_le fun η hη A hA => ?_) h2
  obtain ⟨e, h3, h4, h5⟩ := ((fr_of_lt h1).and_eventually (prod_mem_prod hA (Metric.ball_mem_nhds (y, x) hη))).exists
  refine ⟨e.1, h4, (e.2.2, e.2.1), ?_, ((E e.1).toExtMetric.comm e.2.2 e.2.1).trans_le h3.le⟩
  have h6 := Metric.mem_ball.1 h5
  rw [Prod.dist_eq, max_lt_iff] at h6 ⊢
  exact ⟨h6.2, h6.1⟩

/-- the limit separates points -/
theorem Glim_sep [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (h0 : Glim E S t (x, y) = 0) : x = y := by
  by_contra hxy
  have ha : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  obtain ⟨m, hm, h1⟩ := sep h7 h (max ‖x‖ ‖y‖ + ‖x - y‖) (half_pos ha)
  have h2 : ∀ᶠ e : ℝ × Space d × Space d in fil S t (x, y), e.1 ∈ S ∧ dist e.2 (x, y) < ‖x - y‖ / 4 :=
    (tendsto_fst.eventually self_mem_nhdsWithin).and (tendsto_snd.eventually (Metric.ball_mem_nhds _ (by positivity)))
  obtain ⟨⟨s, x', y'⟩, h3, hs, h4⟩ := ((fr_of_lt (h0.trans_lt (ENNReal.ofReal_pos.2 hm))).and_eventually h2).exists
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h4
  obtain ⟨h4, h5⟩ := h4
  simp only at h3 h4 h5 hs
  refine absurd h3 (not_lt.2 (h1 s hs x' ?_ y' ?_ ?_))
  · linarith [norm_le_norm_add_norm_sub' x' x, le_max_left ‖x‖ ‖y‖]
  · linarith [norm_le_norm_add_norm_sub' y' y, le_max_right ‖x‖ ‖y‖]
  · have h6 : ‖x - y‖ ≤ ‖x' - x‖ + ‖x' - y'‖ + ‖y' - y‖ := by
      calc ‖x - y‖ = ‖-(x' - x) + (x' - y') + (y' - y)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg]))
    linarith

/-- near geodesics of a length metric, on `[0,L]` -/
theorem exists_arc {D : LSCMetric (Space d)} (hD : D.toExtMetric.IsLength) (hc : Curves D) {x y : Space d} {c : ℝ} (hxy : D (x, y) < ENNReal.ofReal c) :
    ∃ (P : ℝ → Space d) (L : ℝ), IsArc D.toExtMetric univ P L ∧ ContinuousOn P (Icc 0 L) ∧ P 0 = x ∧ P L = y ∧ L ≤ c := by
  have h1 : NonposCharge.intDist D.toExtMetric univ x y < ENNReal.ofReal c := by
    have := D.toExtMetric.internal_univ hD x y
    exact (show NonposCharge.intDist D.toExtMetric univ x y = D (x, y) from this).trans_lt hxy
  obtain ⟨P, L, hP, h2, h3, h4⟩ := Tkt.exists_arc_lt h1
  exact ⟨P, L, hP, hc P 0 L hP.isCurve (by rw [hP.len]; exact ENNReal.ofReal_ne_top), h2, h3, (ENNReal.ofReal_le_ofReal_iff' .. |>.1 h4.le).elim id fun h => h.trans (ENNReal.ofReal_pos.1 (pos_of_gt h4)).le⟩

/-- one step of the triangle inequality, with `N` bands -/
theorem triangle_step [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (hSI : I ⊆ closure S) (ht : t ∈ I) (hxy : x ≠ y) (hyz : y ≠ z) {a b : ℝ}
    (ha : Glim E S t (x, y) < ENNReal.ofReal a) (hb : Glim E S t (y, z) < ENNReal.ofReal b) {N : ℕ} (hN : 0 < N) :
    Glim E S t (x, z) ≤ ENNReal.ofReal ((a + b) * (1 + C / N)) := by
  have := neBot hSI ht
  have hx0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hz0 : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz.symm)
  have hC : 0 ≤ C := zero_le_one.trans h.one_le
  obtain ⟨Z, r, r1, r2, r3, r4, r5⟩ := exists_bands h y (div_pos (lt_min hx0 hz0) (by norm_num : (0 : ℝ) < 16))
  refine Glim_le fun η hη A hA => ?_
  have hη1 : 0 < min η (min ‖x - y‖ ‖z - y‖ / 2) := lt_min hη (half_pos (lt_min hx0 hz0))
  have hη' : 0 < min (min η (min ‖x - y‖ ‖z - y‖ / 2)) (r N) := lt_min hη1 (r1 N)
  obtain ⟨s, ⟨⟨x', y₁, u1, u2, u3⟩, ⟨y₂, z', v1, v2, v3⟩⟩, hsA, hsS⟩ := (((upper h7 h ht ha hη').and (upper h7 h ht hb hη')).and ((show ∀ᶠ s in 𝓝[S] t, s ∈ A from hA).and self_mem_nhdsWithin)).exists
  obtain ⟨P, L, hP, hcP, P0, P1, hL⟩ := exists_arc (h.length s hsS) (h.curves s hsS) u3
  obtain ⟨Q, M, hQ, hcQ, Q0, Q1, hM⟩ := exists_arc (h.length s hsS) (h.curves s hsS) v3
  simp only [lt_min_iff, dist_eq_norm] at u1 u2 v1 v2
  have key : ∀ q q' : Space d, ‖q' - q‖ < min ‖x - y‖ ‖z - y‖ / 2 → min ‖x - y‖ ‖z - y‖ ≤ ‖q - y‖ → 8 * r 0 ≤ ‖q' - y‖ := fun q q' h1 h2 => by
    have h3 : ‖q - y‖ ≤ ‖q' - y‖ + ‖q' - q‖ := by
      calc ‖q - y‖ = ‖(q' - y) - (q' - q)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  have h1 := join_paths hcP hcQ hP hQ hC r1 r2 r3 hN (fun i _ => r5 i s hsS) (by rw [P0]; exact key x x' u1.1.2 (min_le_left _ _)) (by rw [P1]; exact u2.2.le) (by rw [Q0]; exact v1.2.le)
    (by rw [Q1]; exact key z z' v2.1.2 (min_le_right _ _))
  rw [P0, Q1] at h1
  refine ⟨s, hsA, (x', z'), ?_, h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (add_le_add hL hM) (by positivity)))⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]; exact ⟨u1.1.1, v2.1.1⟩

theorem Glim_triangle [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (hSI : I ⊆ closure S) (ht : t ∈ I) (x y z : Space d) : Glim E S t (x, z) ≤ Glim E S t (x, y) + Glim E S t (y, z) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [Glim_self hSI ht, zero_add]
  rcases eq_or_ne y z with rfl | hyz
  · rw [Glim_self hSI ht, add_zero]
  by_cases h1 : Glim E S t (x, y) = ∞
  · rw [h1, top_add]; exact le_top
  by_cases h2 : Glim E S t (y, z) = ∞
  · rw [h2, add_top]; exact le_top
  -- `N → ∞`
  have h3 : ∀ a b : ℝ, Glim E S t (x, y) < ENNReal.ofReal a → Glim E S t (y, z) < ENNReal.ofReal b → Glim E S t (x, z) ≤ ENNReal.ofReal (a + b) := fun a b ha hb => by
    have h4 : Tendsto (fun N : ℕ => ENNReal.ofReal ((a + b) * (1 + C / N))) atTop (𝓝 (ENNReal.ofReal ((a + b) * (1 + 0)))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C)))
    rw [add_zero, mul_one] at h4
    exact ge_of_tendsto h4 ((eventually_gt_atTop 0).mono fun N hN => triangle_step h7 h hSI ht hxy hyz ha hb hN)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have h4 : ∀ {g : ℝ≥0∞}, g ≠ ∞ → g < ENNReal.ofReal (g.toReal + ε / 2) := fun {g} hg => by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hg]
    exact ENNReal.lt_add_right hg (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (h3 _ _ (h4 h1) (h4 h2)).trans_eq ?_
  rw [show (Glim E S t (x, y)).toReal + ε / 2 + ((Glim E S t (y, z)).toReal + ε / 2) = (Glim E S t (x, y)).toReal + (Glim E S t (y, z)).toReal + ε by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2, ENNReal.ofReal_coe_nnreal]

/-- **the limit at `t ∈ I`**, a separating lsc extended metric -/
def limMet [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (hSI : I ⊆ closure S) (ht : t ∈ I) : LSCMetric (Space d) :=
  ⟨Glim E S t, ⟨Glim_self hSI ht, fun _ _ => Glim_sep h7 h, fun x y => le_antisymm (Glim_comm_le x y) (Glim_comm_le y x), Glim_triangle h7 h hSI ht⟩, Glim_lsc E S t⟩

theorem limMet_apply [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (hSI : I ⊆ closure S) (ht : t ∈ I) (q : Space d × Space d) : limMet h7 h hSI ht q = Glim E S t q := rfl

theorem limMet_converges [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (hSI : I ⊆ closure S) (ht : t ∈ I) {sn : ℕ → ℝ} (hS : ∀ n, sn n ∈ S) (hs : Tendsto sn atTop (𝓝 t)) :
    LscConverges (fun n => E (sn n)) (limMet h7 h hSI ht) :=
  ⟨fun _ _ _ _ hx hy => Glim_lower hS hs (hx.prodMk_nhds hy), recovery h7 h ht hS hs⟩

/-- convergence in the words of the library -/
theorem lscTendsto {Dn : ℕ → LSCMetric (Space d)} {D : LSCMetric (Space d)} (h : LscConverges Dn D) :
    SupercriticalLQGUniqueness.LSCTendsto (fun n p => ((Dn n).toExtMetric p : EReal)) (fun p => (D p : EReal)) :=
  (epigraphCriterion_iff_LSCTendsto (fun n => (Dn n).toEpigraph) D.toEpigraph).1 ((LSCMetric.tendsto_iff_epigraphCriterion _ _).1 ((ST.lscConverges_iff _ _).1 h))

/-- a map of `[0,1]` which is `c`-Lipschitz for `D` bounds the internal distance of its ends -/
theorem internal_le_of_lip (D : ExtMetric (Space d)) {Q : ℝ → Space d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, D (Q u, Q v) ≤ ENNReal.ofReal (c * |u - v|)) :
    internalEDist univ (D.pt (Q 0)) (D.pt (Q 1)) ≤ ENNReal.ofReal c := by
  have h1 : LipschitzOnWith (Real.toNNReal c) (D.pt ∘ Q) (Icc 0 1) := fun u hu v hv => by
    refine (h u hu v hv).trans_eq ?_
    rw [ENNReal.ofReal_mul hc, edist_dist, Real.dist_eq]; rfl
  refine (internalEDist_le_curveLength zero_le_one h1.continuousOn (mapsTo_univ _ _)).trans ?_
  have h2 := h1.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h2
  exact h2

/-- **the limit is a length metric** -/
theorem isLength [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (hSI : I ⊆ closure S) (ht : t ∈ I) : (limMet h7 h hSI ht).toExtMetric.IsLength := fun x y => by
  refine le_antisymm (le_of_forall_gt fun c' hc' => ?_) (show edist ((limMet h7 h hSI ht).toExtMetric.pt x) ((limMet h7 h hSI ht).toExtMetric.pt y) ≤ _ from edist_le_internalEDist univ _ _)
  -- real numbers `Glim < b < c < c'`
  obtain ⟨c, c1, c2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc'
  obtain ⟨b, b1, b2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 c1
  refine lt_of_le_of_lt ?_ c2
  have hbc : (b : ℝ) < c := by exact_mod_cast b2
  have hc0 : (0 : ℝ) < c := b.2.trans_lt hbc
  obtain ⟨sn, hS, hs⟩ := mem_closure_iff_seq_limit.1 (hSI ht)
  have hconv := limMet_converges h7 h hSI ht hS hs
  obtain ⟨xn, yn, r1, r2, r3⟩ := hconv.recovery x y
  obtain ⟨K, hK, hpath⟩ := path h7 h (max ‖x‖ ‖y‖ + 1) b.2 hbc
  have hx : ‖x‖ < max ‖x‖ ‖y‖ + 1 := by linarith [le_max_left ‖x‖ ‖y‖]
  have hy : ‖y‖ < max ‖x‖ ‖y‖ + 1 := by linarith [le_max_right ‖x‖ ‖y‖]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((r3.eventually (gt_mem_nhds b1)).and ((r1.norm.eventually (gt_mem_nhds hx)).and (r2.norm.eventually (gt_mem_nhds hy))))
  have hp : ∀ n, ∃ (P : ℝ → Space d) (L : ℝ), IsArc (E (sn (n + n₀))).toExtMetric K P L ∧ P 0 = xn (n + n₀) ∧ P L = yn (n + n₀) ∧ L ≤ c := fun n => by
    obtain ⟨m1, m2, m3⟩ := hn₀ (n + n₀) (by omega)
    exact hpath _ (hS _) _ m2.le _ m3.le (m1.le.trans_eq (ENNReal.ofReal_coe_nnreal).symm)
  choose P L hP P0 P1 hL using hp
  have hsc : ∀ n, ∀ u : Icc (0 : ℝ) 1, L n * u ∈ Icc 0 (L n) := fun n u => ⟨mul_nonneg (hP n).nonneg u.2.1, mul_le_of_le_one_right (hP n).nonneg u.2.2⟩
  let γ : ℕ → C(Icc (0 : ℝ) 1, Space d) := fun n => ⟨fun u => P n (L n * u), by
    have h1 : ContinuousOn (P n) (Icc 0 (L n)) := h.curves _ (hS _) (P n) 0 (L n) (hP n).isCurve (by rw [(hP n).len]; exact ENNReal.ofReal_ne_top)
    exact h1.comp_continuous (by fun_prop) (hsc n)⟩
  have hlim := lscTendsto (limMet_converges h7 h hSI ht (fun n => hS (n + n₀)) (hs.comp (tendsto_add_atTop_nat n₀)))
  obtain ⟨φ, hφ, Q, hQ, -, hQd⟩ := compact_prelimit_path_subsequence (limMet h7 h hSI ht) (fun n => (E (sn (n + n₀))).toExtMetric) hlim hK γ c (fun n u => (hP n).mapsTo (hsc n u)) fun n u v => by
    refine ((hP n).dist_le (hsc n u) (hsc n v)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hP n).nonneg]
    exact mul_le_mul_of_nonneg_right (hL n) (abs_nonneg _)
  have hshift : Tendsto (fun n => φ n + n₀) atTop atTop := (tendsto_add_atTop_nat n₀).comp hφ.tendsto_atTop
  have e0 : Q ⟨0, by simp⟩ = x := tendsto_nhds_unique (hQ.tendsto_at _) ((r1.comp hshift).congr fun n => by simp [γ, P0])
  have e1 : Q ⟨1, by simp⟩ = y := tendsto_nhds_unique (hQ.tendsto_at _) ((r2.comp hshift).congr fun n => by simp [γ, P1])
  have h1 := internal_le_of_lip (limMet h7 h hSI ht).toExtMetric (Q := fun u => Q (projIcc 0 1 zero_le_one u)) hc0.le fun u hu v hv => by
    rw [projIcc_of_mem _ hu, projIcc_of_mem _ hv]
    exact (hQd _ _).1.trans (hQd _ _).2
  rw [projIcc_of_mem _ (left_mem_Icc.2 zero_le_one), projIcc_of_mem _ (right_mem_Icc.2 zero_le_one), e0, e1, ENNReal.ofReal_coe_nnreal] at h1
  exact h1

/-- **`StS8`**, from `StS7` -/
theorem main (d : ℕ) [NeZero d] (h7 : StS7 d) : StS8 d := fun S I E p w C h hS hSI => by
  classical
  have key : ∀ t (ht : t ∈ I) (sn : ℕ → ℝ), (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (limMet h7 h hSI ht) := fun t ht sn h1 h2 => limMet_converges h7 h hSI ht h1 h2
  refine ⟨fun t => if ht : t ∈ I then limMet h7 h hSI ht else E t, fun s hs => ?_, fun t ht sn h1 h2 => ?_, fun t ht => ?_⟩
  · simp only [dite_eq_left (hS hs)]
    exact tendsto_nhds_unique ((ST.lscConverges_iff _ _).1 (key s (hS hs) (fun _ => s) (fun _ => hs) tendsto_const_nhds)) tendsto_const_nhds
  · simp only [dite_eq_left ht]; exact key t ht sn h1 h2
  · simp only [dite_eq_left ht]; exact isLength h7 h hSI ht

end ChargeContinuity.S8
