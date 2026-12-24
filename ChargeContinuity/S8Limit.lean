import ChargeContinuity.SkelS
import ChargeContinuity.A6Defs

/-!
# `StS8`, part 2: the lower limit of the family and its convergence

`Glim E S t (x,y) = liminf E_s(x',y')` as `s → t` in `S`, `x' → x`, `y' → y`. It is lsc, and (L) holds along every `s_n → t` by definition. On the simultaneous event also (R) holds:
`upper`: if `Glim(x,y) < c` then for ALL `s ∈ S` near `t` there are `x'`, `y'` near `x`, `y` with `E_s(x',y') < c`. This is the place where the local limits `F_{j,t}` (`S4a`) and `StS7` are used: `F_{j,t} ≤ (1+ε) Glim`.
Then the facts on `E` which are used in the sequel, without weights: `sep`, `path` (paths in one compact set).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric StrongConfluence ChargeContinuity.Skel
open StrongConfluence.Tkt (IsArc)
open scoped ENNReal

namespace ChargeContinuity.S8
variable {d : ℕ} {S I : Set ℝ} {E : ℝ → LSCMetric (Space d)} {p C : ℝ} {w : ℕ → Space d → ℝ} {t : ℝ} {x y : Space d}

/-- the filter `s → t` in `S`, `x' → x`, `y' → y` -/
def fil (S : Set ℝ) (t : ℝ) (q : Space d × Space d) : Filter (ℝ × Space d × Space d) := 𝓝[S] t ×ˢ 𝓝 q

/-- the lower limit -/
def Glim (E : ℝ → LSCMetric (Space d)) (S : Set ℝ) (t : ℝ) (q : Space d × Space d) : ℝ≥0∞ := liminf (fun e : ℝ × Space d × Space d => E e.1 e.2) (fil S t q)

instance (S : Set ℝ) (t : ℝ) (q : Space d × Space d) : (fil S t q).IsCountablyGenerated := by unfold fil; infer_instance

theorem ev_of_lt {q : Space d × Space d} {c : ℝ≥0∞} (h : c < Glim E S t q) : ∀ᶠ e in fil S t q, c < E e.1 e.2 := eventually_lt_of_lt_liminf h

theorem fr_of_lt {q : Space d × Space d} {c : ℝ≥0∞} (h : Glim E S t q < c) : ∃ᶠ e in fil S t q, E e.1 e.2 < c := frequently_lt_of_liminf_lt (by isBoundedDefault) h

/-- the lower limit is at most `c` if values `≤ c` occur near `(x,y)` at parameters in `S` arbitrarily close to `t` -/
theorem Glim_le {q : Space d × Space d} {c : ℝ≥0∞} (h : ∀ η : ℝ, 0 < η → ∀ A ∈ 𝓝[S] t, ∃ s ∈ A, ∃ q', dist q' q < η ∧ E s q' ≤ c) : Glim E S t q ≤ c := by
  refine le_of_forall_lt fun c' hc' => ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (ev_of_lt hc')
  obtain ⟨η, hη, hB'⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨s, hs, q', hq', h1⟩ := h η hη A hA
  have h2 : c' < E s q' := hAB (show (s, q') ∈ A ×ˢ B from ⟨hs, hB' hq'⟩)
  exact h2.trans_le h1

theorem Glim_lsc (E : ℝ → LSCMetric (Space d)) (S : Set ℝ) (t : ℝ) : LowerSemicontinuous (Glim E S t) := fun q c hc => by
  obtain ⟨c', h1, h2⟩ := exists_between hc
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (ev_of_lt h2)
  filter_upwards [eventually_mem_nhds_iff.2 hB] with q' hq'
  exact h1.trans_le (le_liminf_of_le (by isBoundedDefault) ((show ∀ᶠ e in fil S t q', c' < E e.1 e.2 from mem_of_superset (prod_mem_prod hA hq') hAB).mono fun _ he => he.le))

/-- (L), along every sequence in `S` -/
theorem Glim_lower {q : Space d × Space d} {sn : ℕ → ℝ} {qn : ℕ → Space d × Space d} (hS : ∀ n, sn n ∈ S) (hs : Tendsto sn atTop (𝓝 t)) (hq : Tendsto qn atTop (𝓝 q)) :
    Glim E S t q ≤ liminf (fun n => E (sn n) (qn n)) atTop := by
  have h1 : Tendsto (fun n => (sn n, qn n)) atTop (fil S t q) := (tendsto_nhdsWithin_iff.2 ⟨hs, .of_forall hS⟩).prodMk hq
  exact le_of_forall_lt fun c hc => by
    obtain ⟨c', h2, h3⟩ := exists_between hc
    exact h2.trans_le (le_liminf_of_le (by isBoundedDefault) ((h1.eventually (ev_of_lt h3)).mono fun n hn => le_of_lt hn))

/-! ### What `StS7` gives on balls -/

theorem mem_Uj {ρ : ℝ} {j : ℕ} (hj : ρ ≤ j) (hx : ‖x‖ ≤ ρ) : x ∈ Uj d j := by
  rw [Uj, Metric.mem_ball, dist_zero_right]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- one index `j` for a ball and an `ε`: `E ≤ M^{(j)} ≤ (1+ε) E` on the ball, for all `s ∈ S` -/
theorem exists_index [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) :
    ∃ j : ℕ, (∀ x : Space d, ‖x‖ ≤ ρ → x ∈ Uj d j) ∧ ∀ s ∈ S, ∀ x : Space d, ‖x‖ ≤ ρ → ∀ y : Space d, ‖y‖ ≤ ρ →
      E s (x, y) ≤ wdist (E s).toExtMetric (w j) (Uj d j) x y ∧ wdist (E s).toExtMetric (w j) (Uj d j) x y ≤ ENNReal.ofReal (1 + ε) * E s (x, y) := by
  obtain ⟨J, hJ⟩ := h7 S I E p w C h ε ρ hε
  obtain ⟨j, hj⟩ := exists_nat_ge (max ρ J)
  exact ⟨j, fun x hx => mem_Uj ((le_max_left _ _).trans hj) hx, fun s hs x hx y hy =>
    hJ j (by exact_mod_cast (le_max_right _ _).trans hj) s hs x (by simpa using hx) y (by simpa using hy)⟩

/-- **(8.2) for the metrics themselves** -/
theorem sep [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (ρ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ S, ∀ x : Space d, ‖x‖ ≤ ρ → ∀ y : Space d, ‖y‖ ≤ ρ → a ≤ ‖x - y‖ → ENNReal.ofReal m ≤ E s (x, y) := by
  obtain ⟨j, hj, h1⟩ := exists_index h7 h one_pos ρ
  obtain ⟨m, hm, h2⟩ := h.sep j (Metric.closedBall 0 ρ) (isCompact_closedBall _ _) (fun x hx => hj x (by simpa using hx)) a ha
  refine ⟨m / 2, half_pos hm, fun s hs x hx y hy hxy => ?_⟩
  have h3 := (h2 s hs x (by simpa using hx) y (by simpa using hy) hxy).trans (h1 s hs x hx y hy).2
  rw [ENNReal.ofReal_div_of_pos two_pos]
  refine ENNReal.div_le_of_le_mul (h3.trans_eq ?_)
  rw [mul_comm]; norm_num

/-- **near geodesics in one compact set**, for all `s ∈ S` -/
theorem path [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (ρ : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hbc : b < c) :
    ∃ K : Set (Space d), IsCompact K ∧ ∀ s ∈ S, ∀ x : Space d, ‖x‖ ≤ ρ → ∀ y : Space d, ‖y‖ ≤ ρ → E s (x, y) ≤ ENNReal.ofReal b →
      ∃ (P : ℝ → Space d) (L : ℝ), IsArc (E s).toExtMetric K P L ∧ P 0 = x ∧ P L = y ∧ L ≤ c := by
  have hb1 : 0 < b + 1 := by linarith
  obtain ⟨j, hj, h1⟩ := exists_index h7 h (div_pos (sub_pos.2 hbc) hb1) ρ
  refine ⟨Metric.closedBall 0 (3 * (j + 1)), isCompact_closedBall _ _, fun s hs x hx y hy hE => ?_⟩
  have h2 : NonposCharge.intDist (E s).toExtMetric (Uj d j) x y < ENNReal.ofReal c := by
    refine ((A6.intDist_le_wdist (h.tpl j).weight.one_le x y).trans ((h1 s hs x hx y hy).2.trans (mul_le_mul_right hE _))).trans_lt ?_
    rw [← ENNReal.ofReal_mul (by have := div_pos (sub_pos.2 hbc) hb1; linarith)]
    refine (ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hbc)).2 ?_
    have h3 : b * ((c - b) / (b + 1)) < c - b := by
      rw [← mul_div_assoc, div_lt_iff₀ hb1]; nlinarith [sub_pos.2 hbc]
    linarith
  obtain ⟨P, L, hP, h3, h4, h5⟩ := Tkt.exists_arc_lt h2
  exact ⟨P, L, hP.mono Metric.ball_subset_closedBall, h3, h4, ((ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hbc)).1 h5).le⟩

/-- **(R), for all `s ∈ S` near `t`** -/
theorem upper [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (ht : t ∈ I) {c : ℝ≥0∞} (hc : Glim E S t (x, y) < c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[S] t, ∃ x' y', dist x' x < η ∧ dist y' y < η ∧ E s (x', y') < c := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  obtain ⟨c', hc1, hc2⟩ := exists_between hb2
  have hb0 : b ≠ ∞ := (hb2.trans_le le_top).ne
  -- `(1+ε) b ≤ c'`
  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (1 + ε) * b ≤ c' := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 + ε) * b) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 + 0) * b)) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun ε : ℝ => 1 + ε).continuousAt.tendsto)) (Or.inr hb0)
    rw [add_zero, ENNReal.ofReal_one, one_mul] at h1
    obtain ⟨ε, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hc1)).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2.le⟩
  obtain ⟨j, hj, h1⟩ := exists_index h7 h hε (max ‖x‖ ‖y‖ + 1)
  obtain ⟨F, hF⟩ := h.ext j
  have hx : ‖x‖ < max ‖x‖ ‖y‖ + 1 := by linarith [le_max_left ‖x‖ ‖y‖]
  have hy : ‖y‖ < max ‖x‖ ‖y‖ + 1 := by linarith [le_max_right ‖x‖ ‖y‖]
  have nx : ∀ {xn : ℕ → Space d}, Tendsto xn atTop (𝓝 x) → ∀ᶠ n in atTop, ‖xn n‖ ≤ max ‖x‖ ‖y‖ + 1 := fun hn => (hn.norm.eventually (gt_mem_nhds hx)).mono fun _ h => h.le
  have ny : ∀ {xn : ℕ → Space d}, Tendsto xn atTop (𝓝 y) → ∀ᶠ n in atTop, ‖xn n‖ ≤ max ‖x‖ ‖y‖ + 1 := fun hn => (hn.norm.eventually (gt_mem_nhds hy)).mono fun _ h => h.le
  -- `F ≤ (1+ε) Glim`
  have h2 : F t x y ≤ c' := by
    have hS : ∀ᶠ e : ℝ × Space d × Space d in fil S t (x, y), e.1 ∈ S := tendsto_fst.eventually self_mem_nhdsWithin
    obtain ⟨en, e1, e2⟩ := exists_seq_forall_of_frequently ((fr_of_lt hb1).and_eventually hS)
    have e3 : Tendsto (fun n => (en n).1) atTop (𝓝 t) := (tendsto_fst.comp e1).mono_right nhdsWithin_le_nhds
    have e4 : Tendsto (fun n => (en n).2) atTop (𝓝 (x, y)) := tendsto_snd.comp e1
    refine ((hF t ht _ (fun n => (e2 n).2) e3).lower x (hj x hx.le) y (hj y hy.le) _ _ e4.fst_nhds e4.snd_nhds).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [nx e4.fst_nhds, ny e4.snd_nhds] with n h3 h4
    exact (h1 _ (e2 n).2 _ h3 _ h4).2.trans ((mul_le_mul_right (e2 n).1.le _).trans hεb)
  by_contra hcon
  obtain ⟨sn, s1, s2⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin)
  obtain ⟨xn, yn, r1, r2, r3⟩ := (hF t ht sn (fun n => (s2 n).2) (s1.mono_right nhdsWithin_le_nhds)).recovery x (hj x hx.le) y (hj y hy.le)
  obtain ⟨n, m1, m2, m3, m4, m5⟩ := ((r3.eventually (gt_mem_nhds (h2.trans_lt hc2))).and ((nx r1).and ((ny r2).and ((r1.eventually (Metric.ball_mem_nhds x hη)).and (r2.eventually (Metric.ball_mem_nhds y hη)))))).exists
  exact (s2 n).1 ⟨xn n, yn n, m4, m5, (h1 _ (s2 n).2 _ m2 _ m3).1.trans_lt m1⟩

/-- **(R), along every sequence in `S`** -/
theorem recovery [NeZero d] (h7 : StS7 d) (h : SimEvent S I E p w C) (ht : t ∈ I) {sn : ℕ → ℝ} (hS : ∀ n, sn n ∈ S) (hs : Tendsto sn atTop (𝓝 t)) (x y : Space d) :
    ∃ xn yn : ℕ → Space d, Tendsto xn atTop (𝓝 x) ∧ Tendsto yn atTop (𝓝 y) ∧ Tendsto (fun n => E (sn n) (xn n, yn n)) atTop (𝓝 (Glim E S t (x, y))) := by
  set g := Glim E S t (x, y)
  let q : ℕ → Space d × Space d → ℝ≥0∞ := fun n e => max (edist e.1 x) (max (edist e.2 y) (E (sn n) e - g))
  have h1 : ∀ n, (⨅ e, q n e) ≠ ∞ := fun n => by
    refine ne_top_of_le_ne_top (?_ : q n (x, x) ≠ ∞) (iInf_le _ _)
    have : E (sn n) (x, x) = 0 := (E (sn n)).toExtMetric.self x
    simp only [q, this, edist_self, zero_tsub]; exact (max_lt ENNReal.zero_lt_top (max_lt (edist_lt_top _ _) ENNReal.zero_lt_top)).ne
  have h2 : ∀ n : ℕ, ∃ e, q n e < (⨅ e, q n e) + ENNReal.ofReal (1 / (n + 1)) := fun n =>
    iInf_lt_iff.1 (ENNReal.lt_add_right (h1 n) (ENNReal.ofReal_pos.2 (by positivity)).ne')
  choose e he using h2
  have h3 : Tendsto (fun n => ⨅ e, q n e) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      obtain ⟨η, h4, h5⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      exact ⟨η, by exact_mod_cast h4, by simpa using h5.le⟩
    have h4 : ∀ᶠ s in 𝓝[S] t, ∃ x' y', dist x' x < η ∧ dist y' y < η ∧ E s (x', y') ≤ g + ε := by
      by_cases hg : g = ∞
      · filter_upwards with s
        exact ⟨x, y, by simpa, by simpa, by rw [hg, top_add]; exact le_top⟩
      · exact (upper h7 h ht (ENNReal.lt_add_right hg hε.ne') hη).mono fun s ⟨x', y', a, b, c⟩ => ⟨x', y', a, b, c.le⟩
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hs, .of_forall hS⟩).eventually h4] with n ⟨x', y', a, b, c⟩
    refine (iInf_le _ (x', y')).trans (max_le ?_ (max_le ?_ (tsub_le_iff_left.2 c)))
    · rw [edist_dist]; exact (ENNReal.ofReal_le_ofReal a.le).trans hηε
    · rw [edist_dist]; exact (ENNReal.ofReal_le_ofReal b.le).trans hηε
  have h4 : Tendsto (fun n => q n (e n)) atTop (𝓝 0) := by
    have h5 := h3.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero, add_zero] at h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) fun n => (he n).le
  have h5 : Tendsto (fun n => (e n).1) atTop (𝓝 x) := tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) fun n => le_max_left _ _)
  have h6 : Tendsto (fun n => (e n).2) atTop (𝓝 y) := tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) fun n => (le_max_left _ _).trans (le_max_right _ _))
  refine ⟨_, _, h5, h6, tendsto_of_le_liminf_of_limsup_le (Glim_lower hS hs (h5.prodMk_nhds h6)) ?_⟩
  have h7 : Tendsto (fun n => g + q n (e n)) atTop (𝓝 (g + 0)) := tendsto_const_nhds.add h4
  rw [add_zero] at h7
  rw [← h7.limsup_eq]
  exact limsup_le_limsup (.of_forall fun n => tsub_le_iff_left.1 ((le_max_right _ _).trans (le_max_right _ _)))

end ChargeContinuity.S8
