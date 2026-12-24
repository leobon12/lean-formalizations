import AlmostSureLFPP.SkelD1

/-!
# Step D1, deterministic part: only countably many levels are bad

Let `F` be a length metric whose non-singular points form a separable set (`Sep`). A level `b` is bad on the outer side if some non-singular point `y` with `|y| = b` has an `F`-ball in `{|x| ≤ b}`. Then `b` is a local maximum value of `|·|` in the
separable space, and the set of local maximum values of any function on a separable space is countable. The same on the inner side with minima. Off these two countable sets the shell cost is continuous from outside (`tendsto_of_good`).

`up`, `lo` are the limits of the shell cost from outside and inside, written with rational levels, hence jointly measurable in the levels and the metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.Shr
open Skel
variable {d : ℕ}

/-- the non-singular points of `F` form a separable set -/
def Sep (F : ExtMetric (Space d)) : Prop := ∃ C : Set (Space d), C.Countable ∧ ∀ x ∈ nonsing F, ∀ e : ℝ≥0∞, 0 < e → ∃ c ∈ C, F (x, c) < e

/-- **Local maximum values are countable.** -/
theorem countable_max {F : ExtMetric (Space d)} (hF : Sep F) (g : Space d → ℝ) :
    {b : ℝ | ∃ y ∈ nonsing F, g y = b ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ w, F (y, w) < e → g w ≤ b}.Countable := by
  obtain ⟨C, hC, h⟩ := hF
  refine ((hC.prod (countable_univ (α := ℕ))).image fun p => sSup (g '' {w | F (p.1, w) < (p.2 : ℝ≥0∞)⁻¹})).mono ?_
  rintro b ⟨y, hy, rfl, e, he, hmax⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos he.ne').ne'
  obtain ⟨c, hc, hyc⟩ := h y hy (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine ⟨(c, n), ⟨hc, mem_univ _⟩, IsGreatest.csSup_eq ⟨⟨y, ?_, rfl⟩, ?_⟩⟩
  · change F (c, y) < _
    rwa [F.comm]
  · rintro _ ⟨w, hw, rfl⟩
    refine hmax w ((F.triangle y c w).trans_lt ((ENNReal.add_lt_add (hyc.trans hn) (lt_trans hw hn)).trans_eq (ENNReal.add_halves e)))

theorem countable_min {F : ExtMetric (Space d)} (hF : Sep F) (g : Space d → ℝ) :
    {b : ℝ | ∃ y ∈ nonsing F, g y = b ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ w, F (y, w) < e → b ≤ g w}.Countable := by
  refine ((countable_max hF fun x => -g x).image fun t => -t).mono ?_
  rintro b ⟨y, hy, rfl, e, he, h⟩
  exact ⟨-g y, ⟨y, hy, rfl, e, he, fun w hw => neg_le_neg (h w hw)⟩, neg_neg _⟩

/-- the levels which are bad on the outer or on the inner side -/
def badLev (F : ExtMetric (Space d)) : Set ℝ :=
  {b : ℝ | ∃ y ∈ nonsing F, ‖WithLp.ofLp y‖ = b ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ w, F (y, w) < e → ‖WithLp.ofLp w‖ ≤ b} ∪
  {b : ℝ | ∃ y ∈ nonsing F, ‖WithLp.ofLp y‖ = b ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ w, F (y, w) < e → b ≤ ‖WithLp.ofLp w‖}

theorem countable_badLev {F : ExtMetric (Space d)} (hF : Sep F) : (badLev F).Countable := (countable_max hF _).union (countable_min hF _)

/-- larger shells cost more -/
theorem cross_mono {D : LSCMetric (Space d)} (hL : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) {a b a' b' : ℝ} (ha : 0 < a) (hab : a < b) (h1 : a' ≤ a) (h2 : b ≤ b') :
    crossT D a b ≤ crossT D a' b' := by
  rcases h2.eq_or_lt with rfl | h2
  · exact crossT_anti _ h1
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => NonposCharge.Proofs.crossT_le_of_length hL hc ha hab (fun i => (hx i).trans h1) fun hy' => ?_
    have h3 := (NonposCharge.Proofs.mem_lsph_zero_iff (by linarith)).1 hy
    have h4 := (NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).1 hy'
    linarith

/-- the right limit of the shell cost, with rational levels -/
def up (D : Space d × Space d → ℝ≥0∞) (u v : ℝ) : ℝ≥0∞ := ⨅ p : ℚ, ⨅ q : ℚ, if (0 : ℝ) < p ∧ (p : ℝ) < u ∧ v < q then crossT D p q else ∞
/-- the left limit of the shell cost, with rational levels -/
def lo (D : Space d × Space d → ℝ≥0∞) (u v : ℝ) : ℝ≥0∞ := ⨆ p : ℚ, ⨆ q : ℚ, if u < (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) < v then crossT D p q else 0

theorem lo_eq (hd : 0 < d) {D : LSCMetric (Space d)} (hL : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) {a b : ℝ} (ha : 0 < a) (hab : a < b) : lo D a b = crossT D a b := by
  refine le_antisymm (iSup₂_le fun p q => ?_) ?_
  · split_ifs with h
    · exact cross_mono hL hc (ha.trans h.1) h.2.1 h.1.le h.2.2.le
    · exact bot_le
  · refine le_of_tendsto (tendsto_crossT_inner hd hL hc ha hab) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (b - a) / 2 by linarith)] with δ hδ
    obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show a < a + δ by linarith [hδ.1])
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show b - δ < b by linarith [hδ.1])
    have h : a < (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) < b := ⟨hp, by linarith [hδ.2], hq'⟩
    refine (cross_mono hL hc (by linarith [hδ.1]) (by linarith [hδ.2]) hp'.le hq.le).trans (le_trans ?_ (le_iSup₂ p q))
    rw [ite_eq_left h]

/-- the levels `a < b` are good for `D`: the conclusion of D1 -/
def Good (D : Space d × Space d → ℝ≥0∞) (a b : ℝ) : Prop := Tendsto (fun δ => crossT D (a - δ) (b + δ)) (𝓝[>] 0) (𝓝 (crossT D a b))

theorem good_iff {D : LSCMetric (Space d)} (hL : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) {a b : ℝ} (ha : 0 < a) (hab : a < b) : Good D a b ↔ up D a b ≤ crossT D a b := by
  constructor
  · intro h
    refine ge_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with δ hδ
    obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show a - δ < a by linarith [hδ.1])
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show b < b + δ by linarith [hδ.1])
    have h : (0 : ℝ) < p ∧ (p : ℝ) < a ∧ b < q := ⟨by linarith [hδ.2], hp', hq⟩
    refine (iInf₂_le p q).trans ?_
    rw [ite_eq_left h]
    exact cross_mono hL hc h.1 (by linarith) hp.le hq'.le
  · intro h
    refine tendsto_order.2 ⟨fun c hcc => ?_, fun c hcc => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ : 0 < δ := hδ
      exact hcc.trans_le (cross_mono hL hc ha hab (by linarith) (by linarith))
    · have h1 := h.trans_lt hcc
      simp only [up, iInf_lt_iff] at h1
      obtain ⟨p, q, h2⟩ := h1
      split_ifs at h2 with h3
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (a - p) (q - b) from lt_min (by linarith [h3.2.1]) (by linarith [h3.2.2]))] with δ hδ
        have h4 := lt_min_iff.1 hδ.2
        exact (cross_mono hL hc (by linarith) (by linarith [hδ.1]) (by linarith) (by linarith)).trans_lt h2
      · exact absurd h2 not_top_lt

/-- **Off the countable set the levels are good.** -/
theorem good_of_notMem (hd : 0 < d) {D : LSCMetric (Space d)} (hL : D.toExtMetric.IsLength) (hc : Continuous D.toExtMetric.val) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h1 : a ∉ badLev D.toExtMetric) (h2 : b ∉ badLev D.toExtMetric) : Good D a b := by
  refine (good_iff hL hc ha hab).2 ?_
  obtain ⟨x, hx, y, hy, he⟩ := exists_setDist_eq D.lowerSemicontinuous (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) b) (cbox_nonempty ha.le) (lsph_nonempty hd (ha.trans hab).le)
  have he : crossT D a b = D (x, y) := he
  rw [he]
  rcases eq_or_ne (D (x, y)) ∞ with h | hfin
  · rw [h]; exact le_top
  have hnx := (NonposCharge.Proofs.mem_cbox_zero_iff ha.le).1 hx
  have hny := (NonposCharge.Proofs.mem_lsph_zero_iff (ha.trans hab)).1 hy
  have hne : y ≠ x := fun h => by rw [h] at hny; linarith
  have hxs : x ∈ nonsing D.toExtMetric := mem_nonsing_iff.2 ⟨y, hne, hfin.lt_top⟩
  have hys : y ∈ nonsing D.toExtMetric := mem_nonsing_iff.2 ⟨x, hne.symm, by rw [D.toExtMetric.comm]; exact hfin.lt_top⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hε).ne'
  -- a point inside the open cube close to `x`
  obtain ⟨x', hx', hx'a⟩ : ∃ x', D.toExtMetric (x, x') < ε / 2 ∧ ‖WithLp.ofLp x'‖ < a := by
    by_contra! hno
    have hxa : ‖WithLp.ofLp x‖ = a := le_antisymm hnx (hno x (by rw [D.toExtMetric.self]; exact hε2))
    exact h1 (Or.inr ⟨x, hxs, hxa, _, hε2, hno⟩)
  obtain ⟨y', hy', hy'b⟩ : ∃ y', D.toExtMetric (y, y') < ε / 2 ∧ b < ‖WithLp.ofLp y'‖ := by
    by_contra! hno
    exact h2 (Or.inl ⟨y, hys, hny, _, hε2, hno⟩)
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (max_lt hx'a ha)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hy'b
  have hpq := max_lt_iff.1 hp
  refine (iInf₂_le p q).trans ?_
  rw [ite_eq_left ⟨hpq.2, hp', hq⟩]
  have h3 : crossT D p q ≤ D.toExtMetric (x', y') := NonposCharge.Proofs.crossT_le_of_length hL hc hpq.2 (by linarith) ((NonposCharge.Proofs.mem_cbox_zero_iff hpq.2.le).2 hpq.1.le)
    fun h => not_le.2 hq' ((NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).1 h)
  refine h3.trans ?_
  calc D.toExtMetric (x', y') ≤ D.toExtMetric (x', x) + (D.toExtMetric (x, y) + D.toExtMetric (y, y')) := (D.toExtMetric.triangle x' x y').trans (add_le_add_right (D.toExtMetric.triangle x y y') _)
    _ ≤ ε / 2 + (D.toExtMetric (x, y) + ε / 2) := by rw [D.toExtMetric.comm x' x]; gcongr
    _ = D (x, y) + ε := by rw [add_left_comm, ENNReal.add_halves]; rfl

/-! ### Measurability -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {D : Ω → LSCMetric (Space d)}

theorem measurable_up (hD : ∀ a b : ℝ, Measurable fun ω => crossT (D ω) a b) (a b : ℝ) : Measurable fun x : ℝ × Ω => up (D x.2) (x.1 * a) (x.1 * b) := by
  refine Measurable.iInf fun p => Measurable.iInf fun q => Measurable.ite ?_ ((hD p q).comp measurable_snd) measurable_const
  exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const (measurable_fst.mul_const a)).inter (measurableSet_lt (measurable_fst.mul_const b) measurable_const))

theorem measurable_lo (hD : ∀ a b : ℝ, Measurable fun ω => crossT (D ω) a b) (a b : ℝ) : Measurable fun x : ℝ × Ω => lo (D x.2) (x.1 * a) (x.1 * b) := by
  refine Measurable.iSup fun p => Measurable.iSup fun q => Measurable.ite ?_ ((hD p q).comp measurable_snd) measurable_const
  exact (measurableSet_lt (measurable_fst.mul_const a) measurable_const).inter ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_fst.mul_const b)))

end

end AlmostSureLFPP.Shr
