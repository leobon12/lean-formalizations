import ConformalDimension.Hull.MetricMeasurabilityEscape

/-!
# Inner and outer radii of hulls as Borel functions of `(D, x)` (packet PC5, item 1, part 3)

Blueprint C §C.5.1.1, consequences 3–4, for the escape-level hulls (ruling C9). On the standing set (proper length
metrics), with `e = e^D_x` continuous (E4) and the Borel escape level `escLevelM` of `MetricMeasurabilityEscape`:

* `a < in_x H°_ρ(x)` iff `a < 0` or there are rationals `r > a`, `ρ' < ρ` with `e_x ≤ ρ'` at every point of the
  dense sequence in `B(x, r)` (`lt_inRad_iff`): "⇒" by the maximum of `e_x` on a closed ball inside `H°_ρ(x)`,
  "⇐" by density and continuity of `e_x`;
* `out_x H•_ρ(x) < a` iff there are rationals `ρ'' > ρ`, `0 ≤ a' < a` with `|q − x| ≤ a'` for every point `q` of the
  dense sequence with `e_x(q) < ρ''` (`outRad_lt_iff`): "⇒" by the upper semicontinuity of `ρ ↦ out_x H•_ρ(x)`
  (PA-1), "⇐" because `H°_{ρ''}(x)` is open and contains `H•_ρ(x)`.

Hence `(D, x) ↦ in_x H°_ρ(x)` and `(D, x) ↦ out_x H•_ρ(x)`, set to `0` off the standing set, are Borel
(`measurable_inRadM`, `measurable_outRadM`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem measurableSet_standingSet_prod {β : Type*} [MeasurableSpace β] :
    MeasurableSet (standingSet d ×ˢ (univ : Set β)) :=
  measurableSet_standingSet.prod MeasurableSet.univ

/-- `(D, x) ↦ e^D_x(dseq k)` is Borel (value `0` off the proper metrics). -/
theorem measurable_escLevelM_dseq (k : ℕ) :
    Measurable fun q : ContMetric d × Rd d => escLevelM ((q.1, q.2, dseq d k) : ContMetric d × Rd d × Rd d) :=
  measurable_escLevelM.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- Points of an open set `U` all satisfy a closed condition `C` once the points of the dense sequence in `U` do. -/
theorem subset_of_dseq {U C : Set (Rd d)} (hU : IsOpen U) (hC : IsClosed C) (h : ∀ k, dseq d k ∈ U → dseq d k ∈ C) :
    U ⊆ C := by
  refine (denseRange_dseq.open_subset_closure_inter hU).trans (closure_minimal ?_ hC)
  rintro _ ⟨hU', k, rfl⟩
  exact h k hU'

/-! ### The inner radius `in_x H°_ρ(x)` -/

/-- The countable description of `{a < in_x H°_ρ(x)}` (exact on the standing set, `lt_inRad_iff`). -/
def inRadGt (ρ a : ℝ) : Set (ContMetric d × Rd d) :=
  {q | a < 0 ∨ ∃ r : ℚ, a < r ∧ ∃ ρ' : ℚ, (ρ' : ℝ) < ρ ∧ ∀ k : ℕ,
    (r : ℝ) ≤ ‖dseq d k - q.2‖ ∨ escLevelM ((q.1, q.2, dseq d k) : ContMetric d × Rd d × Rd d) ≤ ρ'}

theorem lt_inRad_iff (hd : 0 < d) (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space] (x : Rd d)
    (ρ a : ℝ) : a < inRad x (hullOpen D x ρ) ↔ ((D, x) : ContMetric d × Rd d) ∈ inRadGt ρ a := by
  have he : Continuous (escLevel D (cocompact (Rd d)) x) := continuous_escLevel hL (cocompact (Rd d)) x
  constructor
  · intro h
    rcases lt_or_ge a 0 with ha | ha
    · exact Or.inl ha
    right
    obtain ⟨r, har, hrin⟩ := exists_rat_btwn h
    have hr0 : (0 : ℝ) ≤ r := ha.trans har.le
    have hball : Metric.closedBall x r ⊆ hullOpen D x ρ :=
      (Metric.closedBall_subset_ball (show (r : ℝ) < (r + inRad x (hullOpen D x ρ)) / 2 by linarith)).trans
        (ball_subset_of_lt_inRad (by linarith))
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall x (r : ℝ)).exists_isMaxOn
      ⟨x, Metric.mem_closedBall_self hr0⟩ he.continuousOn
    have hz₀ρ : escLevel D (cocompact (Rd d)) x z₀ < ρ := hball hz₀
    obtain ⟨ρ', hρ'1, hρ'2⟩ := exists_rat_btwn hz₀ρ
    refine ⟨r, har, ρ', hρ'2, fun k => ?_⟩
    rcases le_or_gt (r : ℝ) ‖dseq d k - x‖ with hk | hk
    · exact Or.inl hk
    · right
      rw [escLevelM_eq]
      have hkb : dseq d k ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hk.le
      exact (hmax hkb).trans hρ'1.le
  · intro h
    rcases lt_or_ge a 0 with ha | ha
    · exact ha.trans_le (inRad_nonneg x _)
    rcases h with h | ⟨r, har, ρ', hρ', hk⟩
    · exact absurd h (not_lt.2 ha)
    have hr0 : (0 : ℝ) ≤ r := ha.trans har.le
    have hsub : Metric.ball x r ⊆ {z | escLevel D (cocompact (Rd d)) x z ≤ ρ'} := by
      refine subset_of_dseq Metric.isOpen_ball (isClosed_le he continuous_const) fun k hkb => ?_
      rw [Metric.mem_ball, dist_eq_norm] at hkb
      rcases hk k with hk' | hk'
      · exact absurd hkb (not_lt.2 hk')
      · rw [escLevelM_eq] at hk'; exact hk'
    obtain ⟨q, hq⟩ := exists_notMem_hullClosed hd (D := D) x ρ
    have hqH : q ∉ hullOpen D x ρ := fun h' => hq (hullOpen_subset_hullClosed x ρ h')
    refine har.trans_le (le_inRad hqH hr0 fun z hz => ?_)
    exact (show escLevel D (cocompact (Rd d)) x z ≤ ρ' from hsub hz).trans_lt hρ'

theorem measurableSet_inRadGt (ρ a : ℝ) : MeasurableSet (inRadGt (d := d) ρ a) := by
  have : inRadGt (d := d) ρ a = {_q | a < 0} ∪ ⋃ r : ℚ, ⋃ (_ : a < r), ⋃ ρ' : ℚ, ⋃ (_ : (ρ' : ℝ) < ρ), ⋂ k : ℕ,
      ({q : ContMetric d × Rd d | (r : ℝ) ≤ ‖dseq d k - q.2‖} ∪
        {q | escLevelM ((q.1, q.2, dseq d k) : ContMetric d × Rd d × Rd d) ≤ ρ'}) := by
    ext q
    simp only [inRadGt, mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter, exists_prop]
  rw [this]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun ρ' => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
      MeasurableSet.union ?_ ?_)
  · by_cases ha : a < 0 <;> simp [ha]
  · exact measurableSet_le measurable_const ((measurable_const.sub measurable_snd).norm)
  · exact measurableSet_le (measurable_escLevelM_dseq k) measurable_const

/-- The inner radius `in_x H°_ρ(x)` as a function of `(D, x)`, set to `0` off the standing set. -/
def inRadM (ρ : ℝ) (q : ContMetric d × Rd d) : ℝ :=
  (standingSet d ×ˢ (univ : Set (Rd d))).indicator
    (fun q : ContMetric d × Rd d => inRad q.2 (hullOpen q.1 q.2 ρ)) q

theorem inRadM_eq {D : ContMetric d} (hD : D ∈ standingSet d) (ρ : ℝ) (x : Rd d) :
    inRadM ρ ((D, x) : ContMetric d × Rd d) = inRad x (hullOpen D x ρ) :=
  Set.indicator_of_mem (show ((D, x) : ContMetric d × Rd d) ∈ standingSet d ×ˢ univ from ⟨hD, trivial⟩) _

/-- **`(D, x) ↦ in_x H°_ρ(x)` is Borel** on the standing set (`d ≥ 1`). -/
theorem measurable_inRadM (hd : 0 < d) (ρ : ℝ) : Measurable (inRadM (d := d) ρ) := by
  refine measurable_indicator_of_superlevel measurableSet_standingSet_prod fun a => ?_
  have : {q : ContMetric d × Rd d | a < inRad q.2 (hullOpen q.1 q.2 ρ)} ∩ (standingSet d ×ˢ univ) =
      inRadGt ρ a ∩ (standingSet d ×ˢ univ) := by
    ext ⟨D, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨h, hD⟩
      have : ProperSpace D.Space := hD.2
      exact ⟨(lt_inRad_iff hd D hD.1 x ρ a).1 h, hD⟩
    · rintro ⟨h, hD⟩
      have : ProperSpace D.Space := hD.2
      exact ⟨(lt_inRad_iff hd D hD.1 x ρ a).2 h, hD⟩
  rw [this]
  exact (measurableSet_inRadGt ρ a).inter measurableSet_standingSet_prod

/-! ### The outer radius `out_x H•_ρ(x)` -/

/-- The countable description of `{out_x H•_ρ(x) < a}` (exact on the standing set, `outRad_lt_iff`). -/
def outRadLt (ρ a : ℝ) : Set (ContMetric d × Rd d) :=
  {q | ∃ ρ'' : ℚ, ρ < ρ'' ∧ ∃ a' : ℚ, (a' : ℝ) < a ∧ (0 : ℝ) ≤ a' ∧ ∀ k : ℕ,
    (ρ'' : ℝ) ≤ escLevelM ((q.1, q.2, dseq d k) : ContMetric d × Rd d × Rd d) ∨ ‖dseq d k - q.2‖ ≤ a'}

theorem outRad_lt_iff (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space] (x : Rd d) (ρ a : ℝ) :
    outRad x (hullClosed D x ρ) < a ↔ ((D, x) : ContMetric d × Rd d) ∈ outRadLt ρ a := by
  constructor
  · intro h
    have husc := upperSemicontinuous_outRad_hullClosed hL (D := D) (x, ρ) a h
    have hev : ∀ᶠ t in 𝓝 ρ, outRad x (hullClosed D x t) < a :=
      ((continuous_const.prodMk continuous_id).tendsto ρ).eventually husc
    obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨ρ'', hρ''1, hρ''2⟩ := exists_rat_btwn (show ρ < ρ + ε by linarith)
    have hout : outRad x (hullClosed D x ρ'') < a := hεt (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn hout
    have ha'0 : (0 : ℝ) ≤ a' := (outRad_nonneg x _).trans ha'1.le
    refine ⟨ρ'', hρ''1, a', ha'2, ha'0, fun k => ?_⟩
    rw [escLevelM_eq]
    rcases le_or_gt (ρ'' : ℝ) (escLevel D (cocompact (Rd d)) x (dseq d k)) with hk | hk
    · exact Or.inl hk
    · right
      exact (norm_sub_le_outRad (isBounded_hullClosed x _) (show dseq d k ∈ hullClosed D x ρ'' from hk.le)).trans
        ha'1.le
  · rintro ⟨ρ'', hρρ'', a', ha'a, ha'0, hk⟩
    have hsub : hullOpen D x ρ'' ⊆ Metric.closedBall x a' := by
      refine subset_of_dseq (isOpen_hullOpen hL x ρ'') Metric.isClosed_closedBall fun k hkH => ?_
      rcases hk k with hk' | hk'
      · rw [escLevelM_eq] at hk'
        exact absurd hkH (not_lt.2 hk')
      · rw [Metric.mem_closedBall, dist_eq_norm]; exact hk'
    refine lt_of_le_of_lt (outRad_le ha'0 fun z hz => ?_) ha'a
    have := hsub (hullClosed_subset_hullOpen hρρ'' hz)
    rwa [Metric.mem_closedBall, dist_eq_norm] at this

theorem measurableSet_outRadLt (ρ a : ℝ) : MeasurableSet (outRadLt (d := d) ρ a) := by
  have : outRadLt (d := d) ρ a = ⋃ ρ'' : ℚ, ⋃ (_ : ρ < ρ''), ⋃ a' : ℚ, ⋃ (_ : (a' : ℝ) < a),
      ⋃ (_ : (0 : ℝ) ≤ a'), ⋂ k : ℕ,
      ({q : ContMetric d × Rd d | (ρ'' : ℝ) ≤ escLevelM ((q.1, q.2, dseq d k) : ContMetric d × Rd d × Rd d)} ∪
        {q | ‖dseq d k - q.2‖ ≤ a'}) := by
    ext q
    simp only [outRadLt, mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter, exists_prop]
  rw [this]
  refine MeasurableSet.iUnion fun ρ'' => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun a' => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun k => MeasurableSet.union ?_ ?_
  · exact measurableSet_le measurable_const (measurable_escLevelM_dseq k)
  · exact measurableSet_le ((measurable_const.sub measurable_snd).norm) measurable_const

/-- The outer radius `out_x H•_ρ(x)` as a function of `(D, x)`, set to `0` off the standing set. -/
def outRadM (ρ : ℝ) (q : ContMetric d × Rd d) : ℝ :=
  (standingSet d ×ˢ (univ : Set (Rd d))).indicator
    (fun q : ContMetric d × Rd d => outRad q.2 (hullClosed q.1 q.2 ρ)) q

theorem outRadM_eq {D : ContMetric d} (hD : D ∈ standingSet d) (ρ : ℝ) (x : Rd d) :
    outRadM ρ ((D, x) : ContMetric d × Rd d) = outRad x (hullClosed D x ρ) :=
  Set.indicator_of_mem (show ((D, x) : ContMetric d × Rd d) ∈ standingSet d ×ˢ univ from ⟨hD, trivial⟩) _

/-- **`(D, x) ↦ out_x H•_ρ(x)` is Borel** on the standing set. -/
theorem measurable_outRadM (ρ : ℝ) : Measurable (outRadM (d := d) ρ) := by
  refine measurable_indicator_of_sublevel measurableSet_standingSet_prod fun a => ?_
  have : {q : ContMetric d × Rd d | outRad q.2 (hullClosed q.1 q.2 ρ) < a} ∩ (standingSet d ×ˢ univ) =
      outRadLt ρ a ∩ (standingSet d ×ˢ univ) := by
    ext ⟨D, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨h, hD⟩
      have : ProperSpace D.Space := hD.2
      exact ⟨(outRad_lt_iff D hD.1 x ρ a).1 h, hD⟩
    · rintro ⟨h, hD⟩
      have : ProperSpace D.Space := hD.2
      exact ⟨(outRad_lt_iff D hD.1 x ρ a).2 h, hD⟩
  rw [this]
  exact (measurableSet_outRadLt ρ a).inter measurableSet_standingSet_prod

end ConformalDimension.Hull
