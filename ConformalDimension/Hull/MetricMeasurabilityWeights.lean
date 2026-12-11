import ConformalDimension.Hull.MetricMeasurabilityRadii
import ConformalDimension.Graph.Weights
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Hull-sphere diameters, `F_*^{(b)}` and `v_j^{(b)}` as Borel functions of `(D, x)` (packet PC5, item 1, part 4)

Blueprint C §C.5.1.1, consequences 5–6, for the escape-level hulls (ruling C9). On the standing set, `d ≥ 1`:

* For `v > 0`, `Σ_v(x) = ∂H°_v(x)` (PA-1, E8). An open ball `B` meets `∂H°_v(x)` iff it meets `H°_v(x)` and its
  complement (`ball_inter_hullSphere_nonempty_iff`, connectedness of `B`); the first is read on the dense sequence
  (`H°_v` is open), the second through maxima of `e_x` on smaller closed balls (`meetsSet`).
* `c < diam_D Σ_v(x)` (`c ≥ 0`) iff two rational balls `B̄(q_i, s)`, `B̄(q_j, t)` with `D ≥ c' > c` on
  `B̄(q_i, s) × B̄(q_j, t)` both meet `Σ_v(x)` (`lt_dDiam_hullSphere_iff`); for `v ≤ 0`, `diam_D Σ_v(x) = 0`.
  Hence `bigSphereSet c = {((D, x), v) : D standing, c < diam_D Σ_v(x)}` is Borel (`measurableSet_bigSphereSet`).
* `{F_*^{(b)}(D; x, j)}` (inside the standing set) is Borel (`measurableSet_fStarB_metric`): measures of sections
  (`measurable_measure_prodMk_left`).
* `v_j^{(b)}(D, x; R₀)`, set to `0` off the standing set, is Borel in `(D, x)` (`measurable_vWeightM`), and so are the
  integrands of Proposition 7.2 (`measurable_prodPow_vWeightM`) and, at a fixed point, of the product estimate
  (`measurable_vWeight_at`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Balls meeting a hull sphere -/

/-- For an open set `H` and a ball `B`: `B` meets `∂H` iff `B` meets `H` and `Hᶜ`. -/
theorem ball_inter_frontier_nonempty_iff {H : Set (Rd d)} (hH : IsOpen H) (q : Rd d) (s : ℝ) :
    (Metric.ball q s ∩ frontier H).Nonempty ↔
      (Metric.ball q s ∩ H).Nonempty ∧ (Metric.ball q s \ H).Nonempty := by
  constructor
  · rintro ⟨z, hzB, hzF⟩
    have hzc : z ∈ closure H := frontier_subset_closure hzF
    have hzH : z ∉ H := by rw [hH.frontier_eq] at hzF; exact hzF.2
    exact ⟨mem_closure_iff.1 hzc _ Metric.isOpen_ball hzB, ⟨z, hzB, hzH⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact inter_frontier_nonempty_of_isPreconnected (convex_ball q s).isPreconnected h₁ h₂

/-- The countable condition "`B(q, s)` meets `H°_v(x)` and its complement", read through `escLevelM`.
Points are `w = ((D, x), v)`. -/
def meetsSet (q : Rd d) (s : ℝ) : Set ((ContMetric d × Rd d) × ℝ) :=
  {w | (∃ k : ℕ, ‖dseq d k - q‖ < s ∧
      escLevelM ((w.1.1, w.1.2, dseq d k) : ContMetric d × Rd d × Rd d) < w.2) ∧
    ∃ s' : ℚ, (0 : ℝ) < s' ∧ (s' : ℝ) < s ∧ ∀ m : ℕ, ∃ k : ℕ, ‖dseq d k - q‖ < s' ∧
      w.2 - 1 / ((m : ℝ) + 1) < escLevelM ((w.1.1, w.1.2, dseq d k) : ContMetric d × Rd d × Rd d)}

theorem measurableSet_meetsSet (q : Rd d) (s : ℝ) : MeasurableSet (meetsSet (d := d) q s) := by
  have hm : ∀ k : ℕ, Measurable fun w : (ContMetric d × Rd d) × ℝ =>
      escLevelM ((w.1.1, w.1.2, dseq d k) : ContMetric d × Rd d × Rd d) := fun k =>
    (measurable_escLevelM_dseq k).comp measurable_fst
  have : meetsSet (d := d) q s = (⋃ k : ℕ, ({_w | ‖dseq d k - q‖ < s} ∩
      {w : (ContMetric d × Rd d) × ℝ | escLevelM ((w.1.1, w.1.2, dseq d k) : ContMetric d × Rd d × Rd d) < w.2}))
      ∩ ⋃ s' : ℚ, ⋃ (_ : (0 : ℝ) < s'), ⋃ (_ : (s' : ℝ) < s), ⋂ m : ℕ, ⋃ k : ℕ,
        ({_w | ‖dseq d k - q‖ < s'} ∩ {w : (ContMetric d × Rd d) × ℝ |
          w.2 - 1 / ((m : ℝ) + 1) < escLevelM ((w.1.1, w.1.2, dseq d k) : ContMetric d × Rd d × Rd d)}) := by
    ext w
    simp only [meetsSet, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, exists_prop]
  rw [this]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_)
    (MeasurableSet.iUnion fun s' => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_)
  · by_cases h : ‖dseq d k - q‖ < s <;> simp [h]
  · exact measurableSet_lt (hm k) measurable_snd
  · by_cases h : ‖dseq d k - q‖ < (s' : ℝ) <;> simp [h]
  · exact measurableSet_lt (measurable_snd.sub_const _) (hm k)

/-- **Balls meeting a hull sphere**, countable form (standing `D`, `v > 0`). -/
theorem ball_inter_hullSphere_nonempty_iff (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space]
    (x : Rd d) {v : ℝ} (hv : 0 < v) (q : Rd d) (s : ℝ) :
    (Metric.ball q s ∩ hullSphere D x v).Nonempty ↔ (((D, x), v) : (ContMetric d × Rd d) × ℝ) ∈ meetsSet q s := by
  have he : Continuous (escLevel D (cocompact (Rd d)) x) := continuous_escLevel hL (cocompact (Rd d)) x
  have hH : IsOpen (hullOpen D x v) := isOpen_hullOpen hL x v
  rw [← frontier_hullOpen hL x hv, ball_inter_frontier_nonempty_iff hH]
  simp only [meetsSet, mem_ofPred_eq, escLevelM_eq]
  apply and_congr
  · constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_dseq_mem (Metric.isOpen_ball.inter hH) h
      refine ⟨k, ?_, hk.2⟩
      have := hk.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    · rintro ⟨k, hk1, hk2⟩
      exact ⟨dseq d k, by rw [Metric.mem_ball, dist_eq_norm]; exact hk1, hk2⟩
  · constructor
    · rintro ⟨z, hzB, hzH⟩
      have hzv : v ≤ escLevel D (cocompact (Rd d)) x z := not_lt.1 hzH
      rw [Metric.mem_ball, dist_eq_norm] at hzB
      obtain ⟨s', hs'1, hs'2⟩ := exists_rat_btwn hzB
      refine ⟨s', (norm_nonneg _).trans_lt hs'1, hs'2, fun m => ?_⟩
      have hopen : IsOpen (Metric.ball q s' ∩ {w | v - 1 / ((m : ℝ) + 1) < escLevel D (cocompact (Rd d)) x w}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const he)
      have hmpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨k, hk⟩ := exists_dseq_mem hopen ⟨z, by rw [Metric.mem_ball, dist_eq_norm]; exact hs'1,
        show v - 1 / ((m : ℝ) + 1) < escLevel D (cocompact (Rd d)) x z by linarith⟩
      refine ⟨k, ?_, hk.2⟩
      have := hk.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    · rintro ⟨s', hs'0, hs's, hm⟩
      obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall q (s' : ℝ)).exists_isMaxOn
        ⟨q, Metric.mem_closedBall_self hs'0.le⟩ he.continuousOn
      refine ⟨z, Metric.closedBall_subset_ball hs's hz, fun hzH => ?_⟩
      have hzv : escLevel D (cocompact (Rd d)) x z < v := hzH
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (sub_pos.2 hzv)
      obtain ⟨k, hk1, hk2⟩ := hm m
      have hkb : dseq d k ∈ Metric.closedBall q s' := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hk1.le
      have := hmax hkb
      simp only [mem_ofPred_eq] at this
      linarith

/-! ### Diameters of hull spheres -/

/-- Hull spheres of nonpositive level lie in `{x}`, so their diameter is `0`. -/
theorem dDiam_hullSphere_of_nonpos (D : ContMetric d) (x : Rd d) {v : ℝ} (hv : v ≤ 0) :
    dDiam D (hullSphere D x v) = 0 := by
  have hsub : ∀ z ∈ hullSphere D x v, z = x := fun z hz => by
    have h := (mem_hullSphere.1 hz).2
    have h0 := D.nonneg x z
    exact (D.eq_of_apply_eq_zero (le_antisymm (h.le.trans hv) h0)).symm
  refine le_antisymm (dDiam_le D le_rfl fun z hz w hw => ?_) (dDiam_nonneg D _)
  rw [hsub z hz, hsub w hw, D.apply_self]

/-- `c < diam_D S` for a `D`-bounded set `S` and `c ≥ 0`: two rational closed balls with `D ≥ c' > c` between
them, both meeting `S` through their interiors. -/
theorem lt_dDiam_iff_exists_balls (D : ContMetric d) {S : Set (Rd d)} (hS : Bornology.IsBounded (D.pt '' S))
    {c : ℝ} (hc : 0 ≤ c) :
    c < dDiam D S ↔ ∃ i j : ℕ, ∃ s t c' : ℚ, (0 : ℝ) < s ∧ (0 : ℝ) < t ∧ c < c' ∧
      (∀ z ∈ Metric.closedBall (dseq d i) s, ∀ w ∈ Metric.closedBall (dseq d j) t, (c' : ℝ) ≤ D.1 (z, w)) ∧
      (Metric.ball (dseq d i) s ∩ S).Nonempty ∧ (Metric.ball (dseq d j) t ∩ S).Nonempty := by
  constructor
  · intro h
    obtain ⟨z₀, hz₀, w₀, hw₀, hlt⟩ := exists_lt_metric_of_lt_dDiam D hc h
    obtain ⟨c', hcc', hc'D⟩ := exists_rat_btwn hlt
    have hopen : IsOpen {p : Rd d × Rd d | (c' : ℝ) < D.1 p} := isOpen_lt continuous_const D.continuous_apply
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (z₀, w₀) hc'D
    obtain ⟨s, hs0, hsδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
    obtain ⟨i, hi⟩ := exists_dseq_mem Metric.isOpen_ball (⟨z₀, Metric.mem_ball_self hs0⟩ :
      (Metric.ball z₀ (s : ℝ)).Nonempty)
    obtain ⟨j, hj⟩ := exists_dseq_mem Metric.isOpen_ball (⟨w₀, Metric.mem_ball_self hs0⟩ :
      (Metric.ball w₀ (s : ℝ)).Nonempty)
    refine ⟨i, j, s, s, c', hs0, hs0, hcc', fun z hz w hw => ?_, ⟨z₀, ?_, hz₀⟩, ⟨w₀, ?_, hw₀⟩⟩
    · have hzw : ((z, w) : Rd d × Rd d) ∈ Metric.ball (z₀, w₀) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        rw [Metric.mem_closedBall] at hz hw
        rw [Metric.mem_ball] at hi hj
        constructor
        · have := dist_triangle z (dseq d i) z₀; linarith
        · have := dist_triangle w (dseq d j) w₀; linarith
      exact (hball hzw).le
    · rw [Metric.mem_ball, dist_comm]; exact hi
    · rw [Metric.mem_ball, dist_comm]; exact hj
  · rintro ⟨i, j, s, t, c', -, -, hcc', hD, ⟨z, hz, hzS⟩, ⟨w, hw, hwS⟩⟩
    exact hcc'.trans_le ((hD z (Metric.ball_subset_closedBall hz) w (Metric.ball_subset_closedBall hw)).trans
      (metric_le_dDiam D hS hzS hwS))

/-- The countable description of `{c < diam_D Σ_v(x)}` (exact on the standing set for `v > 0`, `c ≥ 0`). -/
def bigSphereGt (c : ℝ) : Set ((ContMetric d × Rd d) × ℝ) :=
  {w | ∃ i j : ℕ, ∃ s t c' : ℚ, (0 : ℝ) < s ∧ (0 : ℝ) < t ∧ c < c' ∧
    (∀ z ∈ Metric.closedBall (dseq d i) s, ∀ z' ∈ Metric.closedBall (dseq d j) t, (c' : ℝ) ≤ w.1.1.1 (z, z')) ∧
    w ∈ meetsSet (dseq d i) s ∧ w ∈ meetsSet (dseq d j) t}

theorem measurableSet_bigSphereGt (c : ℝ) : MeasurableSet (bigSphereGt (d := d) c) := by
  have hcl : ∀ (a b : Rd d) (s t : ℝ) (c' : ℝ), MeasurableSet {w : (ContMetric d × Rd d) × ℝ |
      ∀ z ∈ Metric.closedBall a s, ∀ z' ∈ Metric.closedBall b t, c' ≤ w.1.1.1 (z, z')} := by
    intro a b s t c'
    have : {w : (ContMetric d × Rd d) × ℝ | ∀ z ∈ Metric.closedBall a s, ∀ z' ∈ Metric.closedBall b t,
        c' ≤ w.1.1.1 (z, z')} = ⋂ z ∈ Metric.closedBall a s, ⋂ z' ∈ Metric.closedBall b t,
        {w : (ContMetric d × Rd d) × ℝ | c' ≤ w.1.1.1 (z, z')} := by
      ext w; simp only [mem_ofPred_eq, mem_iInter]
    rw [this]
    refine IsClosed.measurableSet (isClosed_biInter fun z _ => isClosed_biInter fun z' _ => ?_)
    exact isClosed_le continuous_const
      (Continuous.metric_eval (continuous_fst.comp continuous_fst) continuous_const continuous_const)
  have : bigSphereGt (d := d) c = ⋃ i : ℕ, ⋃ j : ℕ, ⋃ s : ℚ, ⋃ t : ℚ, ⋃ c' : ℚ, ⋃ (_ : (0 : ℝ) < s),
      ⋃ (_ : (0 : ℝ) < t), ⋃ (_ : c < c'),
      ({w : (ContMetric d × Rd d) × ℝ | ∀ z ∈ Metric.closedBall (dseq d i) s,
          ∀ z' ∈ Metric.closedBall (dseq d j) t, (c' : ℝ) ≤ w.1.1.1 (z, z')} ∩
        (meetsSet (dseq d i) s ∩ meetsSet (dseq d j) t)) := by
    ext w
    simp only [bigSphereGt, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [this]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun c' => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        (hcl _ _ _ _ _).inter ((measurableSet_meetsSet _ _).inter (measurableSet_meetsSet _ _))

/-- **Hull-sphere diameters, countable form** (standing `D`, `v > 0`, `c ≥ 0`). -/
theorem lt_dDiam_hullSphere_iff (D : ContMetric d) (hL : D.IsLength) [ProperSpace D.Space] (x : Rd d)
    {v : ℝ} (hv : 0 < v) {c : ℝ} (hc : 0 ≤ c) :
    c < dDiam D (hullSphere D x v) ↔ (((D, x), v) : (ContMetric d × Rd d) × ℝ) ∈ bigSphereGt c := by
  rw [lt_dDiam_iff_exists_balls D (isBounded_image_hullSphere x v) hc]
  simp only [bigSphereGt, mem_ofPred_eq, ← ball_inter_hullSphere_nonempty_iff D hL x hv]

/-- The set of `((D, x), v)` with `D` standing and `c < diam_D Σ_v(x)`. -/
def bigSphereSet (c : ℝ) : Set ((ContMetric d × Rd d) × ℝ) :=
  {w | w.1.1 ∈ standingSet d ∧ c < dDiam w.1.1 (hullSphere w.1.1 w.1.2 w.2)}

/-- **`{((D, x), v) : D standing, diam_D Σ_v(x) > c}` is Borel.** -/
theorem measurableSet_bigSphereSet (c : ℝ) : MeasurableSet (bigSphereSet (d := d) c) := by
  have hS : MeasurableSet {w : (ContMetric d × Rd d) × ℝ | w.1.1 ∈ standingSet d} :=
    measurableSet_standingSet.preimage (measurable_fst.comp measurable_fst)
  rcases lt_or_ge c 0 with hc | hc
  · have : bigSphereSet (d := d) c = {w : (ContMetric d × Rd d) × ℝ | w.1.1 ∈ standingSet d} := by
      ext w
      simp only [bigSphereSet, mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun _ => hc.trans_le (dDiam_nonneg _ _)
    rw [this]; exact hS
  have : bigSphereSet (d := d) c =
      {w : (ContMetric d × Rd d) × ℝ | w.1.1 ∈ standingSet d} ∩ ({w | 0 < w.2} ∩ bigSphereGt c) := by
    ext ⟨⟨D, x⟩, v⟩
    simp only [bigSphereSet, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hD, h⟩
      have : ProperSpace D.Space := hD.2
      have hv : 0 < v := by
        by_contra hv
        rw [dDiam_hullSphere_of_nonpos D x (not_lt.1 hv)] at h
        exact absurd h (not_lt.2 hc)
      exact ⟨hD, hv, (lt_dDiam_hullSphere_iff D hD.1 x hv hc).1 h⟩
    · rintro ⟨hD, hv, h⟩
      have : ProperSpace D.Space := hD.2
      exact ⟨hD, (lt_dDiam_hullSphere_iff D hD.1 x hv hc).2 h⟩
  rw [this]
  exact hS.inter ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_bigSphereGt c))

/-! ### `F_*^{(b)}` and `v_j^{(b)}` -/

/-- On the standing set, the `v`-section of `bigSphereSet c` is `bigSphereRadii D x c`. -/
theorem prodMk_preimage_bigSphereSet {D : ContMetric d} (hD : D ∈ standingSet d) (x : Rd d) (c : ℝ)
    (I : Set ℝ) :
    Prod.mk ((D, x) : ContMetric d × Rd d) ⁻¹' (bigSphereSet c ∩ (univ ×ˢ I)) = I ∩ bigSphereRadii D x c := by
  ext v
  simp only [bigSphereSet, bigSphereRadii, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ,
    true_and]
  tauto

/-- **`{(D, x) : F_*^{(b)}(D; x, j)}` is Borel** inside the standing set. -/
theorem measurableSet_fStarB_metric (α ζ R₀ b : ℝ) (j : ℤ) :
    MeasurableSet ({q : ContMetric d × Rd d | Graph.FStarB q.1 α ζ R₀ b j q.2} ∩ (standingSet d ×ˢ univ)) := by
  set I : Set ℝ := Icc (3 * b * rScale α R₀ (j - 1) / 16) (rScale α R₀ (j - 1) / 4)
  set c : ℝ := 32 * b * uScale α ζ R₀ j
  have hT : MeasurableSet (bigSphereSet (d := d) c ∩ (univ ×ˢ I)) :=
    (measurableSet_bigSphereSet c).inter (MeasurableSet.univ.prod measurableSet_Icc)
  have hf := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hT
  have : {q : ContMetric d × Rd d | Graph.FStarB q.1 α ζ R₀ b j q.2} ∩ (standingSet d ×ˢ univ) =
      {q | 0 < volume (Prod.mk q ⁻¹' (bigSphereSet c ∩ (univ ×ˢ I)))} ∩ (standingSet d ×ˢ univ) := by
    ext ⟨D, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨h, hD⟩
      refine ⟨?_, hD⟩
      rw [prodMk_preimage_bigSphereSet hD x c I]
      exact h
    · rintro ⟨h, hD⟩
      refine ⟨?_, hD⟩
      rw [prodMk_preimage_bigSphereSet hD x c I] at h
      exact h
  rw [this]
  exact (measurableSet_lt measurable_const hf).inter measurableSet_standingSet_prod

/-- `v_j^{(b)}(D, x; R₀)` as a function of `(D, x)`, set to `0` off the standing set. -/
def vWeightM (α ζ η R₀ b : ℝ) (j : ℤ) (q : ContMetric d × Rd d) : ℝ :=
  (standingSet d ×ˢ (univ : Set (Rd d))).indicator
    (fun q : ContMetric d × Rd d => Graph.vWeight q.1 α ζ η R₀ b j q.2) q

theorem vWeightM_eq {D : ContMetric d} (hD : D ∈ standingSet d) (α ζ η R₀ b : ℝ) (j : ℤ) (x : Rd d) :
    vWeightM α ζ η R₀ b j ((D, x) : ContMetric d × Rd d) = Graph.vWeight D α ζ η R₀ b j x :=
  Set.indicator_of_mem (show ((D, x) : ContMetric d × Rd d) ∈ standingSet d ×ˢ univ from ⟨hD, trivial⟩) _

/-- **`(D, x) ↦ v_j^{(b)}(D, x; R₀)` is Borel** on the standing set (`d ≥ 1`; every `α, ζ, η, R₀, b, j`). -/
theorem measurable_vWeightM (hd : 0 < d) (α ζ η R₀ b : ℝ) (j : ℤ) :
    Measurable (vWeightM (d := d) α ζ η R₀ b j) := by
  set S : Set (ContMetric d × Rd d) := standingSet d ×ˢ univ
  set F : Set (ContMetric d × Rd d) := {q | Graph.FStarB q.1 α ζ R₀ b j q.2} ∩ S
  have hF : MeasurableSet F := measurableSet_fStarB_metric α ζ R₀ b j
  have h1 : Measurable fun q : ContMetric d × Rd d => outRadM (64 * b * rScale α R₀ j) q :=
    measurable_outRadM (d := d) (64 * b * rScale α R₀ j)
  have h2 : Measurable fun q : ContMetric d × Rd d => inRadM (uScale α ζ R₀ j / 2) q :=
    measurable_inRadM (d := d) hd (uScale α ζ R₀ j / 2)
  have hg : Measurable fun q : ContMetric d × Rd d =>
      Graph.vFormula η (outRadM (64 * b * rScale α R₀ j) q) (inRadM (uScale α ζ R₀ j / 2) q) (q ∈ F) := by
    unfold Graph.vFormula
    refine measurable_const.min (((measurable_const.add ((measurable_const.mul h1).div h2))).add
      (measurable_const.mul ?_))
    exact Measurable.ite hF measurable_const measurable_const
  have heq : vWeightM (d := d) α ζ η R₀ b j = S.indicator fun q : ContMetric d × Rd d =>
      Graph.vFormula η (outRadM (64 * b * rScale α R₀ j) q) (inRadM (uScale α ζ R₀ j / 2) q) (q ∈ F) := by
    funext q
    unfold vWeightM
    refine congrFun (Set.indicator_congr fun ⟨D, x⟩ hq => ?_) q
    have hD : D ∈ standingSet d := hq.1
    have hFq : ((D, x) : ContMetric d × Rd d) ∈ F ↔ Graph.FStarB D α ζ R₀ b j x :=
      ⟨fun h => h.1, fun h => ⟨h, hq⟩⟩
    simp only [Graph.vWeight, outRadM_eq hD, inRadM_eq hD, propext hFq]
  rw [heq]
  exact hg.indicator measurableSet_standingSet_prod

/-- The superlevel sets of `v_j^{(b)}` inside the standing set are Borel. -/
theorem measurableSet_lt_vWeight (hd : 0 < d) (α ζ η R₀ b : ℝ) (j : ℤ) (c : ℝ) :
    MeasurableSet ({q : ContMetric d × Rd d | c < Graph.vWeight q.1 α ζ η R₀ b j q.2} ∩
      (standingSet d ×ˢ univ)) :=
  measurableSet_superlevel_of_indicator measurableSet_standingSet_prod (measurable_vWeightM hd α ζ η R₀ b j) c

/-- **The integrand of Proposition 7.2** (and of PA-5's (H2)): `(D, x) ↦ (∏_{j ∈ s} v_j^{(b)}(D, x; R₀))^p` in the
`ℝ≥0∞`-form of `ProductDecay`, with `vWeightM` in place of `vWeight` (equal on the standing set,
`prod_vWeightM_eq`), is Borel. -/
theorem measurable_prodPow_vWeightM (hd : 0 < d) (α ζ η R₀ b p : ℝ) (s : Finset ℕ) :
    Measurable fun q : ContMetric d × Rd d =>
      ENNReal.ofReal ((∏ j ∈ s, vWeightM α ζ η R₀ b (j : ℤ) q) ^ p) :=
  ENNReal.measurable_ofReal.comp
    ((Finset.measurable_prod s fun j _ => measurable_vWeightM hd α ζ η R₀ b (j : ℤ)).pow_const p)

theorem prod_vWeightM_eq {D : ContMetric d} (hD : D ∈ standingSet d) (α ζ η R₀ b : ℝ) (s : Finset ℕ)
    (x : Rd d) :
    ∏ j ∈ s, vWeightM α ζ η R₀ b (j : ℤ) ((D, x) : ContMetric d × Rd d) =
      ∏ j ∈ s, Graph.vWeight D α ζ η R₀ b (j : ℤ) x :=
  Finset.prod_congr rfl fun j _ => vWeightM_eq hD α ζ η R₀ b j x

/-- **The integrand of the product estimate** (Proposition 5.1, at a fixed point `x`, e.g. `x = 0`):
`D ↦ v_j^{(b)}(D, x; R₀)`, set to `0` off the standing set, is Borel. -/
theorem measurable_vWeight_at (hd : 0 < d) (α ζ η R₀ b : ℝ) (j : ℤ) (x : Rd d) :
    Measurable ((standingSet d).indicator fun D : ContMetric d => Graph.vWeight D α ζ η R₀ b j x) := by
  have h := (measurable_vWeightM hd α ζ η R₀ b j).comp
    (measurable_id.prodMk measurable_const : Measurable fun D : ContMetric d => ((D, x) : ContMetric d × Rd d))
  convert h using 1
  funext D
  simp only [Function.comp_apply, id_eq, vWeightM]
  by_cases hD : D ∈ standingSet d
  · rw [Set.indicator_of_mem hD, Set.indicator_of_mem (show ((D, x) : ContMetric d × Rd d) ∈
      standingSet d ×ˢ univ from ⟨hD, trivial⟩)]
  · rw [Set.indicator_of_notMem hD, Set.indicator_of_notMem (show ((D, x) : ContMetric d × Rd d) ∉
      standingSet d ×ˢ univ from fun h => hD h.1)]

/-- The indicator of `F_*^{(b)}` at a fixed point is Borel in `D` (inside the standing set). -/
theorem measurableSet_fStarB_at (α ζ R₀ b : ℝ) (j : ℤ) (x : Rd d) :
    MeasurableSet ({D : ContMetric d | Graph.FStarB D α ζ R₀ b j x} ∩ standingSet d) := by
  have h := (measurableSet_fStarB_metric (d := d) α ζ R₀ b j).preimage
    (measurable_id.prodMk measurable_const : Measurable fun D : ContMetric d => ((D, x) : ContMetric d × Rd d))
  convert h using 1
  ext D
  simp

end ConformalDimension.Hull
