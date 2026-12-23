import NonposCharge.Defs.S15
import NonposCharge.Proofs.S09LocA

/-!
# Lemma 15.12 (`lem:sep`): separability of the set of nonsingular points

For every pair of disjoint balls from a countable family choose a `D`-path of almost minimal length between them. A `D`-path is continuous for `D`, so its range has a countable `D`-dense subset
(this replaces the rational times of the text); `Q` is the union of these sets. The contact property for `V = {x}` joins a short initial piece of a path which leaves `x` to one of the chosen paths.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- In a length metric a strict upper bound of the distance is the bound of the length of a path. -/
theorem exists_isCurve_len_lt {D : ExtMetric (Space d)} (hD : D.IsLength) {x y : Space d} {X : ℝ≥0∞}
    (h : D (x, y) < X) : ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ P a = x ∧ P b = y ∧ D.len P a b < X := by
  rw [← hD x y, internalEDist] at h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  exact ⟨D.val ∘ γ.1.extend, 0, 1, ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩, by simp, by simp, hγ⟩

/-- Between two sets of finite distance there is a path of length at most `D(A,B) + 1`. -/
theorem exists_isCurve_setDist {D : ExtMetric (Space d)} (hD : D.IsLength) {A B : Set (Space d)}
    (h : setDist D A B < ∞) : ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ P a ∈ A ∧ P b ∈ B ∧
      D.len P a b ≤ setDist D A B + 1 := by
  have h1 : setDist D A B < setDist D A B + 1 := ENNReal.lt_add_right h.ne one_ne_zero
  have h2 : (⨅ x ∈ A, ⨅ y ∈ B, D (x, y)) < setDist D A B + 1 := h1
  simp only [iInf_lt_iff] at h2
  obtain ⟨x, hx, y, hy, hxy⟩ := h2
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := exists_isCurve_len_lt hD hxy
  exact ⟨P, a, b, hP, ha ▸ hx, hb ▸ hy, hl.le⟩

/-- The range of a `D`-path has a countable `D`-dense set. -/
theorem exists_countable_dense_curve {D : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b) :
    ∃ C : Set (Space d), C.Countable ∧ ∀ t ∈ Icc a b, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ C, D (P t, p) < e := by
  have h : IsSeparable ((D.pt ∘ P) '' Icc a b) := (isCompact_Icc.image_of_continuousOn hP.2).isSeparable
  obtain ⟨C, hC, hsub⟩ := h
  refine ⟨D.val '' C, hC.image _, fun t ht e he => ?_⟩
  obtain ⟨p, hp, hd⟩ := EMetric.mem_closure_iff.1 (hsub (mem_image_of_mem _ ht)) e he
  exact ⟨D.val p, mem_image_of_mem _ hp, hd⟩

/-- A nonsingular point is left by arbitrarily short paths. -/
theorem exists_short_exit {D : ExtMetric (Space d)} (hD : D.IsLength) {x : Space d} (hx : x ∈ nonsing D) {e : ℝ}
    (he : 0 < e) : ∃ (Q : ℝ → Space d) (s : ℝ), D.IsCurve Q 0 s ∧ Q 0 = x ∧ D.len Q 0 s ≤ ENNReal.ofReal e ∧
      ∃ t ∈ Icc 0 s, Q t ≠ x := by
  obtain ⟨y, hyx, hy⟩ := mem_nonsing_iff.1 hx
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := exists_isCurve_len_lt hD hy
  obtain ⟨Q, σ, hQ, hσ, him, hPQ, hlen⟩ := exists_length_param D hP hl.ne
  set L := (D.len P a b).toReal
  have hL : 0 ≤ L := hQ.1
  have haI : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have h0 : σ a = 0 := by
    obtain ⟨u, hu, hu0⟩ : (0 : ℝ) ∈ σ '' Icc a b := him ▸ left_mem_Icc.2 hL
    exact le_antisymm (hu0 ▸ hσ haI hu hu.1) (him ▸ mem_image_of_mem σ haI : σ a ∈ Icc 0 L).1
  have hQ0 : Q 0 = x := by rw [← h0, ← ha]; exact (hPQ haI).symm
  have hLpos : 0 < L := by
    refine ENNReal.toReal_pos (fun h => hyx ?_) hl.ne
    have h1 := D.le_len P hP.1
    rw [h, ha, hb] at h1
    exact ((D.eq_zero_iff x y).1 (le_antisymm h1 bot_le)).symm
  have hs : 0 < min e L := lt_min he hLpos
  have hls : D.len Q 0 (min e L) = ENNReal.ofReal (min e L) := by
    rw [hlen 0 _ le_rfl hs.le (min_le_right _ _), sub_zero]
  refine ⟨Q, min e L, ⟨hs.le, hQ.2.mono (Icc_subset_Icc le_rfl (min_le_right _ _))⟩, hQ0,
    hls.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)), ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : D.len Q 0 (min e L) = 0 := by
    refine eVariationOn.constant_on ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [Function.comp_apply, hcon u hu, hcon v hv]
  rw [hls] at h1
  exact absurd h1 (ENNReal.ofReal_pos.2 hs).ne'

/-- The countable family of balls. -/
def sepBall (d : ℕ) (k : ℕ × ℕ) : Set (Space d) := Metric.closedBall (denseSeq (Space d) k.1) (1 / ((k.2 : ℝ) + 1))

theorem exists_sepBall (y : Space d) {r : ℝ} (hr : 0 < r) : ∃ k, y ∈ sepBall d k ∧ sepBall d k ⊆ Metric.closedBall y r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨m, hm⟩ := (denseRange_denseSeq (Space d)).exists_dist_lt y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  refine ⟨(m, n), hm.le, fun z hz => ?_⟩
  have h1 : dist z (denseSeq (Space d) m) ≤ 1 / ((n : ℝ) + 1) := hz
  have h2 := dist_triangle_right z y (denseSeq (Space d) m)
  exact Metric.mem_closedBall.2 (by linarith)

theorem abs_coord_le_dist (z x : Space d) (i : Fin d) : |z i - x i| ≤ dist z x := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (z - x) i

theorem exists_coord_ne {x y : Space d} (h : y ≠ x) : ∃ i, 0 < |y i - x i| := by
  by_contra hcon
  push Not at hcon
  exact h (PiLp.ext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (hcon i)))

set_option linter.unusedVariables false in
/-- **Lemma 15.12** (`lem:sep`), separability. The assumption `3 ≤ d` is not used. -/
theorem exists_countable_dense_nonsing (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hc : HasContactProperty D)
    (hfin : ∀ (z₁ z₂ : Space d) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) →
      setDist D (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) < ∞) :
    ∃ Q : Set (Space d), Q.Countable ∧ ∀ x ∈ nonsing D, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ Q, D (x, p) < e := by
  have key : ∀ k : (ℕ × ℕ) × (ℕ × ℕ), ∃ C : Set (Space d), C.Countable ∧ (Disjoint (sepBall d k.1) (sepBall d k.2) →
      ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ P a ∈ sepBall d k.1 ∧ P b ∈ sepBall d k.2 ∧
        D.len P a b ≤ setDist D (sepBall d k.1) (sepBall d k.2) + 1 ∧
        ∀ t ∈ Icc a b, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ C, D (P t, p) < e) := by
    intro k
    by_cases hk : Disjoint (sepBall d k.1) (sepBall d k.2)
    · obtain ⟨P, a, b, hP, ha, hb, hl⟩ := exists_isCurve_setDist hD.isLength
        (hfin _ _ _ _ Nat.one_div_pos_of_nat Nat.one_div_pos_of_nat hk)
      obtain ⟨C, hC, h⟩ := exists_countable_dense_curve hP
      exact ⟨C, hC, fun _ => ⟨P, a, b, hP, ha, hb, hl, h⟩⟩
    · exact ⟨∅, countable_empty, fun h => absurd h hk⟩
  choose C hC hCP using key
  refine ⟨⋃ k, C k, countable_iUnion hC, fun x hx e he => ?_⟩
  -- a real number below `e`
  obtain ⟨η, hη, hηe⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ e := by
    refine ⟨(min e 1).toReal, ENNReal.toReal_pos (lt_min he one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)), ?_⟩
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  obtain ⟨y, hyx, hy⟩ := mem_nonsing_iff.1 hx
  obtain ⟨P, s, hP, hP0, hPl, t, ht, hPt⟩ := exists_short_exit hD.isLength hx (show 0 < η / 4 by positivity)
  obtain ⟨i, hi⟩ := exists_coord_ne hyx
  obtain ⟨j, hj⟩ := exists_coord_ne hPt
  -- the number `ε'` of the text
  obtain ⟨ε, hε, hε1⟩ := exists_between (show (0 : ℝ) < min (min 1 (η / 4)) (min (|y i - x i| / 2) |P t j - x j|) from
    lt_min (lt_min one_pos (by positivity)) (lt_min (half_pos hi) hj))
  obtain ⟨⟨hε1, hε2⟩, hε3, hε4⟩ : (ε < 1 ∧ ε < η / 4) ∧ ε < |y i - x i| / 2 ∧ ε < |P t j - x j| := by
    simpa only [lt_min_iff] using hε1
  obtain ⟨ϱ, hϱ, hcon⟩ := hc {x} isCompact_singleton ε ⟨hε, hε1⟩ (max (η / 4) ((D (x, y)).toReal + 1))
  obtain ⟨k, hxk, hk⟩ := exists_sepBall x hϱ.1
  obtain ⟨l, hyl, hl⟩ := exists_sepBall y (half_pos hi)
  have hkc : sepBall d k ⊆ cbox x ϱ := fun z hz m => (abs_coord_le_dist z x m).trans (hk hz)
  have hlc : ∀ z ∈ sepBall d l, z ∉ cbox x ε := fun z hz hzc => by
    have h1 := (abs_coord_le_dist z y i).trans (hl hz)
    have h2 : |z i - x i| ≤ ε := hzc i
    have h3 := abs_sub_le (y i) (z i) (x i)
    rw [abs_sub_comm (y i) (z i)] at h3
    linarith
  have hdisj : Disjoint (sepBall d k) (sepBall d l) := disjoint_left.2 fun z hz hz' =>
    hlc z hz' fun m => (hkc hz m).trans hϱ.2.le
  obtain ⟨P', a', b', hP', ha', hb', hl', hdense⟩ := hCP (k, l) hdisj
  have hset : setDist D (sepBall d k) (sepBall d l) ≤ D (x, y) := (iInf₂_le x hxk).trans (iInf₂_le y hyl)
  have hlen' : D.len P' a' b' ≤ ENNReal.ofReal (max (η / 4) ((D (x, y)).toReal + 1)) := by
    refine (hl'.trans (add_le_add_left hset 1)).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hy.ne, ENNReal.ofReal_one]
  have h0 : (0 : ℝ) ∈ Icc 0 s := left_mem_Icc.2 hP.1
  obtain ⟨p, ⟨⟨u, hu, rfl⟩, -⟩, p', ⟨⟨v, hv, rfl⟩, -⟩, hpp⟩ := hcon x (mem_singleton x) P P' 0 s a' b' hP hP'
    (hPl.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hlen'
    ⟨P 0, mem_image_of_mem P h0, fun m => by rw [hP0, sub_self, abs_zero]; exact hϱ.1.le⟩
    ⟨P' a', mem_image_of_mem P' (left_mem_Icc.2 hP'.1), hkc ha'⟩
    (fun h => absurd (h (mem_image_of_mem P ht) j) (not_le.2 hε4))
    (fun h => hlc _ hb' (h (mem_image_of_mem P' (right_mem_Icc.2 hP'.1))))
  obtain ⟨q, hq, hvq⟩ := hdense v hv (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨q, mem_iUnion.2 ⟨(k, l), hq⟩, lt_of_lt_of_le ?_ hηe⟩
  have h1 : D (x, P u) ≤ ENNReal.ofReal (η / 4) := by
    have h2 := D.le_len P hu.1
    rw [hP0] at h2
    exact (h2.trans (curveLength_mono (D.pt ∘ P) le_rfl hu.2)).trans hPl
  have hη4 : (0 : ℝ) ≤ η / 4 := by positivity
  calc D (x, q) ≤ D (x, P u) + (D (P u, P' v) + D (P' v, q)) :=
        (D.triangle x (P u) q).trans (add_le_add_right (D.triangle _ (P' v) _) _)
    _ ≤ ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) :=
        add_le_add h1 (add_le_add (hpp.trans (ENNReal.ofReal_le_ofReal hε2.le)) hvq.le)
    _ = ENNReal.ofReal (η / 4 + (η / 4 + η / 4)) := by rw [ENNReal.ofReal_add hη4 (add_nonneg hη4 hη4), ENNReal.ofReal_add hη4 hη4]
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)

end NonposCharge.Proofs
