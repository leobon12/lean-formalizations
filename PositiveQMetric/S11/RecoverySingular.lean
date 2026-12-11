import PositiveQMetric.S11.LinkRecovery
import PositiveQMetric.S15.Inputs

/-!
# SV-11.18 for extended-valued (possibly singular) weak metrics

Lemma 12.8, paper §12.3 p. 44, text lines 2353–2378 (first part of its proof), as used in
Proposition 13.11 (p. 63, text lines 3348–3359) for the ORIGINAL weak-metric sequence `D_j`.

The landed SV-11.18 (`eventual_quantitative_rational_link_recovery`) assumes that every prelimit
distance `D_n(x, y)` is finite. That holds for the LFPP metrics but fails for canonical weak metrics,
which may be singular (points at infinite distance). The proof only needs finiteness of the finitely
many rational links it concatenates. These links join rational points `x_j, x_(j+1)` whose limiting
distance is finite (at most a piece of the finite limiting path plus `2δ`). Rational-pair
convergence then makes `D_n(x_j, x_(j+1))` finite for all large `n`. To have finitely many links
only, the rational nodes are frozen after the last grid index.

* `eventual_quantitative_rational_link_recovery_singular`: SV-11.18 with no finiteness hypothesis on
  the prelimit metrics. The limit `D` is an lsc separating metric (it may also be singular). The
  prelimit metrics are length metrics with Euclidean-continuous points.
* `quantitativeRationalLinkRecoveryInput_singular`: S15's `QuantitativeRationalLinkRecoveryInput`,
  in exactly the form SV-15.8 / SV-15.11 consume.
* `quantitativeRationalLinkRecoveryInput_of_lsc`: the same when the original metrics are lsc
  metrics with bounded unit balls (Proposition 12.7 for canonical metrics); their points are then
  Euclidean continuous (`LSCMetric.continuous_val_of_bounded_balls`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

open LQGMetric.GM.Tight in
/-- **SV-11.18 for extended-valued (possibly singular) metrics.** As
`eventual_quantitative_rational_link_recovery`, without the hypothesis that every prelimit distance
is finite: the prelimit metrics `Dn n` may take the value `∞` (singular weak metrics). Finiteness is
needed only for the finitely many rational links, and there it follows from rational-pair
convergence to the finite limiting link distances. -/
theorem eventual_quantitative_rational_link_recovery_singular {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength)
    (hval : ∀ n, Continuous (Dn n).val)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hdens : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ)
    (hrat : ∀ p q : Fin d → ℚ,
      Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))))
    {P : ℝ → Space d} (hP : D.toExtMetric.IsCurve P 0 1)
    (hfin : D.toExtMetric.len P 0 1 < ∞)
    (hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s ≠ P t)
    {O : Set (Space d)} {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hO : ∀ t ∈ Icc (0 : ℝ) 1, ball (P t) a ⊆ O) :
    ∀ᶠ n in atTop, ∃ Q : ℝ → Space d, (Dn n).IsCurve Q 0 1 ∧
      (Dn n).len Q 0 1 ≤ D.toExtMetric.len P 0 1 + ENNReal.ofReal η ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dist (Q t) (P t) < a) ∧ MapsTo Q (Icc 0 1) O ∧
      (∀ q : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt q → Q 0 = P 0) ∧
      (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → Q 1 = P 1) := by
  classical
  have hPe : ContinuousOn P (Icc 0 1) := D.finite_path_euclidean_continuous hbounded hP
  have hK : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hPe
  obtain ⟨b, hb, hbar⟩ := eventual_prelimit_exit_barrier D Dn hD (hK.cthickening (r := a))
    (by positivity : (0 : ℝ) < a / 4)
  obtain ⟨m, hm, hpart⟩ := D.finite_path_small_partition hbounded hP hfin
    (by positivity : (0 : ℝ) < a / 4) (by positivity : (0 : ℝ) < b / 4)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set δr : ℝ := min (b / 32) (η / (8 * m)) with hδr
  have hδ0 : 0 < δr := lt_min (by positivity) (by positivity)
  have hδb : δr ≤ b / 32 := min_le_left _ _
  have hδη : δr ≤ η / (8 * m) := min_le_right _ _
  -- Grid nodes.
  let node : ℕ → ℝ := fun i => ((min i m : ℕ) : ℝ) / m
  have hnode_mem (i : ℕ) : node i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hmR).mpr ?_⟩
    exact_mod_cast min_le_right i m
  have hnode_eq (i : ℕ) (hi : i ≤ m) : node i = (i : ℝ) / m := by
    simp only [node, Nat.min_eq_left hi]
  have hnode_mono : Monotone node := by
    intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right m hij) hmR.le
  have hnode0 : node 0 = 0 := by simp [node]
  have hnodem : node m = 1 := by rw [hnode_eq m le_rfl, div_self hmR.ne']
  -- Rational nodes.
  have hq (i : ℕ) : ∃ q : Fin d → ℚ, dist (HigherDimLFPP.ratPt q) (P (node i)) < a / 4 ∧
      D (P (node i), HigherDimLFPP.ratPt q) < ENNReal.ofReal δr ∧
      ∀ q' : Fin d → ℚ, P (node i) = HigherDimLFPP.ratPt q' →
        HigherDimLFPP.ratPt q = P (node i) := by
    by_cases h : ∃ q' : Fin d → ℚ, P (node i) = HigherDimLFPP.ratPt q'
    · obtain ⟨q', hq'⟩ := h
      refine ⟨q', by rw [← hq', dist_self]; positivity, ?_, fun _ _ => hq'.symm⟩
      rw [← hq', show D (P (node i), P (node i)) = 0 from D.toExtMetric.self _]
      exact ENNReal.ofReal_pos.mpr hδ0
    · have hns := D.nonsingular_of_mem_nonconstant_finite_path hfin hnc (hnode_mem i)
      obtain ⟨q, hq1, hq2⟩ := hdens _ hns (a / 4) (by positivity) _
        (ENNReal.ofReal_pos.mpr hδ0)
      exact ⟨q, hq1, hq2, fun q' h' => (h ⟨q', h'⟩).elim⟩
  choose q0 hqdist0 hqD0 hqrat0 using hq
  -- Freeze the rational nodes after index `m`, so that the links after `m` are constant.
  have hnode_min (i : ℕ) : node (min i m) = node i := by
    simp only [node, min_assoc, min_self]
  let x : ℕ → Space d := fun i => HigherDimLFPP.ratPt (q0 (min i m))
  have hqdist (i : ℕ) : dist (x i) (P (node i)) < a / 4 := by
    have h := hqdist0 (min i m)
    rwa [hnode_min] at h
  have hqD (i : ℕ) : D (P (node i), x i) < ENNReal.ofReal δr := by
    have h := hqD0 (min i m)
    rwa [hnode_min] at h
  have hqrat (i : ℕ) (q' : Fin d → ℚ) (h' : P (node i) = HigherDimLFPP.ratPt q') :
      x i = P (node i) := by
    have h := hqrat0 (min i m) q' (by rw [hnode_min]; exact h')
    rwa [hnode_min] at h
  have hx_frozen (i : ℕ) (hi : m ≤ i) : x (i + 1) = x i := by
    simp only [x, min_eq_right hi, min_eq_right (show m ≤ i + 1 by omega)]
  -- Pieces.
  let l : ℕ → ℝ≥0∞ := fun j => D.toExtMetric.len P (node j) (node (j + 1))
  have hpiece (j : ℕ) (hj : j < m) : l j < ENNReal.ofReal (b / 4) ∧
      ∀ s ∈ Icc (node j) (node (j + 1)), ∀ t ∈ Icc (node j) (node (j + 1)),
        dist (P s) (P t) < a / 4 := by
    have h1 : node j = (j : ℝ) / m := hnode_eq j hj.le
    have h2 : node (j + 1) = ((j : ℝ) + 1) / m := by
      rw [hnode_eq (j + 1) hj]; push_cast; rfl
    simp only [l, h1, h2]
    exact hpart j hj
  have hD_link (j : ℕ) (hj : j < m) :
      D (x j, x (j + 1)) ≤ l j + 2 * ENNReal.ofReal δr := by
    have hle : node j ≤ node (j + 1) := hnode_mono (Nat.le_succ j)
    calc D (x j, x (j + 1))
        ≤ D (x j, P (node j)) + (D (P (node j), P (node (j + 1))) + D (P (node (j + 1)), x (j + 1))) :=
          (D.toExtMetric.triangle _ _ _).trans (add_le_add le_rfl (D.toExtMetric.triangle _ _ _))
      _ ≤ ENNReal.ofReal δr + (l j + ENNReal.ofReal δr) := by
          gcongr
          · rw [show D (x j, P (node j)) = D (P (node j), x j) from D.toExtMetric.comm _ _]
            exact (hqD j).le
          · exact D.toExtMetric.le_len P hle
          · exact (hqD (j + 1)).le
      _ = l j + 2 * ENNReal.ofReal δr := by ring
  have hlfin (j : ℕ) (hj : j < m) : l j < ∞ := (hpiece j hj).1.trans ENNReal.ofReal_lt_top
  have hDfin (j : ℕ) (hj : j < m) : D (x j, x (j + 1)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(hlfin j hj).ne,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩) (hD_link j hj)
  have hevrat : ∀ᶠ n in atTop, ∀ j ∈ Finset.range m,
      Dn n (x j, x (j + 1)) < D (x j, x (j + 1)) + ENNReal.ofReal δr := by
    refine (Finset.range m).eventually_all.mpr fun j hj => ?_
    exact (hrat (q0 (min j m)) (q0 (min (j + 1) m))).eventually (gt_mem_nhds
      (ENNReal.lt_add_right (hDfin j (Finset.mem_range.mp hj))
        (ENNReal.ofReal_pos.mpr hδ0).ne'))
  filter_upwards [hbar, hevrat] with n hbn hrn
  -- Links and their concatenation on the original partition.
  let E := Dn n
  -- Only the links in use need finite distances; they are close to the finite limiting ones.
  have hEfin (i : ℕ) : E (x i, x (i + 1)) < ∞ := by
    by_cases hi : i < m
    · exact (hrn i (Finset.mem_range.mpr hi)).trans
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hDfin i hi), ENNReal.ofReal_lt_top⟩)
    · rw [hx_frozen i (not_lt.mp hi), E.self]
      exact ENNReal.zero_lt_top
  choose γ hγ using fun i => exists_near_minimizer E (hLen n) (x i) (x (i + 1))
    (hEfin i) hδ0
  let w : ℕ → E.Space := fun i => E.pt (x i)
  let C : ℝ → E.Space := concatCurve w γ m
  have hClen : curveLength C 0 m = ∑ j ∈ Finset.range m, pathLength (γ j) :=
    curveLength_concatCurve w γ m
  let Q : ℝ → Space d := fun t => E.val (C (m * t))
  have hlink (j : ℕ) (hj : j < m) : pathLength (γ j) ≤ l j + 4 * ENNReal.ofReal δr := by
    have h1 := (hγ j).le
    have h2 := (hrn j (Finset.mem_range.mpr hj)).le
    have h3 := hD_link j hj
    calc pathLength (γ j) ≤ E (x j, x (j + 1)) + ENNReal.ofReal δr := h1
      _ ≤ (D (x j, x (j + 1)) + ENNReal.ofReal δr) + ENNReal.ofReal δr := by gcongr
      _ ≤ ((l j + 2 * ENNReal.ofReal δr) + ENNReal.ofReal δr) + ENNReal.ofReal δr := by gcongr
      _ = l j + 4 * ENNReal.ofReal δr := by ring
  have h4δ : 4 * ENNReal.ofReal δr ≤ ENNReal.ofReal (b / 8) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hlink_b (j : ℕ) (hj : j < m) : pathLength (γ j) < ENNReal.ofReal b := by
    calc pathLength (γ j) ≤ l j + 4 * ENNReal.ofReal δr := hlink j hj
      _ < ENNReal.ofReal (b / 4) + ENNReal.ofReal (b / 8) :=
          ENNReal.add_lt_add_of_lt_of_le
            (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) (hpiece j hj).1 h4δ
      _ = ENNReal.ofReal (b / 4 + b / 8) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal (by linarith)
  -- Each link stays within a/4 of its rational start.
  have hnear (j : ℕ) (hj : j < m) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      dist (x j) (E.val ((γ j).extend s)) < a / 4 := by
    by_contra hfar
    push Not at hfar
    let R : ℝ → Space d := pathCurve E (γ j)
    have hRc : ContinuousOn R (Icc 0 1) :=
      ((hval n).comp (γ j).continuous_extend).continuousOn
    have hR0 : R 0 = x j := pathCurve_zero E (γ j)
    have hRH : R 0 ∈ cthickening a (P '' Icc 0 1) := by
      rw [hR0]
      exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem P (hnode_mem j))
        ((hqdist j).le.trans (by linarith))
    have hlow := hbn R 0 1 zero_le_one hRc hRH ⟨s, hs, by rw [hR0]; exact hfar⟩
    rw [pathCurve_len] at hlow
    exact (not_lt_of_ge hlow) (hlink_b j hj)
  have herr : ∀ t ∈ Icc (0 : ℝ) 1, dist (Q t) (P t) < a := by
    intro t ht
    have hmt : (m : ℝ) * t ∈ Icc (0 : ℝ) m :=
      ⟨mul_nonneg hmR.le ht.1, by nlinarith [ht.2]⟩
    obtain ⟨j, hj, hjt, hCj⟩ := concatCurve_mem w γ m hm hmt
    have hQt : Q t = E.val ((γ j).extend ((m : ℝ) * t - j)) := by
      change E.val (C (m * t)) = _
      rw [show C (m * t) = _ from hCj]
    have hs : (m : ℝ) * t - j ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hjt.1], by linarith [hjt.2]⟩
    have htpiece : t ∈ Icc (node j) (node (j + 1)) := by
      rw [hnode_eq j hj.le, hnode_eq (j + 1) hj]
      push_cast
      constructor
      · rw [div_le_iff₀ hmR]; linarith [hjt.1]
      · rw [le_div_iff₀ hmR]; linarith [hjt.2]
    have hnodepiece : node j ∈ Icc (node j) (node (j + 1)) :=
      ⟨le_rfl, hnode_mono (Nat.le_succ j)⟩
    have e1 := hnear j hj _ hs
    have e2 := hqdist j
    have e3 := (hpiece j hj).2 (node j) hnodepiece t htpiece
    rw [hQt]
    calc dist (E.val ((γ j).extend ((m : ℝ) * t - j))) (P t)
        ≤ dist (E.val ((γ j).extend ((m : ℝ) * t - j))) (x j) +
          (dist (x j) (P (node j)) + dist (P (node j)) (P t)) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ < a / 4 + (a / 4 + a / 4) := by
          rw [dist_comm]
          gcongr
      _ < a := by linarith
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨zero_le_one, ((continuous_concatCurve w γ m).comp
      (continuous_const.mul continuous_id)).continuousOn⟩
  · have hcomp : E.len Q 0 1 = curveLength C 0 m := by
      have h := curveLength_comp_of_continuousOn_monotoneOn C (φ := fun t => (m : ℝ) * t)
        zero_le_one (continuous_const.mul continuous_id).continuousOn
        (fun s _ t _ hst => mul_le_mul_of_nonneg_left hst hmR.le)
      simp only [mul_zero, mul_one] at h
      exact h
    have hsum : ∑ j ∈ Finset.range m, l j = D.toExtMetric.len P 0 1 := by
      have h := sum_curveLength_eq (D.toExtMetric.pt ∘ P) hnode_mono m
      rw [hnode0, hnodem] at h
      exact h
    rw [hcomp, hClen]
    calc ∑ j ∈ Finset.range m, pathLength (γ j)
        ≤ ∑ j ∈ Finset.range m, (l j + 4 * ENNReal.ofReal δr) :=
          Finset.sum_le_sum fun j hj => hlink j (Finset.mem_range.mp hj)
      _ = D.toExtMetric.len P 0 1 + m * (4 * ENNReal.ofReal δr) := by
          rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ D.toExtMetric.len P 0 1 + ENNReal.ofReal η := by
          gcongr
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h8 : (m : ℝ) * (4 * (η / (8 * m))) = η / 2 := by field_simp; ring
          nlinarith [mul_le_mul_of_nonneg_left hδη (by positivity : (0 : ℝ) ≤ 4 * m)]
  · exact herr
  · intro t ht
    exact hO t ht (mem_ball.mpr (herr t ht))
  · intro q' hq'
    have hC0 : C 0 = w 0 := by
      have h := concatCurve_eqOn w γ m 0 hm (show (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) by
        norm_num)
      simp only [Nat.cast_zero, sub_zero, Path.extend_zero] at h
      exact h
    have hQ0 : Q 0 = x 0 := by
      change E.val (C (m * 0)) = x 0
      rw [mul_zero, hC0]; rfl
    rw [hQ0]
    have h := hqrat 0 q' (by rw [hnode0]; exact hq')
    rwa [hnode0] at h
  · intro q' hq'
    have hQ1 : Q 1 = x m := by
      change E.val (C (m * 1)) = x m
      rw [mul_one, show C m = w m from concatCurve_of_ge w γ m m le_rfl]; rfl
    rw [hQ1]
    have h := hqrat m q' (by rw [hnodem]; exact hq')
    rwa [hnodem] at h

/-- **S15's `QuantitativeRationalLinkRecoveryInput` for possibly singular original metrics.** The
original sequence `Dn` consists of length metrics with Euclidean-continuous points; it may take
infinite values. It epi-converges to the lsc limit `D`, whose rational distances it approximates.
`D` has Euclidean-bounded unit balls and rational points intrinsically near each nonsingular point
(Proposition 12.7 for the limit). -/
theorem quantitativeRationalLinkRecoveryInput_singular {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : EpigraphConvergenceInput Dn D.toExtMetric)
    (hLen : ∀ n, (Dn n).IsLength) (hval : ∀ n, Continuous (Dn n).val)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hdens : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ)
    (hrat : ∀ p q : Fin d → ℚ,
      Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))) :
    S15.QuantitativeRationalLinkRecoveryInput Dn D.toExtMetric := by
  intro P hP hfin hnc O _ _ a η ha hη hball
  have h := eventual_quantitative_rational_link_recovery_singular D Dn hD hLen hval hbounded
    hdens hrat hP hfin hnc ha hη hball
  filter_upwards [h] with n ⟨Q, hQc, hQlen, hQd, hQO, hQ0, hQ1⟩
  have hQe : ContinuousOn Q (Icc 0 1) := by
    have h2 := (hval n).comp_continuousOn hQc.2
    simpa only [Function.comp_def, ExtMetric.val_pt] using h2
  exact ⟨Q, hQc, hQe, hQO, hQd, hQlen, hQ0, hQ1⟩

/-- **The same for lsc original metrics with bounded unit balls** (canonical weak metrics,
Proposition 12.7), possibly singular. -/
theorem quantitativeRationalLinkRecoveryInput_of_lsc {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → LSCMetric (Space d))
    (hD : EpigraphConvergenceInput (fun n => (Dn n).toExtMetric) D.toExtMetric)
    (hLen : ∀ n, (Dn n).toExtMetric.IsLength)
    (hballs : ∀ n (x : Space d), Bornology.IsBounded {y : Space d | Dn n (y, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hdens : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ)
    (hrat : ∀ p q : Fin d → ℚ,
      Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))) :
    S15.QuantitativeRationalLinkRecoveryInput (fun n => (Dn n).toExtMetric) D.toExtMetric :=
  quantitativeRationalLinkRecoveryInput_singular D _ hD hLen
    (fun n => (Dn n).continuous_val_of_bounded_balls (hballs n)) hbounded hdens hrat

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.eventual_quantitative_rational_link_recovery_singular
#print axioms PositiveQMetric.S11.quantitativeRationalLinkRecoveryInput_singular
#print axioms PositiveQMetric.S11.quantitativeRationalLinkRecoveryInput_of_lsc
