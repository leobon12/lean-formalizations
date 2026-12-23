import NonposCharge.Defs.S16
import NonposCharge.Proofs.S15Sep

/-!
# Lemma 16.5 (`lem:compdet`): one component

Density: two disjoint small balls in every open set. One component: by the link property the paths which leave `x` and `x'` both have finite distance from a path between small balls about `x` and `x'`.
Separability is Lemma 15.12 (`exists_countable_dense_nonsing`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- Every ball contains a rational ball. -/
theorem exists_rational_ball (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ (w : Space d) (s : ℚ), IsRationalPt w ∧ 0 < s ∧ Metric.closedBall w (s : ℝ) ⊆ Metric.closedBall z r := by
  obtain ⟨ϱ, hϱ, h⟩ := exists_obox_sub (d := d) (half_pos hr)
  choose q hq1 hq2 using fun i => exists_rat_btwn (show z i - ϱ < z i + ϱ by linarith)
  obtain ⟨s, hs0, hs⟩ := exists_rat_btwn (half_pos hr)
  have hw : dist (WithLp.toLp 2 fun i => (q i : ℝ) : Space d) z < r / 2 := h z _ fun i => by
    change |(q i : ℝ) - z i| < ϱ
    rw [abs_lt]; constructor <;> linarith [hq1 i, hq2 i]
  refine ⟨WithLp.toLp 2 fun i => (q i : ℝ), s, fun i => ⟨q i, rfl⟩, by exact_mod_cast hs0, fun y hy => ?_⟩
  have h1 : dist y (WithLp.toLp 2 fun i => (q i : ℝ) : Space d) ≤ s := hy
  have h2 := dist_triangle y (WithLp.toLp 2 fun i => (q i : ℝ) : Space d) z
  exact Metric.mem_closedBall.2 (by linarith)

theorem setDist_anti {D : ExtMetric (Space d)} {A A' B B' : Set (Space d)} (hA : A ⊆ A') (hB : B ⊆ B') : setDist D A' B' ≤ setDist D A B :=
  le_iInf₂ fun x hx => le_iInf₂ fun y hy => (iInf₂_le x (hA hx)).trans (iInf₂_le y (hB hy))

/-- **Lemma 16.5** (`lem:compdet`), one component. -/
theorem one_component (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hc : HasContactProperty D) (hl : HasLinkProperty D)
    (hball : ∀ (z z' : Space d) (r r' : ℚ), IsRationalPt z → IsRationalPt z' → 0 < r → 0 < r' →
      Disjoint (Metric.closedBall z (r : ℝ)) (Metric.closedBall z' (r' : ℝ)) →
        setDist D (Metric.closedBall z (r : ℝ)) (Metric.closedBall z' (r' : ℝ)) < ∞) :
    OneSeparableDenseComponent D := by
  have hfin : ∀ (z₁ z₂ : Space d) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) →
      setDist D (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂) < ∞ := by
    intro z₁ z₂ r₁ r₂ h₁ h₂ hdis
    obtain ⟨w₁, s₁, hw₁, hs₁, hsub₁⟩ := exists_rational_ball z₁ h₁
    obtain ⟨w₂, s₂, hw₂, hs₂, hsub₂⟩ := exists_rational_ball z₂ h₂
    exact (setDist_anti hsub₁ hsub₂).trans_lt (hball w₁ w₂ s₁ s₂ hw₁ hw₂ hs₁ hs₂ (hdis.mono hsub₁ hsub₂))
  refine ⟨fun x hx x' hx' => ?_, ?_, ?_⟩
  · -- one component
    rcases eq_or_ne x' x with rfl | hne
    · rw [D.self]; exact ENNReal.zero_lt_top
    obtain ⟨y, hyx, hy⟩ := mem_nonsing_iff.1 hx
    obtain ⟨y', hyx', hy'⟩ := mem_nonsing_iff.1 hx'
    obtain ⟨P, a, b, hP, ha, hb, hPl⟩ := exists_isCurve_len_lt hD.isLength hy
    obtain ⟨P', a', b', hP', ha', hb', hPl'⟩ := exists_isCurve_len_lt hD.isLength hy'
    obtain ⟨i, hi⟩ := exists_coord_ne hyx
    obtain ⟨j, hj⟩ := exists_coord_ne hyx'
    obtain ⟨k, hk⟩ := exists_coord_ne hne
    obtain ⟨r, hr, hr1⟩ := exists_between (lt_min hi (lt_min hj (half_pos hk)))
    obtain ⟨hri, hrj, hrk⟩ : r < |y i - x i| ∧ r < |y' j - x' j| ∧ r < |x' k - x k| / 2 := by simpa only [lt_min_iff] using hr1
    have hdis : Disjoint (cbox x r) (cbox x' r) := disjoint_left.2 fun z hz hz' => by
      have h1 : |z k - x k| ≤ r := hz k
      have h2 : |z k - x' k| ≤ r := hz' k
      have h3 := abs_sub_le (x' k) (z k) (x k)
      rw [abs_sub_comm (x' k) (z k)] at h3
      linarith
    obtain ⟨s, hs, hlink⟩ := hl x r hr
    obtain ⟨s', hs', hlink'⟩ := hl x' r hr
    have hsub : ∀ (z : Space d) (u : ℝ), Metric.closedBall z u ⊆ cbox z u := fun z u w hw m => (abs_coord_le_dist w z m).trans hw
    have hmono : ∀ (z : Space d) {u v : ℝ}, u ≤ v → cbox z u ⊆ cbox z v := fun z u v huv w hw m => (hw m).trans huv
    have hset := hfin x x' s s' hs.1 hs'.1 (hdis.mono ((hsub _ _).trans (hmono x hs.2.le)) ((hsub _ _).trans (hmono x' hs'.2.le)))
    obtain ⟨R, u, v, hR, hu, hv, hRl⟩ := exists_isCurve_setDist hD.isLength hset
    have hRl' : D.len R u v < ∞ := hRl.trans_lt (ENNReal.add_lt_top.2 ⟨hset, ENNReal.one_lt_top⟩)
    have huI : R u ∈ R '' Icc u v := mem_image_of_mem R (left_mem_Icc.2 hR.1)
    have hvI : R v ∈ R '' Icc u v := mem_image_of_mem R (right_mem_Icc.2 hR.1)
    have hxP : x ∈ P '' Icc a b := ⟨a, left_mem_Icc.2 hP.1, ha⟩
    have hyP : y ∈ P '' Icc a b := ⟨b, right_mem_Icc.2 hP.1, hb⟩
    have hxP' : x' ∈ P' '' Icc a' b' := ⟨a', left_mem_Icc.2 hP'.1, ha'⟩
    have hyP' : y' ∈ P' '' Icc a' b' := ⟨b', right_mem_Icc.2 hP'.1, hb'⟩
    have hself : ∀ (z : Space d) {t : ℝ}, 0 < t → z ∈ cbox z t := fun z t ht m => by rw [sub_self, abs_zero]; exact ht.le
    have h1 := hlink P R a b u v hP hR hPl hRl' ⟨x, hxP, hself x hs.1⟩ ⟨R u, huI, hsub _ _ hu⟩
      (fun h => absurd (h hyP i) (not_le.2 hri))
      (fun h => disjoint_left.1 hdis (h hvI) (hmono x' hs'.2.le (hsub _ _ hv))) x hxP (R u) huI
    have h2 := hlink' P' R a' b' u v hP' hR hPl' hRl' ⟨x', hxP', hself x' hs'.1⟩ ⟨R v, hvI, hsub _ _ hv⟩
      (fun h => absurd (h hyP' j) (not_le.2 hrj))
      (fun h => disjoint_left.1 hdis (hmono x hs.2.le (hsub _ _ hu)) (h huI)) x' hxP' (R u) huI
    refine (D.triangle x (R u) x').trans_lt (ENNReal.add_lt_top.2 ⟨h1, ?_⟩)
    rw [D.comm]; exact h2
  · -- separability
    obtain ⟨Q, hQ, h⟩ := exists_countable_dense_nonsing hd hD hc hfin
    refine ⟨Q ∩ nonsing D, inter_subset_right, hQ.mono inter_subset_left, fun x hx e he => ?_⟩
    obtain ⟨p, hp, hxp⟩ := h x hx e he
    refine ⟨p, ⟨hp, ?_⟩, hxp⟩
    rcases eq_or_ne x p with rfl | hne
    · exact hx
    · exact mem_nonsing_iff.2 ⟨x, hne, by rw [D.comm]; exact hxp.trans_le le_top⟩
  · -- density
    refine Metric.dense_iff.2 fun x r hr => ?_
    have h0 : 0 < d := by omega
    let x' : Space d := x + EuclideanSpace.single (⟨0, h0⟩ : Fin d) r
    have hxx : dist x' x = r := by
      rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_of_nonneg hr.le]
    have hdis : Disjoint (Metric.closedBall x (r / 3)) (Metric.closedBall x' (r / 3)) :=
      Metric.closedBall_disjoint_closedBall (by rw [dist_comm, hxx]; linarith)
    obtain ⟨R, u, v, hR, hu, hv, hRl⟩ := exists_isCurve_setDist hD.isLength (hfin x x' _ _ (by positivity) (by positivity) hdis)
    refine ⟨R u, Metric.closedBall_subset_ball (by linarith) hu, mem_nonsing_iff.2 ⟨R v, fun h => disjoint_left.1 hdis hu (h ▸ hv), ?_⟩⟩
    exact (D.le_len R hR.1).trans_lt (hRl.trans_lt
      (ENNReal.add_lt_top.2 ⟨hfin x x' _ _ (by positivity) (by positivity) hdis, ENNReal.one_lt_top⟩))

end NonposCharge.Proofs
