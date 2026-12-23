import NonposCharge.Defs.S09
import PositiveQMetric.Appendix.B1

/-!
# Lemma 14.1 (`lem:axregular`), the pathwise part

Two lsc extended metrics `D`, `D₂` with `D = w' · D₂`, where `D₂` has large distances between a ball and the next sphere: then `D₂`-paths of finite
length are Euclidean continuous (Sierpinski), and `D` is locally regular. No regularity of `w'` is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Function

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- An lsc metric has a positive infimum over a compact set of pairs of distinct points. -/
theorem iInf_compact_pos (D : LSCMetric (Space d)) {S : Set (Space d × Space d)} (hS : IsCompact S)
    (hne : ∀ p ∈ S, p.1 ≠ p.2) : 0 < ⨅ p ∈ S, D p := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  · obtain ⟨p, hp, hmin⟩ := (D.lowerSemicontinuous.lowerSemicontinuousOn S).exists_isMinOn h hS
    refine lt_of_lt_of_le ?_ (le_iInf₂ fun q hq => hmin hq)
    exact pos_iff_ne_zero.2 fun h0 => hne p hp ((D.toExtMetric.eq_zero_iff p.1 p.2).1 h0)

/-- The arclength measure of a piece of a path is the restricted arclength measure. -/
theorem arclengthMeasure_sub {X : Type*} [EMetricSpace X] {Q : ℝ → X} {a b s t : ℝ} (hab : a ≤ b)
    (hQ : ContinuousOn Q (Icc a b)) (hL : curveLength Q a b ≠ ⊤) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hQ' : ContinuousOn Q (Icc s t)) (hL' : curveLength Q s t ≠ ⊤) :
    curveArclengthMeasure Q hst hQ' hL' = (curveArclengthMeasure Q hab hQ hL).restrict (Ioc s t) := by
  have hfin : IsFiniteMeasure (curveArclengthMeasure Q hst hQ' hL') :=
    ⟨by rw [curveArclengthMeasure_univ]; exact hL'.lt_top⟩
  have hself : curveArclengthMeasure Q hst hQ' hL' = (curveArclengthMeasure Q hst hQ' hL').restrict (Ioc s t) := by
    rw [curveArclengthMeasure, Measure.restrict_restrict measurableSet_Ioc, inter_self]
  refine Measure.ext_of_Ioc _ _ fun u v _ => ?_
  rw [hself, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
  rcases le_or_gt (u ⊔ s) (v ⊓ t) with h | h
  · have h1 : s ≤ u ⊔ s := le_sup_right
    have h2 : v ⊓ t ≤ t := inf_le_right
    rw [curveArclengthMeasure_Ioc Q hst hQ' hL' ⟨h1, h.trans h2⟩ ⟨h1.trans h, h2⟩ h,
      curveArclengthMeasure_Ioc Q hab hQ hL ⟨has.trans h1, (h.trans h2).trans htb⟩ ⟨has.trans (h1.trans h), h2.trans htb⟩ h]
  · rw [Ioc_eq_empty (not_lt.2 h.le), measure_empty, measure_empty]

/-- The weighted distance of two points of a path is at most the weighted length of the path. -/
theorem weyl_le_sub (D : ExtMetric (Space d)) (w : Space d → ℝ) {P : ℝ → Space d} {a b s t : ℝ} (hP : D.IsCurve P a b)
    (hL : D.len P a b ≠ ∞) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) : weyl D w (P s, P t) ≤ arcIntegral D w P hP hL := by
  have hP' : D.IsCurve P s t := ⟨hst, hP.2.mono (Icc_subset_Icc has htb)⟩
  have hL' : D.len P s t ≠ ∞ := ne_top_of_le_ne_top hL (curveLength_mono (D.pt ∘ P) has htb)
  refine (weyl_le D w hP' hL').trans ?_
  unfold arcIntegral
  rw [arclengthMeasure_sub hP.1 hP.2 hL has hst htb hP'.2 hL']
  exact setLIntegral_le_lintegral _ _

/-- Step 2: a large weight outside the ball of radius `n` makes the distance from this ball to the next sphere at least `n`. -/
theorem weyl_shell_ge (D : LSCMetric (Space d)) {w : Space d → ℝ} {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hD : ∀ x ∈ Metric.closedBall (0 : Space d) n, ∀ y ∈ Metric.sphere (0 : Space d) (n + 1), ENNReal.ofReal c ≤ D (x, y))
    (hw : ∀ z : Space d, (n : ℝ) ≤ ‖z‖ → n / c ≤ w z) {x y : Space d} (hx : x ∈ Metric.closedBall (0 : Space d) n)
    (hy : y ∈ Metric.sphere (0 : Space d) (n + 1)) : (n : ℝ≥0∞) ≤ weyl D.toExtMetric w (x, y) := by
  refine le_weyl fun P a b hP hL ha hb => ?_
  simp only at ha hb
  have hcl := isClosed_preimage_of_isCurve D hP (isCompact_closedBall (0 : Space d) (n : ℝ))
  obtain ⟨τ, ⟨hτ, hτn⟩, hgr⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest
    ⟨a, left_mem_Icc.2 hP.1, by rw [mem_preimage, ha]; exact hx⟩
  have hpiece : ∀ t ∈ Ioc τ b, ENNReal.ofReal (n / c) ≤ ENNReal.ofReal (w (P t)) := fun t ht => by
    refine ENNReal.ofReal_le_ofReal (hw _ ?_)
    by_contra h
    refine absurd (hgr ⟨⟨hτ.1.trans ht.1.le, ht.2⟩, ?_⟩) (not_le.2 ht.1)
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact (not_le.1 h).le
  calc (n : ℝ≥0∞) = ENNReal.ofReal (n / c) * ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hc.ne', ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (n / c) * D.toExtMetric.len P τ b := by
        refine mul_le_mul' le_rfl ((hD _ hτn _ (hb ▸ hy)).trans ?_)
        exact D.toExtMetric.le_len P hτ.2
    _ = ENNReal.ofReal (n / c) * curveArclengthMeasure (D.toExtMetric.pt ∘ P) hP.1 hP.2 hL (Ioc τ b) := by
        rw [curveArclengthMeasure_Ioc _ hP.1 hP.2 hL hτ (right_mem_Icc.2 hP.1) hτ.2]; rfl
    _ ≤ ∫⁻ t in Ioc τ b, ENNReal.ofReal (w (P t)) ∂(curveArclengthMeasure (D.toExtMetric.pt ∘ P) hP.1 hP.2 hL) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ioc hpiece
    _ ≤ arcIntegral D.toExtMetric w P hP hL := setLIntegral_le_lintegral _ _

/-- Step 1(ii): a path of an lsc metric with bounded image is Euclidean continuous. -/
theorem continuousOn_of_bounded (D : LSCMetric (Space d)) {P : ℝ → Space d} {a b : ℝ} (hP : D.toExtMetric.IsCurve P a b)
    {R : ℝ} (hR : ∀ t ∈ Icc a b, ‖P t‖ ≤ R) : ContinuousOn P (Icc a b) := by
  refine continuousOn_iff_isClosed.2 fun F hF => ⟨Icc a b ∩ P ⁻¹' (F ∩ Metric.closedBall 0 R),
    isClosed_preimage_of_isCurve D hP ((isCompact_closedBall 0 R).inter_left hF), ?_⟩
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, h1, by rw [Metric.mem_closedBall, dist_zero_right]; exact hR t h2⟩, h2⟩
  · rintro ⟨⟨-, h1, -⟩, h2⟩; exact ⟨h1, h2⟩

/-- Step 3: if the distance from the ball of radius `n` to the next sphere is at least `n` for large `n`, then paths of finite length are Euclidean
continuous, by the theorem of Sierpinski. -/
theorem continuousOn_of_shells (D : LSCMetric (Space d)) {N : ℕ}
    (hD : ∀ n : ℕ, N ≤ n → ∀ x ∈ Metric.closedBall (0 : Space d) n, ∀ y ∈ Metric.sphere (0 : Space d) (n + 1), (n : ℝ≥0∞) ≤ D (x, y))
    {P : ℝ → Space d} {a b : ℝ} (hP : D.toExtMetric.IsCurve P a b) (hL : D.toExtMetric.len P a b ≠ ∞) :
    ContinuousOn P (Icc a b) := by
  obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt hL
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖P a‖
  set M := max N (max n₁ n₂) with hM
  have hMN : N ≤ M := le_max_left _ _
  have hM1 : n₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : n₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmiss : ∀ k : ℕ, ∀ t ∈ Icc a b, ‖P t‖ ≠ (M + k : ℕ) + 1 := fun k t ht he => by
    have h1 := hD (M + k) (hMN.trans (Nat.le_add_right _ _)) (P a) (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hn₂.trans (by exact_mod_cast hM2.trans (Nat.le_add_right _ _))) (P t) (by rw [mem_sphere_zero_iff_norm]; exact he)
    have h2 : D (P a, P t) ≤ D.toExtMetric.len P a b :=
      (D.toExtMetric.le_len P ht.1).trans (curveLength_mono (D.toExtMetric.pt ∘ P) le_rfl ht.2)
    have h3 : (n₁ : ℝ≥0∞) ≤ (M + k : ℕ) := by exact_mod_cast hM1.trans (Nat.le_add_right _ _)
    exact absurd (h3.trans (h1.trans h2)) (not_le.2 hn₁)
  let K : ℕ → Set (Space d) := fun k => {z | ‖z‖ ≤ (M + k : ℕ) + 1 ∧ (k ≠ 0 → (M + k : ℕ) ≤ ‖z‖)}
  have hKc : ∀ k, IsCompact (K k) := fun k => by
    refine (isCompact_closedBall (0 : Space d) ((M + k : ℕ) + 1)).of_isClosed_subset ?_ fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.1
    refine (isClosed_le continuous_norm continuous_const).inter ?_
    by_cases hk : k = 0
    · have h : {z : Space d | k ≠ 0 → ((M + k : ℕ) : ℝ) ≤ ‖z‖} = univ := eq_univ_of_forall fun z h => absurd hk h
      change IsClosed {z : Space d | k ≠ 0 → ((M + k : ℕ) : ℝ) ≤ ‖z‖}
      rw [h]; exact isClosed_univ
    · have h : {z : Space d | k ≠ 0 → ((M + k : ℕ) : ℝ) ≤ ‖z‖} = {z | ((M + k : ℕ) : ℝ) ≤ ‖z‖} :=
        Set.ext fun z => ⟨fun h => h hk, fun h _ => h⟩
      change IsClosed {z : Space d | k ≠ 0 → ((M + k : ℕ) : ℝ) ≤ ‖z‖}
      rw [h]; exact isClosed_le continuous_const continuous_norm
  have hdisj : ∀ i j : ℕ, i < j → Disjoint (Icc a b ∩ P ⁻¹' K i) (Icc a b ∩ P ⁻¹' K j) := fun i j hij => by
    refine disjoint_left.2 fun t hi hj => ?_
    have h1 := hj.2.2 (by omega)
    have h2 : ((M + i : ℕ) : ℝ) + 1 ≤ (M + j : ℕ) := by exact_mod_cast (by omega : M + i + 1 ≤ M + j)
    exact hmiss i t hi.1 (le_antisymm hi.2.1 (h2.trans h1))
  obtain ⟨k, hk⟩ := Appendix.sierpinski_Icc (a := a) (b := b) (fun k => Icc a b ∩ P ⁻¹' K k)
    (fun k => isClosed_preimage_of_isCurve D hP (hKc k)) (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj i j h
      · exact (hdisj j i h).symm) (fun t ht => by
      by_cases h : ‖P t‖ ≤ (M + 0 : ℕ) + 1
      · exact mem_iUnion.2 ⟨0, ht, h, fun h => absurd rfl h⟩
      · have h' := not_le.1 h
        have hMf : M + 1 ≤ ⌊‖P t‖⌋₊ := Nat.le_floor (by push_cast at h' ⊢; linarith)
        refine mem_iUnion.2 ⟨⌊‖P t‖⌋₊ - M, ht, ?_, fun _ => ?_⟩
        · rw [Nat.add_sub_cancel' (by omega)]; exact (Nat.lt_floor_add_one _).le
        · rw [Nat.add_sub_cancel' (by omega)]; exact Nat.floor_le (norm_nonneg _))
  exact continuousOn_of_bounded D hP fun t ht => (hk ht).2.1

/-- Step 4: the conclusion for one realization. -/
theorem isLocallyRegular_of_shells (D D₂ : LSCMetric (Space d)) (hlen : D.toExtMetric.IsLength) {w : Space d → ℝ}
    (hw : ∀ x y, D (x, y) = weyl D₂.toExtMetric w (x, y)) {N : ℕ}
    (hD : ∀ n : ℕ, N ≤ n → ∀ x ∈ Metric.closedBall (0 : Space d) n, ∀ y ∈ Metric.sphere (0 : Space d) (n + 1),
      (n : ℝ≥0∞) ≤ D₂ (x, y)) : IsLocallyRegular D.toExtMetric where
  isLength := hlen
  lsc_below V _ := by
    refine ⟨1, one_pos, fun x y x₀ y₀ _ _ _ _ hx hy _ => ?_⟩
    have h1 : Tendsto (fun n => (x n, y n)) atTop (𝓝 (x₀, y₀)) := hx.prodMk_nhds hy
    exact (lowerSemicontinuousAt_iff_le_liminf.1 (D.lowerSemicontinuous (x₀, y₀))).trans (liminf_le_liminf_of_le h1)
  escape_pos V hV ϱ hϱ := by
    let g : Space d × (Fin d → ℝ) → Space d × Space d := fun q => (q.1, q.1 + WithLp.toLp 2 q.2)
    have hg : Continuous g := continuous_fst.prodMk (continuous_fst.add ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    have hS : IsCompact (g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ)) := (hV.prod (isCompact_sphere _ _)).image hg
    refine (iInf_compact_pos D hS ?_).trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    · rintro _ ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩ h
      have h1 : x = x + WithLp.toLp 2 u := h
      have h2 : WithLp.toLp 2 u = (0 : Space d) := by simpa using h1.symm
      have h3 : u = 0 := congrArg WithLp.ofLp h2
      rw [mem_sphere_zero_iff_norm, h3, norm_zero] at hu
      exact hϱ.ne hu
    · change _ ≤ D (x, y)
      rw [hw]
      refine le_weyl fun P a b hP hL ha hb => ?_
      simp only at ha hb
      have hc := continuousOn_of_shells D₂ hD hP hL
      let r : ℝ → ℝ := fun t => ‖WithLp.ofLp (P t) - WithLp.ofLp x‖
      have hr : ContinuousOn r (Icc a b) :=
        (((PiLp.continuous_ofLp 2 _).comp_continuousOn hc).sub continuousOn_const).norm
      have hra : r a = 0 := by simp only [r, ha, sub_self, norm_zero]
      have hrb : ϱ ≤ r b := by
        by_contra h
        refine hy fun i => ?_
        have h1 := norm_le_pi_norm (WithLp.ofLp (P b) - WithLp.ofLp x) i
        rw [hb] at h1
        exact h1.trans_lt (hb ▸ not_le.1 h)
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hP.1 hr ⟨hra.le.trans hϱ.le, hrb⟩
      have hmem : (x, P t) ∈ g '' (V ×ˢ Metric.sphere (0 : Fin d → ℝ) ϱ) := by
        refine ⟨(x, WithLp.ofLp (P t) - WithLp.ofLp x), ⟨hx, mem_sphere_zero_iff_norm.2 hrt⟩, Prod.ext rfl ?_⟩
        change x + WithLp.toLp 2 (WithLp.ofLp (P t) - WithLp.ofLp x) = P t
        rw [WithLp.toLp_sub]; simp
      refine (iInf₂_le (x, P t) hmem).trans ?_
      rw [hw, ← ha]
      exact weyl_le_sub D₂.toExtMetric w hP hL le_rfl ht.1 ht.2

end NonposCharge.Proofs
