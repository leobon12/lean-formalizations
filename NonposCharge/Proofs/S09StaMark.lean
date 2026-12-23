import NonposCharge.Defs.S11Con
import NonposCharge.Proofs.S09LocB
import NonposCharge.Proofs.S04LawCube

/-!
# Lemma 11.5 (`lem:markshape`), shape of a mark

`mark_shape` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem isCompact_polycube (F : Polycube d) : IsCompact (F : Set (Space d)) := by
  obtain ⟨T, hT⟩ := F.2.1
  rw [hT]
  refine T.finite_toSet.isCompact_biUnion fun q _ => ?_
  obtain ⟨z, hz⟩ := interior_gridCube_nonempty (q.1 : ℝ) q.2
  exact (isCompact_closedBall z _).of_isClosed_subset (isClosed_gridCube _ _) fun x hx =>
    dist_le_of_mem_gridCube hx (interior_subset hz)

/-- Two points on a mark with `D(Q(s),Q(s')) > s' - s`, for a parametrization `Q` by `E`-length. -/
theorem exists_mark_pair {D E : ExtMetric (Space d)} {U : Set (Space d)} (hJ : HasMark D E U) :
    ∃ (Q : ℝ → Space d) (s s' : ℝ), s ≤ s' ∧ E.IsCurve Q s s' ∧ MapsTo Q (Icc s s') U ∧
      E.len Q s s' = ENNReal.ofReal (s' - s) ∧ ENNReal.ofReal (s' - s) < D (Q s, Q s') := by
  obtain ⟨J, a, b, hJc, hJU, hfin, hlt⟩ := hJ
  obtain ⟨Q, σ, hQ, hmono, him, heq, hlen⟩ := exists_length_param E hJc hfin.ne
  set e := (E.len J a b).toReal with he
  have hQU : MapsTo Q (Icc 0 e) U := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := him.ge hr
    have h : J t = Q (σ t) := heq ht
    rw [← h]; exact hJU ht
  by_contra! hcon
  have key : ∀ s ∈ Icc 0 e, ∀ s' ∈ Icc 0 e, s ≤ s' → D (Q s, Q s') ≤ ENNReal.ofReal (s' - s) := fun s hs s' hs' hss =>
    hcon Q s s' hss ⟨hss, hQ.2.mono (Icc_subset_Icc hs.1 hs'.2)⟩ (hQU.mono_left (Icc_subset_Icc hs.1 hs'.2))
      (hlen s s' hs.1 hss hs'.2)
  have hlip : LipschitzOnWith 1 (D.pt ∘ Q) (Icc 0 e) := lip_iff.2 fun s hs s' hs' => by
    rcases le_total s s' with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s hs s' hs' h
    · rw [D.comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s' hs' s hs h
  have h1 : D.len J a b ≤ D.len Q 0 e := by
    change eVariationOn (D.pt ∘ J) (Icc a b) ≤ eVariationOn (D.pt ∘ Q) (Icc 0 e)
    have h2 : EqOn (D.pt ∘ J) ((D.pt ∘ Q) ∘ σ) (Icc a b) := fun t ht => congrArg D.pt (heq ht)
    rw [eVariationOn.eq_of_eqOn h2]
    exact eVariationOn.comp_le_of_monotoneOn _ σ hmono fun t ht => him.le ⟨t, ht, rfl⟩
  have h2 := h1.trans (len_le_of_lip hlip)
  rw [sub_zero, he, ENNReal.ofReal_toReal hfin.ne] at h2
  exact absurd hlt (not_lt.2 h2)

/-- An injective geodesic of `E` in a compact set `V`, for two different points at finite distance in `V`. -/
theorem exists_injective_geodesic {E : ExtMetric (Space d)} (hE : IsLocallyRegular E) {V : Set (Space d)} (hV : IsCompact V)
    {x y : Space d} (h : intDist E V x y < ∞) : ∃ (Q : ℝ → Space d) (e : ℝ), 0 ≤ e ∧ E.IsCurve Q 0 e ∧ InjOn Q (Icc 0 e) ∧
      MapsTo Q (Icc 0 e) V ∧ Q 0 = x ∧ Q e = y ∧ E.len Q 0 e = ENNReal.ofReal e ∧ intDist E V x y = ENNReal.ofReal e := by
  obtain ⟨P, a, b, hP, hPV, hPa, hPb, hlenP⟩ := exists_geodesic_compact hE hV h
  have hfin : E.len P a b ≠ ∞ := by rw [hlenP]; exact h.ne
  obtain ⟨Q, σ, hQ, hmono, him, heq, hlen⟩ := exists_length_param E hP hfin
  have he : intDist E V x y = ENNReal.ofReal (E.len P a b).toReal := by rw [ENNReal.ofReal_toReal hfin, hlenP]
  set e := (E.len P a b).toReal
  have he0 : 0 ≤ e := hQ.1
  have ha : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 hP.1
  have hσ : ∀ t ∈ Icc a b, σ t ∈ Icc 0 e := fun t ht => him.le ⟨t, ht, rfl⟩
  have hσa : σ a = 0 := by
    obtain ⟨t, ht, h0⟩ := him.ge (left_mem_Icc.2 he0)
    exact le_antisymm (h0 ▸ hmono ha ht ht.1) (hσ a ha).1
  have hσb : σ b = e := by
    obtain ⟨t, ht, h0⟩ := him.ge (right_mem_Icc.2 he0)
    exact le_antisymm (hσ b hb).2 (h0 ▸ hmono ht hb ht.2)
  have hQ0 : Q 0 = x := by rw [← hPa, heq ha, Function.comp_apply, hσa]
  have hQe : Q e = y := by rw [← hPb, heq hb, Function.comp_apply, hσb]
  have hQV : MapsTo Q (Icc 0 e) V := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := him.ge hr
    have h : P t = Q (σ t) := heq ht
    rw [← h]; exact hPV ht
  have hsub : ∀ r r' : ℝ, 0 ≤ r → r ≤ r' → r' ≤ e → intDist E V (Q r) (Q r') ≤ ENNReal.ofReal (r' - r) :=
    fun r r' h0 h1 h2 => by
      rw [← hlen r r' h0 h1 h2]
      exact intDist_le_len ⟨h1, hQ.2.mono (Icc_subset_Icc h0 h2)⟩ (hQV.mono_left (Icc_subset_Icc h0 h2))
  have hne : ∀ r r' : ℝ, 0 ≤ r → r < r' → r' ≤ e → Q r ≠ Q r' := fun r r' h0 h1 h2 hrr => by
    have h3 : intDist E V x y ≤ intDist E V (Q 0) (Q r) + intDist E V (Q r') (Q e) := by
      rw [hQ0, hQe, ← hrr]; exact internalEDist_triangle _ _ _ _
    have h4 := h3.trans (add_le_add (hsub 0 r le_rfl h0 (h1.le.trans h2)) (hsub r' e (h0.trans h1.le) h2 le_rfl))
    rw [he, ← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
    linarith
  refine ⟨Q, e, he0, hQ, fun r hr r' hr' hrr => ?_, hQV, hQ0, hQe, ?_, he⟩
  · rcases lt_trichotomy r r' with h1 | h1 | h1
    · exact absurd hrr (hne r r' hr.1 h1 hr'.2)
    · exact h1
    · exact absurd hrr.symm (hne r' r hr'.1 h1 hr.2)
  · rw [hlen 0 e le_rfl he0 le_rfl, sub_zero]

theorem tendsto_radius : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem iInter_cbox_radius (x : Space d) : ⋂ n : ℕ, cbox x (1 / ((n : ℝ) + 1)) = {x} := by
  refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun n i => by
    rw [sub_self, abs_zero]; positivity))
  refine mem_singleton_iff.2 (PiLp.ext fun i => ?_)
  have h : |z i - x i| ≤ 0 := ge_of_tendsto' tendsto_radius fun n => mem_iInter.1 hz n i
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

theorem eventually_cbox_sub {x : Space d} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, cbox x (1 / ((n : ℝ) + 1)) ⊆ Metric.ball x ε := by
  obtain ⟨ϱ, hϱ, h⟩ := exists_obox_sub (d := d) hε
  filter_upwards [tendsto_radius.eventually (gt_mem_nhds hϱ)] with n hn z hz
  exact h x z fun i => (hz i).trans_lt hn

set_option linter.unusedVariables false in
/-- **Lemma 11.5** (`lem:markshape`), shape of a mark. The assumption `3 ≤ d` is not used. -/
theorem mark_shape (hd : 3 ≤ d) (D E : ExtMetric (Space d)) (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (U : Set (Space d))
    (hU : IsOpen U) (hJ : HasMark D E U) :
    ∃ (Js : ℝ → Space d) (a b : ℝ) (F : Polycube d) (r cm : ℝ), E.IsCurve Js a b ∧ InjOn Js (Icc a b) ∧ MapsTo Js (Icc a b) U ∧ Js a ≠ Js b ∧
      (F : Set (Space d)) ⊆ U ∧ MapsTo Js (Icc a b) (interior (F : Set (Space d))) ∧ 0 < r ∧ cm ∈ Ioo (0 : ℝ) 1 ∧
      Disjoint (cbox (Js a) r) (cbox (Js b) r) ∧ cbox (Js a) r ⊆ interior (F : Set (Space d)) ∧ cbox (Js b) r ⊆ interior (F : Set (Space d)) ∧
      0 < E.len Js a b ∧ E.len Js a b < ∞ ∧
      ENNReal.ofReal (1 + 2 * cm) * E.len Js a b ≤ intSetDist D F (cbox (Js a) r) (cbox (Js b) r) := by
  obtain ⟨Q, s, s', hss, hQ, hQU, hQlen, hlt⟩ := exists_mark_pair hJ
  set V := Q '' Icc s s' with hV
  have hQc := isCurve_continuousOn hE hQ
  have hVc : IsCompact V := isCompact_Icc.image_of_continuousOn hQc
  have hVconn : IsConnected V := (isConnected_Icc hss).image Q hQc
  have hEV : intDist E V (Q s) (Q s') ≤ ENNReal.ofReal (s' - s) := by
    rw [← hQlen]; exact intDist_le_len hQ fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨Js, e, he0, hJs, hinj, hJV, hJ0, hJe, hJlen, hdist⟩ :=
    exists_injective_geodesic hE hVc (hEV.trans_lt ENNReal.ofReal_lt_top)
  have hne : Q s ≠ Q s' := fun h => by
    rw [h, D.self] at hlt; exact absurd hlt not_lt_zero
  have he : 0 < e := he0.lt_of_ne fun h => hne (by rw [← hJ0, ← hJe, ← h])
  obtain ⟨F, hVF, hFU, -⟩ := exists_polycube hVc hVconn hU (image_subset_iff.2 hQU)
  have hDF : ENNReal.ofReal e < intDist D F (Q s) (Q s') := by
    rw [← hdist]
    exact (hEV.trans_lt hlt).trans_le (edist_le_internalEDist _ (D.pt (Q s)) (D.pt (Q s')))
  obtain ⟨c, hc1, hc2⟩ := exists_between hDF
  have hct : c ≠ ∞ := (hc2.trans_le le_top).ne
  have hec : e < c.toReal := (ENNReal.ofReal_lt_iff_lt_toReal he0 hct).1 hc1
  have hlim : Tendsto (fun n : ℕ => intSetDist D F (cbox (Q s) (1 / ((n : ℝ) + 1))) (cbox (Q s') (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (intDist D F (Q s) (Q s'))) := by
    have hanti : ∀ x : Space d, Antitone fun n : ℕ => cbox x (1 / ((n : ℝ) + 1)) := fun x n m hnm z hz i =>
      (hz i).trans (one_div_le_one_div_of_le (by positivity) (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
                                                                 linarith))
    have h := tendsto_intSetDist hD (G := fun _ => (F : Set (Space d))) (fun _ => isCompact_polycube F) antitone_const
      (iInter_const _) (fun n : ℕ => HigherDimLQGMetric.DGZ.isCompact_cbox (Q s) (1 / ((n : ℝ) + 1)))
      (fun n : ℕ => HigherDimLQGMetric.DGZ.isCompact_cbox (Q s') (1 / ((n : ℝ) + 1))) (hanti _) (hanti _)
    rw [iInter_cbox_radius, iInter_cbox_radius] at h
    simpa only [intSetDist, iInf_singleton] using h
  have hint : ∀ x ∈ V, ∀ᶠ n : ℕ in atTop, cbox x (1 / ((n : ℝ) + 1)) ⊆ interior (F : Set (Space d)) := fun x hx => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x (hVF hx)
    exact (eventually_cbox_sub hε).mono fun n hn => hn.trans hb
  have hδ : 0 < dist (Q s) (Q s') / 2 := half_pos (dist_pos.2 hne)
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := ((hlim.eventually (lt_mem_nhds hc2)).and ((hint (Q s) ⟨s, left_mem_Icc.2 hss, rfl⟩).and
    ((hint (Q s') ⟨s', right_mem_Icc.2 hss, rfl⟩).and ((eventually_cbox_sub (x := Q s) hδ).and
      (eventually_cbox_sub (x := Q s') hδ))))).exists
  set cm := min (1 / 2) ((c.toReal - e) / (2 * e)) with hcm
  have hcm0 : 0 < cm := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hcm1 : cm ≤ 1 / 2 := min_le_left _ _
  have hcm2 : cm * (2 * e) ≤ c.toReal - e := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  refine ⟨Js, 0, e, F, 1 / ((n : ℝ) + 1), cm, hJs, hinj, fun t ht => hFU (interior_subset (hVF (hJV ht))), ?_, hFU,
    fun t ht => hVF (hJV ht), by positivity, ⟨hcm0, by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ0, hJe]; exact hne
  · rw [hJ0, hJe]; exact (Metric.ball_disjoint_ball (by linarith)).mono h4 h5
  · rw [hJ0]; exact h2
  · rw [hJe]; exact h3
  · rw [hJlen]; exact ENNReal.ofReal_pos.2 he
  · rw [hJlen]; exact ENNReal.ofReal_lt_top
  · rw [hJ0, hJe, hJlen, ← ENNReal.ofReal_mul (by linarith)]
    refine le_trans ?_ h1.le
    rw [← ENNReal.ofReal_toReal hct]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end NonposCharge.Proofs
