import AlmostSureLFPP.BorDet

/-!
# Step C11: the weights: `e^{ψg}T_n → e^{ψg}·L` for every bounded continuous `g` (one realization)

* `Cfg.near`: for points at small `L`-distance the limit of the weighted metrics is at most `e^{ψ(g+η)}` times `L`: almost shortest curves of `T_n` stay near.
* `Cfg.weyl_le`: a chain along an almost shortest curve; `Cfg.weyl`: equality, by the same with the weight `-g`.
* `Cfg.lim`: the setting `Skel.Lim` of J19 with the constant `1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open NonposCharge.Proofs.Bind (isCurve_sub len_mono cbox_trans cbox_le cbox_symm exists_exit)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Lcz (W)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor
variable {d : ℕ} {ψ : ℝ} {φ : ℕ → C(Space d, ℝ)} {L L' : LSC d} {D D' : LSCMetric (Space d)} {g : C(Space d, ℝ)}

/-- continuity of `g`, uniform on a cube -/
theorem osc_cube (g : C(Space d, ℝ)) (R : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u ∈ cbox (0 : Space d) R, ∀ v ∈ cbox u δ, g v ≤ g u + η := by
  by_contra! hno
  choose u hu v hv huv using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity) (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨u₀, -, s, hs, h1⟩ := (isCompact_cbox (0 : Space d) R).tendsto_subseq hu
  have h2 : Tendsto (fun n => dist (v (s n)) (u (s n))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => WithLp.toLp 2 (WithLp.ofLp (v (s n) - u (s n)))) atTop (𝓝 (0 : Space d)) := by
      refine ((PiLp.continuous_toLp 2 _).tendsto 0).comp (tendsto_pi_nhds.2 fun i => ?_)
      refine squeeze_zero_norm (fun n => (hv (s n) i)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hs.tendsto_atTop)
    have h4 := h3.norm
    simpa [dist_eq_norm] using h4
  have h3 : Tendsto (fun n => v (s n)) atTop (𝓝 u₀) := (tendsto_iff_of_dist (by simpa [dist_comm] using h2)).1 h1
  have h4 := le_of_tendsto_of_tendsto' (((g.continuous.tendsto u₀).comp h1).add_const η) ((g.continuous.tendsto u₀).comp h3) fun n => (huv (s n)).le
  linarith

theorem le_dist_of_not_obox {x y : Space d} {δ : ℝ} (h : y ∉ obox x δ) : δ ≤ dist x y := by
  by_contra! h1
  exact h fun i => (Prt.dist_coord i).trans_lt (by rwa [dist_comm])

/-- **short distances** -/
theorem Cfg.near (h : Cfg ψ φ L D) (h' : Cfg ψ (fun n => φ n + g) L' D') (R : ℝ) {η : ℝ} (hη : 0 < η) : ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ cbox (0 : Space d) R, ∀ v, h.met (u, v) < ENNReal.ofReal κ →
    L' (u, v) ≤ ENNReal.ofReal (Real.exp (ψ * (g u + η))) * h.met (u, v) := by
  obtain ⟨δ, hδ, hδ1, hg⟩ := osc_cube g R hη
  obtain ⟨κ, hκ, hsep⟩ := h.met.compact_pair_separation (isCompact_cbox (0 : Space d) (R + 1)) hδ
  refine ⟨κ, hκ, fun u hu v huv => ?_⟩
  obtain ⟨p, q, hp, hq, h1⟩ := h.recov u v
  have key : ∀ c : ℝ≥0, h.met (u, v) < c → (c : ℝ≥0∞) < ENNReal.ofReal κ → L' (u, v) ≤ ENNReal.ofReal (Real.exp (ψ * (g u + η))) * c := by
    intro c hc1 hc2
    have hstay : ∀ᶠ n in atTop, ∀ (P : ℝ → Space d) (a b : ℝ), (pathMet ψ (φ n)).IsCurve P a b → P a = p n → (pathMet ψ (φ n)).len P a b ≤ c → MapsTo P (Icc a b) (cbox u δ) := by
      by_contra hcon
      obtain ⟨s, hs, hP⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually (hp.eventually (Acv.cbox_mem_nhds u hδ)))
      have key : ∀ n, ∃ w ∈ lsph u δ, pathMet ψ (φ (s n)) (p (s n), w) ≤ c := fun n => by
        obtain ⟨h1, h2⟩ := hP n
        push Not at h1
        obtain ⟨P, a, b, hc, ha, hl, hm⟩ := h1
        obtain ⟨t, ht, hout⟩ : ∃ t ∈ Icc a b, P t ∉ cbox u δ := by simpa only [MapsTo, not_forall, exists_prop] using hm
        obtain ⟨t', ht', -, h3⟩ := exists_exit ht.1 ((Acv.eucCont_pathMet ψ _ P a b hc (ne_top_of_le_ne_top ENNReal.coe_ne_top hl)).mono (Icc_subset_Icc le_rfl ht.2)) (ha ▸ h2) fun h' => hout (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h')
        exact ⟨P t', h3, ha ▸ (Acv.dist_le_len_sub ⟨ht'.1, ht'.2.trans ht.2⟩).trans hl⟩
      choose w hw hwc using key
      obtain ⟨w₀, hw₀, t, ht, htw⟩ := (isCompact_lsph u δ).tendsto_subseq hw
      have h2 := ((h.sub hs.tendsto_atTop).sub ht.tendsto_atTop).le_of ((hp.comp hs.tendsto_atTop).comp ht.tendsto_atTop) htw (Eventually.of_forall fun n => hwc (t n)).frequently
      exact absurd (hsep u (cbox_le hu (by linarith)) w₀ (cbox_le (cbox_trans hw₀.1 hu) (by linarith)) (le_dist_of_not_obox hw₀.2)) (not_le.2 (lt_of_le_of_lt h2 hc2))
    refine h'.le_of hp hq (Eventually.frequently ?_)
    filter_upwards [hstay, h1.eventually (gt_mem_nhds hc1)] with n k1 k2
    obtain ⟨P, a, b, hP, ha, hb, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt (pathMet_isLength ψ (φ n)) k2
    have h3 := k1 P a b hP ha hl.le
    have h4 := Loc.len_add_le h.pos.le (φ n) g hP fun t ht => hg u hu _ (h3 ht)
    have h5 : (pathMet ψ (φ n + g)).IsCurve P a b := (NonposCharge.Proofs.pathMet_isCurve_iff _ _ _ _ _).2 ((NonposCharge.Proofs.pathMet_isCurve_iff _ _ _ _ _).1 hP)
    rw [← ha, ← hb]
    exact ((ExtMetric.le_len _ P h5.1).trans h4).trans (mul_le_mul_right hl.le _)
  refine le_of_forall_gt_imp_ge_of_dense fun B hB => ?_
  have hE : 0 < ENNReal.ofReal (Real.exp (ψ * (g u + η))) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have h2 : h.met (u, v) < B / ENNReal.ofReal (Real.exp (ψ * (g u + η))) := (ENNReal.lt_div_iff_mul_lt (.inl hE.ne') (.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
  obtain ⟨c, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min h2 huv)
  refine (key c h3 (h4.trans_le (min_le_right _ _))).trans ?_
  rw [mul_comm]
  exact ENNReal.mul_le_of_le_div (h4.trans_le (min_le_left _ _)).le

/-- **upper bound by a chain along a curve** -/
theorem Cfg.weyl_le (h : Cfg ψ φ L D) (h' : Cfg ψ (fun n => φ n + g) L' D') {B : ℝ} (hB : ∀ x, |g x| ≤ B) (p : Space d × Space d) : L' p ≤ W ψ h.met.toExtMetric g p := by
  obtain ⟨x, y⟩ := p
  have hE := h.regular
  have hW := Lcz.W_reg (ψ := ψ) hE g
  have hψ := h.pos
  have key : ∀ c : ℝ≥0, W ψ h.met.toExtMetric g (x, y) < c → ∀ η : ℝ, 0 < η → L' (x, y) ≤ ENNReal.ofReal (Real.exp (ψ * (2 * η))) * c := by
    intro c hc η hη
    obtain ⟨P, a, b, hP, rfl, rfl, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt hW.isLength hc
    obtain ⟨Q, hQ, hQ0, hQ1, -, hQl⟩ := Loc.exists_unit_param _ hP hl.ne_top
    rw [← hQ0, ← hQ1]
    have hQc := NonposCharge.Proofs.isCurve_continuousOn hW hQ
    have hfin : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (W ψ h.met.toExtMetric g).len Q s t ≤ ENNReal.ofReal ((t - s) * c) := fun s t h1 h2 h3 => by
      rw [hQl s t h1 h2 h3, ENNReal.ofReal_mul (sub_nonneg.2 h2), ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right hl.le _
    obtain ⟨R, -, hR⟩ := Lcz.subset_cbox (isCompact_Icc.image_of_continuousOn hQc)
    obtain ⟨κ, hκ, hnear⟩ := h.near h' R hη
    -- the partition
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (g.continuous.comp_continuousOn hQc)) η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) (Real.exp (ψ * B) * c / κ))
    have hN0 : (0 : ℝ) < N := (le_max_of_le_left (by positivity)).trans_lt hN
    have hN1 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hN0]; have := (div_lt_iff₀ hδ).1 ((le_max_left _ _).trans_lt hN); linarith
    have hN2 : Real.exp (ψ * B) * (1 / N * c) < κ := by
      have h1 := (div_lt_iff₀ hκ).1 ((le_max_right _ _).trans_lt hN)
      rw [show Real.exp (ψ * B) * (1 / (N : ℝ) * c) = Real.exp (ψ * B) * c / N by ring, div_lt_iff₀ hN0]
      linarith
    have claim : ∀ i : ℕ, i ≤ N → L' (Q 0, Q ((i : ℝ) / N)) ≤ ENNReal.ofReal (Real.exp (ψ * (2 * η))) * (W ψ h.met.toExtMetric g).len Q 0 ((i : ℝ) / N) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.cast_zero, zero_div]
        exact (show L' (Q 0, Q 0) = 0 from h'.met.toExtMetric.self _).le.trans bot_le
      | succ i ih =>
        intro hi
        have ht0 : (0 : ℝ) ≤ i / N := by positivity
        have ht1 : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; omega
        have ht2 : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN0).2 (Nat.cast_le.2 hi)
        have hdt : ((i + 1 : ℕ) : ℝ) / N - i / N = 1 / N := by push_cast; ring
        set s := (i : ℝ) / N
        set t := ((i + 1 : ℕ) : ℝ) / N
        have hl1 : (W ψ h.met.toExtMetric g).len Q s t ≤ ENNReal.ofReal (1 / N * c) := by
          have := hfin s t ht0 ht1 ht2
          rwa [hdt] at this
        have hsmem : s ∈ Icc (0 : ℝ) 1 := ⟨ht0, ht1.trans ht2⟩
        have hF : FinCurve (W ψ h.met.toExtMetric g) (Q '' Icc s t) Q s t := ⟨isCurve_sub hQ ht0 ht1 ht2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl1, mapsTo_image _ _⟩
        have hosc' : ∀ z ∈ Q '' Icc s t, (0 : C(Space d, ℝ)) z - g z ≤ -g (Q s) + η := by
          rintro _ ⟨r, hr, rfl⟩
          have h1 := hosc r ⟨ht0.trans hr.1, hr.2.trans ht2⟩ s hsmem (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]; linarith [hr.2])
          rw [Real.dist_eq] at h1
          have h2 := (abs_lt.1 h1).1
          simp only [Function.comp_apply] at h2
          rw [ContinuousMap.zero_apply]; linarith
        obtain ⟨k1, k2⟩ := Lcz.len_change hψ hE g 0 hF hosc'
        obtain ⟨-, k3⟩ := Lcz.len_change hψ hE g 0 hF (η := B) fun z _ => by rw [ContinuousMap.zero_apply]; linarith [(abs_le.1 (hB z)).1]
        rw [Lcz.W_zero hE] at k1 k2 k3
        have hd1 := h.met.toExtMetric.le_len Q ht1
        have h3 : h.met (Q s, Q t) < ENNReal.ofReal κ := by
          refine (hd1.trans (k3.trans (mul_le_mul_right hl1 _))).trans_lt ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact (ENNReal.ofReal_lt_ofReal_iff hκ).2 hN2
        have h4 := hnear (Q s) (hR (mem_image_of_mem _ hsmem)) (Q t) h3
        have h5 : L' (Q s, Q t) ≤ ENNReal.ofReal (Real.exp (ψ * (2 * η))) * (W ψ h.met.toExtMetric g).len Q s t := by
          refine h4.trans ((mul_le_mul_right (hd1.trans k2) _).trans (le_of_eq ?_))
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3; ring
        refine (h'.tri (Q 0) (Q s) (Q t)).trans ((add_le_add (ih (by omega)) h5).trans (le_of_eq ?_))
        rw [← mul_add, ExtMetric.len_add _ Q ht0 ht1]
    have h1 := claim N le_rfl
    rw [div_self hN0.ne'] at h1
    refine h1.trans (mul_le_mul_right ?_ _)
    have := hfin 0 1 le_rfl zero_le_one le_rfl
    rwa [sub_zero, one_mul, ENNReal.ofReal_coe_nnreal] at this
  refine le_of_forall_gt_imp_ge_of_dense fun A hA => ?_
  obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hA
  refine le_trans ?_ h2.le
  have h3 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp (ψ * (2 * η))) * c) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (ψ * (2 * 0))) * c)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (((by fun_prop : Continuous fun η : ℝ => Real.exp (ψ * (2 * η))).tendsto 0).mono_left nhdsWithin_le_nhds)) (.inr ENNReal.coe_ne_top)
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h3
  exact ge_of_tendsto h3 (eventually_mem_nhdsWithin.mono fun η hη => key c h1 η hη)

/-- **the limit of the weighted metrics is the weighted limit** -/
theorem Cfg.weyl (h : Cfg ψ φ L D) (h' : Cfg ψ (fun n => φ n + g) L' D') {B : ℝ} (hB : ∀ x, |g x| ≤ B) (p : Space d × Space d) : L' p = W ψ h.met.toExtMetric g p := by
  refine le_antisymm (h.weyl_le h' hB p) ?_
  have e : (fun n => φ n + g + -g) = φ := funext fun n => by rw [add_neg_cancel_right]
  have h1 : Cfg ψ (fun n => φ n + g + -g) L D := e.symm ▸ h
  have h2 : ∀ x y, h.met.toExtMetric (x, y) ≤ W ψ h'.met.toExtMetric (-g) (x, y) := fun x y => h'.weyl_le h1 (B := B) (fun x => by rw [ContinuousMap.neg_apply, abs_neg]; exact hB x) (x, y)
  have h3 := NonposCharge.Proofs.Nor.weylMet_mono (Lcz.W_reg (ψ := ψ) h'.regular (-g)) h.regular h2 (NonposCharge.Proofs.continuous_expW ψ g) (NonposCharge.Proofs.expW_pos ψ g) p.1 p.2
  have h4 : W ψ (W ψ h'.met.toExtMetric (-g)) g = h'.met.toExtMetric := by rw [Lcz.W_W h'.regular, neg_add_cancel, Lcz.W_zero h'.regular]
  exact h3.trans (le_of_eq (congrArg (fun X : ExtMetric (Space d) => X p) h4))

/-- a weight `≤ B` changes the distances at most by the factor `e^{ψB}` -/
theorem pathMet_add_le (hψ : 0 < ψ) (χ g : C(Space d, ℝ)) {B : ℝ} (hB : ∀ x, g x ≤ B) (p : Space d × Space d) : pathMet ψ (χ + g) p ≤ ENNReal.ofReal (Real.exp (ψ * B)) * pathMet ψ χ p := by
  have hE : 0 < ENNReal.ofReal (Real.exp (ψ * B)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  refine le_of_forall_gt_imp_ge_of_dense fun A hA => ?_
  have h2 : pathMet ψ χ p < A / ENNReal.ofReal (Real.exp (ψ * B)) := (ENNReal.lt_div_iff_mul_lt (.inl hE.ne') (.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
  obtain ⟨P, a, b, hP, ha, hb, hl⟩ := NonposCharge.Proofs.exists_isCurve_len_lt (x := p.1) (y := p.2) (pathMet_isLength ψ χ) h2
  have h5 : (pathMet ψ (χ + g)).IsCurve P a b := (NonposCharge.Proofs.pathMet_isCurve_iff _ _ _ _ _).2 ((NonposCharge.Proofs.pathMet_isCurve_iff _ _ _ _ _).1 hP)
  have h6 : pathMet ψ (χ + g) (P a, P b) ≤ A := ((ExtMetric.le_len _ P h5.1).trans (Loc.len_add_le hψ.le χ g hP fun t _ => hB _)).trans (by rw [mul_comm]; exact ENNReal.mul_le_of_le_div hl.le)
  rwa [ha, hb] at h6

theorem lim_le {F G : ℕ → C(Space d, ℝ)} {A B : LSC d} (hF : Tendsto (fun n => pLSC ψ (F n)) atTop (𝓝 A)) (hG : Tendsto (fun n => pLSC ψ (G n)) atTop (𝓝 B)) {k : ℝ≥0∞} (hk : k ≠ ∞) (h : ∀ n p, pathMet ψ (F n) p ≤ k * pathMet ψ (G n) p) (p : Space d × Space d) : A p ≤ k * B p := by
  obtain ⟨z, hz, hT⟩ := ((lsc_tendsto_iff _ _).1 hG).2 p
  refine (Appendix.EpigraphFun.le_liminf_of_tendsto hF z p hz).trans ?_
  rw [← (ENNReal.Tendsto.const_mul hT (.inr hk)).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => h n (z n))

/-- the setting is stable under bounded weights -/
theorem Cfg.weight (h : Cfg ψ φ L D) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hL' : Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 L')) : Cfg ψ (fun n => φ n + g) L' D := by
  obtain ⟨K, hK, H⟩ := h.comp
  have hE := Real.exp_pos (ψ * B)
  have e : ∀ n, φ n = φ n + g + -g := fun n => by rw [add_neg_cancel_right]
  have h1 := lim_le hL' h.conv (k := ENNReal.ofReal (Real.exp (ψ * B))) ENNReal.ofReal_ne_top fun n => pathMet_add_le h.pos (φ n) g fun x => (abs_le.1 (hB x)).2
  have h2 := lim_le h.conv hL' (k := ENNReal.ofReal (Real.exp (ψ * B))) ENNReal.ofReal_ne_top fun n p => by
    conv_lhs => rw [e n]
    exact pathMet_add_le h.pos _ (-g) (fun x => by rw [ContinuousMap.neg_apply]; linarith [(abs_le.1 (hB x)).1]) p
  obtain ⟨C, hC, hS⟩ := h.sh
  refine ⟨h.pos, hL', ⟨K * Real.exp (ψ * B), by positivity, fun p => ⟨?_, ?_⟩⟩, h.cont, h.far, ⟨Real.exp (ψ * B) * (C * Real.exp (ψ * B)), by positivity, fun R => (hS R).mono fun m hm => hm.mono fun n hn z hz => ?_⟩⟩
  · rw [ENNReal.ofReal_mul hK.le, mul_assoc]
    exact (H p).1.trans (mul_le_mul_right (h2 p) _)
  · rw [mul_comm K, ENNReal.ofReal_mul hE.le, mul_assoc]
    exact (h1 p).trans (mul_le_mul_right (H p).2 _)
  · obtain ⟨S, h3, h4⟩ := hn z hz
    refine ⟨S, h3, fun j hj => ⟨(h4 j hj).1, (h4 j hj).2.1, (h4 j hj).2.2.1, ?_⟩⟩
    change Contact (pathMet ψ (φ n + g)) z _ _
    rw [Lcz.pathMet_W]
    exact Lcz.contact_W h.pos (NonposCharge.Proofs.pathMet_isLocallyRegular ψ (φ n)) hB hC (h4 j hj).2.2.2

/-- **all bounded weights** -/
theorem Cfg.all (h : Cfg ψ φ L D) {B : ℝ} (hB : ∀ x, |g x| ≤ B) : ∃ E : LSC d, (∀ p, E p = expWeight ψ g h.met p) ∧ Tendsto (fun n => pLSC ψ (φ n + g)) atTop (𝓝 E) := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  let _ : MetricSpace (LSC d) := TopologicalSpace.metrizableSpaceMetric _
  have key : ∀ (s : ℕ → ℕ) (E : LSC d), Tendsto s atTop atTop → Tendsto (fun n => pLSC ψ (φ (s n) + g)) atTop (𝓝 E) → ∀ p, E p = expWeight ψ g h.met p := fun s E hs hE p => by
    have h1 := (h.sub hs).weyl ((h.sub hs).weight hB hE) hB p
    rw [h1, ← Lcz.W_apply h.met h.regular]
    rfl
  obtain ⟨E, s, hs, hE⟩ := CompactSpace.tendsto_subseq fun n => pLSC ψ (φ n + g)
  refine ⟨E, key s E hs.tendsto_atTop hE, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨E', t, ht, hE'⟩ := CompactSpace.tendsto_subseq fun n => pLSC ψ (φ (ns n) + g)
  refine ⟨t, ?_⟩
  have e : E' = E := Subtype.ext (funext fun p => (key _ E' (hns.comp ht.tendsto_atTop) hE' p).trans (key s E hs.tendsto_atTop hE p).symm)
  rw [← e]; exact hE'

/-- **the setting of J19 with the constant `1`** -/
theorem Cfg.lim (h : Cfg ψ φ L D) {f : ℕ → C(Space d, ℝ)} (hf : IsDir f) (hb : ∀ i, ∃ B, ∀ x, |f i x| ≤ B) : Lim ψ 1 f h.met φ := by
  choose B hB using hb
  choose E hE hT using fun i => h.all (g := f i) (hB i)
  exact ⟨h.pos, le_rfl, hf, h.length, h.eucCont, E, hT, fun i p => by rw [hE, inv_one, ENNReal.ofReal_one, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩

end AlmostSureLFPP.Bor
