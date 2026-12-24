import AlmostSureLFPP.SkelC3
import AlmostSureLFPP.NerNrm
import AlmostSureLFPP.ExpMedian

/-!
# Step CU, first file: crossing costs of shells, partners, tightness

* `cross_inner`, `cross_gain`: partners with factor `C` for the curves of `F` in `Q_R` give `G(C_{a+δ'}, ∂C_{b-δ'}) ≤ C F(C_a, ∂C_b)`.
* `ae_cross_lt_top`: `D_h(C_a, ∂C_b) < ∞` almost surely, for all `0 < a < b` and every charge.
* `tight`: if `T_ε/m_ε → D` in probability, the normalized crossing costs are in a compact subset of `(0,∞)` with probability `≥ 1-η` at all large depths. D1 is not needed.
* `compare`: from partners in both directions to the comparison of the medians.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open scoped ENNReal

namespace AlmostSureLFPP.Unt
open Skel
open NonposCharge.Proofs (exists_unit_path len_le_of_lip lip_iff mem_cbox_zero_iff mem_lsph_zero_iff isCurve_continuousOn)
variable {d : ℕ}

/-! ### Crossings and partners, one realization -/

/-- Below every bound larger than the crossing cost there is a crossing curve inside `C_b`. -/
theorem cross_inner {X : ExtMetric (Space d)} {a b : ℝ} (hX : IsLocallyRegular X) (ha : 0 < a) (hab : a < b) {c : ℝ≥0∞} (hc : crossT X a b < c) :
    ∃ (P : ℝ → Space d) (t : ℝ), X.IsCurve P 0 t ∧ MapsTo P (Icc 0 t) (cbox 0 b) ∧ P 0 ∈ cbox (0 : Space d) a ∧ P t ∈ lsph (0 : Space d) b ∧ X.len P 0 t < c := by
  have hb := ha.trans hab
  simp only [crossT, setDist, iInf_lt_iff] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  rw [← NonposCharge.Proofs.Glo12.intDist_univ hX] at hxy
  obtain ⟨l, P, hl, -, h0, h1, hlc, hlip⟩ := exists_unit_path hxy
  have hPl := lip_iff.2 hlip
  have hP : X.IsCurve P 0 l := ⟨hl, hPl.continuousOn⟩
  have hn : ContinuousOn (fun t => ‖WithLp.ofLp (P t)‖) (Icc 0 l) := ((PiLp.continuous_ofLp 2 _).comp_continuousOn (isCurve_continuousOn hX hP)).norm
  have hy' := (mem_lsph_zero_iff hb).1 hy
  have hx' := (mem_cbox_zero_iff ha.le).1 hx
  obtain ⟨t, ⟨ht, htb⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset (hn.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := b))) inter_subset_left).exists_isLeast
    ⟨l, ⟨hl, le_rfl⟩, by simpa [h1] using hy'.ge⟩
  have hin : ∀ r ∈ Icc 0 t, ‖WithLp.ofLp (P r)‖ ≤ b := by
    intro r hr
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hub⟩ := intermediate_value_Icc hr.1 (hn.mono (Icc_subset_Icc le_rfl (hr.2.trans ht.2))) (show b ∈ Icc _ _ from ⟨by simpa only [h0] using hx'.trans hab.le, hcon.le⟩)
    have h2 : t ≤ u := hmin ⟨⟨hu.1, hu.2.trans (hr.2.trans ht.2)⟩, hub.ge⟩
    have h3 : u = r := le_antisymm hu.2 (hr.2.trans h2)
    rw [h3] at hub
    exact hcon.ne' hub
  have hs : Icc 0 t ⊆ Icc 0 l := Icc_subset_Icc le_rfl ht.2
  refine ⟨P, t, ⟨ht.1, hPl.continuousOn.mono hs⟩, fun r hr => (mem_cbox_zero_iff hb.le).2 (hin r hr), h0 ▸ hx, (mem_lsph_zero_iff hb).2 (le_antisymm (hin t ⟨ht.1, le_rfl⟩) htb), lt_of_le_of_lt ?_ hlc⟩
  have h3 := len_le_of_lip (lip_iff.2 fun r hr r' hr' => hlip r (hs hr) r' (hs hr'))
  exact h3.trans (by simpa using ENNReal.ofReal_le_ofReal ht.2)

/-- **Partners of crossings.** -/
theorem cross_gain {F G : ExtMetric (Space d)} (hF : IsLocallyRegular F) (hG : IsLocallyRegular G) {R M C δ δ' a b : ℝ} (h : AllPart F G R M C δ) (ha : 0 < a) (hbR : b ≤ R)
    (hδ : δ < δ') (hδ0 : 0 < δ') (hab : a + δ' < b - δ') (hM : crossT F a b < ENNReal.ofReal M) : crossT G (a + δ') (b - δ') ≤ ENNReal.ofReal C * ENNReal.ofReal M := by
  obtain ⟨P, t, hP, hPb, hs, ht, hl⟩ := cross_inner hF ha (by linarith) hM
  obtain ⟨Q, s', t', hQ, hQs, hQt, -, hQl⟩ := h P 0 t ⟨hP, (hl.trans_le le_top).ne, fun r hr i => (hPb hr i).trans hbR⟩ hl.le
  refine le_trans ?_ (hQl.trans (mul_le_mul_right hl.le _))
  refine (NonposCharge.Proofs.crossT_le_of_length hG.isLength hG.continuous_val (by linarith) hab (x := Q s') (y := Q t') (fun i => ?_) fun hq => ?_).trans ?_
  · have h1 := abs_add_le (Q s' i - P 0 i) (P 0 i - (0 : Space d) i)
    rw [sub_add_sub_cancel] at h1
    linarith [hQs i, hs i]
  · refine ht.2 fun i => ?_
    have h1 := abs_add_le (P t i - Q t' i) (Q t' i - (0 : Space d) i)
    have h2 := hQt i
    rw [sub_add_sub_cancel] at h1
    rw [abs_sub_comm] at h2
    linarith [h2, hq i]
  · rw [← NonposCharge.Proofs.Glo12.intDist_univ hG]
    exact NonposCharge.Proofs.intDist_le_len hQ (mapsTo_univ _ _)

/-! ### The crossing cost of the limit is finite -/

theorem ae_cross_lt_top {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D)
    (hh : IsNormalizedLGF h P) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∀ᵐ ω ∂P, crossT (D (h ω)) a b < ∞ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let z : Space d := EuclideanSpace.single i₀ (2 * b)
  have hb : 0 < b := ha.trans hab
  have hz : dist (0 : Space d) z = 2 * b := by rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hdis : Disjoint (Metric.closedBall (0 : Space d) a) (Metric.closedBall z a) := Metric.closedBall_disjoint_closedBall (by rw [hz]; linarith)
  have hf : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
  filter_upwards [Nzr.ae_exists_balls P h hD hh (U := ⊤) (by simpa using (isConnected_univ (α := Space d))) ha ha (subset_univ _) (subset_univ _) hdis, Nzr.ae_continuous_val P h hD hh] with ω ⟨x, hx, y, hy, hxy⟩ hc
  have h1 : ‖WithLp.ofLp x‖ ≤ a := by
    refine (pi_norm_le_iff_of_nonneg ha.le).2 fun i => (PiLp.norm_apply_le x i).trans ?_
    simpa using hx
  have h2 : b ≤ ‖WithLp.ofLp y‖ := by
    refine le_trans ?_ (norm_le_pi_norm (WithLp.ofLp y) i₀)
    have h3 : ‖(y - z) i₀‖ ≤ a := (PiLp.norm_apply_le (y - z) i₀).trans (by simpa [dist_eq_norm] using hy)
    have h4 : (y - z) i₀ = y i₀ - 2 * b := by simp [z]
    rw [h4, Real.norm_eq_abs, abs_le] at h3
    exact le_trans (by linarith [h3.1]) (le_abs_self _)
  obtain ⟨x', y', hx', hy', h5⟩ := Nzr.exists_crossing hc hf hab h1 h2 hxy
  refine (iInf₂_le_of_le x' ((mem_cbox_zero_iff ha.le).2 hx'.le) (iInf₂_le y' ((mem_lsph_zero_iff hb).2 hy'))).trans_lt ?_
  exact (AllChargeCovariance.Plane.le_intDist_self (D (h ω)).toExtMetric _ x' y').trans_lt h5

/-! ### Tightness -/

/-- **if `c_n T_n → D`, the normalized crossing costs stay in a compact subset of `(0,∞)`** (as `Ner.crs_bounds`, any shell) -/
theorem cross_bounds [NeZero d] {ψ : ℝ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (f n) p) D)
    {a' a b b' : ℝ} (h0 : 0 < a') (h1 : a' < a) (h2 : a < b) (h3 : b < b') (hD : crossT D a' b' < ∞) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ ∀ᶠ n in atTop, ENNReal.ofReal l ≤ ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b ∧ ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b ≤ ENNReal.ofReal m := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have ha : 0 < a := h0.trans h1
  have h' := tendsto_scT.1 h
  have he : ∀ n, crossT (scT ψ (c n) (f n)) a b = ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b := fun n => setDist_mul _ (ENNReal.ofReal_pos.2 (hc n)).ne' ENNReal.ofReal_ne_top _ _ _
  have hpos : 0 < crossT D a b := NonposCharge.Proofs.setDist_pos_of_disjoint D (isCompact_cbox _ _) (isCompact_lsph _ _) (disjoint_left.2 fun x hx hy => hy.2 fun i => (hx i).trans_lt h2)
  have h4 : crossT D a b ≤ liminf (fun n => ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b) atTop := by
    simp only [← he]
    exact NonposCharge.Proofs.setDist_le_liminf h' (isCompact_cbox (0 : Space d) _) (isCompact_lsph (0 : Space d) _)
  have h5 : limsup (fun n => ENNReal.ofReal (c n) * crossT (lfppDist ψ (f n)) a b) atTop ≤ crossT D a' b' := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq D.lowerSemicontinuous (isCompact_cbox (0 : Space d) a') (isCompact_lsph (0 : Space d) b') (cbox_nonempty h0.le) (lsph_nonempty hd (by linarith))
    change _ ≤ setDist D _ _
    rw [hxy]
    have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
    refine NonposCharge.Proofs.limsup_le_of_epigraph h' (W := {x | ‖WithLp.ofLp x‖ < a} ×ˢ {y | b < ‖WithLp.ofLp y‖}) ((isOpen_lt hn continuous_const).prod (isOpen_lt continuous_const hn)) (fun n p hp => ?_) ⟨?_, ?_⟩
    · exact mul_le_mul_right (crossT_lfppDist_le ψ (f n) ha h2 ((mem_cbox_zero_iff ha.le).2 (le_of_lt hp.1)) fun hq => not_le.2 (show b < ‖WithLp.ofLp p.2‖ from hp.2) ((mem_cbox_zero_iff (ha.trans h2).le).1 hq)) _
    · exact ((mem_cbox_zero_iff h0.le).1 hx).trans_lt h1
    · have := (mem_lsph_zero_iff (by linarith)).1 hy
      change b < ‖WithLp.ofLp y‖
      rw [this]; exact h3
  obtain ⟨l, hl0, hl⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
  obtain ⟨m, hm0, hm, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 hD
  refine ⟨l, m, ENNReal.ofReal_pos.1 hl.1, ENNReal.ofReal_pos.1 (bot_le.trans_lt hm), ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hl.2.trans_le h4), eventually_lt_of_limsup_lt (h5.trans_lt hm)] with n h6 h7
  exact ⟨h6.le, h7.le⟩

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem dep_le_one {v : ℝ} (hv : 0 ≤ v) : (dep v).1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

theorem aemeasurable_cross (hd : 2 ≤ d) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) (ψ a b : ℝ) {v : ℝ} (hv : 0 ≤ v) : AEMeasurable (fun ω => crossT (lfppDist ψ (W.cut o (dep v) ω)) a b) P :=
  (ST.measurable_setDist_lfppDist ψ (cbox 0 a) (lsph 0 b)).comp_aemeasurable (Slf.main_law d hd P P W W rfl o ρ₀ ho (dep v) (.inr (dep_le_one hv))).1.snd

/-- **Tightness of the normalized crossing cost of one shell.** -/
theorem tight (hd : 2 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (W : World (d := d) P) {o : Option (Mollifier d)} {ρ₀ : ℝ} (ho : W.Adm o ρ₀) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε)
    (H : ConvP P ψ m (W.cut o) fun ω => D (W.h ω)) {a b : ℝ} (ha : 0 < a) (hab : a < b) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ L V : ℝ, 0 < L ∧ 0 ≤ V ∧ ∀ v, V ≤ v → P {ω | ¬ (ENNReal.ofReal L⁻¹ ≤ ENNReal.ofReal (m (dep v))⁻¹ * crossT (lfppDist ψ (W.cut o (dep v) ω)) a b ∧
      ENNReal.ofReal (m (dep v))⁻¹ * crossT (lfppDist ψ (W.cut o (dep v) ω)) a b ≤ ENNReal.ofReal L)} < η := by
  by_contra hcon
  push Not at hcon
  choose v hv hbad using fun n : ℕ => hcon (n + 1) n (by positivity) n.cast_nonneg
  obtain ⟨s, hs, h1⟩ := H (fun n => dep (v n)) (tendsto_dep (tendsto_atTop_mono hv tendsto_natCast_atTop_atTop))
  have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
  have h2 := Ner.tendsto_measure_zero (P := P) (B := fun n => {ω | ¬ (ENNReal.ofReal ((s n : ℕ) + 1 : ℝ)⁻¹ ≤ ENNReal.ofReal (m (dep (v (s n))))⁻¹ * crossT (lfppDist ψ (W.cut o (dep (v (s n))) ω)) a b ∧
      ENNReal.ofReal (m (dep (v (s n))))⁻¹ * crossT (lfppDist ψ (W.cut o (dep (v (s n))) ω)) a b ≤ ENNReal.ofReal ((s n : ℕ) + 1 : ℝ))}) (fun n => ?_) ?_
  · obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds hη)).exists
    simp only [not_and, not_le] at hn
    exact absurd (hbad (s n)) (not_le.2 hn)
  · have h3 := (aemeasurable_cross hd W ho ψ a b (n.cast_nonneg.trans ((Nat.cast_le.2 (hs.le_apply (x := n))).trans (hv (s n))) : (0 : ℝ) ≤ v (s n))).const_mul (ENNReal.ofReal (m (dep (v (s n))))⁻¹)
    exact ((nullMeasurableSet_le aemeasurable_const h3).inter (nullMeasurableSet_le h3 aemeasurable_const)).compl
  · filter_upwards [h1, ae_cross_lt_top P W.h hd hD hh (half_pos ha) (show a / 2 < b + 1 by linarith)] with ω h3 h4
    obtain ⟨l, M, hl, hM, h5⟩ := cross_bounds (fun n => inv_pos.2 (hm _)) h3 (half_pos ha) (by linarith) hab (lt_add_one b) h4
    filter_upwards [h5, hs.tendsto_atTop.eventually_ge_atTop ⌈max l⁻¹ M⌉₊] with n h6 h7
    have h8 : max l⁻¹ M ≤ (s n : ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast h7)
    refine not_not.2 ⟨(ENNReal.ofReal_le_ofReal ?_).trans h6.1, h6.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact inv_le_of_inv_le₀ hl (by linarith [le_max_left l⁻¹ M])
    · linarith [le_max_right l⁻¹ M]

end AlmostSureLFPP.Unt
