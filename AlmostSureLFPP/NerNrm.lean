import AlmostSureLFPP.NerNear
import AlmostSureLFPP.SlfMain
import AlmostSureLFPP.ShjMol

/-!
# Step NRM: a normalizer is bounded on bounded sets of large depths

No medians and no continuity of the levels (D1) are needed. If `a` is unbounded on `[n,V]`, there are `u, w ∈ [n,V]` as close as one likes with `|log a_u - log a_w| ≥ n`. The crossing cost of the shell `{5/4 ≤ |x| ≤ 7/4}` is continuous in the depth, so its values at `u` and `w`
differ by a factor `≤ 2` off probability `2^{-n}`. Along `n → ∞` both `a_u^{-1}T_u` and `a_w^{-1}T_w` converge to `D`, so the normalized crossing costs stay in a compact subset of `(0,∞)`: contradiction.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF ofCont)
open scoped ENNReal

namespace AlmostSureLFPP.Ner
variable {d : ℕ}

/-! ### The cutoffs are continuous in `ε` -/

/-- the mollification of a family which is continuous in `(ε,x)` -/
theorem continuous_mollify_family (κ : Mollifier d) {F : Scale → C(Space d, ℝ)} (hF : Continuous fun p : Scale × Space d => F p.1 p.2) :
    Continuous fun p : Scale × Space d => mollifiedField κ p.1 (ofCont (F p.1)) p.2 := by
  have : LocallyCompactSpace Scale := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  have hκ : Continuous fun w => κ.1 w := κ.1.contDiff.continuous
  have h1 : Continuous (Function.uncurry fun (p : Scale × Space d) (w : Space d) => κ.1 w * F p.1 (p.2 - p.1.1 • w)) := by
    have h0 : Continuous fun q : (Scale × Space d) × Space d => q.1.2 - q.1.1.1 • q.2 :=
      (continuous_snd.comp continuous_fst).sub ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul continuous_snd)
    exact (hκ.comp continuous_snd).mul (hF.comp ((continuous_fst.comp continuous_fst).prodMk h0))
  have h2 := continuous_parametric_integral_of_continuous (μ := volume) h1 (s := tsupport κ.1) κ.1.hasCompactSupport.isCompact
  refine h2.congr fun p => ?_
  change _ = mollify κ p.1 (ofCont (F p.1)) p.2
  rw [Shj.mollify_ofCont_eq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]

variable [NeZero d]

/-- **almost surely `ε ↦ W.cut o ε` is continuous**, for locally uniform convergence -/
theorem ae_continuous_cut {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : Skel.World (d := d) P) (o : Option (Mollifier d)) : ∀ᵐ ω ∂P, Continuous fun ε => W.cut o ε ω := by
  match W, o with
  | .field h _, some κ => exact Eventually.of_forall fun ω => ContinuousMap.continuous_of_continuous_uncurry _ (ST.continuous_mollify_joint κ (h ω))
  | .field _ _, none => exact Eventually.of_forall fun _ => continuous_const
  | .noise _ _ S hS, none => exact (ST.HasJointSharpField.hcut hS).mono fun ω h => ContinuousMap.continuous_of_continuous_uncurry _ h
  | .noise _ _ S hS, some κ => exact (ST.HasJointSharpField.hcut hS).mono fun ω h => ContinuousMap.continuous_of_continuous_uncurry _ (continuous_mollify_family κ (F := fun ε => S.hcut .sphere ε.1 ω) h)

/-! ### The crossing cost -/

/-- the crossing cost of `{5/4 ≤ |x| ≤ 7/4}` for the path metric of `e^{ψf}` -/
def crs (ψ : ℝ) (f : C(Space d, ℝ)) : ℝ≥0∞ := crossT (lfppDist ψ f) (5 / 4) (7 / 4)

omit [NeZero d] in
theorem measurable_crs (ψ : ℝ) : Measurable (crs (d := d) ψ) := ST.measurable_setDist_lfppDist ψ _ _

omit [NeZero d] in
/-- the crossing cost sees the field only in `Q_2` -/
theorem crs_le (ψ : ℝ) (f g : C(Space d, ℝ)) (h : ∀ z ∈ cbox (0 : Space d) 2, ψ * f z ≤ ψ * g z + Real.log 2) : crs ψ f ≤ 2 * crs ψ g := by
  have e : ∀ f : C(Space d, ℝ), crs ψ f = weightedSetDistanceIn ψ f (cbox 0 (7 / 4) \ obox 0 (5 / 4)) (lsph 0 (5 / 4)) (lsph 0 (7 / 4)) := fun f => by
    rw [← crossT_plDist_eq_shell ψ f.continuous (by norm_num)]
    exact congrArg (fun F => crossT F (5 / 4) (7 / 4)) (funext fun p => ST.lfppDist_eq_polygonal ψ f.continuous p.1 p.2)
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (Real.log 2)) := by rw [Real.exp_log two_pos]; simp
  refine le_of_le_of_eq ?_ (congrArg (· * crs ψ g) e2.symm)
  rw [e, e, weightedSetDistanceIn, weightedSetDistanceIn, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
  exact iInf_mono fun p => Nzr.weightedDistanceIn_le_mul (fun z hz => h z fun i => (hz.1 i).trans (by norm_num)) _ _

omit [NeZero d] in
/-- close fields have close crossing costs -/
theorem eventually_crs {ι : Type*} {l : Filter ι} (ψ : ℝ) {F : ι → C(Space d, ℝ)} {f : C(Space d, ℝ)} (h : Tendsto F l (𝓝 f)) : ∀ᶠ k in l, crs ψ (F k) ≤ 2 * crs ψ f ∧ crs ψ f ≤ 2 * crs ψ (F k) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h (cbox 0 2) (isCompact_cbox 0 2)) (Real.log 2 / (|ψ| + 1)) (by positivity)
  filter_upwards [h1] with k hk
  have h2 : ∀ z ∈ cbox (0 : Space d) 2, |ψ * f z - ψ * F k z| ≤ Real.log 2 := fun z hz => by
    have h3 := (hk z hz).le
    rw [Real.dist_eq, le_div_iff₀ (by positivity)] at h3
    rw [← mul_sub, abs_mul]
    nlinarith [abs_nonneg (f z - F k z)]
  exact ⟨crs_le ψ _ _ fun z hz => by linarith [(abs_le.1 (h2 z hz)).1], crs_le ψ _ _ fun z hz => by linarith [(abs_le.1 (h2 z hz)).2]⟩

/-- **if `c_n T_n → D`, the normalized crossing costs stay in a compact subset of `(0,∞)`** -/
theorem crs_bounds {ψ : ℝ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (f n) p) D) (hD : crossT D 1 2 < ∞) :
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ ∀ᶠ n in atTop, ENNReal.ofReal l ≤ ENNReal.ofReal (c n) * crs ψ (f n) ∧ ENNReal.ofReal (c n) * crs ψ (f n) ≤ ENNReal.ofReal m := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h' := Skel.tendsto_scT.1 h
  have he : ∀ n, crossT (Skel.scT ψ (c n) (f n)) (5 / 4) (7 / 4) = ENNReal.ofReal (c n) * crs ψ (f n) := fun n => setDist_mul _ (ENNReal.ofReal_pos.2 (hc n)).ne' ENNReal.ofReal_ne_top _ _ _
  have hpos : 0 < crossT D (5 / 4) (7 / 4) := NonposCharge.Proofs.setDist_pos_of_disjoint D (isCompact_cbox _ _) (isCompact_lsph _ _) (disjoint_left.2 fun x hx hy => hy.2 fun i => (hx i).trans_lt (by norm_num))
  have h1 : crossT D (5 / 4) (7 / 4) ≤ liminf (fun n => ENNReal.ofReal (c n) * crs ψ (f n)) atTop := by
    simp only [← he]
    exact NonposCharge.Proofs.setDist_le_liminf h' (isCompact_cbox (0 : Space d) _) (isCompact_lsph (0 : Space d) _)
  have h2 : limsup (fun n => ENNReal.ofReal (c n) * crs ψ (f n)) atTop ≤ crossT D 1 2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_setDist_eq D.lowerSemicontinuous (isCompact_cbox (0 : Space d) 1) (isCompact_lsph (0 : Space d) 2) (cbox_nonempty (by norm_num)) (lsph_nonempty hd (by norm_num))
    change _ ≤ setDist D _ _
    rw [hxy]
    have hn : Continuous fun x : Space d => ‖WithLp.ofLp x‖ := (PiLp.continuous_ofLp 2 _).norm
    refine NonposCharge.Proofs.limsup_le_of_epigraph h' (W := {x | ‖WithLp.ofLp x‖ < 5 / 4} ×ˢ {y | 7 / 4 < ‖WithLp.ofLp y‖}) ((isOpen_lt hn continuous_const).prod (isOpen_lt continuous_const hn)) (fun n p hp => ?_) ⟨?_, ?_⟩
    · exact mul_le_mul_right (Skel.crossT_lfppDist_le ψ (f n) (by norm_num) (by norm_num) ((NonposCharge.Proofs.mem_cbox_zero_iff (by norm_num)).2 (le_of_lt hp.1)) fun hq => not_le.2 (show 7 / 4 < ‖WithLp.ofLp p.2‖ from hp.2) ((NonposCharge.Proofs.mem_cbox_zero_iff (by norm_num)).1 hq)) _
    · exact ((NonposCharge.Proofs.mem_cbox_zero_iff (by norm_num)).1 hx).trans_lt (by norm_num)
    · have := (NonposCharge.Proofs.mem_lsph_zero_iff (by norm_num)).1 hy
      change 7 / 4 < ‖WithLp.ofLp y‖
      rw [this]; norm_num
  obtain ⟨l, hl0, hl⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
  obtain ⟨m, hm0, hm, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 hD
  refine ⟨l, m, ENNReal.ofReal_pos.1 hl.1, ENNReal.ofReal_pos.1 (bot_le.trans_lt hm), ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hl.2.trans_le h1), eventually_lt_of_limsup_lt (h2.trans_lt hm)] with n h3 h4
  exact ⟨h3.le, h4.le⟩

/-- one half of the comparison of the normalizers -/
theorem ratio_le {a b l m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) {X Y : ℝ≥0∞} (h1 : ENNReal.ofReal l ≤ ENNReal.ofReal a⁻¹ * X) (h2 : X ≤ 2 * Y) (h3 : ENNReal.ofReal b⁻¹ * Y ≤ ENNReal.ofReal m) : l * a ≤ 2 * m * b := by
  have h4 : Y ≤ ENNReal.ofReal (b * m) := by
    calc Y = ENNReal.ofReal b * (ENNReal.ofReal b⁻¹ * Y) := by rw [← mul_assoc, ← ENNReal.ofReal_mul hb.le, mul_inv_cancel₀ hb.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal m := by gcongr
      _ = _ := (ENNReal.ofReal_mul hb.le).symm
  have h5 : ENNReal.ofReal l ≤ ENNReal.ofReal (a⁻¹ * (2 * (b * m))) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (inv_pos.2 ha).le, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    gcongr
    exact h2.trans (by gcongr)
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  rw [inv_mul_eq_div, le_div_iff₀ ha] at h6
  linarith

theorem continuous_dep : Continuous Skel.dep :=
  Continuous.subtype_mk (continuous_const.rpow continuous_neg fun _ => .inl two_ne_zero) _

/-! ### The theorem -/


/-- a normalizer which is not bounded on `[V₀,V]` explodes along a convergent sequence of depths -/
theorem exists_jump {a : Scale → ℝ} (ha : ∀ ε, 0 < a ε) {V₀ : ℝ} (h : ¬ Skel.NrmOn a V₀) :
    ∃ (v : ℕ → ℝ) (w : ℝ), V₀ ≤ w ∧ (∀ k, V₀ ≤ v k) ∧ Tendsto v atTop (𝓝 w) ∧ Tendsto (fun k => |Real.log (a (Skel.dep (v k)))|) atTop atTop := by
  rw [Skel.NrmOn] at h
  push Not at h
  obtain ⟨V, hV⟩ := h
  have h1 : ∀ k : ℕ, ∃ v ∈ Icc V₀ V, (k : ℝ) ≤ |Real.log (a (Skel.dep v))| := fun k => by
    obtain ⟨v, hv, h2⟩ := hV (Real.exp k) (Real.exp_pos _)
    refine ⟨v, hv, not_lt.1 fun h3 => ?_⟩
    rw [abs_lt] at h3
    have h4 : (Real.exp k)⁻¹ ≤ a (Skel.dep v) := by
      rw [← Real.exp_neg, ← Real.exp_log (ha (Skel.dep v))]; exact Real.exp_le_exp.2 h3.1.le
    exact absurd (h2 h4) (not_lt.2 ((Real.log_le_iff_le_exp (ha _)).1 h3.2.le))
  choose v hv hk using h1
  obtain ⟨w, hw, s, hs, hsw⟩ := isCompact_Icc.tendsto_subseq hv
  exact ⟨v ∘ s, w, hw.1, fun k => (hv _).1, hsw, tendsto_atTop_mono (fun k => hk (s k)) (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop)⟩

/-- **NRM** (`Skel.StNrm`). -/
theorem main_b (d : ℕ) [NeZero d] : Skel.StNrm d := by
  intro hd ψ q D hD Ω _ P _ W o ρ₀ ho a ha H
  by_contra hcon
  push Not at hcon
  have hX : ∀ v : ℝ, 0 ≤ v → AEMeasurable (fun ω => crs ψ (W.cut o (Skel.dep v) ω)) P := fun v hv =>
    (measurable_crs ψ).comp_aemeasurable (Slf.main_law d hd P P W W rfl o ρ₀ ho (Skel.dep v) (.inr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))).1.snd
  -- the bad event for a pair of depths
  let B : ℝ → ℝ → Set Ω := fun u w => {ω | ¬ (crs ψ (W.cut o (Skel.dep u) ω) ≤ 2 * crs ψ (W.cut o (Skel.dep w) ω) ∧ crs ψ (W.cut o (Skel.dep w) ω) ≤ 2 * crs ψ (W.cut o (Skel.dep u) ω))}
  have key : ∀ n : ℕ, ∃ u w : ℝ, (n : ℝ) ≤ u ∧ (n : ℝ) ≤ w ∧ (n : ℝ) ≤ |Real.log (a (Skel.dep u)) - Real.log (a (Skel.dep w))| ∧ P (B u w) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    obtain ⟨v, w, hw, hv, hvw, hlog⟩ := exists_jump ha (hcon n hn)
    have h1 : Tendsto (fun k => P (B (v k) w)) atTop (𝓝 0) := by
      refine tendsto_measure_zero (fun k => ?_) ?_
      · have h2 := hX (v k) (hn.trans (hv k))
        have h3 := hX w (hn.trans hw)
        exact ((nullMeasurableSet_le h2 (h3.const_mul 2)).inter (nullMeasurableSet_le h3 (h2.const_mul 2))).compl
      · filter_upwards [ae_continuous_cut W o] with ω hω
        filter_upwards [eventually_crs ψ (((hω.comp continuous_dep).tendsto w).comp hvw)] with k hk
        exact not_not.2 hk
    obtain ⟨k, h4, h5⟩ := ((hlog.eventually (eventually_ge_atTop (n + |Real.log (a (Skel.dep w))|))).and (h1.eventually (ge_mem_nhds (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) n)))).exists
    exact ⟨v k, w, hv k, hw, by linarith [abs_sub_abs_le_abs_sub (Real.log (a (Skel.dep (v k)))) (Real.log (a (Skel.dep w)))], h5⟩
  choose u w hu hw hjump hB using key
  have hs : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ B (u n) (w n) := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB))
    rw [ENNReal.tsum_geometric]; simp
  obtain ⟨s, hs1, h1⟩ := H (fun n => Skel.dep (u n)) (Skel.tendsto_dep (tendsto_atTop_mono hu tendsto_natCast_atTop_atTop))
  obtain ⟨t, ht1, h2⟩ := H (fun n => Skel.dep (w (s n))) (Skel.tendsto_dep ((tendsto_atTop_mono hw tendsto_natCast_atTop_atTop).comp hs1.tendsto_atTop))
  have hh : IsNormalizedLGF W.h P := W.isNormalizedLGF
  obtain ⟨ω, h1, h2, h3, h4⟩ := (h1.and (h2.and (hs.and (Nzr.ae_shell_lt_top P W.h hd hD hh one_pos)))).exists
  have hD1 : crossT (D (W.h ω)) 1 2 < ∞ := by
    refine lt_of_le_of_lt ?_ h4
    rw [shell, mul_one]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self (D (W.h ω)).toExtMetric univ x y
  have h1' : Assembly.EpiConverges (fun n p => ENNReal.ofReal (a (Skel.dep (u (s (t n)))))⁻¹ * lfppDist ψ (W.cut o (Skel.dep (u (s (t n)))) ω) p) (D (W.h ω)) :=
    Skel.tendsto_scT.2 ((Skel.tendsto_scT.1 h1).comp ht1.tendsto_atTop)
  obtain ⟨l, m, hl, hm, h5⟩ := crs_bounds (fun n => inv_pos.2 (ha _)) h1' hD1
  obtain ⟨l', m', hl', hm', h6⟩ := crs_bounds (fun n => inv_pos.2 (ha _)) h2 hD1
  have hst := (hs1.comp ht1).tendsto_atTop
  obtain ⟨n, ⟨h5, h5'⟩, ⟨h6, h6'⟩, h7, h8⟩ := (h5.and (h6.and ((hst.eventually h3).and (hst.eventually_ge_atTop (⌈max (Real.log (2 * m' / l)) (Real.log (2 * m / l'))⌉₊ + 1))))).exists
  obtain ⟨h7, h7'⟩ := not_not.1 h7
  set N := s (t n) with hN
  have h9 := ratio_le (ha _) (ha _) hm' h5 h7 h6'
  have h10 := ratio_le (ha _) (ha _) hm h6 h7' h5'
  have aux : ∀ {x y l m : ℝ}, 0 < x → 0 < y → 0 < l → 0 < m → l * x ≤ 2 * m * y → Real.log x - Real.log y ≤ Real.log (2 * m / l) := fun {x y l m} hx hy hl hm h => by
    rw [← Real.log_div hx.ne' hy.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hy hl]; linarith
  have h11 := aux (ha _) (ha _) hl hm' h9
  have h12 := aux (ha _) (ha _) hl' hm h10
  have h13 : max (Real.log (2 * m' / l)) (Real.log (2 * m / l')) + 1 ≤ N := by
    refine le_trans (add_le_add_left (Nat.le_ceil _) 1) ?_
    exact_mod_cast h8
  have h14 := hjump N
  have h15 : |Real.log (a (Skel.dep (u N))) - Real.log (a (Skel.dep (w N)))| ≤ max (Real.log (2 * m' / l)) (Real.log (2 * m / l')) :=
    abs_le.2 ⟨by linarith [le_max_right (Real.log (2 * m' / l)) (Real.log (2 * m / l'))], h11.trans (le_max_left _ _)⟩
  linarith

end AlmostSureLFPP.Ner
