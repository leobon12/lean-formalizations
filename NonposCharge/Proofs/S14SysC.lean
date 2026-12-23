import NonposCharge.Proofs.S14SysA
import NonposCharge.Proofs.S12LocC

/-!
# Proposition 14.4 (`prop:axsystem`), third part: `Ē(W)` is the local limit

`famMet_eq_of_epi`: if `E_n` is a good sequence with `E_n(·,·;F) → M^F` for all `F`, and `E_n → Y` in `LSC`, where `Y` is locally regular, then `inf_F M^F = Y`. A short piece of a `Y`-path is approximated by short
`E_n`-paths, and these stay in a compact set because the escape distances of `E_n` are bounded from below. So no confinement lemma is needed.
`ae_limit_bar`: for the metric `D` of Theorem 13.8 and every limit law of `(W,(d_{t_n}^F)_F)`, `inf_F M^F = Ē(W)` almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge.Proofs.Sys14
open S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ}

theorem intDist_univ' {D : ExtMetric (Space d)} (hD : D.IsLength) (x y : Space d) : intDist D univ x y = D (x, y) :=
  D.internal_univ hD x y

theorem good_sub {E : ℕ → ExtMetric (Space d)} (hE : Good E) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Good fun k => E (φ k) where
  reg n := hE.reg _
  esc V hV ϱ hϱ := by
    obtain ⟨δ, h1, h2⟩ := hE.esc V hV ϱ hϱ
    exact ⟨δ, h1, fun n => h2 _⟩
  spl V hV y r ε hr hε := by
    obtain ⟨η, h1, h2⟩ := hE.spl V hV y r ε hr hε
    exact ⟨η, h1, hφ.eventually h2⟩

/-- Short distances of `Y` are bounds for the limit metric. -/
theorem famMet_le_short {E : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hE : Good E) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F)))
    {Y : LSC d} {En : ℕ → LSC d} (he : ∀ n p, En n p = E n p) (hlim : Tendsto En atTop (𝓝 Y)) (m : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ p ∈ (bigPoly d m : Set (Space d)), ∀ p', Y (p, p') < δ → famMet M (p, p') ≤ Y (p, p') := by
  obtain ⟨δ, hδ, hesc⟩ := hE.esc _ (bigPoly d (m + 1)).isCompact 1 one_pos
  refine ⟨δ, hδ, fun p hp p' hpp => ?_⟩
  obtain ⟨q, hq, hq'⟩ := ((lsc_tendsto_iff _ _).1 hlim).2 (p, p')
  refine (hE.famMet_le hM (bigPoly d (m + 2)) p p').trans (ev_le hE.reg hM ⟨fun n => (q n).1, fun n => (q n).2,
    (continuous_fst.tendsto _).comp hq, (continuous_snd.tendsto _).comp hq, fun c hc => ?_⟩)
  have h1 : ∀ᶠ n in atTop, (q n).1 ∈ (bigPoly d (m + 1) : Set (Space d)) := by
    have h2 : obox p 1 ∈ 𝓝 p := (HigherDimLFPP.DGZ.isOpen_obox p 1).mem_nhds fun i => by simp
    exact (((continuous_fst.tendsto _).comp hq).eventually h2).mono fun n hn => bigPoly_near hp fun i => (hn i).le
  filter_upwards [h1, hq'.eventually (eventually_lt_nhds (lt_min hc hpp))] with n h2 h3
  rw [he] at h3
  have h4 : intDist (E n) univ (q n).1 (q n).2 < min c δ := by rwa [intDist_univ' (hE.reg n).isLength]
  obtain ⟨l, P, hl, -, h5, h6, hlc, hP⟩ := exists_unit_path h4
  have h7 : MapsTo P (Icc 0 l) (bigPoly d (m + 2) : Set (Space d)) := fun s hs => by
    refine bigPoly_near (m := m + 1) h2 fun i => ?_
    by_contra hi
    have h8 : P s ∉ obox (q n).1 1 := fun h => hi (h i).le
    refine absurd (hesc n _ h2 _ h8) (not_le.2 ?_)
    rw [← h5]
    refine (hP 0 (left_mem_Icc.2 hl) s hs).trans_lt ((ENNReal.ofReal_le_ofReal ?_).trans_lt (hlc.trans_le (min_le_right _ _)))
    rw [zero_sub, abs_neg, abs_of_nonneg hs.1]; exact hs.2
  have hL : LipschitzOnWith 1 ((E n).pt ∘ P) (Icc 0 l) := lip_iff.2 hP
  have h8 := intDist_le_len (D := E n) ⟨hl, hL.continuousOn⟩ h7
  rw [h5, h6] at h8
  refine (h8.trans (len_le_of_lip hL)).trans_lt ?_
  rw [sub_zero]; exact hlc.trans_le (min_le_left _ _)

/-- The limit in `LSC` of a good sequence is its local limit. -/
theorem famMet_eq_of_epi {E : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hE : Good E) (hM : ∀ F, Tendsto (fun n => (E n).fam F) atTop (𝓝 (M F)))
    {Y : ExtMetric (Space d)} (hY : IsLocallyRegular Y) {Y' : LSC d} (hYY : ∀ p, Y' p = Y p) {En : ℕ → LSC d} (he : ∀ n p, En n p = E n p)
    (hlim : Tendsto En atTop (𝓝 Y')) : famMet M = Y := by
  refine ExtMetric.ext fun ⟨x, y⟩ => le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hc' : intDist Y univ x y < c := by rwa [intDist_univ' hY.isLength]
    obtain ⟨l, P, hl, -, h0, h1, hlc, hP⟩ := exists_unit_path hc'
    have hL : LipschitzOnWith 1 (Y.pt ∘ P) (Icc 0 l) := lip_iff.2 hP
    have hcont : ContinuousOn P (Icc 0 l) := hY.continuous_val.comp_continuousOn hL.continuousOn
    obtain ⟨m, hm⟩ := exists_bigPoly (isCompact_Icc.image_of_continuousOn hcont)
    obtain ⟨δ, hδ, hs⟩ := famMet_le_short hE hM he hlim m
    obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ ENNReal.ofReal (l / N) < δ := by
      have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (l / N)) atTop (𝓝 0) := by
        have h3 := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat l)
        rwa [ENNReal.ofReal_zero] at h3
      obtain ⟨N, h4, h5⟩ := ((h2.eventually (eventually_lt_nhds hδ)).and (eventually_gt_atTop 0)).exists
      exact ⟨N, h5, h4⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hr : 0 ≤ l / N := div_nonneg hl hN'.le
    have hmem : ∀ k : ℕ, k ≤ N → (k : ℝ) * (l / N) ∈ Icc 0 l := fun k hk => by
      refine ⟨mul_nonneg (Nat.cast_nonneg k) hr, ?_⟩
      calc (k : ℝ) * (l / N) ≤ N * (l / N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hr
        _ = l := mul_div_cancel₀ l hN'.ne'
    have key : ∀ k : ℕ, k ≤ N → famMet M (P 0, P (k * (l / N))) ≤ ENNReal.ofReal (k * (l / N)) := fun k => by
      induction k with
      | zero =>
        intro _
        rw [Nat.cast_zero, zero_mul, (famMet M).self]; exact zero_le
      | succ k ih =>
        intro hk
        have h2 := hP _ (hmem k (Nat.le_of_succ_le hk)) _ (hmem (k + 1) hk)
        have h3 : |(k : ℝ) * (l / N) - ((k + 1 : ℕ) : ℝ) * (l / N)| = l / N := by
          rw [show (k : ℝ) * (l / N) - ((k + 1 : ℕ) : ℝ) * (l / N) = -(l / N) by push_cast; ring, abs_neg, abs_of_nonneg hr]
        rw [h3] at h2
        have h4 := hs _ (hm ⟨_, hmem k (Nat.le_of_succ_le hk), rfl⟩) (P (((k + 1 : ℕ) : ℝ) * (l / N))) (by rw [hYY]; exact h2.trans_lt hN)
        rw [hYY] at h4
        calc famMet M (P 0, P (((k + 1 : ℕ) : ℝ) * (l / N))) ≤ _ := (famMet M).triangle _ (P (k * (l / N))) _
          _ ≤ ENNReal.ofReal (k * (l / N)) + ENNReal.ofReal (l / N) := add_le_add (ih (Nat.le_of_succ_le hk)) (h4.trans h2)
          _ = _ := by rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hr) hr]; congr 1; push_cast; ring
    have h5 := key N le_rfl
    rw [mul_div_cancel₀ l hN'.ne', h0, h1] at h5
    exact h5.trans hlc.le
  · change Y (x, y) ≤ famMet M (x, y)
    rw [hE.famMet_eq hM]
    refine le_iInf fun F => le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨u, v, hu, hv, h⟩ := apr_ev hE.reg hM (hc.trans_le le_top)
    have h1 := ((lsc_tendsto_iff _ _).1 hlim).1 (fun n => (u n, v n)) (x, y) (hu.prodMk_nhds hv)
    rw [hYY] at h1
    refine h1.trans (liminf_le_of_frequently_le' ((h c hc).frequently.mono fun n hn => ?_))
    rw [he]
    exact (le_intDist (E n) F (u n) (v n)).trans hn.le

/-! ### The limit laws -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {D : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

local instance sysMeasurableSpaceLSC : MeasurableSpace (LSC d) := borel _
local instance sysBorelSpaceLSC : BorelSpace (LSC d) := ⟨rfl⟩

theorem measurable_G' (S : Setup K P) : Measurable S.G := by
  have hc : Measurable S.sphereConst := (measurable_sphereAvg_left 1 0).comp (S.fine.measurable.add (Measurable.ofCont S.measurable_g))
  exact ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 S.measurable_g) x).sub hc

theorem measurable_toEpi (hd : 3 ≤ d) (S : Setup K P) {q : ℝ} (hD : IsStrongExpMetric ξ q D) : Measurable fun w => (D (S.h w)).toEpigraph :=
  LSCMetric.isEmbedding_toEpigraph.continuous.measurable.comp (hD.measurable.comp (S.isNormalizedLGF_h hd).1.measurable)

/-- `a_t^{-1} D_{h_t} = e^{ξG} · d_t`. -/
theorem approx_eq_weyl (S : Setup K P) (hξ : 0 < ξ) (t : ℝ≥0) (ω : Ω) (p : Space d × Space d) :
    S.approx ξ t ω p = weylMet (S.dMet ξ t ω) (fun x => Real.exp (ξ * S.G ω x)) p := by
  rw [weyl_dMet, ← S.dTilde_apply hξ]; rfl

/-- The deterministic part: at a limit point of good outcomes. -/
theorem famMet_eq_at (S : Setup K P) (hξ : 0 < ξ) {t : ℕ → ℝ≥0} {ω : ℕ → Ω} (hE : Good fun k => S.dMet ξ (t k) (ω k)) {M : FamLSC d}
    (hM : Tendsto (fun k => (S.dMet ξ (t k) (ω k)).fam) atTop (𝓝 M)) {g : C(Space d, ℝ)} (hg : Tendsto (fun k => S.G (ω k)) atTop (𝓝 g))
    {B : ExtMetric (Space d)} (hB : IsLocallyRegular B) {Y : LSC d} (hY : ∀ p, Y p = weylMet B (fun x => Real.exp (ξ * g x)) p)
    (hlim : Tendsto (fun k => S.approx ξ (t k) (ω k)) atTop (𝓝 Y)) : famMet M = B := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have hc : Continuous fun f : C(Space d, ℝ) => ξ • f := continuous_const_smul ξ
  have hg' : Tendsto (fun k => ξ • S.G (ω k)) atTop (𝓝 (ξ • g)) := (hc.tendsto g).comp hg
  have hE' := hE.weyl hg'
  obtain ⟨M', φ, hφ, hM'⟩ := CompactSpace.tendsto_subseq fun k => (weylMet (S.dMet ξ (t k) (ω k)) (ew (ξ • S.G (ω k)))).fam
  have hφt := hφ.tendsto_atTop
  have hEφ : Good fun k => S.dMet ξ (t (φ k)) (ω (φ k)) := good_sub hE hφt
  have hEφ' := hEφ.weyl (hg'.comp hφt)
  have h1 := hEφ.famMet_weyl (tendsto_pi_nhds.1 (hM.comp hφt)) (hg'.comp hφt) (tendsto_pi_nhds.1 hM')
  have h2 : famMet M' = weylMet B (ew (ξ • g)) := by
    refine famMet_eq_of_epi hEφ' (tendsto_pi_nhds.1 hM') (weylMet_isLocallyRegular hB (ew_cont _) (ew_pos _)) (fun p => hY p)
      (En := fun k => S.approx ξ (t (φ k)) (ω (φ k))) (fun k p => approx_eq_weyl S hξ _ _ p) (hlim.comp hφt)
  have h3 := hEφ.isLocallyRegular (tendsto_pi_nhds.1 (hM.comp hφt))
  rw [← weyl_ew_neg h3 (ξ • g), ← h1, h2, weyl_ew_neg hB]

omit [NeZero d] in
theorem std_lsc : StandardBorelSpace (LSC d) := by
  have := (Appendix.epigraph_topology (Space d × Space d)).1
  have := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have := S10Lim.secondCountable_of_compact (LSC d)
  let _ := metrizableSpaceMetric (LSC d)
  infer_instance

/-- For the metric `D` of Theorem 13.8 every limit of the laws of `(W,(d_{t_n}^F)_F)` is carried by the pairs `(w, M)` with `inf_F M^F = Ē(w)`. -/
theorem ae_limit_bar (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (hD : IsLimitMetric K ξ D) {S : Setup K P} {B : Noise d → ExtMetric (Space d)}
    (hB : IsBar S D B) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) {ν : NoiseLaw d (FamLSC d)}
    (h : Tendsto (fun n => S.lawWith fun ω => (S.dMet ξ (t n) ω).fam) atTop (𝓝 ν)) : ∀ᵐ p ∂ν.toMeasure, famMet p.2 = B p.1 := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  have := S10Lim.secondCountable_of_compact (FamLSC d)
  have := S10Can.std (d := d)
  have := (Appendix.epigraph_topology (Space d × Space d)).1
  have := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have := S10Lim.secondCountable_of_compact (LSC d)
  have := std_lsc (d := d)
  set S₀ := setup₀ S with hS₀
  have hW : S₀.W = fun v w => w v := setup₀_W S
  have h' : Tendsto (fun n => S₀.lawWith fun w => (S₀.dMet ξ (t n) w).fam) atTop (𝓝 ν) := h.congr fun n => by
    rw [Loc12.lawWith_one S S hξ.le, Loc12.lawWith_one S S₀ hξ.le]
  let Y : Noise d → LSC d := fun w => (D (S₀.h w)).toEpigraph
  have hYm : Measurable Y := measurable_toEpi hd S₀ hD.1
  have hgm : Measurable fun w => eH d (S₀.G w) := isEmbedding_eH.continuous.measurable.comp (measurable_G' S₀)
  let X : ℕ → Noise d → (ℕ → I) × LSC d × FamLSC d := fun n w => (eH d (S₀.G w), Y w, (S₀.dMet ξ (t n) w).fam)
  have hX : ∀ n, Measurable (X n) := fun n => hgm.prodMk (hYm.prodMk (measurable_dMet_fam S₀ hξ.le _))
  obtain ⟨φ, hφ, ρ, hρm, hρ⟩ := exists_subseq S₀ hX
  let _ := metrizableSpaceMetric (LSC d)
  have hp : ∀ m : ℕ, ∀ᶠ k in atTop, noiseLaw S {w | ¬ dist (S₀.approx ξ (t (φ k)) w) (Y w) < 1 / ((m : ℝ) + 1)} ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m => by
    have h1 := (hD.2 S₀ {q | dist q.1 q.2 < 1 / ((m : ℝ) + 1)} (isOpen_lt continuous_dist continuous_const) fun e => by
      rw [mem_ofPred_eq, dist_self]; positivity).comp (ht.comp hφ.tendsto_atTop)
    exact (h1.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.2 (by positivity)))).mono fun k hk => hk.le
  obtain ⟨ψ, hψ, hp⟩ := extraction_forall_of_eventually hp
  have hτ : Tendsto (fun m => t (φ (ψ m))) atTop atTop := ht.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hρ' := hρ.comp hψ.tendsto_atTop
  have hXm : ∀ m, Measurable (X (φ (ψ m))) := fun m => hX _
  -- the two marginals
  have e1 : ρ.toMeasure.map (Prod.map id fun q : (ℕ → I) × LSC d × FamLSC d => q.2.2) = ν.toMeasure :=
    map_unique S₀ hXm hρ' (continuous_snd.comp continuous_snd) (measurable_snd.comp measurable_snd) (h'.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
  have e2 : ρ.toMeasure.map (Prod.map id fun q : (ℕ → I) × LSC d × FamLSC d => (q.1, q.2.1)) = (S₀.lawWith fun w => (eH d (S₀.G w), Y w)).toMeasure :=
    map_unique S₀ hXm hρ' (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) tendsto_const_nhds
  have h2 : ∀ᵐ p ∂ρ.toMeasure, p.2.1 = eH d (S₀.G p.1) ∧ p.2.2.1 = Y p.1 := by
    have h3 : ∀ᵐ p ∂(S₀.lawWith fun w => (eH d (S₀.G w), Y w)).toMeasure, p.2.1 = eH d (S₀.G p.1) ∧ p.2.2 = Y p.1 := by
      have hm : MeasurableSet {p : Noise d × (ℕ → I) × LSC d | p.2.1 = eH d (S₀.G p.1) ∧ p.2.2 = Y p.1} :=
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (hgm.comp measurable_fst)).inter
          (measurableSet_eq_fun (measurable_snd.comp measurable_snd) (hYm.comp measurable_fst))
      refine (ae_map_iff ((measurable_noise S₀).prodMk (hgm.prodMk hYm)).aemeasurable hm).2 (Eventually.of_forall fun w => ?_)
      have h4 : (fun v => S₀.W v w) = w := by rw [hW]
      simp only [h4, and_self]
    rw [← e2] at h3
    exact ae_of_ae_map (measurable_id.prodMap (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aemeasurable h3
  have h3 : ∀ᵐ p ∂ρ.toMeasure, B p.1 = S₀.barMet D p.1 ∧ ∀ f : C(Space d, ℝ),
      (D (addFun (S₀.Hfine p.1) f)).toExtMetric = weylMet (S₀.barMet D p.1) fun x => Real.exp (ξ * f x) := by
    refine ae_of_ae_map (μ := ρ.toMeasure) (f := Prod.fst) measurable_fst.aemeasurable (p := fun w => B w = S₀.barMet D w ∧ ∀ f : C(Space d, ℝ),
      (D (addFun (S₀.Hfine w) f)).toExtMetric = weylMet (S₀.barMet D w) fun x => Real.exp (ξ * f x)) ?_
    rw [show ρ.toMeasure.map Prod.fst = noiseLaw S₀ from hρm, noiseLaw_eq S S₀]
    exact hB.ae_eq.and (ae_weylMet hd hξ hD.1 S₀)
  -- the good events
  obtain ⟨Lc, Λ, hLc, hG⟩ := goodEvt_prob.{0} hd K hξ hq
  have h4 := ae_limit S₀ hXm hρ' continuous_id measurable_id
    (𝒢 := {G | ∃ J₀ v, ∃ N : ℕ, G = fun m => goodEvt S₀ ξ Lc Λ J₀ v (t (φ (ψ m))) ∩ {w | N ≤ m → dist (S₀.approx ξ (t (φ (ψ m))) w) (Y w) < 1 / ((m : ℝ) + 1)}}) fun ε hε => by
      have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
      obtain ⟨J₀, v, h5⟩ := hG (ε / 2) hε2
      have h6 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [ENNReal.ofReal_zero] at this
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h6.eventually (eventually_lt_nhds (pos_iff_ne_zero.2 hε2)))
      refine ⟨_, ⟨J₀, v, N, rfl⟩, fun m => ?_⟩
      rw [compl_inter]
      refine (measure_union_le _ _).trans ((add_le_add (h5 S₀ _) ?_).trans_eq (ENNReal.add_halves ε))
      by_cases hm : N ≤ m
      · refine le_trans (measure_mono fun w hw => ?_) ((hp m).trans (hN m hm).le)
        exact fun h7 => hw fun _ => h7
      · have h7 : {w | N ≤ m → dist (S₀.approx ξ (t (φ (ψ m))) w) (Y w) < 1 / ((m : ℝ) + 1)}ᶜ = ∅ := by
          simp only [hm, false_imp_iff, ofPred_true, compl_univ]
        rw [h7, measure_empty]; exact zero_le
  have main : ∀ᵐ p ∂ρ.toMeasure, famMet p.2.2.2 = B p.1 := by
    filter_upwards [h2, h3, h4] with p h2 h3 h4
    obtain ⟨_, ⟨J₀, v, N, rfl⟩, n, ω, hn, hω, hlim⟩ := h4
    have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
    have hE := good_of_mem hd hξ hLc S₀ (hτ.comp hnt) fun k => (hω k).1
    have l1 : Tendsto (fun k => eH d (S₀.G (ω k))) atTop (𝓝 p.2.1) := (continuous_fst.tendsto _).comp hlim
    have l2 : Tendsto (fun k => Y (ω k)) atTop (𝓝 p.2.2.1) := (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
    have l3 : Tendsto (fun k => (S₀.dMet ξ (t (φ (ψ (n k)))) (ω k)).fam) atTop (𝓝 p.2.2.2) := (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim)
    rw [h2.1] at l1
    have l1' : Tendsto (fun k => S₀.G (ω k)) atTop (𝓝 (S₀.G p.1)) := isEmbedding_eH.tendsto_nhds_iff.2 l1
    have l4 : Tendsto (fun k => S₀.approx ξ (t (φ (ψ (n k)))) (ω k)) atTop (𝓝 p.2.2.1) := by
      refine (tendsto_iff_of_dist ?_).2 l2
      refine squeeze_zero' (Eventually.of_forall fun k => dist_nonneg) ?_ ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hnt)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact ((hω k).2 (hk.trans (hn k))).le
    refine famMet_eq_at S₀ hξ (t := fun k => t (φ (ψ (n k)))) hE l3 l1' (hB.regular p.1) (fun q => ?_) l4
    rw [h2.2, h3.1, ← h3.2 (S₀.G p.1)]; rfl
  -- back to `ν`
  have hreg := Loc12.ae_regular hd hξ hq S₀ ht h'
  have hfam : Measurable fun w => (B w).fam := measurable_fam.comp hB.measurable
  have hπ : Measurable (Prod.map id fun q : (ℕ → I) × LSC d × FamLSC d => q.2.2 : Noise d × _ → Noise d × FamLSC d) := measurable_id.prodMap (measurable_snd.comp measurable_snd)
  have h7 : ∀ᵐ p ∂ν.toMeasure, psi p.2 = (B p.1).fam := by
    have hreg' := hreg
    rw [← e1] at hreg' ⊢
    refine (ae_map_iff hπ.aemeasurable (measurableSet_eq_fun (measurable_psi.comp measurable_snd) (hfam.comp measurable_fst))).2 ?_
    filter_upwards [ae_of_ae_map hπ.aemeasurable hreg', main] with p hp hp'
    exact hp.2.symm.trans (congrArg ExtMetric.fam hp')
  filter_upwards [hreg, h7] with p hp hp'
  rw [← Loc12.famMet_of_fam hp.1, hp.2, hp', Loc12.famMet_of_fam (hB.regular _)]

end NonposCharge.Proofs.Sys14
