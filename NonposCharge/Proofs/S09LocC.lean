import NonposCharge.Proofs.S09LocB

/-!
# Lemma 9.2 (`lem:locreg`), part (d)

`w · D` is locally regular for a positive continuous `w`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem exists_min_pos {V : Set (Space d)} (hV : IsCompact V) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ V, m ≤ w x := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x, -, hx⟩ := hV.exists_isMinOn hne hw.continuousOn
    exact ⟨w x, hpos x, fun y hy => hx hy⟩

/-- A path that starts in a compact set and leaves the `ε`-ball of its starting point has weighted length at least `c`. -/
theorem weighted_exit {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {V : Set (Space d)} (hV : IsCompact V) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b → P a ∈ V →
      (∃ t ∈ Icc a b, ε ≤ dist (P t) (P a)) → c ≤ D.weightedLen w P a b := by
  obtain ⟨m, hm, hmw⟩ := exists_min_pos (hV.cthickening (r := ε)) hw hpos
  obtain ⟨m₁, hm₁, hsep⟩ := exists_sep hD hV hε
  refine ⟨ENNReal.ofReal m * m₁, ENNReal.mul_pos (ENNReal.ofReal_pos.2 hm).ne' hm₁.ne', fun P a b hP ha hex => ?_⟩
  have hc : ContinuousOn (fun t => dist (P t) (P a)) (Icc a b) :=
    (continuous_id.dist continuous_const).comp_continuousOn (isCurve_continuousOn hD hP)
  have hS : IsCompact (Icc a b ∩ (fun t => dist (P t) (P a)) ⁻¹' Ici ε) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, htε⟩, hleast⟩ := hS.exists_isLeast hex
  have hta : a < t := ht.1.lt_of_ne fun h => by
    subst h
    have h1 : ε ≤ dist (P a) (P a) := htε
    rw [dist_self] at h1; linarith
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hin : Icc a t ⊆ Icc a t ∩ (fun t => dist (P t) (P a)) ⁻¹' Iic ε := by
    have h1 := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := ε))
    calc Icc a t = closure (Ico a t) := (closure_Ico hta.ne).symm
      _ ⊆ _ := h1.closure_subset_iff.2 fun s hs => ⟨⟨hs.1, hs.2.le⟩, by
        by_contra h
        have h2 : ε ≤ dist (P s) (P a) := le_of_not_ge h
        exact absurd (hleast ⟨⟨hs.1, hs.2.le.trans ht.2⟩, h2⟩) (not_le.2 hs.2)⟩
  have hD1 : m₁ ≤ D (P a, P t) := by
    by_contra h
    exact absurd (hsep _ ha _ (not_le.1 h)) (not_lt.2 htε)
  calc ENNReal.ofReal m * m₁ ≤ ENNReal.ofReal m * D.len P a t := mul_le_mul' le_rfl (hD1.trans (D.le_len P ht.1))
    _ ≤ D.weightedLen w P a t := ofReal_mul_curveLength_le_weightedLength ht.1 fun s hs =>
        hmw _ (Metric.mem_cthickening_of_dist_le _ _ _ _ ha (hin hs).2)
    _ ≤ D.weightedLen w P a b := weightedLength_mono_interval le_rfl ht.1 ht.2

/-- The weighted length of a `1`-Lipschitz path is at most the time integral of the weight. -/
theorem weightedLen_le_lintegral {D : ExtMetric (Space d)} {w : Space d → ℝ} {Q : ℝ → Space d} {a b : ℝ}
    (hQ : LipschitzOnWith 1 (D.pt ∘ Q) (Icc a b)) :
    D.weightedLen w Q a b ≤ ∫⁻ τ in Ioc a b, ENNReal.ofReal (w (Q τ)) := by
  refine partitionSup_le fun p => ?_
  have hmono : Monotone fun i => p.t (min i p.n) := fun i j hij =>
    p.le_t (min_le_min_right p.n hij) (min_le_right _ _)
  calc p.sum (fun u v => infAlong (w ∘ D.val) (D.pt ∘ Q) u v * curveLength (D.pt ∘ Q) u v)
      ≤ ∑ i ∈ Finset.range p.n, ∫⁻ τ in Ioc (p.t (min i p.n)) (p.t (min (i + 1) p.n)), ENNReal.ofReal (w (Q τ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [min_eq_left hi'.le, min_eq_left (by omega)]
        obtain ⟨h1, h2, h3⟩ := p.step hi'
        have h4 : curveLength (D.pt ∘ Q) (p.t i) (p.t (i + 1)) ≤ volume (Ioc (p.t i) (p.t (i + 1))) := by
          rw [Real.volume_Ioc]
          exact len_le_of_lip (hQ.mono (Icc_subset_Icc h1 h3))
        refine (mul_le_mul' le_rfl h4).trans ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_Ioc fun τ hτ => infAlong_le (w := w ∘ D.val) (P := D.pt ∘ Q) ⟨hτ.1.le, hτ.2⟩
    _ = ∫⁻ τ in Ioc a b, ENNReal.ofReal (w (Q τ)) := by
        rw [sum_setLIntegral_Ioc _ hmono p.n]
        simp only [Nat.zero_min, min_self, p.zero, p.last]

/-- Fatou's lemma for the time integrals along a uniform limit of paths. -/
theorem lintegral_limit_le {w : Space d → ℝ} (hw : Continuous w) {P : ℕ → ℝ → Space d} {l : ℕ → ℝ} {l₀ : ℝ} {Q : ℝ → Space d}
    (hcont : ∀ n, ContinuousOn (P n) (Icc 0 (l n))) (hl : Tendsto l atTop (𝓝 l₀))
    (hlim : ∀ s ∈ Icc 0 l₀, Tendsto (fun n => P n (min s (l n))) atTop (𝓝 (Q s))) {c : ℝ≥0∞}
    (hc : ∀ n, ∫⁻ s in Icc 0 (l n), ENNReal.ofReal (w (P n s)) ≤ c) :
    ∫⁻ s in Ioc 0 l₀, ENNReal.ofReal (w (Q s)) ≤ c := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n => (Icc 0 (l n)).indicator fun s => ENNReal.ofReal (w (P n s))
  have hf : ∀ n, AEMeasurable (f n) (volume.restrict (Ioo 0 l₀)) := fun n => by
    refine AEMeasurable.restrict ((aemeasurable_indicator_iff measurableSet_Icc).2 ?_)
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hw.comp_continuousOn (hcont n))).aemeasurable measurableSet_Icc
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume)).symm]
  calc ∫⁻ s in Ioo 0 l₀, ENNReal.ofReal (w (Q s)) ≤ ∫⁻ s in Ioo 0 l₀, liminf (fun n => f n s) atTop := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have h1 : Tendsto (fun n => ENNReal.ofReal (w (P n (min s (l n))))) atTop (𝓝 (ENNReal.ofReal (w (Q s)))) :=
          ((ENNReal.continuous_ofReal.comp hw).tendsto _).comp (hlim s ⟨hs.1.le, hs.2.le⟩)
        refine (h1.congr' ?_).liminf_eq.ge
        filter_upwards [hl.eventually (lt_mem_nhds hs.2)] with n hn
        change _ = (Icc 0 (l n)).indicator _ s
        rw [min_eq_left hn.le]
        exact (indicator_of_mem (s := Icc 0 (l n)) (f := fun s => ENNReal.ofReal (w (P n s))) ⟨hs.1.le, hn.le⟩).symm
    _ ≤ liminf (fun n => ∫⁻ s in Ioo 0 l₀, f n s) atTop := lintegral_liminf_le' hf
    _ ≤ c := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => (setLIntegral_le_lintegral _ _).trans ?_)
        rw [lintegral_indicator measurableSet_Icc]
        exact hc n

theorem weyl_isLocallyRegular {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) (hw' : Continuous (w ∘ D.val)) : IsLocallyRegular (D.weighted w hw' hpos) where
  isLength := D.weighted_isLength w hw' hpos
  escape_pos V hV ϱ hϱ := by
    obtain ⟨c, hc, hex⟩ := weighted_exit hD hw hpos hV hϱ
    refine hc.trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    refine le_weylDistOn fun P hP h0 h1 _ => ?_
    have h0' : (D.val ∘ P) 0 = x := h0
    have h1' : (D.val ∘ P) 1 = y := h1
    refine hex (D.val ∘ P) 0 1 ⟨zero_le_one, hP⟩ (h0' ▸ hx) ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [h0', h1']
    exact le_dist_of_notMem_obox hy
  lsc_below V hV := by
    obtain ⟨r, hr, hex⟩ := weighted_exit hD hw hpos hV one_pos
    obtain ⟨m, hm, hmw⟩ := exists_min_pos (hV.cthickening (r := 1)) hw hpos
    refine ⟨r, hr, fun x y x₀ y₀ hx _ _ _ hxl hyl hlt => ?_⟩
    refine le_of_forall_gt_imp_ge_of_dense fun c₁ hc₁ => ?_
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_min hc₁ hlt)
    refine le_trans ?_ (hc'.le.trans (min_le_left _ _))
    have hcr : c < r := hc'.trans_le (min_le_right _ _)
    obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hc)
    have h' : ∀ n, ∃ (l : ℝ) (P : ℝ → D.Space), 0 ≤ l ∧ ContinuousOn P (Icc 0 l) ∧ HasUnitSpeedOn P (Icc 0 l) ∧
        P 0 = D.pt (x (φ n)) ∧ P l = D.pt (y (φ n)) ∧ ∫⁻ t in Icc 0 l, ENNReal.ofReal (w (D.val (P t))) < c := fun n => by
      have h1 : D.weightedDistOn w univ (x (φ n), y (φ n)) < c := h n
      rw [D.weightedDistOn_eq_iInf_unitSpeed w univ hw'.continuousOn fun z _ => hpos z] at h1
      simp only [iInf_lt_iff] at h1
      obtain ⟨l, P, h2, h3, h4, h5, h6, -, h7⟩ := h1
      exact ⟨l, P, h2, h3, h4, h5, h6, h7⟩
    choose l P' hl hPc hPu hP0 hP1 hPw using h'
    let P : ℕ → ℝ → Space d := fun n => D.val ∘ P' n
    have hP0' : ∀ n, P n 0 = x (φ n) := hP0
    have hP1' : ∀ n, P n (l n) = y (φ n) := hP1
    have hcurve : ∀ n, D.IsCurve (P n) 0 (l n) := fun n => ⟨hl n, hPc n⟩
    have hlen : ∀ n, D.weightedLen w (P n) 0 (l n) < c := fun n => by
      have h1 := D.weightedLen_eq_lintegral_of_unitSpeed w (P := P n) (hl n) (hPu n) (hw'.comp_continuousOn (hPc n))
      exact h1.trans_lt (hPw n)
    have hPV : ∀ n, MapsTo (P n) (Icc 0 (l n)) (Metric.cthickening 1 V) := fun n s hs => by
      have hx0 : P n 0 ∈ V := by rw [hP0']; exact hx _
      refine Metric.mem_cthickening_of_dist_le _ _ _ _ hx0 ?_
      by_contra hcon
      exact absurd ((hlen n).trans hcr) (not_lt.2 (hex _ _ _ (hcurve n) hx0 ⟨s, hs, (not_le.1 hcon).le⟩))
    have hlbd : ∀ n, l n ∈ Icc 0 (c.toReal / m) := fun n => by
      refine ⟨hl n, ?_⟩
      have h1 : ENNReal.ofReal m * D.len (P n) 0 (l n) ≤ D.weightedLen w (P n) 0 (l n) :=
        ofReal_mul_curveLength_le_weightedLength (hl n) fun s hs => hmw _ (hPV n hs)
      have h2 : D.len (P n) 0 (l n) = ENNReal.ofReal (l n) := by
        have := curveLength_of_hasUnitSpeedOn (hPu n) (left_mem_Icc.2 (hl n)) (right_mem_Icc.2 (hl n))
        rwa [sub_zero] at this
      rw [h2, ← ENNReal.ofReal_mul hm.le] at h1
      rw [le_div_iff₀ hm, mul_comm]
      exact (ENNReal.ofReal_le_iff_le_toReal (hcr.trans_le le_top).ne).1 (h1.trans (hlen n).le)
    obtain ⟨l₀, hl₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hlbd
    obtain ⟨χ, Q, hχ, hunif, hlip, hend, -⟩ := limit_paths hD (hV.cthickening (r := 1)) (fun n => P (ψ n)) (fun n => l (ψ n))
      l₀ (fun n => hl _) (fun n => hPV _) (fun n => lip_iff.1 (lipschitzOnWith_of_hasUnitSpeedOn (hPu _))) hlim
    have hsub : Tendsto (fun n => φ (ψ (χ n))) atTop atTop := (hφ.comp (hψ.comp hχ)).tendsto_atTop
    have hQ0 : Q 0 = x₀ := by
      refine tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.2 hl₀.1)) ((hxl.comp hsub).congr fun n => ?_)
      rw [min_eq_left (hl _), hP0']; rfl
    have hQ1 : Q l₀ = y₀ := tendsto_nhds_unique hend ((hyl.comp hsub).congr fun n => (hP1' _).symm)
    have hQl := lip_iff.2 hlip
    have h1 := D.weightedDistOn_le_weightedLen w univ ⟨hl₀.1, hQl.continuousOn⟩ (mapsTo_univ Q _)
    rw [hQ0, hQ1] at h1
    refine h1.trans ((weightedLen_le_lintegral hQl).trans ?_)
    exact lintegral_limit_le hw (P := fun n => P (ψ (χ n))) (l := fun n => l (ψ (χ n)))
      (fun n => isCurve_continuousOn hD (hcurve _)) (hlim.comp hχ.tendsto_atTop) (fun s hs => hunif.tendsto_at hs)
      fun n => (hPw _).le

end NonposCharge.Proofs
