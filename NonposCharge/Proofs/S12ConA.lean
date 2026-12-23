import NonposCharge.Defs.S12a
import NonposCharge.Proofs.S10OneD
import NonposCharge.Proofs.S11BindContact
import NonposCharge.Proofs.S15Sep

/-!
# Lemma 12.6 (`lem:contactprop`), deterministic parts (b) and (c)

`weyl_contact` is (b), `lsc_of_contact` is (c). In (c) no limit path is used: the initial pieces of the paths `P_n` up to the exit from a box show only that `x` is nonsingular. So there is a short path which leaves `x`
(`exists_short_exit`), and the contact property is applied to it and to `P_n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Con12
open NonposCharge.Proofs.Bind (isCurve_sub len_mono arcIntegral_le)

variable {d : ℕ}

/-! ### General lemmas -/

theorem dist_le_intDist (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : D (x, y) ≤ intDist D U x y :=
  edist_le_internalEDist (D.pt '' U) (D.pt x) (D.pt y)

theorem dist_le_len {D : ExtMetric (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (hP : D.IsCurve P a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    D (P s, P t) ≤ D.len P a b :=
  (dist_le_intDist D univ _ _).trans (Bind.intDist_le_len_sub hP (mapsTo_univ _ _) hs ht)

theorem not_mem_cbox_of_lsph {x z : Space d} {r r' : ℝ} (hr : r' < r) (hz : z ∈ lsph x r) : z ∉ cbox x r' :=
  fun h => hz.2 fun i => (h i).trans_lt hr

theorem ofReal_mul_len_le (D : ExtMetric (Space d)) {w : Space d → ℝ} {Q : ℝ → Space d} {a b c : ℝ} (hQ : D.IsCurve Q a b)
    (hL : D.len Q a b ≠ ∞) (h : ∀ t ∈ Icc a b, c ≤ w (Q t)) : ENNReal.ofReal c * D.len Q a b ≤ arcIntegral D w Q hQ hL := by
  have h1 : ∀ᵐ t ∂(curveArclengthMeasure (D.pt ∘ Q) hQ.1 hQ.2 hL), ENNReal.ofReal c ≤ ENNReal.ofReal (w (Q t)) := by
    unfold curveArclengthMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))
  refine le_trans ?_ (lintegral_mono_ae h1)
  rw [lintegral_const]
  exact (congrArg _ (curveArclengthMeasure_univ (D.pt ∘ Q) hQ.1 hQ.2 hL)).ge

/-- A piece of a path in `C_ε(x)` which meets `C_ϱ(x)` and `∂C_ε(x)`. -/
theorem exists_piece {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {x : Space d} {ϱ ε : ℝ} (hϱ : ϱ < ε)
    (h1 : (P '' Icc a b ∩ cbox x ϱ).Nonempty) (h2 : ¬ P '' Icc a b ⊆ cbox x ε) :
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ MapsTo P (Icc u v) (cbox x ε) ∧ (P '' Icc u v ∩ cbox x ϱ).Nonempty ∧ ∃ t ∈ Icc u v, P t ∈ lsph x ε := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hsϱ⟩ := h1
  obtain ⟨_, ⟨t, ht, rfl⟩, htε⟩ := not_subset.1 h2
  have h3 : P s ∈ cbox x ε := cbox_mono _ hϱ.le hsϱ
  have h4 : P t ∉ obox x ε := fun h => htε fun i => (h i).le
  rcases le_total s t with hst | hst
  · obtain ⟨v, hv, hm, hl⟩ := Bind.exists_exit hst (hP.mono (Icc_subset_Icc hs.1 ht.2)) h3 h4
    exact ⟨s, v, hs.1, hv.1, hv.2.trans ht.2, hm, ⟨P s, ⟨s, left_mem_Icc.2 hv.1, rfl⟩, hsϱ⟩, v, right_mem_Icc.2 hv.1, hl⟩
  · obtain ⟨u, hu, hm, hl⟩ := Bind.exists_exit_rev hst (hP.mono (Icc_subset_Icc ht.1 hs.2)) h3 h4
    exact ⟨u, s, ht.1.trans hu.1, hu.2, hs.2, hm, ⟨P s, ⟨s, right_mem_Icc.2 hu.2, rfl⟩, hsϱ⟩, u, left_mem_Icc.2 hu.2, hl⟩

theorem exists_cbox_of_compact {V : Set (Space d)} (hV : IsCompact V) : ∃ R : ℝ, 0 ≤ R ∧ V ⊆ cbox 0 R := by
  obtain ⟨R, hR⟩ := hV.isBounded.exists_norm_le
  refine ⟨max R 0, le_max_right _ _, fun x hx i => ?_⟩
  rw [PiLp.zero_apply, sub_zero]
  exact (PiLp.norm_apply_le x i).trans ((hR x hx).trans (le_max_left _ _))

/-! ### Part (b) -/

theorem weyl_contact (hd : 3 ≤ d) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hc : HasContactProperty D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) : HasContactProperty (weylMet D w) := by
  obtain ⟨-, hval, hpath, hlen, -⟩ := (locallyRegular_paths hd hD).2.2.2 w hw hpos
  intro V hV ε hε A
  obtain ⟨R, hR0, hVR⟩ := exists_cbox_of_compact hV
  have hF : IsCompact (cbox (0 : Space d) (R + 2)) := isCompact_cbox _ _
  obtain ⟨M₁, hM₁⟩ := hF.bddAbove_image hw.continuousOn
  obtain ⟨M₂, hM₂⟩ := hF.bddAbove_image (hw.inv₀ fun x => (hpos x).ne').continuousOn
  obtain ⟨M, hM1, hMw, hMw'⟩ : ∃ M : ℝ, 1 ≤ M ∧ (∀ z ∈ cbox (0 : Space d) (R + 2), w z ≤ M) ∧ ∀ z ∈ cbox (0 : Space d) (R + 2), M⁻¹ ≤ w z := by
    refine ⟨max 1 (max M₁ M₂), le_max_left _ _, fun z hz => (hM₁ (mem_image_of_mem _ hz)).trans ((le_max_left _ _).trans (le_max_right _ _)), fun z hz => ?_⟩
    exact inv_le_of_inv_le₀ (hpos z) ((hM₂ (mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨c, -, hc0, hcD⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hD.escape_pos _ hF 1 one_pos)
  have hc0 : 0 < c := ENNReal.ofReal_pos.1 hc0
  obtain ⟨ε', hε', hε'1⟩ := exists_between (show (0 : ℝ) < min (ε / (4 * M)) (c / 2) from lt_min (div_pos hε.1 (by positivity)) (half_pos hc0))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hε'1
  have h1' : ε' * (4 * M) < ε := (lt_div_iff₀ (by positivity)).1 h1
  have h3 : ε' < ε := by nlinarith
  obtain ⟨ϱ, hϱ, hcon⟩ := hc V hV ε' ⟨hε', h3.trans hε.2⟩ (M * A)
  refine ⟨ϱ, ⟨hϱ.1, hϱ.2.trans h3⟩, fun x hx P P' a b a' b' hP hP' hl hl' hm hm' ho ho' => ?_⟩
  have hxR : ∀ z ∈ cbox x ε, z ∈ cbox (0 : Space d) (R + 1) := fun z hz i => by
    have k1 := hz i; have k2 := hVR hx i
    have k3 := abs_sub_le (z i) (x i) ((0 : Space d) i)
    linarith [hε.2]
  have hR2 : cbox (0 : Space d) (R + 1) ⊆ cbox 0 (R + 2) := cbox_mono _ (by linarith)
  -- the pieces near `x`
  have piece : ∀ (P : ℝ → Space d) (a b : ℝ), (weylMet D w).IsCurve P a b → (weylMet D w).len P a b ≤ ENNReal.ofReal A → (P '' Icc a b ∩ cbox x ϱ).Nonempty →
      ¬ P '' Icc a b ⊆ cbox x ε → ∃ u v : ℝ, a ≤ u ∧ v ≤ b ∧ D.IsCurve P u v ∧ D.len P u v ≤ ENNReal.ofReal (M * A) ∧ MapsTo P (Icc u v) (cbox x ε) ∧
        (P '' Icc u v ∩ cbox x ϱ).Nonempty ∧ ¬ P '' Icc u v ⊆ cbox x ε' := by
    intro P a b hP hl hm ho
    obtain ⟨hPD, hLD⟩ := (hpath P a b).1 ⟨hP, (hl.trans_lt ENNReal.ofReal_lt_top).ne⟩
    obtain ⟨u, v, hau, huv, hvb, hmap, hmeet, t, ht, hts⟩ := exists_piece (((locallyRegular_paths hd hD).1 P a b hPD).1) (hϱ.2.trans h3) hm ho
    have hPuv := isCurve_sub hPD hau huv hvb
    have hLuv : D.len P u v ≠ ∞ := ((len_mono D P hau hvb).trans_lt hLD.lt_top).ne
    refine ⟨u, v, hau, hvb, hPuv, ?_, hmap, hmeet, fun h => not_mem_cbox_of_lsph h3 hts (h ⟨t, ht, rfl⟩)⟩
    have h4 := (ofReal_mul_len_le D hPuv hLuv fun t ht => hMw' _ (hR2 (hxR _ (hmap ht)))).trans
      (((hlen P u v hPuv hLuv).ge.trans (len_mono _ P hau hvb)).trans hl)
    calc D.len P u v = ENNReal.ofReal M * (ENNReal.ofReal M⁻¹ * D.len P u v) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM0.le, mul_inv_cancel₀ hM0.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal A := mul_le_mul' le_rfl h4
      _ = _ := (ENNReal.ofReal_mul hM0.le).symm
  obtain ⟨u, v, hau, hvb, hC, hCl, hCm, hCn, hCo⟩ := piece P a b hP hl hm ho
  obtain ⟨u', v', hau', hvb', hC', hCl', hCm', hCn', hCo'⟩ := piece P' a' b' hP' hl' hm' ho'
  obtain ⟨p, ⟨⟨s, hs, rfl⟩, -⟩, p', ⟨⟨s', hs', rfl⟩, -⟩, hpp⟩ := hcon x hx P P' u v u' v' hC hC' hCl hCl' hCn hCn' hCo hCo'
  refine ⟨P s, ⟨⟨s, Icc_subset_Icc hau hvb hs, rfl⟩, hCm hs⟩, P' s', ⟨⟨s', Icc_subset_Icc hau' hvb' hs', rfl⟩, hCm' hs'⟩, ?_⟩
  -- a short path between the two points
  obtain ⟨Q, α, β, hQ, hα, hβ, hQl⟩ := exists_isCurve_len_lt hD.isLength (hpp.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith : ε' < 2 * ε')))
  have hQF : ∀ t ∈ Icc α β, Q t ∈ cbox (0 : Space d) (R + 2) := by
    intro t ht
    by_contra hcon
    have k1 : Q t ∉ obox (P s) 1 := fun h => hcon fun i => by
      have k2 := h i; have k3 := hxR _ (hCm hs) i
      have k4 := abs_sub_le (Q t i) (P s i) ((0 : Space d) i)
      linarith
    have k2 : (⨅ z ∈ cbox (0 : Space d) (R + 2), ⨅ y ∈ (obox z 1)ᶜ, D (z, y)) ≤ _ := ((iInf₂_le (P s) (hR2 (hxR _ (hCm hs)))).trans (iInf₂_le (Q t) k1)).trans (hα ▸ dist_le_len hQ (left_mem_Icc.2 hQ.1) ht)
    exact absurd ((hcD.trans_le k2).trans hQl) (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith)))
  have hQL : D.len Q α β ≠ ∞ := (hQl.trans ENNReal.ofReal_lt_top).ne
  have h5 := (weyl_le D w hQ hQL).trans (arcIntegral_le hQ hQL fun t ht => hMw _ (hQF t ht))
  rw [hα, hβ] at h5
  rw [hval]
  refine h5.trans ((mul_le_mul' le_rfl hQl.le).trans ?_)
  rw [← ENNReal.ofReal_mul hM0.le]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### Part (c) -/

/-- The claim in (c). -/
theorem near_left {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hc : HasContactProperty D) {x y : Space d} (hxy : y ≠ x) {u v : ℕ → Space d}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) {l : ℝ} (hl : 0 ≤ l) (h : ∀ n, D (u n, v n) ≤ ENNReal.ofReal l) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, D (x, v n) ≤ ENNReal.ofReal (l + 3 * η) := by
  obtain ⟨i, hi⟩ := exists_coord_ne hxy
  have hr : 0 < |y i - x i| / 2 := half_pos hi
  have hbox : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, u n ∈ cbox x r := fun r hr => by
    have h1 : ∀ᶠ n in atTop, u n ∈ obox x r := hu.eventually ((HigherDimLFPP.DGZ.isOpen_obox x r).mem_nhds fun i => by simpa using hr)
    exact h1.mono fun n hn i => (hn i).le
  have hfar : ∀ᶠ n in atTop, v n ∉ cbox x (|y i - x i| / 2) := by
    have h1 : Tendsto (fun n => |v n i - x i|) atTop (𝓝 |y i - x i|) :=
      ((((PiLp.continuous_apply 2 _ i).tendsto y).comp hv).sub_const (x i)).abs
    filter_upwards [h1.eventually (lt_mem_nhds (half_lt_self hi))] with n hn hn'
    exact absurd (hn' i) (not_le.2 hn)
  have hpath : ∀ n, ∃ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b ∧ P a = u n ∧ P b = v n ∧ D.len P a b < ENNReal.ofReal (l + η) := fun n =>
    exists_isCurve_len_lt hD.isLength ((h n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  choose P a b hP ha hb hPl using hpath
  -- `x` is nonsingular
  have hx : x ∈ nonsing D := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hbox _ hr).and hfar)
    have h1 : ∀ n, ∃ z ∈ lsph x (|y i - x i| / 2), intDist D (cbox x (|y i - x i| / 2)) (u (n + N)) z ≤ ENNReal.ofReal (l + η) := fun n => by
      obtain ⟨h2, h3⟩ := hN (n + N) (Nat.le_add_left _ _)
      have hcont : ContinuousOn (P (n + N)) (Icc (a (n + N)) (b (n + N))) := hD.continuous_val.comp_continuousOn (hP (n + N)).2
      obtain ⟨t, ht, hm, hs⟩ := Bind.exists_exit (hP (n + N)).1 hcont (by rwa [ha]) (by rw [hb]; exact fun h => h3 fun i => (h i).le)
      refine ⟨_, hs, ?_⟩
      rw [← ha]
      exact (Proofs.intDist_le_len (isCurve_sub (hP _) le_rfl ht.1 ht.2) hm).trans ((len_mono D _ le_rfl ht.2).trans (hPl _).le)
    choose z hz hzl using h1
    obtain ⟨z₀, hz₀, φ, hφ, hlim⟩ := (isCompact_lsph x (|y i - x i| / 2)).tendsto_subseq hz
    refine mem_nonsing_iff.2 ⟨z₀, fun h => not_mem_cbox_of_lsph hr hz₀ fun i => by simp [h], ?_⟩
    have h2 := One.intDist_le_of_tendsto hD (isCompact_cbox x (|y i - x i| / 2)) (hu.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)) hlim
      tendsto_const_nhds fun n => hzl (φ n)
    exact ((dist_le_intDist D _ _ _).trans h2).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Q, s, hQ, hQ0, hQl, t, ht, hQt⟩ := exists_short_exit hD.isLength hx hη
  obtain ⟨j, hj⟩ := exists_coord_ne hQt
  obtain ⟨ε, hε, hε1⟩ := exists_between (show (0 : ℝ) < min (min 1 η) (min (|y i - x i| / 2) |Q t j - x j|) from lt_min (lt_min one_pos hη) (lt_min hr hj))
  obtain ⟨⟨hε1, hε2⟩, hε3, hε4⟩ : (ε < 1 ∧ ε < η) ∧ ε < |y i - x i| / 2 ∧ ε < |Q t j - x j| := by simpa only [lt_min_iff] using hε1
  obtain ⟨ϱ, hϱ, hcon⟩ := hc {x} isCompact_singleton ε ⟨hε, hε1⟩ (l + η)
  filter_upwards [hbox ϱ hϱ.1, hfar] with n h1 h2
  obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, -⟩, _, ⟨⟨τ', hτ', rfl⟩, -⟩, h3⟩ := hcon x rfl Q (P n) 0 s (a n) (b n) hQ (hP n) (hQl.trans (ENNReal.ofReal_le_ofReal (by linarith))) (hPl n).le
    ⟨Q 0, ⟨0, left_mem_Icc.2 hQ.1, rfl⟩, by rw [hQ0]; exact fun i => by simpa using hϱ.1.le⟩ ⟨P n (a n), ⟨a n, left_mem_Icc.2 (hP n).1, rfl⟩, by rwa [ha]⟩
    (fun h => absurd (h ⟨t, ht, rfl⟩ j) (not_le.2 hε4)) fun h => h2 (cbox_mono _ hε3.le (hb n ▸ h ⟨b n, right_mem_Icc.2 (hP n).1, rfl⟩))
  have h4 := hQ0 ▸ dist_le_len hQ (left_mem_Icc.2 hQ.1) hτ
  have h5 := hb n ▸ dist_le_len (hP n) hτ' (right_mem_Icc.2 (hP n).1)
  calc D (x, v n) ≤ D (x, Q τ) + (D (Q τ, P n τ') + D (P n τ', v n)) := (D.triangle _ (Q τ) _).trans (add_le_add le_rfl (D.triangle _ _ _))
    _ ≤ ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal (l + η)) :=
        add_le_add (h4.trans hQl) (add_le_add (h3.trans (ENNReal.ofReal_le_ofReal hε2.le)) (h5.trans (hPl n).le))
    _ = _ := by rw [← ENNReal.ofReal_add hη.le (by positivity), ← ENNReal.ofReal_add hη.le (by positivity)]; congr 1; ring

theorem lsc_of_contact {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hc : HasContactProperty D) :
    LowerSemicontinuous fun p : Space d × Space d => D p := by
  rintro ⟨x, y⟩ c hcD
  by_contra hcon
  obtain ⟨p, hp, hpc⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  rcases eq_or_ne y x with rfl | hxy
  · have h0 : D (y, y) = 0 := (D.eq_zero_iff y y).2 rfl
    have h1 : c < D (y, y) := hcD
    rw [h0] at h1
    exact absurd h1 not_lt_zero
  have hct : c ≠ ∞ := (hcD.trans_le le_top).ne
  have hle : D (x, y) ≤ c := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have hη' : (0 : ℝ) < η / 6 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (near_left hD hc hxy ((continuous_fst.tendsto _).comp hp) ((continuous_snd.tendsto _).comp hp) ENNReal.toReal_nonneg
      (fun n => by rw [ENNReal.ofReal_toReal hct]; exact not_lt.1 (hpc n)) hη')
    obtain ⟨n, hn⟩ := (near_left hD hc hxy.symm (((continuous_snd.tendsto _).comp hp).comp (tendsto_add_atTop_nat N)) (tendsto_const_nhds (x := x))
      (l := c.toReal + 3 * (η / 6)) (by positivity) (fun n => by rw [D.comm]; exact hN (n + N) (Nat.le_add_left _ _)) hη').exists
    rw [D.comm]
    refine hn.trans (le_of_eq ?_)
    rw [show c.toReal + 3 * ((η : ℝ) / 6) + 3 * (η / 6) = c.toReal + η by ring, ENNReal.ofReal_add ENNReal.toReal_nonneg η.coe_nonneg, ENNReal.ofReal_toReal hct,
      ENNReal.ofReal_coe_nnreal]
  exact absurd hcD (not_lt.2 hle)

end NonposCharge.Proofs.Con12
