import NonposCharge.Proofs.S10LocA

/-!
# Theorem 10.1 (`thm:local`), second part: the limit is a locally regular metric and (10.2) holds

For one outcome: if `D_n` is `Good` and `D_n(·,·;F) → M^F` for all polycubes `F`, then `inf_F M^F` is an extended metric (`Good.isExt`), `famMet M` is locally regular (`Good.isLocallyRegular`)
and `famMet M (x,y;F) = sup_{F' ⋑ F} M^{F'}(x,y)` (`Good.isOuterLimit`). These are Steps 6 and 7 of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Loc
open NonposCharge.Proofs.Bind

variable {d : ℕ} {D : ℕ → ExtMetric (Space d)} {M : FamLSC d}

theorem coe_bigPoly (m : ℕ) : (bigPoly d m : Set (Space d)) = cbox 0 ((2 : ℝ) ^ m) := rfl

theorem exists_bigPoly {K : Set (Space d)} (hK : IsCompact K) : ∃ m : ℕ, K ⊆ (bigPoly d m : Set (Space d)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  refine ⟨m, fun x hx i => ?_⟩
  simpa using ((PiLp.norm_apply_le x i).trans (hR x hx)).trans hm.le

theorem bigPoly_near {m : ℕ} {y : Space d} (hy : y ∈ (bigPoly d m : Set (Space d))) : cbox y 1 ⊆ (bigPoly d (m + 1) : Set (Space d)) :=
  Bind.cbox_sub_cbox hy (by rw [pow_succ]; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := m)])

/-- Step 6, first part: `inf_F M^F` is an extended metric. -/
theorem Good.isExt (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) :
    SupercriticalLQGUniqueness.IsExtMetric (famInf M) := by
  have hle : ∀ (x y : Space d) (F : Polycube d), famInf M (x, y) ≤ ev M F x y := fun x y F => iInf_le _ F
  have hs : ∀ (x y : Space d) (F : Polycube d), ev M F y x ≤ ev M F x y := fun x y F => by
    rcases eq_top_or_lt_top (ev M F x y) with h | h
    · rw [h]; exact le_top
    · exact ev_le hD.reg hM (apr_ev hD.reg hM h).symm
  refine ⟨fun x => ?_, fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
  · obtain ⟨m, hm⟩ := exists_bigPoly (isCompact_singleton (x := x))
    exact nonpos_iff_eq_zero.1 ((hle x x (bigPoly d m)).trans (ev_le hD.reg hM (Apr.refl (hm (mem_singleton x)))))
  · by_contra hne
    obtain ⟨r, hr, hy⟩ := exists_notMem_obox (Ne.symm hne)
    obtain ⟨δ, hδ, h1⟩ := hD.ev_pos hM (isCompact_singleton (x := x)) hr
    refine absurd h (hδ.trans_le ?_).ne'
    exact le_iInf fun F => h1 F x (mem_singleton x) y hy
  · exact le_antisymm (le_iInf fun F => (hle x y F).trans (hs y x F)) (le_iInf fun F => (hle y x F).trans (hs x y F))
  · change famInf M (x, z) ≤ (⨅ F, ev M F x y) + ⨅ F, ev M F y z
    rw [ENNReal.iInf_add]
    refine le_iInf fun F₁ => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun F₂ => ?_
    rcases eq_top_or_lt_top (ev M F₁ x y) with h1 | h1
    · rw [h1, top_add]; exact le_top
    rcases eq_top_or_lt_top (ev M F₂ y z) with h2 | h2
    · rw [h2, add_top]; exact le_top
    obtain ⟨m, hm⟩ := exists_bigPoly (F₁.isCompact.union F₂.isCompact)
    refine (hle x z (bigPoly d (m + 1))).trans (ev_le hD.reg hM ?_)
    exact hD.splice (bigPoly d m).isCompact ((apr_ev hD.reg hM h1).mono (subset_union_left.trans hm) le_rfl)
      ((apr_ev hD.reg hM h2).mono (subset_union_right.trans hm) le_rfl) one_pos
      ((cbox_mono 0 (by rw [pow_succ]; linarith [pow_pos (zero_lt_two' ℝ) m]))) (bigPoly_near (hm (Or.inl (ev_mem h1).2)))

theorem Good.famMet_eq (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) (x y : Space d) :
    famMet M (x, y) = ⨅ F, ev M F x y := famMet_apply (hD.isExt hM) (x, y)

theorem Good.famMet_le (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) (F : Polycube d) (x y : Space d) :
    famMet M (x, y) ≤ ev M F x y := (hD.famMet_eq hM x y).trans_le (iInf_le _ F)

theorem len_le_of_lipschitz {E : ExtMetric (Space d)} {R : ℝ → Space d} {c : ℝ≥0}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, E (R s, R s') ≤ c * ENNReal.ofReal |s - s'|) : E.IsCurve R 0 1 ∧ E.len R 0 1 ≤ c := by
  have h1 : LipschitzOnWith c (E.pt ∘ R) (Icc 0 1) := fun s hs s' hs' => by
    rw [edist_dist s, Real.dist_eq]; exact h s hs s' hs'
  have h2 := h1.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h2
  exact ⟨⟨zero_le_one, h1.continuousOn⟩, h2⟩

/-- Step 3 for the limit metric. -/
theorem Good.intDist_le_ev (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) (F : Polycube d) (x y : Space d) :
    intDist (famMet M) F x y ≤ ev M F x y := by
  rcases eq_top_or_lt_top (ev M F x y) with h | h
  · rw [h]; exact le_top
  obtain ⟨R, hR, h0, h1, h2⟩ := hD.exists_curve hM h
  lift ev M F x y to ℝ≥0 using h.ne with c
  obtain ⟨h3, h4⟩ := len_le_of_lipschitz fun s hs s' hs' => (hD.famMet_le hM F _ _).trans (h2 s hs s' hs')
  have h5 := intDist_le_len h3 hR
  rw [h0, h1] at h5
  exact h5.trans h4

theorem isClosed_ev_le (M : FamLSC d) (F : Polycube d) (c : ℝ≥0∞) (hc : c < ∞) : IsClosed {p : Space d × Space d | ev M F p.1 p.2 ≤ c} := by
  have h1 : IsClosed {p : F.1 × F.1 | M F p ≤ c} := (M F).2.isClosed_preimage c
  have h2 : {p : Space d × Space d | ev M F p.1 p.2 ≤ c} = (fun p : F.1 × F.1 => ((p.1 : Space d), (p.2 : Space d))) '' {p | M F p ≤ c} := by
    ext ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨hx, hy⟩ := ev_mem (lt_of_le_of_lt h hc)
      refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      change M F _ ≤ c
      rwa [← ev_eq]
    · rintro ⟨p, hp, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      change ev M F p.1 p.2 ≤ c
      rwa [ev_eq]
  rw [h2]
  exact (F.1.isClosed.isClosedEmbedding_subtypeVal.prodMap F.1.isClosed.isClosedEmbedding_subtypeVal).isClosedMap _ h1

/-- Step 6. -/
theorem Good.isLocallyRegular (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) : IsLocallyRegular (famMet M) where
  isLength x y := by
    refine le_antisymm ?_ (edist_le_internalEDist univ ((famMet M).pt x) ((famMet M).pt y))
    rw [hD.famMet_eq hM]
    refine le_iInf fun F => le_trans ?_ (hD.intDist_le_ev hM F x y)
    exact internalEDist_anti (subset_univ _) _ _
  escape_pos V hV ϱ hϱ := by
    obtain ⟨δ, hδ, h⟩ := hD.ev_pos hM hV hϱ
    refine hδ.trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    rw [hD.famMet_eq hM]
    exact le_iInf fun F => h F x hx y hy
  lsc_below V hV := by
    obtain ⟨δ, hδ, h⟩ := hD.short hM hV one_pos
    obtain ⟨m, hm⟩ := exists_bigPoly (Bind.isCompact_supNhd hV 1)
    have key : ∀ x ∈ V, ∀ y, famMet M (x, y) < δ → ev M (bigPoly d m) x y ≤ famMet M (x, y) := fun x hx y hlt => by
      rw [hD.famMet_eq hM] at hlt ⊢
      refine le_iInf fun F => ?_
      obtain ⟨F₀, hF₀⟩ := iInf_lt_iff.1 hlt
      rcases lt_or_ge (ev M F x y) δ with hF | hF
      · exact ev_le hD.reg hM ((h F x hx y hF).mono hm le_rfl)
      · exact (ev_le hD.reg hM ((h F₀ x hx y hF₀).mono hm le_rfl)).trans (hF₀.le.trans hF)
    refine ⟨δ, hδ, fun x y x₀ y₀ hx _ _ _ hxl hyl hlim => le_of_forall_gt fun c hc => ?_⟩
    obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between (lt_min hc hlim)
    have h1 : ∃ᶠ n in atTop, famMet M (x n, y n) < c₁ := frequently_lt_of_liminf_lt (h := hc₁)
    have h2 := (isClosed_ev_le M (bigPoly d m) c₁ (hc₁'.trans_le le_top)).mem_of_frequently_of_tendsto (b := atTop)
      (f := fun n => (x n, y n)) (h1.mono fun n hn => (key _ (hx n) _ (hn.trans (hc₁'.trans_le (min_le_right _ _)))).trans hn.le)
      (hxl.prodMk_nhds hyl)
    exact ((hD.famMet_le hM _ _ _).trans h2).trans_lt (hc₁'.trans_le (min_le_left _ _))

/-- The union of the cubes `C_r(p)`, `p ∈ F`, is in `U` for small `r`. -/
theorem exists_supNhd_sub {F U : Set (Space d)} (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) : ∃ r : ℝ, 0 < r ∧ supNhd F r ⊆ U := by
  obtain ⟨δ, hδ, h⟩ := hF.exists_thickening_subset_open hU hFU
  obtain ⟨ϱ, hϱ, h1⟩ := exists_obox_sub (d := d) hδ
  refine ⟨ϱ / 2, by positivity, fun x ⟨y, hy, hx⟩ => h (Metric.mem_thickening_iff.2 ⟨y, hy, h1 y x fun i => (hx i).trans_lt (by linarith)⟩)⟩

/-- Step 7, first inequality. -/
theorem Good.ev_le_intDist (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) {F F' : Polycube d} (hF : F.Inside F')
    (x y : Space d) : ev M F' x y ≤ intDist (famMet M) F x y := by
  refine le_of_forall_gt fun c hc => ?_
  have hreg := hD.isLocallyRegular hM
  obtain ⟨P, a, b, hP, hPF, rfl, rfl, hl⟩ := exists_geodesic_compact hreg F.isCompact (hc.trans_le le_top)
  rw [← hl] at hc
  obtain ⟨ρ, hρ, hρF⟩ := exists_supNhd_sub F.isCompact isOpen_interior hF
  obtain ⟨δ, hδ, h⟩ := hD.short hM F.isCompact (half_pos hρ)
  -- a partition with small steps
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hP.1
    (c := fun s : Icc a b => {s' : Icc a b | edist ((famMet M).pt (P s')) ((famMet M).pt (P s)) < δ / 2})
    (fun s => by
      have h1 : Continuous fun s' : Icc a b => (famMet M).pt (P s') := continuousOn_iff_continuous_domRestrict.1 hP.2
      exact isOpen_lt (h1.edist continuous_const) continuous_const)
    fun s _ => mem_iUnion.2 ⟨s, by simp only [mem_ofPred_eq, edist_self]; exact ENNReal.half_pos hδ.ne'⟩
  have hstep : ∀ n, famMet M (P (t n), P (t (n + 1))) < δ := fun n => by
    obtain ⟨i, hi⟩ := htc n
    have h1 := hi (left_mem_Icc.2 (htm (Nat.le_succ n)))
    have h2 := hi (right_mem_Icc.2 (htm (Nat.le_succ n)))
    refine (edist_triangle_right ((famMet M).pt (P (t n))) ((famMet M).pt (P (t (n + 1)))) ((famMet M).pt (P i))).trans_lt ?_
    exact (ENNReal.add_lt_add h1 h2).trans_eq (ENNReal.add_halves δ)
  have hstep' : ∀ (n : ℕ) (σ : ℝ≥0∞), 0 < σ → Apr D (supNhd F (ρ / 2)) (P (t n)) (P (t (n + 1))) ((famMet M).len P (t n) (t (n + 1)) + σ) :=
    fun n σ hσ => by
      have h1 := hstep n
      have h2 : famMet M (P (t n), P (t (n + 1))) ≤ (famMet M).len P (t n) (t (n + 1)) := (famMet M).le_len P (htm (Nat.le_succ n))
      have h3 : famMet M (P (t n), P (t (n + 1))) < min δ (famMet M (P (t n), P (t (n + 1))) + σ) :=
        lt_min h1 (ENNReal.lt_add_right (h1.trans_le le_top).ne hσ.ne')
      conv_lhs at h3 => rw [hD.famMet_eq hM]
      obtain ⟨F₁, hF₁⟩ := iInf_lt_iff.1 h3
      exact (h F₁ _ (hPF (t n).2) _ (hF₁.trans_le (min_le_left _ _))).mono subset_rfl
        ((hF₁.le.trans (min_le_right _ _)).trans (add_le_add h2 le_rfl))
  -- the sum of the steps
  have hsum : ∀ σ : ℝ≥0∞, 0 < σ → ∀ n ≤ N, Apr D (supNhd F (ρ / 2 + ρ / 2 * (n / N))) (P a) (P (t n)) ((famMet M).len P a (t n) + n * σ) :=
    fun σ hσ n => by
      induction n with
      | zero =>
        intro _
        have e : (t 0 : ℝ) = a := ht0
        rw [e, ExtMetric.len_self, Nat.cast_zero, Nat.cast_zero, zero_mul, add_zero]
        exact Apr.refl (Bind.mem_supNhd_self (by simp; positivity) (hPF (left_mem_Icc.2 hP.1)))
      | succ n ih =>
        intro hn
        have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos n).trans_le hn
        have e1 : (((n + 1 : ℕ) : ℝ)) / N = n / N + 1 / N := by push_cast; ring
        have h0 : 0 ≤ (n : ℝ) / N := by positivity
        have h1 := hD.splice (G' := supNhd F (ρ / 2 + ρ / 2 * (((n + 1 : ℕ) : ℝ) / N))) (Bind.isCompact_supNhd F.isCompact _)
          (ih ((Nat.le_succ n).trans hn)) ((hstep' n σ hσ).mono (Bind.supNhd_mono subset_rfl (le_add_of_nonneg_right (by positivity))) le_rfl)
          (r := ρ / 2 * (1 / N)) (by positivity)
          (Bind.supNhd_mono subset_rfl (by rw [e1]; have : 0 < 1 / (N : ℝ) := by positivity
                                           nlinarith))
          (fun z hz => ⟨P (t n), hPF (t n).2, Bind.cbox_le hz (by rw [e1]; nlinarith)⟩)
        refine h1.mono subset_rfl (le_of_eq ?_)
        rw [← (famMet M).len_add P (t n).2.1 (htm (Nat.le_succ n))]
        push_cast; ring
  have hfin : ∀ σ : ℝ≥0∞, 0 < σ → ev M F' (P a) (P b) ≤ (famMet M).len P a b + N * σ := fun σ hσ => by
    have h1 := hsum σ hσ N le_rfl
    rw [hN N le_rfl] at h1
    refine ev_le hD.reg hM (h1.mono ((Bind.supNhd_mono subset_rfl ?_).trans (hρF.trans interior_subset)) le_rfl)
    have : (N : ℝ) / N ≤ 1 := div_self_le_one _
    nlinarith
  have h0 : Tendsto (fun σ : ℝ≥0∞ => (famMet M).len P a b + N * σ) (𝓝[>] 0) (𝓝 ((famMet M).len P a b + N * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr (ENNReal.natCast_ne_top N)))
  rw [mul_zero, add_zero] at h0
  exact (ge_of_tendsto h0 (by filter_upwards [self_mem_nhdsWithin] with σ hσ using hfin σ hσ)).trans_lt hc

theorem isConnected_polycube (F : Polycube d) : IsConnected (F : Set (Space d)) := by
  obtain ⟨T, hT⟩ := F.2.1
  have h1 : (F : Set (Space d)) ⊆ closure (interior (F : Set (Space d))) := by
    intro x hx
    have hx' := hx
    rw [hT] at hx'
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
    have h2 : gridCube (q.1 : ℝ) q.2 ⊆ (F : Set (Space d)) := hT ▸ subset_biUnion_of_mem (u := fun q : ℤ × _ => gridCube (q.1 : ℝ) q.2) hq
    refine closure_mono (interior_mono h2) ?_
    rw [(convex_gridCube _ _).closure_interior_eq_closure_of_nonempty_interior (interior_gridCube_nonempty _ _)]
    exact subset_closure hxq
  exact F.2.2.subset_closure interior_subset h1

/-- Step 7: (10.2). -/
theorem Good.isOuterLimit (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F))) : IsOuterLimit (famMet M) M := by
  intro F p
  refine le_antisymm ?_ (iSup₂_le fun F' hF' => ?_)
  · have hsub : ∀ n : ℕ, ∃ F' : Polycube d, F.Inside F' ∧ (F' : Set (Space d)) ⊆ supNhd F (1 / ((n : ℝ) + 1)) := fun n => by
      have ho : IsOpen (⋃ x ∈ (F : Set (Space d)), obox x (1 / ((n : ℝ) + 1))) := isOpen_biUnion fun x _ => HigherDimLFPP.DGZ.isOpen_obox _ _
      obtain ⟨F', h1, h2, -⟩ := exists_polycube F.isCompact (isConnected_polycube F) ho fun x hx =>
        mem_iUnion₂.2 ⟨x, hx, fun i => by simpa using (by positivity : (0 : ℝ) < n + 1)⟩
      refine ⟨F', h1, fun x hx => ?_⟩
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (h2 hx)
      exact ⟨y, hy, fun i => (hxy i).le⟩
    choose F' hF' hF's using hsub
    have hG : ⋂ n : ℕ, supNhd (F : Set (Space d)) (1 / ((n : ℝ) + 1)) = F := by
      refine subset_antisymm (fun x hx => ?_) (subset_iInter fun n => Bind.mem_supNhd_self (by positivity))
      by_contra hxF
      obtain ⟨r, hr, h1⟩ := exists_supNhd_sub F.isCompact (isOpen_compl_singleton (x := x)) fun y hy hyx => hxF (hyx ▸ hy)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact h1 (Bind.supNhd_mono subset_rfl hn.le (mem_iInter.1 hx n)) rfl
    have h1 := intDist_le_liminf (hD.isLocallyRegular hM) (fun n => Bind.isCompact_supNhd F.isCompact (1 / ((n : ℝ) + 1)))
      (fun m n hmn => Bind.supNhd_mono subset_rfl (by gcongr)) hG (tendsto_const_nhds (x := (p.1 : Space d)))
      (tendsto_const_nhds (x := (p.2 : Space d)))
    refine h1.trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans (liminf_const _).le)
    refine (Bind.intDist_anti _ (hF's n) _ _).trans ((hD.intDist_le_ev hM _ _ _).trans ?_)
    refine le_iSup₂_of_le (F' n) (hF' n) (le_of_eq ?_)
    exact ev_eq M (F := F' n) (⟨p.1, _⟩, ⟨p.2, _⟩)
  · have h1 := hD.ev_le_intDist hM hF' p.1 p.2
    rwa [ev_eq M (F := F') (⟨p.1, interior_subset (hF' p.1.2)⟩, ⟨p.2, interior_subset (hF' p.2.2)⟩)] at h1

end NonposCharge.Proofs.S10Loc
