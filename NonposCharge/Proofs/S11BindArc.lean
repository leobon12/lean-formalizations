import NonposCharge.Proofs.S11BindSteps
import NonposCharge.Proofs.S11BindGeom
import NonposCharge.Proofs.S11BindConst

/-!
# `prop:binding`: Steps 1 and 2, the arc `N` (`Step01`) and the cells (`Step02`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

theorem step01 : Step01 := by
  intro d hd D hD AP T₀ P₀ hP
  have hT := hP.pos
  have hPc := isCurve_continuousOn hD hP.curve
  set V : Set (Space d) := P₀ '' Icc 0 T₀ with hV
  have hVc : IsCompact V := isCompact_Icc.image_of_continuousOn hPc
  have hVm : MapsTo P₀ (Icc 0 T₀) V := mapsTo_image _ _
  have hle : ∀ s ∈ Icc 0 T₀, ∀ s' ∈ Icc 0 T₀, s ≤ s' → intDist D V (P₀ s) (P₀ s') ≤ ENNReal.ofReal (s' - s) := fun s hs s' hs' h =>
    (intDist_le_len (isCurve_sub hP.curve hs.1 h hs'.2) (hVm.mono_left (Icc_subset_Icc hs.1 hs'.2))).trans (hP.len_le s s' hs.1 h hs'.2)
  have h0T : (0 : ℝ) ∈ Icc 0 T₀ := left_mem_Icc.2 hT.le
  have hTT : T₀ ∈ Icc 0 T₀ := right_mem_Icc.2 hT.le
  have hfin : ∀ s ∈ Icc 0 T₀, intDist D V (P₀ 0) (P₀ s) < ∞ := fun s hs => (hle 0 h0T s hs hs.1).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Q, a, b, hQ, hQV, hQa, hQb, hQl⟩ := exists_geodesic_compact hD hVc (hfin T₀ hTT)
  have hQL : D.len Q a b ≠ ∞ := by rw [hQl]; exact (hfin T₀ hTT).ne
  obtain ⟨N, σ, hN, hσm, hσi, hσe, hNl⟩ := exists_length_param D hQ hQL
  set l := (D.len Q a b).toReal with hl
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have hlT : l ≤ T₀ := by
    refine ENNReal.toReal_le_of_le_ofReal hT.le ?_
    rw [hQl]; simpa using hle 0 h0T T₀ hTT hT.le
  have hlE : intDist D V (P₀ 0) (P₀ T₀) = ENNReal.ofReal l := by rw [hl, ENNReal.ofReal_toReal hQL, hQl]
  have haI : a ∈ Icc a b := left_mem_Icc.2 hQ.1
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hQ.1
  have hσI : ∀ t ∈ Icc a b, σ t ∈ Icc 0 l := fun t ht => hσi ▸ mem_image_of_mem σ ht
  have hσa : σ a = 0 := by
    obtain ⟨t, ht, h⟩ : (0 : ℝ) ∈ σ '' Icc a b := by rw [hσi]; exact left_mem_Icc.2 hl0
    exact le_antisymm (h ▸ hσm haI ht ht.1) (hσI a haI).1
  have hσb : σ b = l := by
    obtain ⟨t, ht, h⟩ : l ∈ σ '' Icc a b := by rw [hσi]; exact right_mem_Icc.2 hl0
    exact le_antisymm (hσI b hbI).2 (h ▸ hσm ht hbI ht.2)
  have hN0 : N 0 = P₀ 0 := by rw [← hQa, hσe haI, Function.comp_apply, hσa]
  have hNL : N l = P₀ T₀ := by rw [← hQb, hσe hbI, Function.comp_apply, hσb]
  have hNV : MapsTo N (Icc 0 l) V := fun r hr => by
    obtain ⟨t, ht, rfl⟩ : r ∈ σ '' Icc a b := by rw [hσi]; exact hr
    have := hσe ht
    rw [Function.comp_apply] at this
    rw [← this]; exact hQV ht
  have hNi : ∀ r ∈ Icc 0 l, ∀ r' ∈ Icc 0 l, r ≤ r' → intDist D V (N r) (N r') ≤ ENNReal.ofReal (r' - r) := fun r hr r' hr' h =>
    (intDist_le_len (isCurve_sub hN hr.1 h hr'.2) (hNV.mono_left (Icc_subset_Icc hr.1 hr'.2))).trans_eq (hNl r r' hr.1 h hr'.2)
  have h0l : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hl0
  have hll : l ∈ Icc 0 l := right_mem_Icc.2 hl0
  have hVs : V ⊆ cbox 0 6 \ obox 0 5 := image_subset_iff.2 hP.mapsTo
  -- the distance from the initial point
  have hφ : ∀ r ∈ Icc 0 l, intDist D V (P₀ 0) (N r) = ENNReal.ofReal r := fun r hr => by
    refine le_antisymm (by simpa [hN0] using hNi 0 h0l r hr hr.1) ?_
    have h1 := (intDist_triangle D V (P₀ 0) (N r) (P₀ T₀)).trans (add_le_add le_rfl (hNL ▸ hNi r hr l hll hr.2))
    rw [hlE] at h1
    have h2 : ENNReal.ofReal l = ENNReal.ofReal r + ENNReal.ofReal (l - r) := by rw [← ENNReal.ofReal_add hr.1 (by linarith [hr.2])]; congr 1; ring
    rw [h2] at h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hlpos : 0 < l := by
    refine lt_of_le_of_ne hl0 fun h => ?_
    have h1 : P₀ 0 = P₀ T₀ := by rw [← hN0, ← hNL, ← h]
    exact hP.stop.2 (h1 ▸ cbox_subset_obox (by norm_num) hP.start.1)
  refine ⟨N, l, ⟨hlpos, hlT.trans hP.le, hN, hNV.mono_right hVs, hN0 ▸ hP.start, hNL ▸ hP.stop, fun s s' h1 h2 h3 => (hNl s s' h1 h2 h3).le⟩, ⟨hN, hNl⟩, ?_, hNV,
    fun x => (intDist D V (P₀ 0) x).toReal, fun r hr => by beta_reduce; rw [hφ r hr, ENNReal.toReal_ofReal hr.1], ?_⟩
  · intro r hr r' hr' h
    have h1 := hφ r hr
    rw [h, hφ r' hr'] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff hr'.1 hr.1).1 h1).symm
  · have hstep : ∀ s ∈ Icc 0 T₀, ∀ s' ∈ Icc 0 T₀, (intDist D V (P₀ 0) (P₀ s)).toReal ≤ (intDist D V (P₀ 0) (P₀ s')).toReal + |s - s'| := fun s hs s' hs' => by
      have h1 : intDist D V (P₀ s') (P₀ s) ≤ ENNReal.ofReal |s - s'| := by
        rcases le_total s s' with h | h
        · rw [intDist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact hle s hs s' hs' h
        · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hle s' hs' s hs h
      have h2 := (intDist_triangle D V (P₀ 0) (P₀ s') (P₀ s)).trans (add_le_add le_rfl h1)
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hfin s' hs').ne, ENNReal.ofReal_ne_top⟩) h2
      rwa [ENNReal.toReal_add (hfin s' hs').ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (abs_nonneg _)] at h3
    intro s hs s' hs'
    have h1 := hstep s hs s' hs'
    have h2 := hstep s' hs' s hs
    rw [abs_sub_comm s' s] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Cells -/

/-- The first and the last time in a small cube around `N t₀`. -/
theorem exists_cell_times {N : ℝ → Space d} {l t₀ ϱ δ : ℝ} (hN : ContinuousOn N (Icc 0 l)) (ht₀ : t₀ ∈ Icc 0 l) (hϱ : 0 < ϱ) (hδ0 : δ < t₀) (hδl : δ < l - t₀)
    (hmod : ∀ r ∈ Icc 0 l, N r ∈ cbox (N t₀) ϱ → |t₀ - r| ≤ δ) :
    ∃ s t : ℝ, s < t₀ ∧ t₀ < t ∧ t₀ - δ ≤ s ∧ t ≤ t₀ + δ ∧ N s ∈ lsph (N t₀) ϱ ∧ N t ∈ lsph (N t₀) ϱ ∧
      ∀ r ∈ Icc 0 l, N r ∈ cbox (N t₀) ϱ → r ∈ Icc s t := by
  have hmem : N t₀ ∈ cbox (N t₀) ϱ := self_mem_cbox _ hϱ.le
  have hcent : N t₀ ∈ obox (N t₀) ϱ := fun i => by simpa using hϱ
  obtain ⟨s, hs, hs1, hs2⟩ := exists_first hN (isClosed_cbox (N t₀) ϱ) ⟨t₀, ht₀, hmem⟩
  obtain ⟨t, ht, ht1, ht2⟩ := exists_last hN (isClosed_cbox (N t₀) ϱ) ⟨t₀, ht₀, hmem⟩
  have hsδ := abs_le.1 (hmod s hs hs1)
  have htδ := abs_le.1 (hmod t ht ht1)
  have hin : ∀ r ∈ Icc 0 l, N r ∈ cbox (N t₀) ϱ → r ∈ Icc s t := fun r hr h =>
    ⟨not_lt.1 fun h' => hs2 r ⟨hr.1, h'⟩ h, not_lt.1 fun h' => ht2 r ⟨h', hr.2⟩ h⟩
  have hs3 : N s ∉ obox (N t₀) ϱ :=
    mapsTo_Icc_of_Ioo (a := 0) (b := s) (by linarith [hsδ.2]) (hN.mono (Icc_subset_Icc le_rfl hs.2)) (isOpen_obox (N t₀) ϱ).isClosed_compl
      (fun r hr h => hs2 r ⟨hr.1.le, hr.2⟩ (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)) (right_mem_Icc.2 hs.1)
  have ht3 : N t ∉ obox (N t₀) ϱ :=
    mapsTo_Icc_of_Ioo (a := t) (b := l) (by linarith [htδ.1]) (hN.mono (Icc_subset_Icc ht.1 le_rfl)) (isOpen_obox (N t₀) ϱ).isClosed_compl
      (fun r hr h => ht2 r ⟨hr.1, hr.2.le⟩ (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)) (left_mem_Icc.2 ht.2)
  have h0 := hin t₀ ht₀ hmem
  exact ⟨s, t, lt_of_le_of_ne h0.1 fun h => hs3 (h ▸ hcent), lt_of_le_of_ne h0.2 fun h => ht3 (h ▸ hcent), by linarith [hsδ.2], by linarith [htδ.1],
    ⟨hs1, hs3⟩, ⟨ht1, ht3⟩, hin⟩

theorem step02 : Step02 := by
  intro d hd N lN hl hNc hNi hNm n hn ϱ₀ hϱ₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set q := lN / n with hq
  have hq0 : 0 < q := div_pos hl hn0
  have hqn : (n : ℝ) * q = lN := by rw [hq]; field_simp
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus hNc hNi (show 0 < q / 16 by positivity)
  set ϱ := min (min ϱ₀ (1 / 16)) (δ / 2) with hϱd
  have hϱ : 0 < ϱ := lt_min (lt_min hϱ₀ (by norm_num)) (by positivity)
  have hϱ2 : 2 * ϱ ≤ δ := by linarith [min_le_right (min ϱ₀ (1 / 16)) (δ / 2)]
  have hr : ∀ i : ℕ, 0 < i → i < n → q ≤ i * q ∧ i * q ≤ lN - q := fun i h0 h1 => by
    have h2 : (1 : ℝ) ≤ i := by exact_mod_cast h0
    have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast h1
    constructor <;> linarith [mul_le_mul_of_nonneg_right h2 hq0.le, mul_le_mul_of_nonneg_right h3 hq0.le]
  have hrI : ∀ i : ℕ, 0 < i → i < n → (i : ℝ) * q ∈ Icc 0 lN := fun i h0 h1 => by
    have := hr i h0 h1; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hex : ∀ i : ℕ, ∃ p : ℝ × ℝ, 0 < i → i < n → p.1 < i * q ∧ i * q < p.2 ∧ i * q - q / 16 ≤ p.1 ∧ p.2 ≤ i * q + q / 16 ∧ N p.1 ∈ lsph (N (i * q)) ϱ ∧
      N p.2 ∈ lsph (N (i * q)) ϱ ∧ ∀ r ∈ Icc 0 lN, N r ∈ cbox (N (i * q)) ϱ → r ∈ Icc p.1 p.2 := fun i => by
    by_cases h : 0 < i ∧ i < n
    · have h1 := hr i h.1 h.2
      have h2 := hrI i h.1 h.2
      obtain ⟨s, t, hst⟩ := exists_cell_times hNc h2 hϱ (δ := q / 16) (by linarith [h1.1]) (by linarith [h1.2]) fun r hr' h' =>
        hmod _ h2 r hr' (cbox_le h' (by linarith))
      exact ⟨(s, t), fun _ _ => hst⟩
    · exact ⟨0, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  choose p hp using hex
  refine ⟨ϱ, fun i => if i = n then lN else (p i).1, fun i => if i = 0 then 0 else (p i).2, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  rintro S rfl rfl rfl hSϱ hSm hSp
  have hm : ∀ i ∈ Finset.Ioo 0 S.n, S.rm i = (p i).1 := fun i hi => by rw [hSm]; simp [(Finset.mem_Ioo.1 hi).2.ne]
  have hpp : ∀ i ∈ Finset.Ioo 0 S.n, S.rp i = (p i).2 := fun i hi => by rw [hSp]; simp [(Finset.mem_Ioo.1 hi).1.ne']
  have hP : ∀ i ∈ Finset.Ioo 0 S.n, _ := fun i hi => hp i (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2
  refine ⟨hNc, hNi, hNm, hl, hn, hSϱ ▸ hϱ, hSϱ ▸ (min_le_left _ _).trans (min_le_right _ _), by rw [hSp]; simp, by rw [hSm]; simp,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi s hs h => ?_, fun i hi k hk hik => ?_⟩
  · rw [hm i hi]; exact (hP i hi).1
  · rw [hpp i hi]; exact (hP i hi).2.1
  · obtain ⟨_, _, h3, h4, _⟩ := hP i hi
    rw [hm i hi, hpp i hi, IsCells.width_eq]; linarith
  · rw [hm i hi, hSϱ]; exact (hP i hi).2.2.2.2.1
  · rw [hpp i hi, hSϱ]; exact (hP i hi).2.2.2.2.2.1
  · rw [hm i hi, hpp i hi]
    refine (hP i hi).2.2.2.2.2.2 s hs ?_
    rw [Skel.cell, hSϱ] at h; exact h
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    rw [Skel.cell, hSϱ] at hx hx'
    have hi' := Finset.mem_Ioo.1 hi; have hk' := Finset.mem_Ioo.1 hk
    have h1 := abs_le.1 (hmod _ (hrI i hi'.1 hi'.2) _ (hrI k hk'.1 hk'.2) (cbox_le (cbox_trans (cbox_symm hx') hx) (by linarith)))
    rcases lt_or_gt_of_ne hik with h | h
    · have h2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h2 hq0.le, h1.1]
    · have h2 : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h2 hq0.le, h1.2]

end NonposCharge.Proofs.Bind
