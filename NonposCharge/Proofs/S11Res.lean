import NonposCharge.Proofs.S11ResA
import NonposCharge.Proofs.S02PathArm

/-!
# Lemma 11.7 (`lem:restore`), restoration
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The last time on a level. -/
theorem exists_last_level {g : ℝ → ℝ} {u v r : ℝ} (hg : ContinuousOn g (Icc u v)) (huv : u ≤ v) (hu : r ≤ g u) (hv : g v < r) :
    ∃ a ∈ Ico u v, g a = r ∧ (∀ s ∈ Icc a v, g s ≤ r) ∧ ∀ s ∈ Icc u v, r ≤ g s → s ≤ a := by
  have hK : IsCompact (Icc u v ∩ g ⁻¹' Ici r) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨a, ⟨ha, hga⟩, ham⟩ := hK.exists_isGreatest ⟨u, ⟨le_rfl, huv⟩, hu⟩
  have hav : a < v := lt_of_le_of_ne ha.2 fun h => (h ▸ hv).not_ge hga
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc' hav.le (hg.mono (Icc_subset_Icc_left ha.1)) ⟨hv.le, hga⟩
  have hta : t = a := le_antisymm (ham ⟨⟨ha.1.trans ht.1, ht.2⟩, htr.ge⟩) ht.1
  have hgar : g a = r := hta ▸ htr
  refine ⟨a, ⟨ha.1, hav⟩, hgar, fun s hs => ?_, fun s hs h => ham ⟨hs, h⟩⟩
  rcases hs.1.eq_or_lt with h | h
  · exact h ▸ hgar.le
  · by_contra h'
    exact (ham ⟨⟨ha.1.trans hs.1, hs.2⟩, (not_le.1 h').le⟩).not_gt h

/-- The first time on a level. -/
theorem exists_first_level_S11Res {g : ℝ → ℝ} {u v r : ℝ} (hg : ContinuousOn g (Icc u v)) (huv : u ≤ v) (hu : g u < r) (hv : r ≤ g v) :
    ∃ b ∈ Ioc u v, g b = r ∧ (∀ s ∈ Icc u b, g s ≤ r) ∧ ∀ s ∈ Icc u v, r ≤ g s → b ≤ s := by
  have h1 : ContinuousOn (fun s => g (-s)) (Icc (-v) (-u)) :=
    hg.comp continuous_neg.continuousOn fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨a, ha, h2, h3, h4⟩ := exists_last_level (r := r) h1 (by linarith) (by simpa using hv) (by simpa using hu)
  refine ⟨-a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, h2, fun s hs => ?_, fun s hs h => ?_⟩
  · simpa using h3 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · linarith [h4 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by simpa using h)]

/-- The growth argument in the proof of (a), in the range `m ≥ m₁` only. -/
theorem exists_good_shell {t κ H : ℕ → ℝ} {ρ T : ℝ} {m₁ : ℕ} (hρ : 1 ≤ ρ) (hκ : ∀ m, m₁ ≤ m → κ m ≤ 1 / (8 * ρ))
    (hH : ∀ m, H (m + 1) = ρ * H m) (hH0 : ∀ m, 0 < H m) (hHT : ∀ B : ℝ, ∃ m, m₁ < m ∧ B < H m) (ht : Monotone t)
    (ht0 : ∀ m, 0 ≤ t m) (htT : ∀ m, t m ≤ T) :
    ∃ m, m₁ ≤ m ∧ H m + κ m * (t (m + 1) - t m) ≤ 1 / 4 * t m + (8 * ρ + 1) * H m₁ := by
  by_contra! hcon
  have hρ0 : 0 < ρ := by linarith
  have hstep : ∀ m, m₁ ≤ m → 1 / 4 * t m + (8 * ρ + 1) * H m₁ - H m < (t (m + 1) - t m) / (8 * ρ) := fun m hm => by
    have h1 := hcon m hm
    have h2 : κ m * (t (m + 1) - t m) ≤ 1 / (8 * ρ) * (t (m + 1) - t m) :=
      mul_le_mul_of_nonneg_right (hκ m hm) (sub_nonneg.2 (ht (Nat.le_succ m)))
    rw [one_div_mul_eq_div] at h2
    linarith
  have key : ∀ m, m₁ + 1 ≤ m → 8 * H m ≤ t m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 := hstep m₁ le_rfl
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [hH]
      nlinarith [ht0 m₁, hH0 m₁, mul_pos hρ0 (hH0 m₁), mul_nonneg hρ0.le (ht0 m₁),
        mul_le_mul_of_nonneg_right hρ (mul_pos hρ0 (hH0 m₁)).le]
    | succ m hm ih =>
      have h1 := hstep m (by omega)
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [hH]
      nlinarith [ht0 m, hH0 m₁, mul_pos hρ0 (hH0 m₁), mul_le_mul_of_nonneg_left ih hρ0.le,
        mul_pos hρ0 (mul_pos hρ0 (hH0 m₁))]
  obtain ⟨m, hm, hB⟩ := hHT T
  linarith [key m hm, htT m, hH0 m]

/-- One shell: the part of the proof of (a) which uses the certificate. -/
theorem shell_step (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      ∀ (P : ℝ → Space d) (m : ℕ) (a b a' b' : ℝ), L ≤ m → a ≤ b → a' ≤ b' →
      X.IsCurve P a b → X.len P a b = ENNReal.ofReal (b - a) → MapsTo P (Icc a b) annA →
      X.IsCurve P a' b' → X.len P a' b' = ENNReal.ofReal (b' - a') → MapsTo P (Icc a' b') annA →
      Icc (8 - (1 / 2 : ℝ) ^ m) (8 - (1 / 2 : ℝ) ^ (m + 1)) ⊆ (fun s => supN (P s)) '' Icc a b →
      Icc (8 - (1 / 2 : ℝ) ^ m) (8 - (1 / 2 : ℝ) ^ (m + 1)) ⊆ (fun s => supN (P s)) '' Icc a' b' →
      ∃ σ ∈ Icc a b, ∃ σ' ∈ Icc a' b', P σ ∈ cbox 0 8 \ obox 0 7 ∧ P σ' ∈ cbox 0 8 \ obox 0 7 ∧
        intDist E (cbox 0 8 \ obox 0 6.9) (P σ) (P σ') ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * (2 * m + 10)) + C * L ^ 2 * ((2 : ℝ) ^ (-(4 / 5) : ℝ)) ^ m * ((b - a) + (b' - a'))) := by
  obtain ⟨C, hC, H⟩ := certificate_consequences hd hξ q
  refine ⟨C, hC, ?_⟩
  intro L η D E hη hD hE hc X hDE P m a b a' b' hm hab hab' hP hL hA hP' hL' hA' hI hI'
  have hX : IsLocallyRegular X := by rcases hDE with rfl | rfl <;> assumption
  set p : ℝ := (1 / 2 : ℝ) ^ m with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpS : (1 / 2 : ℝ) ^ (m + 1) = p / 2 := by rw [pow_succ]; ring
  rw [hpS] at hI hI'
  have hpr : p = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [hp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  set l : ℕ := 2 * m + 10 with hl
  have hlc : (l : ℝ) = 2 * m + 10 := by rw [hl]; push_cast; ring
  have e1 : (2 : ℝ) ^ (-(l : ℝ) / 2) = p / 32 := by
    rw [hpr, hlc, show -(2 * (m : ℝ) + 10) / 2 = -(m : ℝ) + (-5 : ℝ) by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e2 : (2 : ℝ) ^ (-(l : ℝ)) = p * p / 1024 := by
    rw [hpr, hlc, show -(2 * (m : ℝ) + 10) = -(m : ℝ) + -(m : ℝ) + (-10 : ℝ) by ring, Real.rpow_add (by norm_num),
      Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (2 : ℝ) ^ (5 - (l : ℝ)) = p * p / 32 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), e2]; norm_num; ring
  have e4 : (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) ≤ p / 4 * ((2 : ℝ) ^ (-(4 / 5) : ℝ)) ^ m := by
    have h4 : p / 4 = (2 : ℝ) ^ (-(m : ℝ) + (-2 : ℝ)) := by rw [Real.rpow_add (by norm_num), ← hpr]; norm_num; ring
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), hlc]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpp : p * p ≤ p := mul_le_of_le_one_left hp0.le hp1
  set α : ℝ := 8 - p + p / 8 with hα
  set β : ℝ := 8 - p / 2 - p / 8 with hβ
  have hβα : β - α = p / 4 := by rw [hα, hβ]; ring
  have hsubI : Icc α β ⊆ Icc (8 - p) (8 - p / 2) := Icc_subset_Icc (by linarith) (by linarith)
  have hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ β - α := by rw [e3, hβα]; linarith
  obtain ⟨x, hx⟩ := exists_isLevelPath_S11Res hd hX hP (hL ▸ ENNReal.ofReal_ne_top) hA (fun τ hτ => hI (hsubI hτ)) hlong
  obtain ⟨x', hx'⟩ := exists_isLevelPath_S11Res hd hX hP' (hL' ▸ ENNReal.ofReal_ne_top) hA' (fun τ hτ => hI' (hsubI hτ)) hlong
  obtain ⟨S, hS, hSc, hSI, hSb⟩ := exists_cube_shell hd (by linarith : 0 < α) (by linarith : α ≤ β) l
  rw [e2] at hSb
  have hnb : supNhd S ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ {y | 7 ≤ supN y ∧ supN y ≤ 8} := by
    rintro y ⟨z, hz, hy⟩
    rw [e1] at hy
    have h1 := abs_le.1 (supN_lip hd z y _ hy)
    have h2 := hSb z hz
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmem : ∀ {P' : ℝ → Space d} {a b : ℝ} {x : ℝ → Space d}, IsLevelPath X supN P' a b α β x l → ∀ τ ∈ Icc α β, x τ ∈ S :=
    fun h τ hτ => hSI (by
      obtain ⟨s, -, h1, h2, -⟩ := h.first τ hτ
      rw [mem_ofPred_eq, h2, h1]; exact hτ)
  obtain ⟨τ, hτ, τ', hτ', hle⟩ := (H L ⊤ η D E hη hD hE hc X hDE l (by omega) le_top supN P a b α β x hx).2.2 S hS hSc
    (fun y hy => (mem_shell (by norm_num) (by norm_num)).2 ⟨by linarith [(hnb hy).1], by linarith [(hnb hy).2]⟩)
    X hDE supN P a' b' α β x' hx' (hmem hx) (hmem hx')
  obtain ⟨σ, hσ, h1, h2, -⟩ := hx.first τ hτ
  obtain ⟨σ', hσ', h1', h2', -⟩ := hx'.first τ' hτ'
  have hσ8 : ∀ {σ τ : ℝ}, supN (P σ) = τ → τ ∈ Icc α β → P σ ∈ cbox 0 8 \ obox 0 7 := fun h hτ =>
    (mem_shell (by norm_num) (by norm_num)).2 ⟨by rw [h]; linarith [hτ.1], by rw [h]; linarith [hτ.2]⟩
  refine ⟨σ, hσ, σ', hσ', hσ8 h1 hτ, hσ8 h1' hτ', ?_⟩
  rw [h2, h2', hL, hL', hβα] at hle
  refine (internalEDist_anti (image_mono fun y hy => (mem_shell (by norm_num) (by norm_num)).2
    ⟨by linarith [(hnb hy).1], (hnb hy).2⟩) _ _).trans (hle.trans ?_)
  have hu : 0 ≤ b - a := sub_nonneg.2 hab
  have hu' : 0 ≤ b' - a' := sub_nonneg.2 hab'
  have hp4 : 0 < p / 4 := by positivity
  rw [← ENNReal.ofReal_div_of_pos hp4, ← ENNReal.ofReal_div_of_pos hp4, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add (by rw [hlc]) ?_)
  rw [← add_div]
  calc C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * ((b - a + (b' - a')) / (p / 4))
      ≤ C * L ^ 2 * (p / 4 * ((2 : ℝ) ^ (-(4 / 5) : ℝ)) ^ m) * ((b - a + (b' - a')) / (p / 4)) := by gcongr
    _ = C * L ^ 2 * ((2 : ℝ) ^ (-(4 / 5) : ℝ)) ^ m * ((b - a) + (b' - a')) := by field_simp

/-- Part (b): a crossing of `{6.5 ≤ |x|_∞ ≤ 7}` takes time at least `2^{-CΛ(Λ+8)}/2`. -/
theorem crossing_time (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), IsBump f → IsAdmissible ξ f X P T →
      ∀ a b : ℝ, 0 ≤ a → b ≤ T → (∃ s ∈ Icc a b, supN (P s) ≤ 6.5) → (∃ s ∈ Icc a b, 7 ≤ supN (P s)) →
        ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (-(C * L * ((L + 8 : ℕ) : ℝ)))) ≤
          volume {s | s ∈ Icc a b ∧ P s ∈ cbox 0 7 \ obox 0 6.5} := by
  obtain ⟨C, hC, H⟩ := certificate_consequences hd hξ q
  refine ⟨C, hC, ?_⟩
  intro L η D E hη hD hE hc X hDE f P T hf hP a b ha hb h1 h2
  have hX : IsLocallyRegular X := by rcases hDE with rfl | rfl <;> assumption
  have hg : ContinuousOn (fun s => supN (P s)) (Icc a b) :=
    continuous_supN.comp_continuousOn (hP.continuousOn.mono (Icc_subset_Icc ha hb))
  obtain ⟨u, hu, v, hv, -, gu, gv, hB⟩ := exists_crossing_times hg (by norm_num : (6.5 : ℝ) < 7) h1 h2
  have hsub : uIcc u v ⊆ Icc a b := uIcc_subset_Icc hu hv
  have hmin : min u v ∈ Icc a b := hsub ⟨le_rfl, min_le_max⟩
  have hmax : max u v ∈ Icc a b := hsub ⟨min_le_max, le_rfl⟩
  obtain ⟨hc1, hl1, hA1⟩ := admissible_segment hf hX hP (a := min u v) (b := max u v) (ha.trans hmin.1) min_le_max
    (hmax.2.trans hb) fun s hs => ⟨(hB s hs).1, (hB s hs).2.trans (by norm_num)⟩
  have hiv : ∀ τ ∈ Icc (6.5 : ℝ) 7, ∃ s ∈ Icc (min u v) (max u v), supN (P s) = τ := fun τ hτ => by
    have h3 := intermediate_value_uIcc (hg.mono hsub)
    rw [gu, gv, uIcc_of_le (by norm_num)] at h3
    exact h3 hτ
  obtain ⟨x, hx⟩ := exists_isLevelPath_S11Res (l := L + 8) hd hX hc1 (hl1 ▸ ENNReal.ofReal_ne_top) hA1 hiv (by
    calc (2 : ℝ) ^ (5 - ((L + 8 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
      _ = 7 - 6.5 := by rw [Real.rpow_neg_one]; norm_num)
  have h4 := (H L ⊤ η D E hη hD hE hc X hDE (L + 8) (by omega) le_top supN P _ _ _ _ x hx).2.1
  rw [hl1, show (7 - 6.5 : ℝ) = 1 / 2 by norm_num, ← Real.volume_Icc] at h4
  exact h4.trans (measure_mono fun s hs => ⟨hsub hs, (mem_shell (by norm_num) (by norm_num)).2 (hB s hs)⟩)

/-- **Lemma 11.7** (`lem:restore`), restoration. -/
theorem restoration (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∀ L : ℕ, ∃ As b₁ : ℝ, 1 ≤ As ∧ b₁ ∈ Ioo (0 : ℝ) 1 ∧ ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
      ∀ (f : Space d → ℝ) (P : ℝ → Space d) (T : ℝ), IsBump f → IsAdmissible ξ f X P T →
      ∀ τm τp : ℝ, IsLeast {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τm → IsGreatest {s | s ∈ Icc 0 T ∧ P s ∈ cbox 0 6.5} τp →
      ∃ σm ∈ Icc 0 τm, ∃ σp ∈ Icc τp T, P σm ∈ cbox 0 8 \ obox 0 7 ∧ P σp ∈ cbox 0 8 \ obox 0 7 ∧
        intDist E (cbox 0 8 \ obox 0 6.9) (P σm) (P σp) ≤ ENNReal.ofReal (1 / 4 * (σp - σm) + As) ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc σm τm ∧ P s ∈ cbox 0 7 \ obox 0 6.5} ∧
        ENNReal.ofReal b₁ ≤ volume {s | s ∈ Icc τp σp ∧ P s ∈ cbox 0 7 \ obox 0 6.5} := by
  obtain ⟨C, hC, hstep⟩ := shell_step hd hξ q
  obtain ⟨C', hC', hcross⟩ := crossing_time hd hξ q
  intro L
  set ρ : ℝ := (2 : ℝ) ^ (2 * (L : ℝ)) with hρ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by norm_num) (by positivity)
  set H : ℕ → ℝ := fun m => (2 : ℝ) ^ ((L : ℝ) * (2 * m + 10)) with hH
  have hH0 : ∀ m, 0 < H m := fun m => Real.rpow_pos_of_pos (by norm_num) _
  have hH1 : ∀ m, 1 ≤ H m := fun m => Real.one_le_rpow (by norm_num) (by positivity)
  have hHs : ∀ m, H (m + 1) = ρ * H m := fun m => by
    rw [hH, hρ, ← Real.rpow_add (by norm_num)]; push_cast; congr 1; ring
  have hlim : Tendsto (fun m : ℕ => C * L ^ 2 * ((2 : ℝ) ^ (-(4 / 5) : ℝ)) ^ m) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-(4 / 5) : ℝ)) (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).const_mul (C * L ^ 2)
    rwa [mul_zero] at h
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hlim.eventually_le_const (by positivity : (0 : ℝ) < 1 / (8 * ρ)))
  set m₁ := max m₀ L with hm₁
  refine ⟨(8 * ρ + 1) * H m₁, 1 / 2 * (2 : ℝ) ^ (-(C' * L * ((L + 8 : ℕ) : ℝ))), ?_, ⟨by positivity, ?_⟩, ?_⟩
  · nlinarith [hH1 m₁]
  · have h : (2 : ℝ) ^ (-(C' * L * ((L + 8 : ℕ) : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (by positivity))
    linarith
  intro η D E hη hD hE hc X hDE f P T hf hP τm τp hτm hτp
  have hX : IsLocallyRegular X := by rcases hDE with rfl | rfl <;> assumption
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hc.one_le
  have hg : ContinuousOn (fun s => supN (P s)) (Icc 0 T) := continuous_supN.comp_continuousOn hP.continuousOn
  have h65 : (0 : ℝ) ≤ 6.5 := by norm_num
  obtain ⟨⟨hmI, hmN⟩, hmL⟩ := hτm
  obtain ⟨⟨hpI, hpN⟩, hpG⟩ := hτp
  have hmp : τm ≤ τp := hmL ⟨hpI, hpN⟩
  rw [mem_cbox_zero_S11Res h65] at hmN hpN
  have h0 : 8 < supN (P 0) := not_le.1 fun h => hP.start ((mem_cbox_zero_S11Res (by norm_num)).2 h)
  have hT : 8 < supN (P T) := not_le.1 fun h => hP.stop ((mem_cbox_zero_S11Res (by norm_num)).2 h)
  have hlowm : ∀ s ∈ Icc 0 T, s < τm → 6.5 ≤ supN (P s) := fun s hs h =>
    (not_le.1 fun h' => (hmL ⟨hs, (mem_cbox_zero_S11Res h65).2 h'⟩).not_gt h).le
  have hlowp : ∀ s ∈ Icc 0 T, τp < s → 6.5 ≤ supN (P s) := fun s hs h =>
    (not_le.1 fun h' => (hpG ⟨hs, (mem_cbox_zero_S11Res h65).2 h'⟩).not_gt h).le
  set r : ℕ → ℝ := fun m => 8 - (1 / 2 : ℝ) ^ m with hr
  have hr7 : ∀ m, 7 ≤ r m := fun m => by
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [hr]; linarith
  have hr8 : ∀ m, r m ≤ 8 := fun m => by
    have : 0 < (1 / 2 : ℝ) ^ m := by positivity
    simp only [hr]; linarith
  have hrs : ∀ m, r m ≤ r (m + 1) := fun m => by
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    simp only [hr]; linarith
  choose A hA1 hA2 hA3 hA4 using fun m => exists_last_level (r := r m) (hg.mono (Icc_subset_Icc_right hmI.2)) hmI.1
    ((hr8 m).trans h0.le) (hmN.trans_lt (by linarith [hr7 m]))
  choose B hB1 hB2 hB3 hB4 using fun m => exists_first_level_S11Res (r := r m) (hg.mono (Icc_subset_Icc_left hpI.1)) hpI.2
    (hpN.trans_lt (by linarith [hr7 m])) ((hr8 m).trans hT.le)
  have hAs : ∀ m, A (m + 1) ≤ A m := fun m => hA4 m _ (Ico_subset_Icc_self (hA1 _)) (by rw [hA2]; exact hrs m)
  have hBs : ∀ m, B m ≤ B (m + 1) := fun m => hB4 m _ (Ioc_subset_Icc_self (hB1 _)) (by rw [hB2]; exact hrs m)
  obtain ⟨m, hm, hgood⟩ := exists_good_shell (t := fun m => B m - A m) (T := T) (m₁ := m₁) hρ1
    (fun m hm => hm₀ m ((le_max_left _ _).trans hm)) hHs hH0 (fun K => by
      obtain ⟨n, hn⟩ := exists_nat_gt K
      refine ⟨n + m₁ + 1, by omega, hn.trans ?_⟩
      calc (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
        _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ H (n + m₁ + 1) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)])
    (monotone_nat_of_le_succ fun m => by linarith [hAs m, hBs m])
    (fun m => by linarith [(hA1 m).2, (hB1 m).1]) (fun m => by linarith [(hA1 m).1, (hB1 m).2])
  obtain ⟨sA1, sA2, sA3⟩ := admissible_segment hf hX hP (hA1 (m + 1)).1 (hAs m) ((hA1 m).2.le.trans hmI.2) fun s hs =>
    ⟨hlowm s ⟨(hA1 _).1.trans hs.1, hs.2.trans ((hA1 m).2.le.trans hmI.2)⟩ (hs.2.trans_lt (hA1 m).2),
      (hA3 (m + 1) s ⟨hs.1, hs.2.trans (hA1 m).2.le⟩).trans (hr8 _)⟩
  obtain ⟨sB1, sB2, sB3⟩ := admissible_segment hf hX hP (hpI.1.trans (hB1 m).1.le) (hBs m) (hB1 (m + 1)).2 fun s hs =>
    ⟨hlowp s ⟨hpI.1.trans ((hB1 m).1.le.trans hs.1), hs.2.trans (hB1 _).2⟩ ((hB1 m).1.trans_le hs.1),
      (hB3 (m + 1) s ⟨(hB1 m).1.le.trans hs.1, hs.2⟩).trans (hr8 _)⟩
  have iA := intermediate_value_Icc' (hAs m) (hg.mono (Icc_subset_Icc (hA1 (m + 1)).1 ((hA1 m).2.le.trans hmI.2)))
  have iB := intermediate_value_Icc (hBs m) (hg.mono (Icc_subset_Icc (hpI.1.trans (hB1 m).1.le) (hB1 (m + 1)).2))
  simp only [hA2] at iA
  simp only [hB2] at iB
  obtain ⟨σ, hσ, σ', hσ', h1, h2, h3⟩ := hstep L η D E hη hD hE hc X hDE P m _ _ _ _ ((le_max_right _ _).trans hm) (hAs m) (hBs m)
    sA1 sA2 sA3 sB1 sB2 sB3 iA iB
  have hσm : σ ∈ Icc 0 τm := ⟨(hA1 _).1.trans hσ.1, hσ.2.trans (hA1 m).2.le⟩
  have hσp : σ' ∈ Icc τp T := ⟨(hB1 m).1.le.trans hσ'.1, hσ'.2.trans (hB1 _).2⟩
  refine ⟨σ, hσm, σ', hσp, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · have h4 : A m - A (m + 1) + (B (m + 1) - B m) = B (m + 1) - A (m + 1) - (B m - A m) := by ring
    rw [h4]
    refine hgood.trans ?_
    linarith [hσ.2, hσ'.1]
  · exact hcross L η D E hη hD hE hc X hDE f P T hf hP σ τm hσm.1 hmI.2 ⟨τm, ⟨hσm.2, le_rfl⟩, hmN⟩
      ⟨σ, ⟨le_rfl, hσm.2⟩, ((mem_shell (by norm_num) (by norm_num)).1 h1).1⟩
  · exact hcross L η D E hη hD hE hc X hDE f P T hf hP τp σ' hpI.1 hσp.2 ⟨τp, ⟨le_rfl, hσp.1⟩, hpN⟩
      ⟨σ', ⟨hσp.1, le_rfl⟩, ((mem_shell (by norm_num) (by norm_num)).1 h2).1⟩

end NonposCharge.Proofs
