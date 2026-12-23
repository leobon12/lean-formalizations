import NonposCharge.Proofs.S11ExtB
import NonposCharge.Proofs.S11BindBasic
import NonposCharge.Proofs.S10NorA
import NonposCharge.Proofs.S15Sep

/-!
# Lemma 12.8 (`lem:confine`), first part: a short cut in a certified shell

`shortcut`: if `(η,X,X)` is `Λ`-certified up to level `n ≥ l ≥ Λ + 20`, then `X(x,y;C_8) ≤ X(x,y) + 2^{Λl} + C Λ² 2^{-9l/10} X(x,y)` for `x, y ∈ C_1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox isOpen_obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnf12

variable {d : ℕ}

/-- Two arms across `{2 ≤ |x|_∞ ≤ 8}` are joined, with explicit constants. -/
theorem join_arms (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (L l : ℕ) (n : ℕ∞) (η : ℕ → Space d → ℝ) (X : ExtMetric (Space d)),
    (∀ l, Continuous (η l)) → IsLocallyRegular X → Certified ξ q L n η X X → L + 20 ≤ l → (l : ℕ∞) ≤ n →
      ∀ (P P' : ℝ → Space d) (u v u' v' : ℝ), ShellArm X P u v → ShellArm X P' u' v' →
        ∃ s ∈ Icc u v, ∃ s' ∈ Icc u' v', intDist X (cbox 0 8) (P s) (P' s') ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * (X.len P u v + X.len P' u' v') := by
  obtain ⟨C, hC, h⟩ := certificate_consequences hd hξ q
  refine ⟨C, hC, fun L l n η X hη hX hc hl hln P P' u v u' v' hP hP' => ?_⟩
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := Ext.exists_shellCover_level (by omega : 2 ≤ d) hl
  have hl20 : (20 : ℝ) ≤ l := by exact_mod_cast (by omega : 20 ≤ l)
  have hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ 7 - 3 :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)).trans (by norm_num)
  have hdiv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal (7 - 3) ≤ x := fun x => by
    refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hlev : ∀ (P : ℝ → Space d) (u v : ℝ), ShellArm X P u v →
      ∃ x : ℝ → Space d, IsLevelPath X (supD 0) P u v 3 7 x l := fun P u v hP => by
    obtain ⟨t₁, ht₁, h₁⟩ := hP.lo
    obtain ⟨t₂, ht₂, h₂⟩ := hP.hi
    exact exists_isLevelPath hX (supD_lip (by omega) 0) hP.curve (fun t ht => shell_subset_annA (hP.maps ht)) hP.finite hlong ht₁ ht₂
      (h₁.trans (by norm_num)) (le_trans (by norm_num) h₂)
  have hin : ∀ {P : ℝ → Space d} {u v : ℝ} {x : ℝ → Space d}, IsLevelPath X (supD 0) P u v 3 7 x l →
      ∀ τ ∈ Icc (3 : ℝ) 7, x τ ∈ T := fun hx τ hτ => by
    obtain ⟨s, -, hs, hxs, -⟩ := hx.first τ hτ
    refine hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 ?_)
    rw [hxs, hs]; exact hτ
  obtain ⟨x, hx⟩ := hlev P u v hP
  obtain ⟨x', hx'⟩ := hlev P' u' v' hP'
  obtain ⟨-, -, h1⟩ := h L n η X X hη hX hX hc X (Or.inl rfl) l (by omega) hln _ P u v 3 7 x hx
  obtain ⟨τ, hτ, τ', hτ', h2⟩ := h1 T hT hTc (hTA.trans shell_subset_annA) X (Or.inl rfl) _ P' u' v' 3 7 x' hx' (hin hx) (hin hx')
  obtain ⟨s, hs, -, e, -⟩ := hx.first τ hτ
  obtain ⟨s', hs', -, e', -⟩ := hx'.first τ' hτ'
  refine ⟨s, hs, s', hs', ?_⟩
  rw [← e, ← e']
  have hsub : supNhd T ((2 : ℝ) ^ (-(l : ℝ) / 2)) ⊆ cbox 0 8 := fun p hp => (hTA hp).1
  exact (Bind.intDist_anti X hsub _ _).trans (h2.trans (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (hdiv _) (hdiv _)))))

/-- An arm of a path which joins `C_1` to the complement of `C°_8` (in any order). -/
theorem exists_arm_sub {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b)
    (hL : X.len P a b ≠ ∞) (h₁ : ∃ t ∈ Icc a b, P t ∈ cbox 0 1) (h₂ : ∃ t ∈ Icc a b, P t ∉ obox 0 8) :
    ∃ a' b' : ℝ, Icc a' b' ⊆ Icc a b ∧ ShellArm X P a' b' ∧ X.len P a' b' ≤ X.len P a b := by
  have hone : ((1 : PosReal) : ℝ) = 1 := rfl
  obtain ⟨a', b', hsub, h, -⟩ := exists_shellArm hX hP hL 1 1 0
    (h₁.imp fun t ht => ⟨ht.1, fun i => (ht.2 i).trans (by rw [hone]; norm_num)⟩)
    (h₂.imp fun t ht => ⟨ht.1, by rw [hone, mul_one]; exact ht.2⟩)
  have e1 : affMet 1 1 0 X = X := Nor.smulMet_one X
  have e2 : (affE (1 : PosReal) (0 : Space d)).symm ∘ P = P := by
    funext t
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [affE_apply, hone, one_smul, zero_add]
  rw [e1, e2] at h
  exact ⟨a', b', hsub, h, eVariationOn.mono _ hsub⟩

theorem shortcut (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (L l : ℕ) (n : ℕ∞) (η : ℕ → Space d → ℝ) (X : ExtMetric (Space d)),
    (∀ l, Continuous (η l)) → IsLocallyRegular X → Certified ξ q L n η X X → L + 20 ≤ l → (l : ℕ∞) ≤ n →
      ∀ x ∈ cbox (0 : Space d) 1, ∀ y ∈ cbox (0 : Space d) 1, intDist X (cbox 0 8) x y ≤
        X (x, y) + ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * X (x, y) := by
  obtain ⟨C, hC, h⟩ := join_arms hd hξ q
  refine ⟨2 * C, by positivity, fun L l n η X hη hX hc hl hln x hx y hy => ?_⟩
  set A := ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) with hA
  set B := ENNReal.ofReal (2 * C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) with hB
  by_cases hfin : X (x, y) = ∞
  · rw [hfin, top_add, top_add]; exact le_top
  have hcont : Continuous fun u : ℝ≥0∞ => u + A + B * u :=
    (continuous_id.add continuous_const).add (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top)
  have hNB : ∀ v : ℝ≥0∞, v ≠ ∞ → (𝓝[>] v).NeBot := fun v hv => nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 hv⟩
  have := hNB _ hfin
  have hlim : Tendsto (fun u : ℝ≥0∞ => u + A + B * u) (𝓝[>] (X (x, y))) (𝓝 (X (x, y) + A + B * X (x, y))) :=
    (hcont.tendsto (X (x, y))).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨P, a, b, hP, rfl, rfl, hlen⟩ := exists_isCurve_len_lt hX.isLength hu
  have hab := hP.1
  by_cases hin : MapsTo P (Icc a b) (cbox 0 8)
  · exact (intDist_le_len hP hin).trans (hlen.le.trans (le_self_add.trans le_self_add))
  obtain ⟨t₀, ht₀, hout⟩ : ∃ t ∈ Icc a b, P t ∉ cbox 0 8 := by
    simpa only [MapsTo, not_forall, exists_prop] using hin
  have hPc : ContinuousOn (fun t => supD 0 (P t)) (Icc a b) :=
    (continuous_of_lip (supD_lip (by omega : 0 < d) 0)).comp_continuousOn (continuousOn_of_isCurve hX hP)
  have hK : IsCompact (Icc a b ∩ (fun t => supD 0 (P t)) ⁻¹' Ici 8) :=
    isCompact_Icc.of_isClosed_subset (hPc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hne : (Icc a b ∩ (fun t => supD 0 (P t)) ⁻¹' Ici 8).Nonempty :=
    ⟨t₀, ht₀, by rw [← supD_le_iff (by norm_num), not_le] at hout; exact hout.le⟩
  obtain ⟨s₁, hs₁, hmin⟩ := hK.exists_isLeast hne
  obtain ⟨s₂, hs₂, hmax⟩ := hK.exists_isGreatest hne
  have h12 : s₁ ≤ s₂ := hmin hs₂
  have hout' : ∀ s, 8 ≤ supD 0 (P s) → P s ∉ obox 0 8 := fun s hs => by
    rw [← supD_lt_iff (by norm_num), not_lt]; exact hs
  have hx1 : supD 0 (P a) ≤ 1 := (supD_le_iff zero_le_one).2 hx
  have hy1 : supD 0 (P b) ≤ 1 := (supD_le_iff zero_le_one).2 hy
  have e1 : supD 0 (P s₁) = 8 := by
    obtain ⟨s, hs, hs8⟩ := intermediate_value_Icc hs₁.1.1 (hPc.mono (Icc_subset_Icc le_rfl hs₁.1.2))
      (show (8 : ℝ) ∈ Icc _ _ from ⟨hx1.trans (by norm_num), hs₁.2⟩)
    rwa [← le_antisymm hs.2 (hmin ⟨⟨hs.1, hs.2.trans hs₁.1.2⟩, hs8.ge⟩)]
  have e2 : supD 0 (P s₂) = 8 := by
    obtain ⟨s, hs, hs8⟩ := intermediate_value_Icc' hs₂.1.2 (hPc.mono (Icc_subset_Icc hs₂.1.1 le_rfl))
      (show (8 : ℝ) ∈ Icc _ _ from ⟨hy1.trans (by norm_num), hs₂.2⟩)
    rwa [le_antisymm hs.1 (hmax ⟨⟨hs₂.1.1.trans hs.1, hs.2⟩, hs8.ge⟩)]
  have hm1 : MapsTo P (Icc a s₁) (cbox 0 8) := fun t ht => by
    rw [← supD_le_iff (by norm_num)]
    by_contra h8
    have h1 := hmin ⟨⟨ht.1, ht.2.trans hs₁.1.2⟩, (not_le.1 h8).le⟩
    rw [le_antisymm ht.2 h1] at h8
    exact h8 e1.le
  have hm2 : MapsTo P (Icc s₂ b) (cbox 0 8) := fun t ht => by
    rw [← supD_le_iff (by norm_num)]
    by_contra h8
    have h1 := hmax ⟨⟨hs₂.1.1.trans ht.1, ht.2⟩, (not_le.1 h8).le⟩
    rw [le_antisymm h1 ht.1] at h8
    exact h8 e2.le
  have hP1 : X.IsCurve P a s₁ := Bind.isCurve_sub hP le_rfl hs₁.1.1 hs₁.1.2
  have hP2 : X.IsCurve P s₂ b := Bind.isCurve_sub hP hs₂.1.1 hs₂.1.2 le_rfl
  have hl1 : X.len P a s₁ ≤ X.len P a b := Bind.len_mono X P le_rfl hs₁.1.2
  have hl2 : X.len P s₂ b ≤ X.len P a b := Bind.len_mono X P hs₂.1.1 le_rfl
  have hLfin : X.len P a b ≠ ∞ := hlen.ne_top
  obtain ⟨u₁, v₁, hsub1, harm1, hla1⟩ := exists_arm_sub hX hP1 (ne_top_of_le_ne_top hLfin hl1)
    ⟨a, left_mem_Icc.2 hs₁.1.1, hx⟩ ⟨s₁, right_mem_Icc.2 hs₁.1.1, hout' _ e1.ge⟩
  obtain ⟨u₂, v₂, hsub2, harm2, hla2⟩ := exists_arm_sub hX hP2 (ne_top_of_le_ne_top hLfin hl2)
    ⟨b, right_mem_Icc.2 hs₂.1.2, hy⟩ ⟨s₂, left_mem_Icc.2 hs₂.1.2, hout' _ e2.ge⟩
  obtain ⟨s, hs, s', hs', hj⟩ := h L l n η X hη hX hc hl hln P P u₁ v₁ u₂ v₂ harm1 harm2
  have hsI := hsub1 hs
  have hsI' := hsub2 hs'
  have hss : s ≤ s' := hsI.2.trans (h12.trans hsI'.1)
  have h1 : intDist X (cbox 0 8) (P a) (P s) ≤ X.len P a s :=
    intDist_le_len (Bind.isCurve_sub hP le_rfl hsI.1 (hsI.2.trans hs₁.1.2)) (hm1.mono_left (Icc_subset_Icc le_rfl hsI.2))
  have h2 : intDist X (cbox 0 8) (P s') (P b) ≤ X.len P s' b :=
    intDist_le_len (Bind.isCurve_sub hP (hs₂.1.1.trans hsI'.1) hsI'.2 le_rfl) (hm2.mono_left (Icc_subset_Icc hsI'.1 le_rfl))
  have h3 : X.len P a s + X.len P s' b ≤ u := by
    refine le_trans ?_ hlen.le
    rw [← X.len_add P hsI.1 (hsI.2.trans hs₁.1.2)]
    exact add_le_add le_rfl (Bind.len_mono X P hss le_rfl)
  have h4 : ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * (X.len P u₁ v₁ + X.len P u₂ v₂) ≤ B * u := by
    have h5 : B = ENNReal.ofReal (C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * 2 := by
      rw [hB, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [h5, mul_assoc _ (2 : ℝ≥0∞) u, two_mul]
    exact mul_le_mul' le_rfl (add_le_add (hla1.trans (hl1.trans hlen.le)) (hla2.trans (hl2.trans hlen.le)))
  calc intDist X (cbox 0 8) (P a) (P b) ≤ intDist X (cbox 0 8) (P a) (P s) + (intDist X (cbox 0 8) (P s) (P s') + intDist X (cbox 0 8) (P s') (P b)) :=
        (Bind.intDist_triangle X _ _ (P s) _).trans (add_le_add le_rfl (Bind.intDist_triangle X _ _ _ _))
    _ ≤ X.len P a s + ((A + B * u) + X.len P s' b) := add_le_add h1 (add_le_add (hj.trans (add_le_add le_rfl h4)) h2)
    _ = (X.len P a s + X.len P s' b) + A + B * u := by ring
    _ ≤ u + A + B * u := by gcongr

end NonposCharge.Proofs.Cnf12
