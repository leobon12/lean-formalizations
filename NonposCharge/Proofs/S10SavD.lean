import NonposCharge.Proofs.S10SavC

/-!
# Proposition 10.11 (`prop:saving`), fourth part: one outcome

`geodesic_interval`: around every time of a geodesic there are short intervals with a saving (Step 2 and the two cases).
`geodesic_saving`: the bound for a geodesic (Step 5). `le_of_geodesics`: the bound for all pairs of points.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox obox_subset_cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Sav

variable {d : ℕ}

/-- The assumptions on one outcome: `H`, `e` are the constants of `shortcut`, `c` is the one of Corollary 10.4, `θ₀ = 2^{-1000(c+1)}`. -/
structure Outcome (ξ q c₀ δ c H e : ℝ) (L : ℕ) (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) : Prop where
  regD : IsLocallyRegular D
  le : ∀ x y : Space d, E (x, y) ≤ ENNReal.ofReal c₀ * D (x, y)
  cont : ∀ l, Continuous (f l)
  short : ∀ (η : ℕ → Space d → ℝ) (sD sE r : PosReal) (z : Space d), (∀ l, Continuous (η l)) →
    Certified ξ q L ⊤ η (affMet sD⁻¹ r z D) (affMet sE⁻¹ r z E) → ∀ (Γ : ℝ → Space d) (l : ℝ), Geo D Γ l →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ l → Γ u ∈ cbox z (2 * r) → Γ v ∈ cbox z (2 * r) → Γ 0 ∉ obox z (8 * r) → Γ l ∉ obox z (8 * r) →
    ∀ α β : ℝ, (∀ s ∈ Icc 0 l, Γ s ∈ cbox z (8 * r) → s ∈ Icc α β) →
    ∃ s s' : ℝ, 0 ≤ s ∧ α ≤ s ∧ s ≤ u ∧ v ≤ s' ∧ s' ≤ β ∧ s' ≤ l ∧ E (Γ s, Γ s') ≤ ENNReal.ofReal (sE * (H + e * (2 * (β - α) / sD)))
  cert : ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) J,
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 100 * J
  low : ∀ V : Set (Space d), IsCompact V → ∃ l₀ : ℕ, ∀ k : ℕ, l₀ ≤ k → ∀ x ∈ V, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (k : ℝ))) →
    ENNReal.ofReal ((2 : ℝ) ^ (-(c * k))) ≤ D (x, y)
  freq : ∀ R : ℕ, ∃ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) R, (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (κ' j : ℝ) / κ j ≤ c₀ ∧
    ¬ NoSaving (4 * ((2 : ℝ) ^ (-(1000 * (c + 1))))⁻¹ * H) ((κ' j : ℝ) / κ j) c₀ δ (labelMet ξ κ f D (centerAt j x) j) (labelMet ξ κ' f E (centerAt j x) j)}

variable {ξ q c₀ δ c H e m : ℝ} {L : ℕ} {κ κ' : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}

theorem geodesic_interval (hd : 0 < d) (h : Outcome ξ q c₀ δ c H e L κ κ' f D E) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hc : 0 < c) (hH : 0 < H) (he : 0 ≤ e)
    (heθ : 2 * e ≤ (2 : ℝ) ^ (-(1000 * (c + 1))) / 8) (hm1 : c₀ / 2 ≤ m) (hm2 : c₀ - δ / (4 * ((2 : ℝ) ^ (-(1000 * (c + 1))))⁻¹ * H) ≤ m)
    {Γ : ℝ → Space d} {l : ℝ} (hΓ : Geo D Γ l) {R : ℕ} (hR : MapsTo Γ (Icc 0 l) (cbox 0 R)) {t : ℝ} (ht : t ∈ Ioo 0 l) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ l ∧ a < b ∧ b - a < ε ∧ E (Γ a, Γ b) ≤ ENNReal.ofReal (m * (b - a)) := by
  have ht' : t ∈ Icc 0 l := Ioo_subset_Icc_self ht
  have hcont := continuousOn_of_isCurve h.regD hΓ.curve
  set θ : ℝ := (2 : ℝ) ^ (-(1000 * (c + 1))) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  set ε' := min (min (ε / 2) (1 / 2)) (min t (l - t)) with hε'
  have hε0 : 0 < ε' := lt_min (lt_min (by positivity) (by norm_num)) (lt_min ht.1 (by linarith [ht.2]))
  have k1 : ε' ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : ε' ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : ε' ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : ε' ≤ l - t := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (eventually_visits hd hcont hΓ.inj ht' hε0)
  obtain ⟨l₀, hl₀⟩ := h.low (cbox 0 R) (HigherDimLFPP.Osc.isCompact_box _ _)
  obtain ⟨J, hfreq, hcert, hJ1, hJ2, hJ3, hJ4⟩ := ((h.freq R).and_eventually (h.cert.and ((eventually_ge_atTop J₀).and ((eventually_ge_atTop l₀).and
    ((eventually_ge_atTop R).and (eventually_ge_atTop 3)))))).exists
  set z : ℕ → Space d := fun j => centerAt j (Γ t) with hz
  set T : ℕ → ℝ := fun j => span Γ l (z j) (8 * rad j) with hT
  set T' : ℕ → ℝ := fun j => span Γ l (z j) (2 * rad j) with hT'
  have hself : ∀ j, t ∈ visits Γ l (z j) (8 * rad j) := fun j => self_mem Γ ht' j (by norm_num)
  have hself' : ∀ j, t ∈ visits Γ l (z j) (2 * rad j) := fun j => self_mem Γ ht' j (by norm_num)
  have hTlt : ∀ j, J₀ ≤ j → T j < 2 * ε' := fun j hj => by
    obtain ⟨h1, h2⟩ := ends_mem hcont (hself j)
    have h3 := abs_lt.1 (hJ₀ j hj _ h1)
    have h4 := abs_lt.1 (hJ₀ j hj _ h2)
    change sSup _ - sInf _ < _
    linarith [h3.1, h4.2]
  have hout0 : ∀ j, J₀ ≤ j → Γ 0 ∉ obox (z j) (8 * rad j) := fun j hj hmem => by
    have h1 := hJ₀ j hj 0 ⟨left_mem_Icc.2 hΓ.pos.le, obox_subset_cbox _ _ hmem⟩
    rw [zero_sub, abs_neg, abs_of_pos ht.1] at h1
    linarith
  have houtl : ∀ j, J₀ ≤ j → Γ l ∉ obox (z j) (8 * rad j) := fun j hj hmem => by
    have h1 := hJ₀ j hj l ⟨right_mem_Icc.2 hΓ.pos.le, obox_subset_cbox _ _ hmem⟩
    rw [abs_of_pos (by linarith [ht.2])] at h1
    linarith
  have hanti : Antitone T := antitone_span hcont ht'
  have hlow : (2 : ℝ) ^ (-(c * (2 * J + 4))) ≤ T (2 * J + 3) := by
    refine le_span h.regD hΓ ht' (hout0 _ (by omega)) fun s hs y hy => ?_
    have h1 := hl₀ (2 * J + 4) (by omega) (Γ s) (hR hs) y
    have h2 : (2 : ℝ) ^ (2 - ((2 * J + 4 : ℕ) : ℝ)) = 2 * rad (2 * J + 3) := by
      change _ = 2 * (2 : ℝ) ^ (-((2 * J + 3 : ℕ) : ℝ))
      nth_rw 3 [← Real.rpow_one 2]
      rw [← Real.rpow_add two_pos]; push_cast; ring_nf
    rw [h2] at h1
    simpa using h1 hy
  have hbal := ncard_unbalanced_le hanti (span_add_three_le hcont ht') hJ4 hc ((hTlt J hJ1).le.trans (by linarith)) hlow
  have hx : Γ t ∈ cbox (0 : Space d) R := hR ht'
  have hx' : Γ t ∈ cbox (0 : Space d) J := fun i => (hx i).trans (Nat.cast_le.2 hJ3)
  have hG := hfreq (Γ t) hx
  have hB := hcert (Γ t) hx'
  obtain ⟨j, ⟨hj1, hj2, hj3, hj4⟩, hj5⟩ : ∃ j, j ∈ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (κ' j : ℝ) / κ j ≤ c₀ ∧
      ¬ NoSaving (4 * θ⁻¹ * H) ((κ' j : ℝ) / κ j) c₀ δ (labelMet ξ κ f D (centerAt j (Γ t)) j) (labelMet ξ κ' f E (centerAt j (Γ t)) j)} ∧
      j ∉ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j (Γ t)) j} ∪ {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ T' j < θ * T j} := by
    by_contra! hcon
    have hfin : ∀ p : ℕ → Prop, {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ p j}.Finite := fun p => (Set.finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩
    have h1 := (Set.ncard_le_ncard (fun j hj => hcon j hj) ((hfin _).union (hfin _))).trans (Set.ncard_union_le _ _)
    have h2 : (Set.ncard _ : ℝ) ≤ _ := Nat.cast_le (α := ℝ).2 h1
    rw [Nat.cast_add] at h2
    have h3 : (3 : ℝ) ≤ J := by exact_mod_cast hJ4
    linarith
  have hc1 : LabelCertified ξ q κ κ' f D E L ⊤ (z j) j := by
    by_contra h1; exact hj5 (Or.inl ⟨hj1, hj2, h1⟩)
  have hc2 : θ * T j ≤ T' j := by
    by_contra h1; exact hj5 (Or.inr ⟨hj1, hj2, not_le.1 h1⟩)
  have hj0 : J₀ ≤ j := hJ1.trans hj1
  have hTpos : 0 < T j := (Real.rpow_pos_of_pos two_pos _).trans_le (hlow.trans (hanti (by omega)))
  obtain ⟨hA, hB'⟩ := ends_mem hcont (hself j)
  obtain ⟨hA', hB''⟩ := ends_mem hcont (hself' j)
  have hsub : ∀ s ∈ visits Γ l (z j) (2 * rad j), s ∈ visits Γ l (z j) (8 * rad j) := fun s hs =>
    ⟨hs.1, fun i => (hs.2 i).trans (by nlinarith [(rad j).2])⟩
  have hα : ∀ s ∈ Icc 0 l, Γ s ∈ cbox (z j) (8 * rad j) → s ∈ Icc (sInf (visits Γ l (z j) (8 * rad j))) (sSup (visits Γ l (z j) (8 * rad j))) :=
    fun s hs hs' => mem_visits hcont ⟨hs, hs'⟩
  have m1 := mem_visits hcont (hsub _ hA')
  have m2 := mem_visits hcont (hsub _ hB'')
  have m3 := mem_visits hcont (hself' j)
  have hη : ∀ l, Continuous (labelEta f (z j) j l) := fun l =>
    ((h.cont (j + l)).comp (continuous_const.add (continuous_id.const_smul ((2 : ℝ) ^ (-(j : ℝ)))))).sub continuous_const
  have hϱ : (unitAt ξ κ' f (z j) j : ℝ) = (κ' j : ℝ) / κ j * unitAt ξ κ f (z j) j := by
    change (2 : ℝ) ^ (-(j : ℝ)) * (κ' j : ℝ) * Real.exp _ = (κ' j : ℝ) / κ j * ((2 : ℝ) ^ (-(j : ℝ)) * (κ j : ℝ) * Real.exp _)
    have := (κ j).2.ne'
    field_simp
  obtain ⟨a, b, r1, r2, r3, r4, r5, r6, r7⟩ := exists_interval h.regD hc₀ hδ h.le hΓ hϱ hj3 hθ0 hH he heθ hm1 hm2 hA.1.1 m1.1 m3.1 m3.2 m2.2 hB'.1.2
    hTpos hc2 hA'.2 (hout0 j hj0) hα
    (h.short _ _ _ (rad j) (z j) hη hc1 Γ l hΓ _ _ hA'.1.1 (m3.1.trans m3.2) hB''.1.2 hA'.2 hB''.2 (hout0 j hj0) (houtl j hj0) _ _ hα) hj4
  exact ⟨a, b, r1, r2, r3, r4, r5, r6.trans_lt ((hTlt j hj0).trans_le (by linarith)), r7⟩

/-- Step 5. -/
theorem geodesic_saving (hle : ∀ x y : Space d, E (x, y) ≤ ENNReal.ofReal c₀ * D (x, y)) (hc₀ : 0 < c₀) (hm : 0 < m) {Γ : ℝ → Space d} {l : ℝ} (hΓ : Geo D Γ l)
    (h : ∀ t ∈ Ioo 0 l, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ t ≤ b ∧ b ≤ l ∧ a < b ∧ b - a < ε ∧ E (Γ a, Γ b) ≤ ENNReal.ofReal (m * (b - a))) :
    E (Γ 0, Γ l) ≤ ENNReal.ofReal (m * l) := by
  have h0 : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hΓ.pos.le
  have hlip : ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, E (Γ s, Γ s') ≤ ENNReal.ofReal (c₀ * |s - s'|) := fun s hs s' hs' => by
    rw [ENNReal.ofReal_mul hc₀.le]
    exact (hle _ _).trans (mul_le_mul' le_rfl (hΓ.dist_le hs hs'))
  set g : ℝ → ℝ := fun u => (E (Γ 0, Γ u)).toReal with hg
  have hfin : ∀ u ∈ Icc 0 l, E (Γ 0, Γ u) ≠ ∞ := fun u hu => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlip 0 h0 u hu)
  have htri : ∀ a ∈ Icc 0 l, ∀ b ∈ Icc 0 l, ∀ x : ℝ, 0 ≤ x → E (Γ a, Γ b) ≤ ENNReal.ofReal x → g b - g a ≤ x := fun a ha b hb x hx hab => by
    have h1 := (E.triangle (Γ 0) (Γ a) (Γ b)).trans (add_le_add le_rfl hab)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin a ha, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin a ha) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx] at h2
    linarith
  have hgl : LipschitzOnWith ⟨c₀, hc₀.le⟩ g (Icc 0 l) := LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => by
    have hn : 0 ≤ c₀ * |s - s'| := by positivity
    rw [Real.dist_eq, Real.dist_eq]
    refine abs_le.2 ⟨?_, htri s' hs' s hs _ hn (by rw [E.comm]; exact hlip s hs s' hs')⟩
    have h1 := htri s hs s' hs' _ hn (hlip s hs s' hs')
    change -(c₀ * |s - s'|) ≤ _
    linarith
  have key := le_of_small_intervals hΓ.pos.le hgl fun t ht ε hε => by
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h t ht ε hε
    exact ⟨a, b, h1, h2, h3, h4, h5, h6, htri a ⟨h1, by linarith⟩ b ⟨by linarith, h4⟩ _ (mul_nonneg hm.le (by linarith)) h7⟩
  have h1 : g 0 = 0 := by simp [hg]
  rw [h1, sub_zero] at key
  exact (ENNReal.le_ofReal_iff_toReal_le (hfin l (right_mem_Icc.2 hΓ.pos.le)) (by have := hΓ.pos; positivity)).2 key

theorem le_of_geodesics (hD : IsLocallyRegular D) (hm : 0 < m)
    (h : ∀ (Γ : ℝ → Space d) (l : ℝ) (R : ℕ), Geo D Γ l → MapsTo Γ (Icc 0 l) (cbox 0 R) → E (Γ 0, Γ l) ≤ ENNReal.ofReal (m * l)) (x y : Space d) :
    E (x, y) ≤ ENNReal.ofReal m * D (x, y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hm0) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt_imp_ge_of_dense fun w hw => ?_
  have hw' : intDist D univ x y < w := by
    have hi : D.pt '' univ = univ := image_id _
    rw [intDist, hi, hD.isLength]; exact hw
  obtain ⟨l, P, hl, -, hP0, hPl, hlw, hP⟩ := exists_unit_path hw'
  have hcurve : D.IsCurve P 0 l := ⟨hl, (lip_iff.2 hP).continuousOn⟩
  obtain ⟨M, hM⟩ := ((isCompact_Icc.image_of_continuousOn (isCurve_continuousOn hD hcurve)).isBounded).exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge M
  have hPR : MapsTo P (Icc 0 l) (cbox 0 R) := fun s hs i => by
    rw [PiLp.zero_apply, sub_zero]
    exact ((PiLp.norm_apply_le (P s) i).trans (hM _ (mem_image_of_mem _ hs))).trans hR
  have h1 : intDist D (cbox 0 R) x y ≤ ENNReal.ofReal l := by
    rw [← hP0, ← hPl]
    refine (intDist_le_len hcurve hPR).trans ((len_le_of_lip (lip_iff.2 hP)).trans_eq ?_)
    rw [sub_zero]
  obtain ⟨Γ, l', hΓ, hΓR, h2, h3, h4⟩ := exists_geodesic hD (HigherDimLFPP.Osc.isCompact_box 0 (R : ℝ)) hxy (h1.trans_lt ENNReal.ofReal_lt_top)
  have h5 := h Γ l' R hΓ hΓR
  rw [h2, h3, ENNReal.ofReal_mul hm.le, h4] at h5
  rw [ENNReal.div_le_iff_le_mul (Or.inl hm0) (Or.inl ENNReal.ofReal_ne_top)]
  exact h5.trans ((mul_le_mul' le_rfl (h1.trans hlw.le)).trans_eq (mul_comm _ _))

end NonposCharge.Proofs.Sav
