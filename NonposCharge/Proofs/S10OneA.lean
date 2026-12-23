import NonposCharge.Proofs.S11FinD
import NonposCharge.Proofs.S09Cert
import NonposCharge.Proofs.S11BindBasic

/-!
# Proposition 10.6 (`prop:onesided`), first part: connections at a certified label

`connect_two`: a `D`-arm and an `E`-arm in the coordinates of a certified label are connected for `E`; the length of the `E`-arm enters with an arbitrarily small factor `δ`.
`label_two`: the same for a label `(z,j)` of `(D,E)`; the length of the `D`-path enters with the factor `κ'_j/κ_j`.
`label_one`: a `D`-path across the shell of a certified label contains two different points with finite `E`-distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.One
open NonposCharge.Proofs.Bind (intDist_anti)

variable {d : ℕ}

theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

theorem div_le_self' {c : ℝ} (hc : 1 ≤ c) (u : ℝ≥0∞) : u / ENNReal.ofReal c ≤ u :=
  ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc))

/-- Lemma 9.7(b), (c) for arms across `{2 ≤ |x|_∞ ≤ 8}`, with the levels in `[α,β]` and `[α',β']`. -/
theorem connect_two (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ Kc : ℝ, 0 < Kc ∧
    ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D → IsLocallyRegular E →
    Certified ξ q L ⊤ η D E → ∀ X : ExtMetric (Space d), X = D ∨ X = E →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), ShellArm D P a b → ShellArm X P' a' b' →
    ∀ α β α' β' : ℝ, 3 ≤ α → α + 1 ≤ β → β ≤ 7 → 3 ≤ α' → α' + 1 ≤ β' → β' ≤ 7 →
    ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', supD 0 (P s) ∈ Icc α β ∧ supD 0 (P' s') ∈ Icc α' β' ∧
      intDist E (shell d 2 8) (P s) (P' s') ≤ ENNReal.ofReal Kc * D.len P a b + ENNReal.ofReal δ * X.len P' a' b' := by
  obtain ⟨C, hC, h⟩ := certificate_consequences hd hξ q
  -- the level `ℓ`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (L + m + 20 : ℕ)) ≤ δ := by
    have h1 : Tendsto (fun m : ℕ => C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (L + m + 20 : ℕ))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(9 / 10 : ℝ) * (L + m + 20 : ℕ))) atTop (𝓝 0) := by
        have h3 : Tendsto (fun m : ℕ => ((L + m + 20 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => (by omega : m ≤ L + m + 20)) tendsto_id)
        exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp (h3.const_mul_atTop_of_neg (by norm_num))
      simpa using h2.const_mul (C * (L : ℝ) ^ 2)
    exact (h1.eventually (Iic_mem_nhds hδ)).exists
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover (by omega : 2 ≤ d) (L + m)
  have hlb := (level_bounds (L + m)).1
  set l := L + m + 20 with hl
  set B := (2 : ℝ) ^ ((L : ℝ) * l) * (2 : ℝ) ^ (C * L * l) with hB
  have hB0 : 0 < B := mul_pos (tpos _) (tpos _)
  refine ⟨B + δ, by positivity, fun η D E hη hD hE hc X hXX P P' a b a' b' hP hP' α β α' β' h1 h2 h3 h1' h2' h3' => ?_⟩
  have hX : IsLocallyRegular X := by rcases hXX with rfl | rfl <;> assumption
  have hlev : ∀ {Y : ExtMetric (Space d)} {Q : ℝ → Space d} {u v α β : ℝ}, IsLocallyRegular Y → ShellArm Y Q u v → 3 ≤ α → α + 1 ≤ β → β ≤ 7 →
      ∃ x : ℝ → Space d, IsLevelPath Y (supD 0) Q u v α β x l := fun {Y Q u v α β} hY hQ h1 h2 h3 => by
    obtain ⟨t₁, ht₁, h₁⟩ := hQ.lo
    obtain ⟨t₂, ht₂, h₂⟩ := hQ.hi
    exact exists_isLevelPath hY (supD_lip (by omega) 0) hQ.curve (fun t ht => shell_subset_annA (hQ.maps ht)) hQ.finite
      (hlb.trans (by linarith)) ht₁ ht₂ (h₁.trans (by linarith)) (le_trans (by linarith) h₂)
  obtain ⟨x, hx⟩ := hlev hD hP h1 h2 h3
  obtain ⟨x', hx'⟩ := hlev hX hP' h1' h2' h3'
  have hin : ∀ {Y : ExtMetric (Space d)} {Q : ℝ → Space d} {u v α β : ℝ} {x : ℝ → Space d}, 3 ≤ α → β ≤ 7 →
      IsLevelPath Y (supD 0) Q u v α β x l → ∀ τ ∈ Icc α β, x τ ∈ T := fun h1 h3 hx τ hτ => by
    obtain ⟨s, -, h1', h2, -⟩ := hx.first τ hτ
    refine hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 ?_)
    rw [h2, h1']; exact ⟨h1.trans hτ.1, hτ.2.trans h3⟩
  obtain ⟨-, hlen, hjoin⟩ := h L ⊤ η D E hη hD hE hc D (Or.inl rfl) l (by omega) le_top (supD 0) P a b α β x hx
  obtain ⟨τ, hτ, τ', hτ', hle⟩ := hjoin T hT hTc (hTA.trans shell_subset_annA) X hXX (supD 0) P' a' b' α' β' x' hx'
    (hin h1 h3 hx) (hin h1' h3' hx')
  obtain ⟨s, hs, hs1, hs2, -⟩ := hx.first τ hτ
  obtain ⟨s', hs', hs1', hs2', -⟩ := hx'.first τ' hτ'
  rw [hs2, hs2'] at hle
  refine ⟨s, hs, s', hs', hs1 ▸ hτ, hs1' ▸ hτ', (intDist_anti E hTA _ _).trans (hle.trans ?_)⟩
  have k1 : ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal B * D.len P a b := by
    calc ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal (B * ((β - α) * (2 : ℝ) ^ (-(C * L * l)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l)) = 1 := by
            rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
          rw [hB, show (2 : ℝ) ^ ((L : ℝ) * l) * (2 : ℝ) ^ (C * L * l) * ((β - α) * (2 : ℝ) ^ (-(C * L * l))) =
            (2 : ℝ) ^ ((L : ℝ) * l) * (β - α) * ((2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l))) by ring, h1, mul_one]
          exact le_mul_of_one_le_right (tpos _).le (by linarith)
      _ = ENNReal.ofReal B * ENNReal.ofReal ((β - α) * (2 : ℝ) ^ (-(C * L * l))) := ENNReal.ofReal_mul hB0.le
      _ ≤ _ := mul_le_mul' le_rfl hlen
  rw [ENNReal.ofReal_add hB0.le hδ.le, add_mul, add_assoc, ← mul_add]
  exact add_le_add k1 (mul_le_mul' (ENNReal.ofReal_le_ofReal hm)
    (add_le_add (div_le_self' (by linarith) _) (div_le_self' (by linarith) _)))

theorem continuous_labelEta {f : ℕ → Space d → ℝ} (hf : ∀ l, Continuous (f l)) (z : Space d) (j l : ℕ) : Continuous (labelEta f z j l) :=
  ((hf (j + l)).comp (continuous_const.add (continuous_id.const_smul ((2 : ℝ) ^ (-(j : ℝ)))))).sub continuous_const

/-- An arm of a path in the coordinates of a label; its length is at most the length of the path. -/
theorem exists_labelArm {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b)
    (hL : X.len P a b ≠ ∞) (c r : PosReal) (z : Space d) (h₁ : ∃ t ∈ Icc a b, P t ∈ cbox z (2 * r))
    (h₂ : ∃ t ∈ Icc a b, P t ∉ obox z (8 * r)) :
    ∃ a' b' : ℝ, Icc a' b' ⊆ Icc a b ∧ ShellArm (affMet c r z X) ((affE r z).symm ∘ P) a' b' ∧
      (affMet c r z X).len ((affE r z).symm ∘ P) a' b' ≤ ENNReal.ofReal c * X.len P a b := by
  obtain ⟨u, v, huv, harm, hlen⟩ := exists_shellArm hX hP hL c r z h₁ h₂
  exact ⟨u, v, huv, harm, hlen.trans (mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans_eq (lenMeasure_univ hX hP hL)))⟩

theorem image_shell (r : PosReal) (z : Space d) : affE r z '' shell d 2 8 ⊆ cbox z (8 * (r : ℝ)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact affE_mem_cbox.2 hx.1

/-- A `D`-path and an `E`-path which cross the shell of a certified label. -/
theorem label_two (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ Kc : ℝ, 0 < Kc ∧
    ∀ (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular D →
    IsLocallyRegular E → ∀ (z : Space d) (j : ℕ), LabelCertified ξ q κ κ' f D E L ⊤ z j →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), D.IsCurve P a b → D.len P a b ≠ ∞ → E.IsCurve P' a' b' → E.len P' a' b' ≠ ∞ →
      (∃ t ∈ Icc a b, P t ∈ cbox z (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a b, P t ∉ obox z (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      (∃ t ∈ Icc a' b', P' t ∈ cbox z (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a' b', P' t ∉ obox z (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist E (cbox z (8 * (2 : ℝ) ^ (-(j : ℝ)))) (P t) (P' t') ≤
        ENNReal.ofReal (Kc * ((κ' j : ℝ) / κ j)) * D.len P a b + ENNReal.ofReal δ * E.len P' a' b' := by
  obtain ⟨Kc, hK, h⟩ := connect_two hd hξ q L hδ
  refine ⟨Kc, hK, fun κ κ' f D E hf hD hE z j hc P P' a b a' b' hP hL hP' hL' h1 h2 h3 h4 => ?_⟩
  set s : PosReal := unitAt ξ κ f z j with hs
  set s' : PosReal := unitAt ξ κ' f z j with hs'
  set r : PosReal := twoPow (-(j : ℝ)) with hr
  obtain ⟨u, v, huv, harm, hlen⟩ := exists_labelArm hD hP hL s⁻¹ r z h1 h2
  obtain ⟨u', v', huv', harm', hlen'⟩ := exists_labelArm hE hP' hL' s'⁻¹ r z h3 h4
  obtain ⟨t, ht, t', ht', -, -, hle⟩ := h (labelEta f z j) (affMet s⁻¹ r z D) (affMet s'⁻¹ r z E) (continuous_labelEta hf z j)
    (affMet_isLocallyRegular hD s⁻¹ r z) (affMet_isLocallyRegular hE s'⁻¹ r z) hc _ (Or.inr rfl)
    _ _ u v u' v' harm harm' 3 7 3 7 le_rfl (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
  refine ⟨t, huv ht, t', huv' ht', (intDist_anti E (image_shell r z) _ _).trans ?_⟩
  rw [affMet_intDist, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  have hs0 : ENNReal.ofReal (s'⁻¹ : PosReal) ≠ 0 := (ENNReal.ofReal_pos.2 (s'⁻¹).2).ne'
  refine (ENNReal.mul_le_mul_iff_right hs0 ENNReal.ofReal_ne_top).1 (hle.trans
    ((add_le_add (mul_le_mul' le_rfl hlen) (mul_le_mul' le_rfl hlen')).trans_eq ?_))
  have e1 : Kc * ((s⁻¹ : PosReal) : ℝ) = ((s'⁻¹ : PosReal) : ℝ) * (Kc * ((κ' j : ℝ) / κ j)) := by
    have k1 := (κ j).2.ne'; have k2 := (κ' j).2.ne'
    have k3 := (twoPow (-(j : ℝ))).2.ne'; have k4 := (expPos (ξ * f j z)).2.ne'
    rw [hs, hs', Positive.coe_inv, Positive.coe_inv]
    simp only [unitAt, Positive.val_mul]
    field_simp
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hK.le, e1, ENNReal.ofReal_mul (s'⁻¹).2.le, mul_assoc]
  congr 1
  exact mul_left_comm _ _ _

/-- A `D`-path which crosses the shell of a certified label contains two different points with finite `E`-distance. -/
theorem label_one (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ)
    {κ κ' : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)} (hf : ∀ l, Continuous (f l)) (hD : IsLocallyRegular D)
    (hE : IsLocallyRegular E) {z : Space d} {j : ℕ} (hc : LabelCertified ξ q κ κ' f D E L ⊤ z j)
    {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞)
    (h1 : ∃ t ∈ Icc a b, P t ∈ cbox z (2 * (2 : ℝ) ^ (-(j : ℝ)))) (h2 : ∃ t ∈ Icc a b, P t ∉ obox z (8 * (2 : ℝ) ^ (-(j : ℝ)))) :
    ∃ t ∈ Icc a b, ∃ t' ∈ Icc a b, P t ≠ P t' ∧ intDist E (cbox z (8 * (2 : ℝ) ^ (-(j : ℝ)))) (P t) (P t') < ∞ := by
  obtain ⟨Kc, -, h⟩ := connect_two hd hξ q L one_pos
  set s : PosReal := unitAt ξ κ f z j with hs
  set s' : PosReal := unitAt ξ κ' f z j with hs'
  set r : PosReal := twoPow (-(j : ℝ)) with hr
  obtain ⟨u, v, huv, harm, -⟩ := exists_labelArm hD hP hL s⁻¹ r z h1 h2
  obtain ⟨t, ht, t', ht', hφ, hφ', hle⟩ := h (labelEta f z j) (affMet s⁻¹ r z D) (affMet s'⁻¹ r z E) (continuous_labelEta hf z j)
    (affMet_isLocallyRegular hD s⁻¹ r z) (affMet_isLocallyRegular hE s'⁻¹ r z) hc _ (Or.inl rfl)
    _ _ u v u v harm harm 3 4 6 7 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  refine ⟨t, huv ht, t', huv ht', fun he => ?_, (intDist_anti E (image_shell r z) _ _).trans_lt ?_⟩
  · simp only [Function.comp_apply, he] at hφ hφ'
    linarith [hφ.2, hφ'.1]
  rw [affMet_intDist, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  have h5 := hle.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top harm.finite.lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top harm.finite.lt_top⟩)
  exact ENNReal.lt_top_of_mul_ne_top_right h5.ne (ENNReal.ofReal_pos.2 (s'⁻¹).2).ne'

end NonposCharge.Proofs.One
