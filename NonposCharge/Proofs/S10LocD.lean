import NonposCharge.Proofs.S10LocA
import NonposCharge.Proofs.S11FinD
import NonposCharge.Proofs.S09Cert
import NonposCharge.Proofs.S09CorFix

/-!
# Theorem 10.1 (`thm:local`), fourth part: splicing at a certified label (Step 4 of the text)

`connect_arms_fin`: two arms across `{2 ≤ |x|_∞ ≤ 8}` in the coordinates of a certified label are connected at a cost of at most a constant times their lengths; the level `n` of the certificate is finite.
`label_join`: the same for a label `(z,j)` of a metric. `exists_cheap_label`: one of the certified labels at `y` has only a small part of the lengths. `join_paths`: the result for two paths.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Loc
open NonposCharge.Proofs.Bind (intDist_anti)

variable {d : ℕ}

theorem connect_arms_fin (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (n : ℕ∞), ((L + 20 : ℕ) : ℕ∞) ≤ n →
    ∀ (η : ℕ → Space d → ℝ) (X : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular X → Certified ξ q L n η X X →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), ShellArm X P a b → ShellArm X P' a' b' →
    ∃ s ∈ Icc a b, ∃ s' ∈ Icc a' b', intDist X (shell d 2 8) (P s) (P' s') ≤ ENNReal.ofReal Kc * (X.len P a b + X.len P' a' b') := by
  obtain ⟨C, hC, h⟩ := certificate_consequences hd hξ q
  obtain ⟨T, hT, hTc, hKT, hTA⟩ := exists_shellCover (by omega : 2 ≤ d) L
  set l := L + 20 with hl
  set B := (2 : ℝ) ^ ((L : ℝ) * l) * (2 : ℝ) ^ (C * L * l) with hB
  have hpow : ∀ x : ℝ, (0 : ℝ) < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  have hB0 : 0 < B := mul_pos (hpow _) (hpow _)
  set E := C * L ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (hpow _).le
  refine ⟨B + E, by positivity, fun n hn η X hη hX hc P P' a b a' b' hP hP' => ?_⟩
  have hlong : (2 : ℝ) ^ (5 - (l : ℝ)) ≤ 7 - 3 := (level_bounds L).1.trans (by norm_num)
  have hlev : ∀ {Q : ℝ → Space d} {u v : ℝ}, ShellArm X Q u v → ∃ x : ℝ → Space d, IsLevelPath X (supD 0) Q u v 3 7 x l := fun {Q u v} hQ => by
    obtain ⟨t₁, ht₁, h₁⟩ := hQ.lo
    obtain ⟨t₂, ht₂, h₂⟩ := hQ.hi
    exact exists_isLevelPath hX (supD_lip (by omega) 0) hQ.curve (fun t ht => shell_subset_annA (hQ.maps ht)) hQ.finite hlong ht₁ ht₂
      (h₁.trans (by norm_num)) (le_trans (by norm_num) h₂)
  obtain ⟨x, hx⟩ := hlev hP
  obtain ⟨x', hx'⟩ := hlev hP'
  have hin : ∀ {Q : ℝ → Space d} {u v : ℝ} {x : ℝ → Space d}, IsLevelPath X (supD 0) Q u v 3 7 x l → ∀ τ ∈ Icc (3 : ℝ) 7, x τ ∈ T :=
    fun hx τ hτ => by
      obtain ⟨s, -, h1, h2, -⟩ := hx.first τ hτ
      refine hKT ((mem_shell_S11Fin (by norm_num) (by norm_num)).2 ?_)
      rw [h2, h1]; exact hτ
  obtain ⟨-, hlen, hjoin⟩ := h L n η X X hη hX hX hc X (Or.inl rfl) l (by omega) hn (supD 0) P a b 3 7 x hx
  obtain ⟨τ, hτ, τ', hτ', hle⟩ := hjoin T hT hTc (hTA.trans shell_subset_annA) X (Or.inl rfl) (supD 0) P' a' b' 3 7 x' hx' (hin hx) (hin hx')
  obtain ⟨s, hs, -, h2, -⟩ := hx.first τ hτ
  obtain ⟨s', hs', -, h2', -⟩ := hx'.first τ' hτ'
  rw [h2, h2'] at hle
  refine ⟨s, hs, s', hs', (intDist_anti X hTA _ _).trans (hle.trans ?_)⟩
  have k1 : ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal B * X.len P a b := by
    calc ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal (B * ((7 - 3) * (2 : ℝ) ^ (-(C * L * l)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l)) = 1 := by
            rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
          rw [hB, show (2 : ℝ) ^ ((L : ℝ) * l) * (2 : ℝ) ^ (C * L * l) * ((7 - 3) * (2 : ℝ) ^ (-(C * L * l))) =
            (2 : ℝ) ^ ((L : ℝ) * l) * (7 - 3) * ((2 : ℝ) ^ (C * L * l) * (2 : ℝ) ^ (-(C * L * l))) by ring, h1, mul_one]
          linarith [hpow ((L : ℝ) * l)]
      _ = ENNReal.ofReal B * ENNReal.ofReal ((7 - 3) * (2 : ℝ) ^ (-(C * L * l))) := ENNReal.ofReal_mul hB0.le
      _ ≤ _ := mul_le_mul' le_rfl hlen
  have k2 : ∀ u : ℝ≥0∞, u / ENNReal.ofReal (7 - 3) ≤ u := fun u =>
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)))
  rw [ENNReal.ofReal_add hB0.le hE0, add_mul]
  exact add_le_add (k1.trans (mul_le_mul' le_rfl le_self_add)) (mul_le_mul' le_rfl (add_le_add (k2 _) (k2 _)))

/-- Two paths which cross the shell of a certified label. -/
theorem label_join (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (n : ℕ), L + 20 ≤ n →
    ∀ (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (X : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular X →
    ∀ (y : Space d) (j : ℕ), LabelCertified ξ q κ κ f X X L (n : ℕ∞) (centerAt j y) j →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ) (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) (hP' : X.IsCurve P' a' b') (hL' : X.len P' a' b' ≠ ∞),
      (∃ t ∈ Icc a b, P t ∈ cbox (centerAt j y) (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a b, P t ∉ obox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      (∃ t ∈ Icc a' b', P' t ∈ cbox (centerAt j y) (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a' b', P' t ∉ obox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist X (cbox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) (P t) (P' t') ≤
        ENNReal.ofReal Kc * (lenMeasure X P hP hL (ring j y) + lenMeasure X P' hP' hL' (ring j y)) := by
  obtain ⟨Kc, hK, h⟩ := connect_arms_fin hd hξ q L
  refine ⟨Kc, hK, fun n hn κ f X hf hX y j hc P P' a b a' b' hP hL hP' hL' h1 h2 h3 h4 => ?_⟩
  set z : Space d := centerAt j y with hz
  set c : PosReal := (unitAt ξ κ f z j)⁻¹ with hcdef
  set r : PosReal := twoPow (-(j : ℝ)) with hr
  have hη : ∀ l, Continuous (labelEta f z j l) := fun l =>
    ((hf (j + l)).comp (continuous_const.add (continuous_id.const_smul ((2 : ℝ) ^ (-(j : ℝ)))))).sub continuous_const
  obtain ⟨u, v, huv, harm, hlen⟩ := exists_shellArm hX hP hL c r z h1 h2
  obtain ⟨u', v', huv', harm', hlen'⟩ := exists_shellArm hX hP' hL' c r z h3 h4
  obtain ⟨s, hs, s', hs', hle⟩ := h (n : ℕ∞) (by exact_mod_cast hn) (labelEta f z j) (affMet c r z X) hη (affMet_isLocallyRegular hX c r z) hc
    _ _ u v u' v' harm harm'
  refine ⟨s, huv hs, s', huv' hs', ?_⟩
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
  rw [affMet_intDist, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  have himg : affE r z '' shell d 2 8 ⊆ cbox z (8 * (2 : ℝ) ^ (-(j : ℝ))) := by
    rintro _ ⟨x, hx, rfl⟩
    exact affE_mem_cbox.2 hx.1
  refine (intDist_anti X himg _ _).trans ?_
  have h5 : ENNReal.ofReal c * intDist X (affE r z '' shell d 2 8) (P s) (P' s') ≤
      ENNReal.ofReal c * (ENNReal.ofReal Kc * (lenMeasure X P hP hL (ring j y) + lenMeasure X P' hP' hL' (ring j y))) := by
    refine hle.trans ((mul_le_mul' le_rfl (add_le_add hlen hlen')).trans_eq ?_)
    rw [← mul_add, mul_left_comm]
    rfl
  exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 h5

/-- One of the certified labels has at most the part `12 L_*/J` of the measure. -/
theorem exists_cheap_label (ν : Measure (Space d)) (y : Space d) {Lc J : ℕ} (hLc : 1 ≤ Lc) (hJ : 2 * Lc ≤ J) {G : ℕ → Prop}
    (h : (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Lc ∣ j ∧ ¬ G j} : ℝ) ≤ 1 / (4 * Lc) * J) :
    ∃ j : ℕ, J ≤ j ∧ j ≤ 2 * J ∧ G j ∧ ν (ring j y) ≤ ENNReal.ofReal (12 * Lc / J) * ν univ := by
  classical
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hL0 : (0 : ℝ) < Lc := by exact_mod_cast hLc
  obtain ⟨a, N, hJa, hN, -, hle, -⟩ := Cor.levels_ap hLc hJ
  set A := (Finset.range N).image fun i => Lc * a + i * Lc with hA
  have hAc : A.card = N := by
    rw [hA, Finset.card_image_of_injective _ fun i i' hii => Nat.eq_of_mul_eq_mul_right hLc (Nat.add_left_cancel hii), Finset.card_range]
  have hAm : ∀ j ∈ A, J ≤ j ∧ j ≤ 2 * J ∧ Lc ∣ j := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨hJa.trans (Nat.le_add_right _ _), hle i (Finset.mem_range.1 hi), dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)⟩
  set F := A.filter G with hF
  have hbad : ((A.filter fun j => ¬ G j).card : ℝ) ≤ 1 / (4 * Lc) * J := by
    refine le_trans ?_ h
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun j hj => ?_) ((Set.finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩))
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    exact ⟨(hAm j h1).1, (hAm j h1).2.1, (hAm j h1).2.2, h2⟩
  have hsplit : (F.card : ℝ) + (A.filter fun j => ¬ G j).card = N := by
    rw [← hAc]; exact_mod_cast Finset.card_filter_add_card_filter_not G
  have hN' : (J : ℝ) ≤ 2 * Lc * N := by exact_mod_cast hN
  have hFc : (J : ℝ) / (4 * Lc) ≤ F.card := by
    have h1 : (J : ℝ) / (2 * Lc) ≤ N := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (J : ℝ) / (2 * Lc) = 1 / (4 * Lc) * J + J / (4 * Lc) := by field_simp; ring
    linarith
  have hne : F.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hFc
    exact_mod_cast this
  by_contra! hcon
  have h1 : ∑ _j ∈ F, ENNReal.ofReal (12 * Lc / J) * ν univ < ∑ j ∈ F, ν (ring j y) :=
    ENNReal.sum_lt_sum_of_nonempty hne fun j hj => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      exact hcon j (hAm j h2).1 (hAm j h2).2.1 h3
  refine absurd (h1.trans_le (sum_measure_ring_le ν F y)) (not_lt.2 ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (3 : ℝ) = J / (4 * Lc) * (12 * Lc / J) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hFc (by positivity)

/-- Step 4 for two paths which come close to `y` and leave a neighborhood of `y`. -/
theorem join_paths (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {Lc : ℕ} (hLc : 1 ≤ Lc) : ∃ Kc : ℝ, 0 ≤ Kc ∧
    ∀ (J : ℕ), 2 * Lc ≤ J → ∀ (m : ℕ), 2 * J + L + 20 ≤ m →
    ∀ (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (X : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular X → ∀ (y : Space d),
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Lc ∣ j ∧ ¬ LabelCertified ξ q κ κ f X X L ((m - j : ℕ) : ℕ∞) (centerAt j y) j} : ℝ) ≤ 1 / (4 * Lc) * J →
    ∀ r : ℝ, 9 * (2 : ℝ) ^ (-(J : ℝ)) ≤ r →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), X.IsCurve P a b → X.len P a b ≠ ∞ → X.IsCurve P' a' b' → X.len P' a' b' ≠ ∞ →
      (∃ t ∈ Icc a b, P t ∈ cbox y ((2 : ℝ) ^ (-(2 * J : ℝ)))) → (∃ t ∈ Icc a b, P t ∉ obox y r) →
      (∃ t ∈ Icc a' b', P' t ∈ cbox y ((2 : ℝ) ^ (-(2 * J : ℝ)))) → (∃ t ∈ Icc a' b', P' t ∉ obox y r) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist X (cbox y r) (P t) (P' t') ≤
        ENNReal.ofReal (Kc * (12 * Lc / J)) * (X.len P a b + X.len P' a' b') := by
  obtain ⟨Kc, hK, h⟩ := label_join hd hξ q L
  refine ⟨Kc, hK, fun J hJ m hm κ f X hf hX y hcount r hr P P' a b a' b' hP hL hP' hL' h1 h2 h3 h4 => ?_⟩
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_cheap_label (lenMeasure X P hP hL + lenMeasure X P' hP' hL') y hLc hJ hcount
  have hj1' : (J : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ 2 * J := by exact_mod_cast hj2
  have e1 : (2 : ℝ) ^ (-(2 * J : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(J : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e3 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have near : ∀ p : Space d, p ∈ cbox y ((2 : ℝ) ^ (-(2 * J : ℝ))) → p ∈ cbox (centerAt j y) (2 * (2 : ℝ) ^ (-(j : ℝ))) := fun p hp i => by
    have k1 := hp i; have k2 := centerAt_near' j y i
    have k3 := abs_sub_le (p i) (y i) (centerAt j y i)
    linarith
  have far : ∀ p : Space d, p ∉ obox y r → p ∉ obox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ))) := fun p hp hp' => hp fun i => by
    have k1 := hp' i; have k2 := centerAt_near' j y i
    have k3 := abs_sub_le (p i) (centerAt j y i) (y i)
    rw [abs_sub_comm (centerAt j y i)] at k3
    linarith
  obtain ⟨t, ht, t', ht', hle⟩ := h (m - j) (by omega) κ f X hf hX y j hj3 P P' a b a' b' hP hL hP' hL'
    (h1.imp fun t ht => ⟨ht.1, near _ ht.2⟩) (h2.imp fun t ht => ⟨ht.1, far _ ht.2⟩)
    (h3.imp fun t ht => ⟨ht.1, near _ ht.2⟩) (h4.imp fun t ht => ⟨ht.1, far _ ht.2⟩)
  have hsub : cbox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ))) ⊆ cbox y r := fun p hp i => by
    have k1 := hp i; have k2 := centerAt_near' j y i
    have k3 := abs_sub_le (p i) (centerAt j y i) (y i)
    rw [abs_sub_comm (centerAt j y i)] at k3
    linarith
  refine ⟨t, ht, t', ht', (intDist_anti X hsub _ _).trans (hle.trans ?_)⟩
  rw [Measure.add_apply, Measure.add_apply, lenMeasure_univ hX, lenMeasure_univ hX] at hj4
  rw [ENNReal.ofReal_mul hK, mul_assoc]
  exact mul_le_mul' le_rfl hj4

end NonposCharge.Proofs.S10Loc
