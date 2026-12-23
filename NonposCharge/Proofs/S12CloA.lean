import NonposCharge.Proofs.S10OneA
import NonposCharge.Proofs.S10LocD

/-!
# Lemma 12.2 (`lem:close`), first part: joining a `D`-path and an `E`-path near a point

`label_join₂`, `join_paths₂`: the lemmas `label_join`, `join_paths` of Section 10.1 for a certificate of a pair `(D,E)`, a `D`-path and an `E`-path, and the `E`-distance (Step 3 of the text).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo12
open NonposCharge.Proofs.Bind (intDist_anti)
open S10Loc NonposCharge.Proofs.One

variable {d : ℕ}

/-- A `D`-path and an `E`-path which cross the shell of a certified label of `(D,E)`; only the lengths in the shell count. -/
theorem label_join₂ (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ Kc : ℝ, 0 < Kc ∧
    ∀ (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular D →
    IsLocallyRegular E → ∀ (y : Space d) (j : ℕ), LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j y) j → ((κ' j : ℝ) / κ j) ≤ 2 →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hP' : E.IsCurve P' a' b') (hL' : E.len P' a' b' ≠ ∞),
      (∃ t ∈ Icc a b, P t ∈ cbox (centerAt j y) (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a b, P t ∉ obox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      (∃ t ∈ Icc a' b', P' t ∈ cbox (centerAt j y) (2 * (2 : ℝ) ^ (-(j : ℝ)))) → (∃ t ∈ Icc a' b', P' t ∉ obox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist E (cbox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ)))) (P t) (P' t') ≤
        ENNReal.ofReal Kc * (lenMeasure D P hP hL (ring j y) + lenMeasure E P' hP' hL' (ring j y)) := by
  obtain ⟨K₀, hK, h⟩ := connect_two hd hξ q L one_pos
  refine ⟨K₀ * 2 + 1, by positivity, fun κ κ' f D E hf hD hE y j hc hκ P P' a b a' b' hP hL hP' hL' h1 h2 h3 h4 => ?_⟩
  set z : Space d := centerAt j y with hz
  set s : PosReal := unitAt ξ κ f z j with hs
  set s' : PosReal := unitAt ξ κ' f z j with hs'
  set r : PosReal := twoPow (-(j : ℝ)) with hr
  obtain ⟨u, v, huv, harm, hlen⟩ := exists_shellArm hD hP hL s⁻¹ r z h1 h2
  obtain ⟨u', v', huv', harm', hlen'⟩ := exists_shellArm hE hP' hL' s'⁻¹ r z h3 h4
  obtain ⟨t, ht, t', ht', -, -, hle⟩ := h (labelEta f z j) (affMet s⁻¹ r z D) (affMet s'⁻¹ r z E) (continuous_labelEta hf z j)
    (affMet_isLocallyRegular hD s⁻¹ r z) (affMet_isLocallyRegular hE s'⁻¹ r z) hc _ (Or.inr rfl)
    _ _ u v u' v' harm harm' 3 7 3 7 le_rfl (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
  refine ⟨t, huv ht, t', huv' ht', (intDist_anti E (image_shell r z) _ _).trans ?_⟩
  rw [affMet_intDist, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle
  have hs0 : ENNReal.ofReal (s'⁻¹ : PosReal) ≠ 0 := (ENNReal.ofReal_pos.2 (s'⁻¹).2).ne'
  have e1 : K₀ * ((s⁻¹ : PosReal) : ℝ) = ((s'⁻¹ : PosReal) : ℝ) * (K₀ * ((κ' j : ℝ) / κ j)) := by
    have k1 := (κ j).2.ne'; have k2 := (κ' j).2.ne'
    have k3 := (twoPow (-(j : ℝ))).2.ne'; have k4 := (expPos (ξ * f j z)).2.ne'
    rw [hs, hs', Positive.coe_inv, Positive.coe_inv]
    simp only [unitAt, Positive.val_mul]
    field_simp
  refine (ENNReal.mul_le_mul_iff_right hs0 ENNReal.ofReal_ne_top).1 (hle.trans
    ((add_le_add (mul_le_mul' le_rfl hlen) (mul_le_mul' le_rfl hlen')).trans ?_))
  change ENNReal.ofReal K₀ * (ENNReal.ofReal (s⁻¹ : PosReal) * lenMeasure D P hP hL (ring j y)) +
    ENNReal.ofReal 1 * (ENNReal.ofReal (s'⁻¹ : PosReal) * lenMeasure E P' hP' hL' (ring j y)) ≤ _
  rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le, e1, ENNReal.ofReal_mul (s'⁻¹).2.le, mul_assoc, ENNReal.ofReal_one, one_mul, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  rw [mul_add]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (le_mul_of_one_le_left' ?_)
  · nlinarith
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Step 3 for a `D`-path and an `E`-path which come close to `y` and leave a neighborhood of `y`. -/
theorem join_paths₂ (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ Kc : ℝ, 0 < Kc ∧
    ∀ (J : ℕ), 2 ≤ J →
    ∀ (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (f l)) → IsLocallyRegular D → IsLocallyRegular E →
    (∀ j, J ≤ j → j ≤ 2 * J → (κ' j : ℝ) / κ j ≤ 2) → ∀ (y : Space d),
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j y) j} : ℝ) ≤ 1 / 4 * J →
    ∀ r : ℝ, 9 * (2 : ℝ) ^ (-(J : ℝ)) ≤ r →
    ∀ (P P' : ℝ → Space d) (a b a' b' : ℝ), D.IsCurve P a b → D.len P a b ≠ ∞ → E.IsCurve P' a' b' → E.len P' a' b' ≠ ∞ →
      (∃ t ∈ Icc a b, P t ∈ cbox y ((2 : ℝ) ^ (-(2 * J : ℝ)))) → (∃ t ∈ Icc a b, P t ∉ obox y r) →
      (∃ t ∈ Icc a' b', P' t ∈ cbox y ((2 : ℝ) ^ (-(2 * J : ℝ)))) → (∃ t ∈ Icc a' b', P' t ∉ obox y r) →
      ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', intDist E (cbox y r) (P t) (P' t') ≤
        ENNReal.ofReal (Kc * (12 / J)) * (D.len P a b + E.len P' a' b') := by
  obtain ⟨Kc, hK, h⟩ := label_join₂ hd hξ q L
  refine ⟨Kc, hK, fun J hJ κ κ' f D E hf hD hE hκ y hcount r hr P P' a b a' b' hP hL hP' hL' h1 h2 h3 h4 => ?_⟩
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := exists_cheap_label (lenMeasure D P hP hL + lenMeasure E P' hP' hL') y (Lc := 1) (J := J) le_rfl (by omega)
    (G := fun j => LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j y) j) (by simpa using hcount)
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
  obtain ⟨t, ht, t', ht', hle⟩ := h κ κ' f D E hf hD hE y j hj3 (hκ j hj1 hj2) P P' a b a' b' hP hL hP' hL'
    (h1.imp fun t ht => ⟨ht.1, near _ ht.2⟩) (h2.imp fun t ht => ⟨ht.1, far _ ht.2⟩)
    (h3.imp fun t ht => ⟨ht.1, near _ ht.2⟩) (h4.imp fun t ht => ⟨ht.1, far _ ht.2⟩)
  have hsub : cbox (centerAt j y) (8 * (2 : ℝ) ^ (-(j : ℝ))) ⊆ cbox y r := fun p hp i => by
    have k1 := hp i; have k2 := centerAt_near' j y i
    have k3 := abs_sub_le (p i) (centerAt j y i) (y i)
    rw [abs_sub_comm (centerAt j y i)] at k3
    linarith
  refine ⟨t, ht, t', ht', (intDist_anti E hsub _ _).trans (hle.trans ?_)⟩
  rw [Measure.add_apply, Measure.add_apply, lenMeasure_univ hD, lenMeasure_univ hE] at hj4
  rw [ENNReal.ofReal_mul hK.le, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  simpa using hj4

end NonposCharge.Proofs.Clo12
