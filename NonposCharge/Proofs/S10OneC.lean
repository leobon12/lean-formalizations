import NonposCharge.Proofs.S10OneA
import NonposCharge.Proofs.S10OneB
import NonposCharge.Proofs.S09CertLow

/-!
# Proposition 10.6 (`prop:onesided`), third part: one step

`GoodPair`: the properties of one outcome which are used. `step_forward`: a `D`-path and an `E`-path with the same starting point are connected for `E` at points which are close to it (Step 2 of the text).
`exists_finite_pair`: Step 1 of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.One
open NonposCharge.Proofs.Bind (intDist_anti cbox_trans cbox_symm)

variable {d : ℕ}

/-- The properties of an outcome: Corollary 10.3 with `ϑ = 1/32` and `R = J`, Corollary 10.4, and the assumption on `R_j = κ'_j/κ_j`. -/
structure GoodPair (ξ q : ℝ) (L : ℕ) (C₂ Rb : ℝ) (κ κ' : ℕ → PosReal) (f : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) : Prop where
  cont : ∀ l, Continuous (f l)
  regD : IsLocallyRegular D
  regE : IsLocallyRegular E
  low : ∀ V : Set (Space d), IsCompact V → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ x ∈ V, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
    ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ D (x, y) ∧ ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * l))) ≤ E (x, y)
  cert : ∀ᶠ J : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) J,
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j x) j} : ℝ) ≤ 1 / 32 * J
  ratio : ∃ᶠ J : ℕ in atTop, (J : ℝ) / 4 ≤ Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (κ' j : ℝ) / κ j ≤ Rb}

/-- `X(P(s),P(s')) ≤ |s-s'|` on `[0,a]`. -/
def IsUnit (X : ExtMetric (Space d)) (P : ℝ → Space d) (a : ℝ) : Prop :=
  ∀ s ∈ Icc 0 a, ∀ s' ∈ Icc 0 a, X (P s, P s') ≤ ENNReal.ofReal |s - s'|

theorem IsUnit.isCurve {X : ExtMetric (Space d)} {P : ℝ → Space d} {a s t : ℝ} (h : IsUnit X P a) (h1 : 0 ≤ s) (h2 : s ≤ t) (h3 : t ≤ a) :
    X.IsCurve P s t := ⟨h2, ((lip_iff.2 h).mono (Icc_subset_Icc h1 h3)).continuousOn⟩

theorem IsUnit.len_le {X : ExtMetric (Space d)} {P : ℝ → Space d} {a s t : ℝ} (h : IsUnit X P a) (h1 : 0 ≤ s) (h3 : t ≤ a) :
    X.len P s t ≤ ENNReal.ofReal (t - s) := len_le_of_lip ((lip_iff.2 h).mono (Icc_subset_Icc h1 h3))

theorem IsUnit.mono {X : ExtMetric (Space d)} {P : ℝ → Space d} {a a' : ℝ} (h : IsUnit X P a) (h' : a' ≤ a) : IsUnit X P a' :=
  fun s hs s' hs' => h s ⟨hs.1, hs.2.trans h'⟩ s' ⟨hs'.1, hs'.2.trans h'⟩

theorem label_near {j : ℕ} {x p : Space d} (h : p ∈ cbox x ((2 : ℝ) ^ (4 - ((j + 4 : ℕ) : ℝ)))) :
    p ∈ cbox (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) := fun i => by
  have k1 := h i; have k2 := centerAt_near' j x i
  have k3 := abs_sub_le (p i) (x i) (centerAt j x i)
  rw [show (4 : ℝ) - ((j + 4 : ℕ) : ℝ) = -(j : ℝ) by push_cast; ring] at k1
  linarith [tpos (-(j : ℝ))]

theorem label_far {j : ℕ} {x p : Space d} (h : p ∉ obox x ((2 : ℝ) ^ (4 - (j : ℝ)))) :
    p ∉ obox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) := fun hp => h fun i => by
  have k1 := hp i; have k2 := centerAt_near' j x i
  have k3 := abs_sub_le (p i) (centerAt j x i) (x i)
  rw [abs_sub_comm (centerAt j x i)] at k3
  rw [show (4 : ℝ) - (j : ℝ) = 4 + -(j : ℝ) by ring, Real.rpow_add (by norm_num), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
  linarith [tpos (-(j : ℝ))]

/-- For large `j` the shell of a label at a point of `C_N` is contained in `C_{N+1}`. -/
theorem label_sub {N : ℝ} {x : Space d} (hx : x ∈ cbox 0 N) {j : ℕ} (hj : 4 ≤ j) :
    cbox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ⊆ cbox 0 (N + 1) := fun p hp i => by
  have k1 := hp i; have k2 := centerAt_near' j x i; have k3 := hx i
  have k4 := abs_sub_le (p i) (centerAt j x i) ((0 : Space d) i)
  have k5 := abs_sub_le (centerAt j x i) (x i) ((0 : Space d) i)
  rw [abs_sub_comm (centerAt j x i) (x i)] at k5
  have k6 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -(j : ℝ) ≤ -4 by have : (4 : ℝ) ≤ j := by exact_mod_cast hj
                                                                                  linarith)).trans ?_
    rw [Real.rpow_neg (by norm_num)]; norm_num
  linarith

/-- Few ratios of the exit times of a unit path are large. -/
theorem few_ratios {X : ExtMetric (Space d)} {P : ℝ → Space d} {a₀ C₂ : ℝ} (hP : IsUnit X P a₀) (ha : a₀ ≤ 1) (hC₂ : 0 < C₂) {T : ℕ → ℝ} {J₁ J : ℕ}
    (hJ : 1 ≤ J) (hJ₁ : J₁ ≤ J) (hT : ∀ j, J₁ ≤ j → T j ∈ Ioc 0 a₀ ∧ P (T j) ∈ cbox (P 0) ((2 : ℝ) ^ (4 - (j : ℝ))) ∧
      P (T j) ∉ obox (P 0) ((2 : ℝ) ^ (4 - (j : ℝ))) ∧ ∀ j', j ≤ j' → T j' ≤ T j)
    (hlow : ∀ y, y ∉ obox (P 0) ((2 : ℝ) ^ (2 - ((2 * J + 2 : ℕ) : ℝ))) → ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * (2 * J + 2 : ℕ)))) ≤ X (P 0, y)) :
    (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (2 : ℝ) ^ (512 * C₂) * T (j + 4) < T j} : ℝ) ≤ 1 / 32 * J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨h1, -, h2, -⟩ := hT (2 * J + 4) (by omega)
  have h3 := hlow (P (T (2 * J + 4))) (by
    rwa [show (2 : ℝ) - ((2 * J + 2 : ℕ) : ℝ) = 4 - ((2 * J + 4 : ℕ) : ℝ) by push_cast; ring])
  have h4 := h3.trans (hP 0 ⟨le_rfl, h1.1.le.trans h1.2⟩ _ ⟨h1.1.le, h1.2⟩)
  rw [zero_sub, abs_neg, abs_of_pos h1.1, ENNReal.ofReal_le_ofReal_iff h1.1.le] at h4
  have h5 := ncard_ratio_le (T := T) (J := J) (m := 512 * C₂) (fun j hj => ⟨(hT j (hJ₁.trans hj)).1.1, (hT j (hJ₁.trans hj)).1.2.trans ha⟩)
    (fun j hj => (hT j (hJ₁.trans hj)).2.2.2) h4
  push_cast at h5
  have h6 : 0 < 512 * C₂ := by positivity
  refine le_of_mul_le_mul_right (h5.trans ?_) h6
  nlinarith

/-- **Step 2.** The constant `Kc` is that of `label_two` for `δ = 2^{-512 C₂}`. -/
theorem step_forward (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {C₂ : ℝ} (hC₂ : 0 < C₂) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {Rb : ℝ}, 0 < Rb → ∀ {κ κ' : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}, GoodPair ξ q L C₂ Rb κ κ' f D E →
    ∀ {N : ℝ} {Γ Q : ℝ → Space d} {a₀ e₀ : ℝ}, a₀ ≤ 1 → e₀ ≤ 1 → IsUnit D Γ a₀ → IsUnit E Q e₀ → Γ 0 = Q 0 → Γ 0 ∈ cbox 0 N →
    (∃ s ∈ Icc 0 a₀, Γ s ≠ Γ 0) → (∃ s ∈ Icc 0 e₀, Q s ≠ Q 0) →
    ∃ a ∈ Ioc 0 a₀, ∃ e ∈ Ioc 0 e₀, intDist E (cbox 0 (N + 1)) (Γ a) (Q e) ≤ ENNReal.ofReal (C₀ * Rb * a + e) := by
  set Θ : ℝ := (2 : ℝ) ^ (512 * C₂) with hΘ
  have hΘ0 : 0 < Θ := tpos _
  obtain ⟨Kc, hK, h⟩ := label_two hd hξ q L (inv_pos.2 hΘ0)
  refine ⟨Kc * Θ, by positivity, fun {Rb} hRb {κ κ' f D E} hG {N Γ Q a₀ e₀} ha₀ he₀ hΓ hQ h0 hx ⟨s₁, hs₁, hs₁'⟩ ⟨s₂, hs₂, hs₂'⟩ => ?_⟩
  obtain ⟨J₁, T, hT⟩ := exists_path_times (isCurve_continuousOn hG.regD (hΓ.isCurve le_rfl (hs₁.1.trans hs₁.2) le_rfl)) (by omega) hs₁ hs₁'
  obtain ⟨J₂, S, hS⟩ := exists_path_times (isCurve_continuousOn hG.regE (hQ.isCurve le_rfl (hs₂.1.trans hs₂.2) le_rfl)) (by omega) hs₂ hs₂'
  obtain ⟨l₀, hl₀⟩ := hG.low {Γ 0} isCompact_singleton
  obtain ⟨N', hN'⟩ := exists_nat_ge N
  -- the choice of `J`
  obtain ⟨J, hratio, hcert, hJ⟩ := (hG.ratio.and_eventually (hG.cert.and (eventually_ge_atTop (J₁ + J₂ + l₀ + N' + 4)))).exists
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hlow := hl₀ (2 * J + 2) (by omega) (Γ 0) rfl
  have b1 := few_ratios (J := J) hΓ ha₀ hC₂ (by omega) (by omega) hT fun y hy => (hlow y hy).1
  have b2 := few_ratios (J := J) hQ he₀ hC₂ (by omega) (by omega) hS fun y hy => by rw [← h0] at hy ⊢; exact (hlow y hy).2
  have b3 := hcert (Γ 0) fun i => (hx i).trans (hN'.trans (by exact_mod_cast (by omega : N' ≤ J)))
  -- the choice of `j`
  obtain ⟨j, hj1, hj2, hjR, hjT, hjS, hjc⟩ : ∃ j : ℕ, J ≤ j ∧ j ≤ 2 * J ∧ (κ' j : ℝ) / κ j ≤ Rb ∧ T j ≤ Θ * T (j + 4) ∧ S j ≤ Θ * S (j + 4) ∧
      LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j (Γ 0)) j := by
    by_contra! hcon
    set A := {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ (κ' j : ℝ) / κ j ≤ Rb}
    set B₁ := {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Θ * T (j + 4) < T j}
    set B₂ := {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ Θ * S (j + 4) < S j}
    set B₃ := {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j (Γ 0)) j}
    have hsub : A ⊆ B₁ ∪ B₂ ∪ B₃ := fun j ⟨h1, h2, h3⟩ => by
      by_cases k1 : T j ≤ Θ * T (j + 4)
      · by_cases k2 : S j ≤ Θ * S (j + 4)
        · exact Or.inr ⟨h1, h2, hcon j h1 h2 h3 k1 k2⟩
        · exact Or.inl (Or.inr ⟨h1, h2, not_le.1 k2⟩)
      · exact Or.inl (Or.inl ⟨h1, h2, not_le.1 k1⟩)
    have hfin : ∀ p : ℕ → Prop, {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ p j}.Finite := fun p =>
      (Set.finite_Icc J (2 * J)).subset fun j hj => ⟨hj.1, hj.2.1⟩
    have h1 : A.ncard ≤ B₁.ncard + B₂.ncard + B₃.ncard := (Set.ncard_le_ncard hsub (((hfin _).union (hfin _)).union (hfin _))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    have h2 : (A.ncard : ℝ) ≤ B₁.ncard + B₂.ncard + B₃.ncard := by exact_mod_cast h1
    linarith
  obtain ⟨t1, t2, t3, t4⟩ := hT j (by omega)
  obtain ⟨t1', t2', -, -⟩ := hT (j + 4) (by omega)
  obtain ⟨u1, u2, u3, u4⟩ := hS j (by omega)
  obtain ⟨u1', u2', -, -⟩ := hS (j + 4) (by omega)
  have t5 := t4 (j + 4) (by omega)
  have u5 := u4 (j + 4) (by omega)
  have hlT := hΓ.len_le t1'.1.le t1.2
  have hlS := hQ.len_le u1'.1.le u1.2
  rw [← h0] at u2' u3
  obtain ⟨a, ha, e, he, hle⟩ := h κ κ' f D E hG.cont hG.regD hG.regE (centerAt j (Γ 0)) j hjc Γ Q (T (j + 4)) (T j) (S (j + 4)) (S j)
    (hΓ.isCurve t1'.1.le t5 t1.2) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlT)
    (hQ.isCurve u1'.1.le u5 u1.2) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlS)
    ⟨_, left_mem_Icc.2 t5, label_near t2'⟩ ⟨_, right_mem_Icc.2 t5, label_far t3⟩
    ⟨_, left_mem_Icc.2 u5, label_near u2'⟩ ⟨_, right_mem_Icc.2 u5, label_far u3⟩
  have ha0 : 0 < a := t1'.1.trans_le ha.1
  have he0 : 0 < e := u1'.1.trans_le he.1
  refine ⟨a, ⟨ha0, ha.2.trans t1.2⟩, e, ⟨he0, he.2.trans u1.2⟩, (intDist_anti E (label_sub hx (by omega)) _ _).trans (hle.trans ?_)⟩
  rw [ENNReal.ofReal_add (by positivity) he0.le]
  have hR0 : 0 < (κ' j : ℝ) / κ j := div_pos (κ' j).2 (κ j).2
  refine add_le_add ((mul_le_mul' le_rfl hlT).trans ?_) ((mul_le_mul' le_rfl hlS).trans ?_)
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Kc * ((κ' j : ℝ) / κ j) * (T j - T (j + 4)) ≤ Kc * Rb * (Θ * a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hjR hK.le) (by nlinarith [mul_le_mul_of_nonneg_left ha.1 hΘ0.le, t1'.1]) (by linarith) (by positivity)
      _ = _ := by ring
  · rw [← ENNReal.ofReal_mul (inv_pos.2 hΘ0).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hΘ0]
    nlinarith [mul_le_mul_of_nonneg_left he.1 hΘ0.le, u1'.1]

/-- **Step 1.** A nonconstant `D`-path contains two different points with finite `E`-distance. -/
theorem exists_finite_pair (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} {L : ℕ} {C₂ Rb : ℝ} {κ κ' : ℕ → PosReal} {f : ℕ → Space d → ℝ}
    {D E : ExtMetric (Space d)} (hG : GoodPair ξ q L C₂ Rb κ κ' f D E) {N : ℝ} {Γ : ℝ → Space d} {a₀ : ℝ} (hΓ : IsUnit D Γ a₀)
    (hx : Γ 0 ∈ cbox 0 N) (h1 : ∃ s ∈ Icc 0 a₀, Γ s ≠ Γ 0) :
    ∃ t ∈ Icc 0 a₀, ∃ t' ∈ Icc 0 a₀, Γ t ≠ Γ t' ∧ intDist E (cbox 0 (N + 1)) (Γ t) (Γ t') < ∞ := by
  obtain ⟨s₁, hs₁, hs₁'⟩ := h1
  obtain ⟨J₁, T, hT⟩ := exists_path_times (isCurve_continuousOn hG.regD (hΓ.isCurve le_rfl (hs₁.1.trans hs₁.2) le_rfl)) (by omega) hs₁ hs₁'
  obtain ⟨N', hN'⟩ := exists_nat_ge N
  obtain ⟨J, hcert, hJ⟩ := (hG.cert.and (eventually_ge_atTop (J₁ + N' + 4))).exists
  have b3 := hcert (Γ 0) fun i => (hx i).trans (hN'.trans (by exact_mod_cast (by omega : N' ≤ J)))
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  obtain ⟨j, hj1, hjc⟩ : ∃ j : ℕ, J ≤ j ∧ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j (Γ 0)) j := by
    by_contra! hcon
    have h2 : {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ ¬ LabelCertified ξ q κ κ' f D E L ⊤ (centerAt j (Γ 0)) j} = (Finset.Icc J (2 * J) : Finset ℕ) := by
      ext j
      simp only [mem_ofPred_eq, Finset.coe_Icc, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hcon j h.1⟩⟩
    rw [h2, Set.ncard_coe_finset, Nat.card_Icc] at b3
    have h3 : (J : ℝ) ≤ ((2 * J + 1 - J : ℕ) : ℝ) := by exact_mod_cast (by omega : J ≤ 2 * J + 1 - J)
    linarith
  obtain ⟨t1, t2, t3, t4⟩ := hT j (by omega)
  obtain ⟨t1', t2', -, -⟩ := hT (j + 4) (by omega)
  have t5 := t4 (j + 4) (by omega)
  obtain ⟨t, ht, t', ht', hne, hlt⟩ := label_one hd hξ q L hG.cont hG.regD hG.regE hjc (hΓ.isCurve t1'.1.le t5 t1.2)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΓ.len_le t1'.1.le t1.2)) ⟨_, left_mem_Icc.2 t5, label_near t2'⟩ ⟨_, right_mem_Icc.2 t5, label_far t3⟩
  have hsub : Icc (T (j + 4)) (T j) ⊆ Icc 0 a₀ := Icc_subset_Icc t1'.1.le t1.2
  exact ⟨t, hsub ht, t', hsub ht', hne, (intDist_anti E (label_sub hx (by omega)) _ _).trans_lt hlt⟩

end NonposCharge.Proofs.One
