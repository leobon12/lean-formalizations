import NonposCharge.Proofs.S09CertA

/-!
# Lemma 9.7 (`lem:certcons`), second part: parts (a), (b) and the choice of levels for (c)

`certConst d` is the constant of (a). The parts (b) and (c) follow from (a) as in the text; in (c) the average is replaced by twice
the average, so that no measurability is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

theorem uFun_pos (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (x : Space d) : 0 < uFun ξ q η l x :=
  mul_pos (tpos _) (Real.exp_pos _)

/-- `Σ_k 2^{-k/40}`. -/
def geoS : ℝ := (1 - (2 : ℝ) ^ (-(1 / 40) : ℝ))⁻¹

theorem ratio_lt_one : (2 : ℝ) ^ (-(1 / 40) : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem one_le_geoS : 1 ≤ geoS :=
  (one_le_inv₀ (by linarith [ratio_lt_one])).2 (by linarith [tpos (-(1 / 40) : ℝ)])

/-- The constant of Lemma 9.7(a). -/
def certConst (d : ℕ) : ℝ := 17 ^ d * geoS

theorem pow_le_certConst (d : ℕ) : (17 : ℝ) ^ d ≤ certConst d := le_mul_of_one_le_right (by positivity) one_le_geoS

theorem one_le_certConst (d : ℕ) : 1 ≤ certConst d := (one_le_pow₀ (by norm_num)).trans (pow_le_certConst d)

/-- The terms of `g_ℓ` are `2^{3k/40} u_k`. -/
theorem gFun_eq (ξ q : ℝ) (η : ℕ → Space d → ℝ) (n : ℕ∞) (i : ℕ) (x : Space d) :
    gFun ξ q η n i x = ∑' k : ℕ, if i ≤ k ∧ (k : ℕ∞) ≤ n then
      ENNReal.ofReal ((2 : ℝ) ^ ((3 / 40 : ℝ) * k)) * ENNReal.ofReal (uFun ξ q η k x) else 0 := by
  refine tsum_congr fun k => ?_
  split_ifs
  · rw [← ENNReal.ofReal_mul (tpos _).le, uFun, ← mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 4; ring
  · rfl

section
variable {ξ q : ℝ} {L : ℕ} {n : ℕ∞} {η : ℕ → Space d → ℝ} {D E X : ExtMetric (Space d)}
  {φ : Space d → ℝ} {P : ℝ → Space d} {a b α β : ℝ} {x : ℝ → Space d} {l : ℕ}

theorem exists_u_majorant (hX : IsLocallyRegular X) (hc : Certified ξ q L n η D E) (hDE : X = D ∨ X = E) (hl : L ≤ l)
    (h : IsLevelPath X φ P a b α β x l) {i : ℕ} (hi : l ≤ i) (hin : (i : ℕ∞) ≤ n) {I₀ : Set ℝ} (hI : I₀ ⊆ Icc α β)
    {V : Set (Space d)} (hV : MeasurableSet V) (hIV : ∀ τ ∈ I₀, cbox (x τ) ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ V) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ τ ∈ I₀, ENNReal.ofReal (uFun ξ q η i (x τ)) ≤ G τ) ∧
      ∫⁻ τ, G τ ≤ ENNReal.ofReal (17 ^ d * L * (2 : ℝ) ^ (-(i : ℝ))) * lenIn X P h.curve h.finite V := by
  have hL : (0 : ℝ) < L := by exact_mod_cast hc.one_le
  have e4 : (2 : ℝ) ^ (2 - (i : ℝ)) = 4 * (2 : ℝ) ^ (-(i : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]; norm_num
  have e32 : 32 * (2 : ℝ) ^ (-(i : ℝ)) ≤ β - α := by
    refine le_trans ?_ h.long
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), show ((2 : ℝ) ^ (5 : ℝ)) = 32 by norm_num]
    gcongr
    norm_num
  obtain ⟨G, hG, h1, h2⟩ := exists_level_majorant hX h (tpos (-(i : ℝ))) e32
    (w := fun p => ENNReal.ofReal ((L : ℝ)⁻¹ * uFun ξ q η i p))
    (fun p hp y hy hout => hc.lower i (hl.trans hi) hin X hDE p hp y hy (by rwa [e4])) hI hV
    (fun τ hτ => by rw [← e4]; exact hIV τ hτ)
  refine ⟨fun τ => ENNReal.ofReal L * G τ, hG.const_mul _, fun τ hτ => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (h1 τ hτ))
    rw [← ENNReal.ofReal_mul hL.le, mul_inv_cancel_left₀ hL.ne']
  · rw [lintegral_const_mul _ hG]
    refine (mul_le_mul' le_rfl h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      show ENNReal.ofReal 17 = 17 by norm_num]
    ring

theorem level_u (hX : IsLocallyRegular X) (hc : Certified ξ q L n η D E) (hDE : X = D ∨ X = E) (hl : L ≤ l)
    (h : IsLevelPath X φ P a b α β x l) {i : ℕ} (hi : l ≤ i) (hin : (i : ℕ∞) ≤ n) {I₀ : Set ℝ} (hI₀ : MeasurableSet I₀)
    (hI : I₀ ⊆ Icc α β) {V : Set (Space d)} (hV : MeasurableSet V)
    (hIV : ∀ τ ∈ I₀, cbox (x τ) ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ V) :
    ∫⁻ τ in I₀, ENNReal.ofReal (uFun ξ q η i (x τ)) ≤
      ENNReal.ofReal (certConst d * L * (2 : ℝ) ^ (-(i : ℝ))) * lenIn X P h.curve h.finite V := by
  obtain ⟨G, -, h1, h2⟩ := exists_u_majorant hX hc hDE hl h hi hin hI hV hIV
  refine ((setLIntegral_mono' hI₀ h1).trans (setLIntegral_le_lintegral _ _)).trans (h2.trans ?_)
  gcongr
  exact pow_le_certConst d

theorem tsum_geo_le (c : ℝ) (hc : 0 ≤ c) (i : ℕ) :
    ∑' k : ℕ, (if i ≤ k ∧ (k : ℕ∞) ≤ n then
      ENNReal.ofReal ((2 : ℝ) ^ ((3 / 40 : ℝ) * k)) * ENNReal.ofReal (c * (2 : ℝ) ^ (-(k : ℝ))) else 0) ≤
      ENNReal.ofReal (c * geoS * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) := by
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 40) : ℝ) with hρ
  have hs : HasSum (fun k : ℕ => c * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * ρ ^ k) (c * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * geoS) :=
    (hasSum_geometric_of_lt_one (tpos _).le ratio_lt_one).mul_left _
  have hnn : ∀ k : ℕ, 0 ≤ c * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * ρ ^ k := fun k => by positivity
  rw [show c * geoS * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) = c * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * geoS by ring, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  refine ENNReal.tsum_le_tsum fun k => ?_
  split_ifs with hk
  · rw [← ENNReal.ofReal_mul (tpos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hik : (i : ℝ) ≤ k := by exact_mod_cast hk.1
    have e1 : ρ ^ k = (2 : ℝ) ^ (-(1 / 40 : ℝ) * k) := by rw [hρ, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have e2 : (2 : ℝ) ^ ((3 / 40 : ℝ) * k) * (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * ρ ^ k := by
      rw [e1, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) ^ ((3 / 40 : ℝ) * k) * (c * (2 : ℝ) ^ (-(k : ℝ)))
        = c * ((2 : ℝ) ^ ((3 / 40 : ℝ) * k) * (2 : ℝ) ^ (-(k : ℝ))) := by ring
      _ ≤ c * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * ρ ^ k) := mul_le_mul_of_nonneg_left e2 hc
      _ = _ := by ring
  · exact zero_le

theorem level_g (hX : IsLocallyRegular X) (hc : Certified ξ q L n η D E) (hDE : X = D ∨ X = E) (hl : L ≤ l)
    (h : IsLevelPath X φ P a b α β x l) {i : ℕ} (hi : l ≤ i) {I₀ : Set ℝ} (hI₀ : MeasurableSet I₀)
    (hI : I₀ ⊆ Icc α β) {V : Set (Space d)} (hV : MeasurableSet V)
    (hIV : ∀ τ ∈ I₀, cbox (x τ) ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ V) :
    ∫⁻ τ in I₀, gFun ξ q η n i (x τ) ≤
      ENNReal.ofReal (certConst d * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * lenIn X P h.curve h.finite V := by
  classical
  have key : ∀ k : ℕ, ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (i ≤ k ∧ (k : ℕ∞) ≤ n →
      (∀ τ ∈ I₀, ENNReal.ofReal (uFun ξ q η k (x τ)) ≤ G τ) ∧
      ∫⁻ τ, G τ ≤ ENNReal.ofReal (17 ^ d * L * (2 : ℝ) ^ (-(k : ℝ))) * lenIn X P h.curve h.finite V) := fun k => by
    by_cases hk : i ≤ k ∧ (k : ℕ∞) ≤ n
    · obtain ⟨G, h1, h2, h3⟩ := exists_u_majorant hX hc hDE hl h (hi.trans hk.1) hk.2 hI hV fun τ hτ y hy =>
        hIV τ hτ fun j => (hy j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by have : (i : ℝ) ≤ k := by exact_mod_cast hk.1
              linarith))
      exact ⟨G, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨fun _ => 0, measurable_const, fun h' => absurd h' hk⟩
  choose G hGm hG using key
  set c : ℕ → ℝ≥0∞ := fun k => if i ≤ k ∧ (k : ℕ∞) ≤ n then ENNReal.ofReal ((2 : ℝ) ^ ((3 / 40 : ℝ) * k)) else 0 with hcdef
  have hle : ∀ τ ∈ I₀, gFun ξ q η n i (x τ) ≤ ∑' k, c k * G k τ := fun τ hτ => by
    rw [gFun_eq]
    refine ENNReal.tsum_le_tsum fun k => ?_
    simp only [hcdef]
    split_ifs with hk
    · exact mul_le_mul' le_rfl ((hG k hk).1 τ hτ)
    · exact zero_le
  refine ((setLIntegral_mono' hI₀ hle).trans (setLIntegral_le_lintegral _ _)).trans ?_
  rw [lintegral_tsum fun k => ((hGm k).const_mul _).aemeasurable]
  calc ∑' k, ∫⁻ τ, c k * G k τ
      ≤ ∑' k : ℕ, (if i ≤ k ∧ (k : ℕ∞) ≤ n then ENNReal.ofReal ((2 : ℝ) ^ ((3 / 40 : ℝ) * k)) *
          ENNReal.ofReal (17 ^ d * L * (2 : ℝ) ^ (-(k : ℝ))) else 0) * lenIn X P h.curve h.finite V := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [lintegral_const_mul _ (hGm k)]
        simp only [hcdef]
        split_ifs with hk
        · rw [mul_assoc]; exact mul_le_mul' le_rfl (hG k hk).2
        · simp
    _ ≤ ENNReal.ofReal (17 ^ d * L * geoS * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * lenIn X P h.curve h.finite V := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' (tsum_geo_le _ (by positivity) i) le_rfl
    _ = _ := by rw [certConst]; congr 3; ring

theorem lenIn_univ (hX : IsLocallyRegular X) (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) :
    lenIn X P hP hL univ = X.len P a b := by
  rw [lenIn_eq hX hP hL MeasurableSet.univ, lenMeasure_univ hX]

/-- (C1) gives a lower bound for `u_ℓ`. -/
theorem uFun_lower (hξ : 0 < ξ) (hc : Certified ξ q L n η D E) (hl : L ≤ l) {p : Space d} (hp : p ∈ annA) :
    (2 : ℝ) ^ (-((|ξ * q| + 1 + 2 * ξ) * L * l)) ≤ uFun ξ q η l p := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hc.one_le
  have hη := (abs_le.1 (hc.bound l hl p hp)).1
  have hlog := Real.log_two_gt_d9
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h1 : (2 : ℝ) ^ (-(2 * ξ * L * l)) ≤ Real.exp (ξ * η l p) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have h2 : ξ * (-(L * l)) ≤ ξ * η l p := mul_le_mul_of_nonneg_left hη hξ.le
    have h3 : 0 ≤ ξ * L * l := by positivity
    nlinarith
  have h2 : (2 : ℝ) ^ (-((|ξ * q| + 1) * L * l)) ≤ (2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h3 : (|ξ * q| + 1) * l ≤ (|ξ * q| + 1) * L * l := by
      have : 0 ≤ (|ξ * q| + 1) * l := by positivity
      nlinarith
    have h4 : (ξ * q + 1 / 40) * l ≤ (|ξ * q| + 1) * l := by
      gcongr
      · exact le_abs_self _
      · norm_num
    linarith
  calc (2 : ℝ) ^ (-((|ξ * q| + 1 + 2 * ξ) * L * l))
      = (2 : ℝ) ^ (-((|ξ * q| + 1) * L * l)) * (2 : ℝ) ^ (-(2 * ξ * L * l)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ _ := mul_le_mul h2 h1 (tpos _).le (tpos _).le

/-- **Lemma 9.7(b)**. -/
theorem level_len (hξ : 0 < ξ) (hX : IsLocallyRegular X) (hc : Certified ξ q L n η D E) (hDE : X = D ∨ X = E) (hl : L ≤ l)
    (hln : (l : ℕ∞) ≤ n) (h : IsLevelPath X φ P a b α β x l) {C : ℝ} (hC : 2 * certConst d + (|ξ * q| + 1 + 2 * ξ) ≤ C) :
    ENNReal.ofReal ((β - α) * (2 : ℝ) ^ (-(C * L * l))) ≤ X.len P a b := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hc.one_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hc.one_le.trans hl
  have hba : 0 < β - α := (tpos _).trans_le h.long
  have hC1 := one_le_certConst d
  set C₂ := |ξ * q| + 1 + 2 * ξ with hC₂
  have h1 := level_u hX hc hDE hl h le_rfl hln measurableSet_Icc subset_rfl MeasurableSet.univ fun _ _ => subset_univ _
  rw [lenIn_univ hX] at h1
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-(C₂ * L * l))) * ENNReal.ofReal (β - α) ≤
      ∫⁻ τ in Icc α β, ENNReal.ofReal (uFun ξ q η l (x τ)) := by
    rw [← Real.volume_Icc, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨t, ht, -, hxt, -⟩ := h.first τ hτ
    exact uFun_lower hξ hc hl (hxt ▸ h.mem ht)
  have h3 := h2.trans h1
  rw [← ENNReal.ofReal_toReal h.finite] at h3 ⊢
  rw [← ENNReal.ofReal_mul (tpos _).le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  refine ENNReal.ofReal_le_ofReal ?_
  set m := (X.len P a b).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have h4 : certConst d * L * (2 : ℝ) ^ (-(l : ℝ)) ≤ (2 : ℝ) ^ (2 * certConst d * L * l) := by
    have h5 : certConst d * L * (2 : ℝ) ^ (-(l : ℝ)) ≤ certConst d * L * l := by
      have : (2 : ℝ) ^ (-(l : ℝ)) ≤ l := (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)).trans hl1
      gcongr
    refine h5.trans ?_
    have hy : 0 ≤ certConst d * L * l := by positivity
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hlog := Real.log_two_gt_d9
    nlinarith
  calc (β - α) * (2 : ℝ) ^ (-(C * L * l))
      ≤ (β - α) * (2 : ℝ) ^ (-(C₂ * L * l) + -(2 * certConst d * L * l)) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hba.le
        have : (2 * certConst d + C₂) * (L * l) ≤ C * (L * l) := by gcongr
        linarith
    _ = (2 : ℝ) ^ (-(C₂ * L * l)) * (β - α) * (2 : ℝ) ^ (-(2 * certConst d * L * l)) := by
        rw [Real.rpow_add (by norm_num)]; ring
    _ ≤ (2 : ℝ) ^ (2 * certConst d * L * l) * m * (2 : ℝ) ^ (-(2 * certConst d * L * l)) := by
        refine mul_le_mul_of_nonneg_right (h3.trans ?_) (tpos _).le
        exact mul_le_mul_of_nonneg_right h4 hm0
    _ = m := by
        rw [Real.rpow_neg (by norm_num)]
        field_simp

/-- A level at which `g_ℓ(x(τ))` is at most twice its average. -/
theorem exists_level_g_le (hξ : 0 < ξ) (hX : IsLocallyRegular X) (hc : Certified ξ q L n η D E) (hDE : X = D ∨ X = E)
    (hl : L ≤ l) (hln : (l : ℕ∞) ≤ n) (h : IsLevelPath X φ P a b α β x l) :
    ∃ τ ∈ Icc α β, gFun ξ q η n l (x τ) ≤
      ENNReal.ofReal (2 * certConst d * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * (X.len P a b / ENNReal.ofReal (β - α)) := by
  by_contra! hcon
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hc.one_le
  have hba : 0 < β - α := (tpos _).trans_le h.long
  have hC1 := one_le_certConst d
  have h0 : X.len P a b ≠ 0 := fun h0 => by
    have h1 := level_len hξ hX hc hDE hl hln h le_rfl
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    exact absurd h1 (not_le.2 (mul_pos hba (tpos _)))
  have h1 := level_g hX hc hDE hl h le_rfl measurableSet_Icc subset_rfl MeasurableSet.univ fun _ _ => subset_univ _
  rw [lenIn_univ hX] at h1
  set c := certConst d * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) with hcdef
  have hcpos : 0 < c := by have := tpos (-(9 / 10 : ℝ) * l); positivity
  have h2 : ENNReal.ofReal (2 * certConst d * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) *
      (X.len P a b / ENNReal.ofReal (β - α)) * ENNReal.ofReal (β - α) ≤ ∫⁻ τ in Icc α β, gFun ξ q η n l (x τ) := by
    refine (le_of_eq ?_).trans (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (2 * certConst d * L *
      (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * (X.len P a b / ENNReal.ofReal (β - α))) measurableSet_Icc fun τ hτ => (hcon τ hτ).le)
    rw [setLIntegral_const, Real.volume_Icc]
  have h3 := h2.trans h1
  rw [mul_assoc, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hba).ne' ENNReal.ofReal_ne_top,
    show 2 * certConst d * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) = 2 * c by rw [hcdef]; ring,
    ENNReal.mul_le_mul_iff_left h0 h.finite, ENNReal.ofReal_le_ofReal_iff hcpos.le] at h3
  linarith

end

end NonposCharge.Proofs
