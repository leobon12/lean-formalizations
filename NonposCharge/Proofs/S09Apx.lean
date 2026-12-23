import NonposCharge.Proofs.S09ApxA

/-!
# Proposition 9.9 (`prop:certapprox`): part (b) and the theorem

`certificate_approximations` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge.Proofs.S05Mta
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace Apx

universe u

variable {d : ℕ}

/-- (9.6) for `H' + c` from bounds for `H'` and for the coarse field `c`; `δ₂` is the number in (9.6). -/
theorem fieldReg_of {ξ δ₂ C₂ k ε₀ : ℝ} (hδ₂ : δ₂ = Real.log 2 / (400 * (1 + ξ))) (h0 : 0 ≤ δ₂) (hk : 1 ≤ k) (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ δ₂ / 4) {f : ℕ → Space d → ℝ} {g : Space d → ℝ} {J : ℕ} (hJ : 1 ≤ J)
    (hsup : ∀ i : ℕ, J ≤ i → ∀ x ∈ cbox (0 : Space d) 18, |f i x| ≤ C₂ * k * i) (hreg : ∀ l : ℕ, J ≤ l → Reg f (δ₂ / 20) l)
    (hg : ∀ x ∈ cbox (0 : Space d) 20, |g x| ≤ ε₀ * J) {l : ℕ} (hl : J ≤ l) : FieldReg ξ ((C₂ + ε₀) * k) (fun l x => f l x + g x) l := by
  have hJl : (J : ℝ) ≤ l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hJ.trans hl
  have hg' : ∀ x ∈ cbox (0 : Space d) 17, |g x| ≤ ε₀ * l := fun x hx =>
    (hg x (Sta.cbox_sub_cbox (by norm_num) hx)).trans (mul_le_mul_of_nonneg_left hJl hε₀)
  rw [FieldReg, ← hδ₂]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun i hi hi4 x hx => ?_⟩
  · have h1 := hsup l hl x (Sta.cbox_sub_cbox (by norm_num) hx)
    have h2 : ε₀ * l ≤ ε₀ * k * l := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε₀ hk) (by linarith)
    calc |f l x + g x| ≤ C₂ * k * l + ε₀ * k * l := (abs_add_le _ _).trans (add_le_add h1 ((hg' x hx).trans h2))
      _ = _ := by ring
  · have h1 := (hreg l hl).1 x hx y hy hxy
    have h2 := hg' x hx
    have h3 := hg' y hy
    have h4 : ε₀ * l ≤ δ₂ / 4 * l := mul_le_mul_of_nonneg_right hε (by linarith)
    have h5 : 0 ≤ δ₂ * l := by positivity
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have h1 : ∀ m : ℕ, |f (l + m) x - f l x| ≤ m * (δ₂ / 20 * (l + m)) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have h2 := (hreg (l + m) (hl.trans (Nat.le_add_right _ _))).2 x hx
        have e : f (l + (m + 1)) x - f l x = (f (l + m + 1) x - f (l + m) x) + (f (l + m) x - f l x) := by rw [← add_assoc]; ring
        rw [e]
        refine (abs_add_le _ _).trans ((add_le_add h2 ih).trans ?_)
        push_cast
        have h3 : 0 ≤ δ₂ / 20 * (m + 1) := by positivity
        linarith
    have h2 := h1 i
    have e : f (l + i) x + g x - (f l x + g x) = f (l + i) x - f l x := by ring
    rw [e]
    refine h2.trans ?_
    have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi4
    calc (i : ℝ) * (δ₂ / 20 * (l + i)) ≤ 4 * (δ₂ / 20 * (l + 4)) := by gcongr
      _ ≤ δ₂ * l := by nlinarith

/-- The lower bound for `e^{ξg} · D` from the one for `D`. -/
theorem lower_of {ξ q c₀ ε₀ : ℝ} (hξ : 0 < ξ) (hε : 2 * ξ * ε₀ ≤ 2 / 1000 * Real.log 2) {f : ℕ → Space d → ℝ} {g : Space d → ℝ} (hgc : Continuous g)
    {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {J l : ℕ} (hc₀ : 0 < c₀) (hJ₀ : c₀⁻¹ ≤ (2 : ℝ) ^ ((2 / 1000 : ℝ) * J)) (hl : J ≤ l)
    (hg : ∀ x ∈ cbox (0 : Space d) 20, |g x| ≤ ε₀ * J) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 17)
    (hlow : ∀ y, y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) → ENNReal.ofReal (c₀ * (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) * uFun ξ q f l x) ≤ D (x, y))
    (hy : y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ)))) :
    ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) / 100) * uFun ξ q (fun l x => f l x + g x) l x) ≤ weylMet D (fun x => Real.exp (ξ * g x)) (x, y) := by
  have hs : 0 < (2 : ℝ) ^ (-(l : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hJl : (J : ℝ) ≤ l := by exact_mod_cast hl
  have hsub : cbox x (3 * (2 : ℝ) ^ (-(l : ℝ))) ⊆ cbox 0 20 := fun z hz =>
    Sta.cbox_sub_cbox (by linarith [Sta.rpow_neg_le l]) (Sta.mem_cbox_trans hz hx)
  have h1 := weylMet_exit hD (w := fun x => Real.exp (ξ * g x)) (Real.continuous_exp.comp (continuous_const.mul hgc)) (fun _ => Real.exp_pos _)
    (x := x) (ϱ := 3 * (2 : ℝ) ^ (-(l : ℝ))) (m := Real.exp (-(ξ * (ε₀ * J)))) (by positivity)
    (fun z hz => Real.exp_le_exp.2 (by nlinarith [(abs_le.1 (hg z (hsub hz))).1])) hlow hy
  refine le_trans ?_ h1
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu := uFun_pos_all ξ q f l x
  have h2 := uFun_shift_le (q := q) (η := f) (l := l) hξ (hg x (Sta.cbox_sub_cbox (by norm_num) hx))
  have h3 : (2 : ℝ) ^ ((l : ℝ) / 100) * Real.exp (ξ * (ε₀ * J)) * Real.exp (ξ * (ε₀ * J)) ≤ c₀ * (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) := by
    have e1 : (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) = (2 : ℝ) ^ ((l : ℝ) / 100) * (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) * (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    have h4 : Real.exp (ξ * (ε₀ * J)) * Real.exp (ξ * (ε₀ * J)) ≤ (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.2 ?_
      have h5 : 2 * ξ * ε₀ * J ≤ 2 / 1000 * Real.log 2 * J := mul_le_mul_of_nonneg_right hε J.cast_nonneg
      have h6 : 2 / 1000 * Real.log 2 * J ≤ 2 / 1000 * Real.log 2 * l := mul_le_mul_of_nonneg_left hJl (by have := Real.log_pos one_lt_two; positivity)
      linarith
    have h5 : 1 ≤ c₀ * (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) := by
      have h6 : c₀⁻¹ ≤ (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) := hJ₀.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
      rwa [inv_le_iff_one_le_mul₀' hc₀] at h6
    have h6 : 0 < (2 : ℝ) ^ ((l : ℝ) / 100) := Real.rpow_pos_of_pos two_pos _
    have h7 : 0 < (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) := Real.rpow_pos_of_pos two_pos _
    rw [e1, mul_assoc]
    calc (2 : ℝ) ^ ((l : ℝ) / 100) * (Real.exp (ξ * (ε₀ * J)) * Real.exp (ξ * (ε₀ * J))) ≤ (2 : ℝ) ^ ((l : ℝ) / 100) * (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) := by gcongr
      _ ≤ (2 : ℝ) ^ ((l : ℝ) / 100) * (2 : ℝ) ^ ((2 / 1000 : ℝ) * l) * (c₀ * (2 : ℝ) ^ ((2 / 1000 : ℝ) * l)) := le_mul_of_one_le_right (by positivity) h5
      _ = _ := by ring
  have hE := Real.exp_pos (ξ * (ε₀ * J))
  have hP : 0 < (2 : ℝ) ^ ((l : ℝ) / 100) := Real.rpow_pos_of_pos two_pos _
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hE]
  calc (2 : ℝ) ^ ((l : ℝ) / 100) * uFun ξ q (fun l x => f l x + g x) l x * Real.exp (ξ * (ε₀ * J))
      ≤ (2 : ℝ) ^ ((l : ℝ) / 100) * (Real.exp (ξ * (ε₀ * J)) * uFun ξ q f l x) * Real.exp (ξ * (ε₀ * J)) := by gcongr
    _ = (2 : ℝ) ^ ((l : ℝ) / 100) * Real.exp (ξ * (ε₀ * J)) * Real.exp (ξ * (ε₀ * J)) * uFun ξ q f l x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hu.le

variable [NeZero d] {ξ : ℝ}

/-- **Proposition 9.9(b).** -/
theorem part_b (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
      (z : Space d) (j J : ℕ) (t : ℝ≥0), 1 ≤ J → (j : ℝ≥0) ≤ t →
      P {ω | ¬ ((∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (S.levels ω) z j) l) ∧
        ∀ l : ℕ, J ≤ l → ((j + l : ℕ) : ℝ≥0) ≤ t → ∀ x ∈ cbox (0 : Space d) 17, ∀ y,
          y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) →
          ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) / 100) * uFun ξ (charge K ξ) (labelEta (S.levels ω) z j) l x) ≤
            labelMet ξ (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) z j (x, y))} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = Real.log 2 / (400 * (1 + ξ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ₂ := by rw [hδ₂]; positivity
  obtain ⟨ε₀, hε₀, hε₁, hε₂⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ δ₂ / 4 ∧ 2 * ξ * ε₀ ≤ 2 / 1000 * Real.log 2 := by
    refine ⟨min (δ₂ / 4) (1 / 1000 * Real.log 2 / ξ), by positivity, min_le_left _ _, ?_⟩
    calc 2 * ξ * min (δ₂ / 4) (1 / 1000 * Real.log 2 / ξ) ≤ 2 * ξ * (1 / 1000 * Real.log 2 / ξ) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨C₂, hC₂, hsup⟩ := sup_tail K
  obtain ⟨c₁, C₁, hc₁, hC₁, hreg⟩ := reg_tail hd K (δ := δ₂ / 20) (by positivity)
  obtain ⟨c₀, c₃, C₃, hc₀, hc₃, hC₃, hlow⟩ := zero_lower.{u} hd K hξ hq
  obtain ⟨c₄, C₄, hc₄, hC₄, hcrs⟩ := coarse_field_at_label hd K
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → c₀⁻¹ ≤ (2 : ℝ) ^ ((2 / 1000 : ℝ) * J) := by
    have h1 : Tendsto (fun J : ℕ => (2 : ℝ) ^ ((2 / 1000 : ℝ) * J)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact eventually_atTop.1 (h1.eventually_ge_atTop _)
  refine ⟨C₂ + ε₀, by positivity, fun K' hK' => ?_⟩
  have hK0 : 0 ≤ K' := by linarith
  obtain ⟨B₁, hB₁, hb₁⟩ := tl_le_pow hc₁ hK0
  obtain ⟨B₃, hB₃, hb₃⟩ := tl_le_pow hc₃ hK0
  have hc₄' : 0 < c₄ * ε₀ ^ 2 := by positivity
  obtain ⟨B₄, hB₄, hb₄⟩ := tl_le_pow (half_pos hc₄') hK0
  refine ⟨4 + C₁ * B₁ + C₃ * B₃ + C₄ * B₄ + (2 : ℝ) ^ (K' * J₀), fun {Ω _ P} S z j J t hJ hjt => ?_⟩
  have := S.isProbabilityMeasure
  have hX : 0 < (2 : ℝ) ^ (-(K' * J)) := Real.rpow_pos_of_pos two_pos _
  have hY : 0 < (2 : ℝ) ^ (K' * J₀) := Real.rpow_pos_of_pos two_pos _
  rcases lt_or_ge J J₀ with hJJ | hJJ
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ (2 : ℝ) ^ (K' * J₀) * (2 : ℝ) ^ (-(K' * J)) := by
      rw [← Real.rpow_add two_pos]
      have h2 : (J : ℝ) ≤ J₀ := by exact_mod_cast hJJ.le
      exact Real.one_le_rpow one_le_two (by nlinarith)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hX.le)
    have : 0 ≤ 4 + C₁ * B₁ + C₃ * B₃ + C₄ * B₄ := by positivity
    linarith
  obtain ⟨S', hS'⟩ := exists_label_setup hd S ξ z j
  have h1 := hsup K' hK' S' J hJ
  have h2 := (hreg S' J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb₁ J) hC₁.le))
  have h3 := (hlow S' (t - j) J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb₃ J) hC₃.le))
  have h4 := (((hcrs S).1 z j).2 (ε₀ * J) (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (show _ ≤ B₄ * (2 : ℝ) ^ (-(K' * J)) by
      refine le_trans ?_ (hb₄ J)
      have e : -c₄ * (ε₀ * J) ^ 2 = -(c₄ * ε₀ ^ 2) * (J : ℝ) ^ 2 := by ring
      rw [e]; exact sq_tail_le hc₄' J) hC₄.le))
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  refine le_trans ?_ (hsum.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    filter_upwards [hS' t hjt] with ω hω h
    by_contra hcon
    simp only [mem_union, not_or, notMem_ofPred_iff, not_not] at hcon
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hcon
    have a5 : ∀ x ∈ cbox (0 : Space d) 20, |S.coarseAt z j x ω| ≤ ε₀ * J := fun x hx => (a4 x hx).1
    refine h ?_
    rw [hω.1, hω.2]
    refine ⟨fun l hl => fieldReg_of hδ₂ hδ0.le (Real.one_le_sqrt.2 hK') hε₀.le hε₁ hJ a1 a2 a5 hl, fun l hl hlt x hx y hy => ?_⟩
    have hlt' : (l : ℝ≥0) ≤ t - j := le_tsub_of_add_le_left (by exact_mod_cast hlt)
    exact lower_of hξ hε₂ (continuous_coarseAt S z j ω) (dMet_isLocallyRegular S' ξ (t - j) ω) hc₀ (hJ₀ J hJJ) hl a5 hx (a3 l hl hlt' x hx) hy
  · nlinarith [mul_pos hY hX]

end Apx

variable {d : ℕ} [NeZero d]

/-- **Proposition 9.9** (`prop:certapprox`). -/
theorem certificate_approximations (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    (∃ Λ : ℝ → ℕ, (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, (Λ p : ℝ) ≤ C * p ^ (-ε)) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (j : ℕ)
        (t : ℝ≥0), ((j + Λ p : ℕ) : ℝ≥0) ≤ t →
        P {ω | ¬ LabelCertifiedM ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) (Λ p)
          ((⌊t⌋₊ - j : ℕ) : ℕ∞) z j} ≤ ENNReal.ofReal p) ∧
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
      (z : Space d) (j J : ℕ) (t : ℝ≥0), 1 ≤ J → (j : ℝ≥0) ≤ t →
      P {ω | ¬ ((∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (S.levels ω) z j) l) ∧
        ∀ l : ℕ, J ≤ l → ((j + l : ℕ) : ℝ≥0) ≤ t → ∀ x ∈ cbox (0 : Space d) 17, ∀ y,
          y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) →
          ENNReal.ofReal ((2 : ℝ) ^ ((l : ℝ) / 100) * uFun ξ (charge K ξ) (labelEta (S.levels ω) z j) l x) ≤
            labelMet ξ (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) z j (x, y))} ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) :=
  ⟨Apx.part_a hd K hξ hq, Apx.part_b hd K hξ hq⟩

end NonposCharge.Proofs
