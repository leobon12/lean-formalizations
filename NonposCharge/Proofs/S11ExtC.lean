import NonposCharge.Proofs.S11ExtB
import NonposCharge.Defs.S11

/-!
# Lemma 11.15 (`lem:extremal`), third part: the statement for one window

`WinGood V ξ γ L m p`: the window `p` is in the event of the proof, that is, the events of Lemma 11.3(c) (with `ϑ = 1/100`) and (d) with `J = m`; the metrics are locally regular and `E ≤ D`.
`extremal_det`: on this event the property of Lemma 11.15 holds, for constants which depend on `d, ξ, q, Λ, γ, A_Q` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt isClosed_cbox isOpen_obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Ext

variable {d : ℕ}

/-! ### The cubes around the centers -/

theorem cbox_center_sub {j j' : ℕ} {x : Space d} {R R' : ℝ}
    (h : R' + 1 / 1024 * (2 : ℝ) ^ (-(j' : ℝ)) + 1 / 1024 * (2 : ℝ) ^ (-(j : ℝ)) ≤ R) : cbox (centerAt j' x) R' ⊆ cbox (centerAt j x) R := fun y hy i => by
  have e1 := abs_le.1 (hy i)
  have e2 := abs_le.1 (centerAt_near' j x i)
  have e3 := abs_le.1 (centerAt_near' j' x i)
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem pow_add_nat (j k : ℕ) : (2 : ℝ) ^ (-((j + k : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) / 2 ^ k := by
  rw [Nat.cast_add, neg_add, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num) (k : ℝ), Real.rpow_natCast]; rfl

theorem center_step (j : ℕ) (x : Space d) :
    cbox (centerAt ((j + 1 : ℕ) : ℤ) x) (8 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ))) ⊆ cbox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) :=
  cbox_center_sub (by rw [pow_add_nat]; have := tpos (-(j : ℝ)); generalize (2 : ℝ) ^ (-(j : ℝ)) = u at this ⊢; norm_num; linarith)

theorem center_step_three (j : ℕ) (x : Space d) :
    cbox (centerAt ((j + 3 : ℕ) : ℤ) x) (8 * (2 : ℝ) ^ (-((j + 3 : ℕ) : ℝ))) ⊆ cbox (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) :=
  cbox_center_sub (by rw [pow_add_nat]; have := tpos (-(j : ℝ)); generalize (2 : ℝ) ^ (-(j : ℝ)) = u at this ⊢; norm_num; linarith)

theorem mem_center (j : ℕ) (x : Space d) : x ∈ cbox (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) := fun i =>
  (centerAt_near' j x i).trans (by linarith [tpos (-(j : ℝ))])

theorem scale_le {m j : ℕ} (h : m ≤ j) : (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.cast_le.2 h))

/-- A point at distance at least `2^{4-m}` from `x` is not in the cubes of the scales `j ≥ m`. -/
theorem far_notMem {m j : ℕ} (h : m ≤ j) {x y : Space d} (hy : y ∉ obox x ((2 : ℝ) ^ (4 - (m : ℝ)))) :
    y ∉ cbox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) := fun hmem => hy fun i => by
  have e0 : (2 : ℝ) ^ (4 - (m : ℝ)) = 16 * (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]; norm_num
  have e1 := abs_le.1 (hmem i)
  have e2 := abs_le.1 (centerAt_near' j x i)
  have e3 := scale_le h
  have e4 := tpos (-(m : ℝ))
  rw [e0, abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- A point outside the open cube of radius `8·2^{-j}` around `z_j(x)` has distance at least `2^{2-j}` from `x`. -/
theorem notMem_near {j : ℕ} {x y : Space d} (hy : y ∉ obox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ)))) : y ∉ obox x ((2 : ℝ) ^ (2 - (j : ℝ))) :=
  fun hmem => hy fun i => by
    have e0 : (2 : ℝ) ^ (2 - (j : ℝ)) = 4 * (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]; norm_num
    have e1 := hmem i
    rw [e0] at e1
    have e1 := abs_lt.1 e1
    have e2 := abs_le.1 (centerAt_near' j x i)
    have e4 := tpos (-(j : ℝ))
    rw [abs_lt]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem center_ringU {j : ℕ} (hj : 4 ≤ j) {x : Space d} (h1 : x ∈ cbox 0 7.6) (h2 : x ∉ obox 0 4.4) :
    cbox (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) ⊆ ringU := fun y hy => by
  have e0 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 16 := (scale_le hj).trans_eq (by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
  have key : ∀ i, |y i - x i| ≤ 1 := fun i => by
    have e1 := abs_le.1 (hy i)
    have e2 := abs_le.1 (centerAt_near' j x i)
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  refine ⟨fun i => ?_, fun h => h2 fun i => ?_⟩
  · have e1 := abs_le.1 (key i)
    have e2 := abs_le.1 (h1 i)
    simp only [PiLp.zero_apply, sub_zero] at e2 ⊢
    rw [abs_le]
    norm_num at e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · have e1 := abs_le.1 (key i)
    have e2 := abs_lt.1 (h i)
    simp only [PiLp.zero_apply, sub_zero] at e2 ⊢
    rw [abs_lt]
    norm_num at e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-! ### The event -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

/-- The event in the proofs of Lemmas 11.15 and 11.16 for one window. -/
structure WinGood {ω : O} (V : A.Field K ω) (ξ γ : ℝ) (L m : ℕ) (p : C(Space d, ℝ) × Triple d) : Prop where
  regular_D : IsLocallyRegular (V.winD ξ p)
  regular_E : IsLocallyRegular (V.winE ξ p)
  le : ∀ x y, V.winE ξ p (x, y) ≤ V.winD ξ p (x, y)
  continuous : ∀ l, Continuous (V.winEta p l)
  /-- Lemma 11.3(c) -/
  count : ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ V.SubCertified ξ L p (centerAt j x) j} : ℝ) ≤ 1 / 100 * m
  /-- Lemma 11.3(d) -/
  low : ∀ l : ℕ, m ≤ l → ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
    ENNReal.ofReal ((2 : ℝ) ^ (-(γ * l))) ≤ V.winD ξ p (x, y) ∧ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * l))) ≤ V.winE ξ p (x, y)

/-- The constants `H, b` of a certified sub-label. -/
theorem subCertified_consts {ω : O} {V : A.Field K ω} {γ : ℝ} {L m : ℕ} {p : C(Space d, ℝ) × Triple d} (hp : WinGood V ξ γ L m p) {H b ε : ℝ}
    (hAC : ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D → IsLocallyRegular E →
      Certified ξ (charge K ξ) L ⊤ η D E → ArmConsts H b ε D E) {z : Space d} {j : ℕ} (h : V.SubCertified ξ L p z j) :
    ArmConsts H b ε (affMet (V.subUnit ξ p z j)⁻¹ (twoPow (-(j : ℝ))) z (V.winD ξ p)) (affMet (V.subUnit ξ p z j)⁻¹ (twoPow (-(j : ℝ))) z (V.winE ξ p)) :=
  hAC _ _ _ (fun l => ((hp.continuous (j + l)).comp (continuous_const.add (continuous_const_smul _))).sub continuous_const)
    (affMet_isLocallyRegular hp.regular_D _ _ _) (affMet_isLocallyRegular hp.regular_E _ _ _) h

/-- **Lemma 11.15** for one window. -/
theorem extremal_det (hd : 3 ≤ d) (hξ : 0 < ξ) (K : NoiseKernel d) (A : ScaleData d O) (L : ℕ) {γ AQ : ℝ} (hγ : 1 ≤ γ) (hAQ : 1 ≤ AQ) :
    ∃ (Ac θ₁ b₂ : ℝ) (m₀ : ℕ), 1 ≤ Ac ∧ θ₁ ∈ Ioo (0 : ℝ) 1 ∧ b₂ ∈ Ioo (0 : ℝ) 1 ∧ ∀ (ω : O) (V : A.Field K ω) (p : C(Space d, ℝ) × Triple d) (m : ℕ),
      m₀ ≤ m → WinGood V ξ γ L m p → V.ExtremalPaths ξ γ AQ L Ac θ₁ b₂ m p := by
  have hγ0 : 0 < γ := by linarith
  set θ₀ := (2 : ℝ) ^ (-(1000 * γ)) with hθ₀
  have hθ0 : 0 < θ₀ := tpos _
  have hθ1 : θ₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  obtain ⟨H, b, hH, ⟨hb0, hb1⟩, hAC⟩ := arm_consts hd hξ (charge K ξ) L (ε := θ₀ / 4) (by positivity)
  set Ac := 2 * H / θ₀ with hAc
  have hAc2 : 2 ≤ Ac := by rw [hAc, le_div_iff₀ hθ0]; nlinarith
  have hAc0 : 0 < Ac := by linarith
  set ρ := 1 - b / Ac with hρ
  have hbA : b / Ac < 1 := (div_lt_one hAc0).2 (by linarith)
  have hbA0 : 0 < b / Ac := div_pos hb0 hAc0
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  set κ := -Real.logb 2 ρ with hκ
  have hκ0 : 0 < κ := neg_pos.2 (Real.logb_neg (by norm_num) hρ0 hρ1)
  have hκρ : (2 : ℝ) ^ (-κ) = ρ := by rw [hκ, neg_neg]; exact Real.rpow_logb (by norm_num) (by norm_num) hρ0
  set a := Real.logb 2 AQ with ha
  have haA : (2 : ℝ) ^ a = AQ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ((9 * γ + 3 * a) / (4 * γ))
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (a / (κ / 15))
  refine ⟨Ac, min (κ / 15) (1 / 2), b, max 25 (max m₁ m₂), by linarith, ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    ⟨hb0, hb1⟩, fun ω V p m hm hp Q l hQ hQU hlA hext t ht hx1 hx2 h0 hl => ?_⟩
  have hm25 : 25 ≤ m := (le_max_left _ _).trans hm
  have hm25' : (25 : ℝ) ≤ m := by exact_mod_cast hm25
  have hM1 : 9 * γ + 3 * a ≤ 4 * γ * m := by
    have := hm₁.trans (Nat.cast_le.2 (((le_max_left _ _).trans (le_max_right _ _)).trans hm))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hM2 : a ≤ κ / 15 * m := by
    have := hm₂.trans (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_right _ _)).trans hm))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  intro T
  have ht' : t ∈ Icc 0 l := Ioo_subset_Icc_self ht
  have hQc := continuousOn_of_isCurve hp.regular_D hQ.1
  set x := Q t with hx
  have hx12 : x ∈ cbox (0 : Space d) 12 := cbox_mono 0 (by norm_num) hx1
  set T' : ℕ → ℝ := fun j => visitSpan Q l (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) with hT'
  have hsp : ∀ j : ℕ, ∃ α β, IsSpan Q l (centerAt j x) (8 * (2 : ℝ) ^ (-(j : ℝ))) α β := fun j =>
    exists_span hQc ht' (cbox_mono _ (by linarith [tpos (-(j : ℝ))]) (mem_center j x))
  have hsp' : ∀ j : ℕ, ∃ α β, IsSpan Q l (centerAt j x) (2 * (2 : ℝ) ^ (-(j : ℝ))) α β := fun j => exists_span hQc ht' (mem_center j x)
  have hT0 : ∀ j, 0 ≤ T j := fun j => by
    obtain ⟨α, β, h⟩ := hsp j
    change 0 ≤ visitSpan _ _ _ _
    rw [h.span]; exact sub_nonneg.2 (h.first.2 h.last.1)
  have hT'0 : ∀ j, 0 ≤ T' j := fun j => by
    obtain ⟨α, β, h⟩ := hsp' j
    change 0 ≤ visitSpan _ _ _ _
    rw [h.span]; exact sub_nonneg.2 (h.first.2 h.last.1)
  have hmono : ∀ j, m ≤ j → T (j + 1) ≤ T j := fun j _ => by
    obtain ⟨α, β, h⟩ := hsp j
    obtain ⟨α', β', h'⟩ := hsp (j + 1)
    change visitSpan _ _ _ _ ≤ visitSpan _ _ _ _
    rw [h.span, h'.span]
    have := h.nested h' (center_step j x)
    linarith [this.1, this.2]
  have hthree : ∀ j, m ≤ j → T (j + 3) ≤ T' j := fun j _ => by
    obtain ⟨α, β, h⟩ := hsp' j
    obtain ⟨α', β', h'⟩ := hsp (j + 3)
    change visitSpan _ _ _ _ ≤ visitSpan _ _ _ _
    rw [h.span, h'.span]
    have := h.nested h' (center_step_three j x)
    linarith [this.1, this.2]
  have hlast : (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ T (2 * m + 3) := by
    obtain ⟨α, β, h⟩ := hsp (2 * m + 3)
    change _ ≤ visitSpan _ _ _ _
    rw [h.span]
    have hmem : t ∈ visits Q l (centerAt ((2 * m + 3 : ℕ) : ℤ) x) (8 * (2 : ℝ) ^ (-((2 * m + 3 : ℕ) : ℝ))) :=
      ⟨ht', cbox_mono _ (by linarith [tpos (-((2 * m + 3 : ℕ) : ℝ))]) (mem_center (2 * m + 3) x)⟩
    have hαt := h.first.2 hmem
    have hβt := h.last.2 hmem
    have h1 := (hp.low (2 * m + 3) (by omega) x hx12 (Q α) (notMem_near (h.first_notMem hQc (far_notMem (by omega) h0)))).1
    have h2 := ExtMetric.le_len (V.winD ξ p) Q hαt
    rw [hQ.2 α t h.first.1.1.1 hαt ht'.2, ExtMetric.comm] at h2
    have h3 := h1.trans h2
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
    push_cast at h3
    linarith
  have hlow : ∀ j, m ≤ j → j ≤ 2 * m + 3 → (2 : ℝ) ^ (-(γ * (2 * m + 3))) ≤ T j := fun j h1 h2 => hlast.trans (anti_from hmono h1 h2)
  have hTm : T m ≤ (2 : ℝ) ^ a := by
    obtain ⟨α, β, h⟩ := hsp m
    change visitSpan _ _ _ _ ≤ _
    rw [h.span, haA]
    linarith [h.first.1.1.1, h.last.1.1.2]
  set G : ℕ → Prop := fun j => V.SubCertified ξ L p (centerAt j x) j ∧ θ₀ * T j ≤ T' j with hG
  -- Step 2
  have step2 : ∀ j, m ≤ j → j ≤ 2 * m → G j → b * (V.subUnit ξ p (centerAt j x) j : ℝ) ≤ T j - T' j ∧
      T j ≤ Ac * (V.subUnit ξ p (centerAt j x) j : ℝ) := fun j h1 h2 hg => by
    obtain ⟨α, β, h⟩ := hsp j
    obtain ⟨α', β', h'⟩ := hsp' j
    have e1 : T j = β - α := h.span
    have e2 : T' j = β' - α' := h'.span
    have hδ : (2 : ℝ) ^ (-(6 * γ * m)) ≤ (β' - α') / 4 := by
      have h3 := (hlow (j + 3) (by omega) (by omega)).trans (hthree j h1)
      rw [e2] at h3
      have h4 : (2 : ℝ) ^ (-(6 * γ * m)) ≤ (2 : ℝ) ^ (-(γ * (2 * m + 3))) * (2 : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith
      have h5 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [h5] at h4
      linarith
    have hone := one_scale hp.regular_D hp.le (by linarith : (0 : ℝ) ≤ H) hθ0 (subCertified_consts hp hAC hg.1) hQ hQU
      (center_ringU (by omega) hx1 hx2) (far_notMem h1 h0) (far_notMem h1 hl) h h' hδ hext
    have hinv : (((V.subUnit ξ p (centerAt j x) j)⁻¹ : PosReal) : ℝ)⁻¹ = V.subUnit ξ p (centerAt j x) j := by
      rw [Positive.coe_inv, inv_inv]
    rw [hinv, ← e1, ← e2] at hone
    refine ⟨hone.1, ?_⟩
    have h3 := hg.2.trans (hone.2 hg.2)
    rw [hAc, div_mul_eq_mul_div, le_div_iff₀ hθ0]
    linarith
  have hfin : ∀ P : ℕ → Prop, {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ P j}.Finite := fun P => (Set.finite_Icc m (2 * m)).subset fun j hj => ⟨hj.1, hj.2.1⟩
  have hbad : ({j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ G j}.ncard : ℝ) ≤ m / 50 := by
    have h1 := balance hγ0 hmono hthree hlow hTm hM1
    have h2 := hp.count x hx12
    have h3 : {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ G j}.ncard ≤ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ V.SubCertified ξ L p (centerAt j x) j}.ncard +
        {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ T' j < (2 : ℝ) ^ (-(1000 * γ)) * T j}.ncard := by
      refine (Set.ncard_le_ncard ?_ ((hfin _).union (hfin _))).trans (Set.ncard_union_le _ _)
      rintro j ⟨h4, h5, h6⟩
      by_cases h7 : V.SubCertified ξ L p (centerAt j x) j
      · exact Or.inr ⟨h4, h5, not_le.1 fun h8 => h6 ⟨h7, h8⟩⟩
      · exact Or.inl ⟨h4, h5, h7⟩
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    push_cast at h4
    linarith
  refine ⟨?_, fun j h1 h2 => ?_, hlow⟩
  · have h1 : {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ (V.SubCertified ξ L p (centerAt j x) j ∧ b * (V.subUnit ξ p (centerAt j x) j : ℝ) ≤ T j ∧
        T j ≤ Ac * (V.subUnit ξ p (centerAt j x) j : ℝ))}.ncard ≤ {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ G j}.ncard := by
      refine Set.ncard_le_ncard ?_ (hfin _)
      rintro j ⟨h4, h5, h6⟩
      refine ⟨h4, h5, fun hg => h6 ?_⟩
      have h7 := step2 j h4 h5 hg
      exact ⟨hg.1, by linarith [h7.1, hT'0 j], h7.2⟩
    refine h1.trans ((Nat.le_div_iff_mul_le (by norm_num)).2 ?_)
    have h2 : (({j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ G j}.ncard * 25 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast h2
  · refine (decay hκ0 (fun j _ => hT0 j) hmono (G := G) (fun j h3 h4 hg => ?_) hbad hTm hM2 hm25 h1 h2).trans ?_
    · have h5 := step2 j h3 h4 hg
      rw [hκρ, hρ]
      have h6 : b / Ac * T j ≤ b * (V.subUnit ξ p (centerAt j x) j : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hAc0]
        have := mul_le_mul_of_nonneg_left h5.2 hb0.le
        linarith
      linarith [h5.1, hthree j h3]
    · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)

end NonposCharge.Proofs.Ext
