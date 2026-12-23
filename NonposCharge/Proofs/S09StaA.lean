import NonposCharge.Defs.S09Cert
import NonposCharge.Proofs.S09Loc

/-!
# Lemma 9.6 (`lem:certstable`), first part: internal distances of `w · D` and the numerical inequalities

`intDist_weylMet_le_mul`, `mul_le_intDist_weylMet`: `m D(x,y;U) ≤ (w·D)(x,y;U) ≤ B D(x,y;U)` if `m ≤ w ≤ B` on `U`.
`weylMet_exit`: a lower bound for `(w·D)(x,y)` that needs a bound for `w` near `x` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem weylMet_len_eq {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b) :
    (weylMet D w).len P a b = D.weightedLen w P a b := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos]
  exact D.len_weighted w _ hpos hP.2

theorem intDist_weylMet_le_mul {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {U : Set (Space d)} {B : ℝ} (hB : 0 < B) (hU : ∀ z ∈ U, w z ≤ B) (x y : Space d) :
    intDist (weylMet D w) U x y ≤ ENNReal.ofReal B * intDist D U x y := by
  have hB0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hB0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨l, P, hl, hPU, h0, h1, hlc, hlip⟩ := exists_unit_path hc
  have hPl := lip_iff.2 hlip
  have hP : D.IsCurve P 0 l := ⟨hl, hPl.continuousOn⟩
  have hlen : D.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hPl
  have hP' := (weylMet_curve_iff hD hw hpos P 0 l).2 ⟨hP, (hlen.trans_lt ENNReal.ofReal_lt_top).ne⟩
  rw [ENNReal.div_le_iff hB0 ENNReal.ofReal_ne_top, mul_comm]
  calc intDist (weylMet D w) U x y ≤ (weylMet D w).len P 0 l := by
        rw [← h0, ← h1]; exact intDist_le_len hP'.1 hPU
    _ = D.weightedLen w P 0 l := weylMet_len_eq hD hw hpos hP
    _ ≤ ENNReal.ofReal B * D.len P 0 l := weightedLength_le_ofReal_mul_curveLength fun s hs => hU _ (hPU hs)
    _ ≤ ENNReal.ofReal B * c := mul_le_mul' le_rfl (hlen.trans hlc.le)

theorem mul_le_intDist_weylMet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {U : Set (Space d)} {m : ℝ} (hU : ∀ z ∈ U, m ≤ w z) (x y : Space d) :
    ENNReal.ofReal m * intDist D U x y ≤ intDist (weylMet D w) U x y := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨l, P, hl, hPU, h0, h1, hlc, hlip⟩ := exists_unit_path hc
  have hPl := lip_iff.2 hlip
  have hlen : (weylMet D w).len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hPl
  have hP := (weylMet_curve_iff hD hw hpos P 0 l).1 ⟨⟨hl, hPl.continuousOn⟩, (hlen.trans_lt ENNReal.ofReal_lt_top).ne⟩
  calc ENNReal.ofReal m * intDist D U x y ≤ ENNReal.ofReal m * D.len P 0 l := by
        rw [← h0, ← h1]; exact mul_le_mul' le_rfl (intDist_le_len hP.1 hPU)
    _ ≤ D.weightedLen w P 0 l := ofReal_mul_curveLength_le_weightedLength hl fun s hs => hU _ (hPU hs)
    _ = (weylMet D w).len P 0 l := (weylMet_len_eq hD hw hpos hP.1).symm
    _ ≤ c := hlen.trans hlc.le

theorem intSetDist_weylMet_le_mul {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {U A A' : Set (Space d)} {B : ℝ} (hB : 0 < B) (hU : ∀ z ∈ U, w z ≤ B) :
    intSetDist (weylMet D w) U A A' ≤ ENNReal.ofReal B * intSetDist D U A A' := by
  have hB0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB).ne'
  rw [mul_comm, ← ENNReal.div_le_iff hB0 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  rw [ENNReal.div_le_iff hB0 ENNReal.ofReal_ne_top, mul_comm]
  exact ((iInf₂_le x hx).trans (iInf₂_le y hy)).trans (intDist_weylMet_le_mul hD hw hpos hB hU x y)

/-- If all points outside the box of radius `ϱ` around `x` have `D`-distance at least `c` from `x` and `m ≤ w` on the closed box, then
their distance for `w · D` is at least `m c`. -/
theorem weylMet_exit {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ} (hw : Continuous w)
    (hpos : ∀ x, 0 < w x) {x : Space d} {ϱ m : ℝ} (hϱ : 0 < ϱ) (hm : ∀ z ∈ cbox x ϱ, m ≤ w z) {c : ℝ≥0∞}
    (hc : ∀ y, y ∉ obox x ϱ → c ≤ D (x, y)) {y : Space d} (hy : y ∉ obox x ϱ) :
    ENNReal.ofReal m * c ≤ weylMet D w (x, y) := by
  rw [weylMet_eq (hw.comp hD.continuous_val) hpos]
  refine le_weylDistOn fun P hP h0 h1 _ => ?_
  have hQ0 : (D.val ∘ P) 0 = x := h0
  have hQ1 : (D.val ∘ P) 1 = y := h1
  have hQ : D.IsCurve (D.val ∘ P) 0 1 := ⟨zero_le_one, hP⟩
  have hQc := isCurve_continuousOn hD hQ
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ (D.val ∘ P) ⁻¹' (obox x ϱ)ᶜ) :=
    isCompact_Icc.of_isClosed_subset (hQc.preimage_isClosed_of_isClosed isClosed_Icc
      (HigherDimLFPP.DGZ.isOpen_obox _ _).isClosed_compl) inter_subset_left
  obtain ⟨t, ⟨ht, hto⟩, hleast⟩ := hS.exists_isLeast ⟨1, right_mem_Icc.2 zero_le_one, by
    rw [mem_preimage, hQ1]; exact hy⟩
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by
    subst h
    refine hto ?_
    rw [hQ0]; intro i; simpa using hϱ
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hin : Icc 0 t ⊆ Icc 0 t ∩ (D.val ∘ P) ⁻¹' cbox x ϱ := by
    have h1 := (hQc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isClosed_cbox x ϱ)
    calc Icc 0 t = closure (Ico 0 t) := (closure_Ico ht0.ne).symm
      _ ⊆ _ := h1.closure_subset_iff.2 fun s hs => ⟨⟨hs.1, hs.2.le⟩, by
        by_contra h
        have h2 : (D.val ∘ P) s ∉ obox x ϱ := fun h3 => h (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h3)
        exact absurd (hleast ⟨⟨hs.1, hs.2.le.trans ht.2⟩, h2⟩) (not_le.2 hs.2)⟩
  have h3 : c ≤ D ((D.val ∘ P) 0, (D.val ∘ P) t) := by rw [hQ0]; exact hc _ hto
  calc ENNReal.ofReal m * c ≤ ENNReal.ofReal m * D.len (D.val ∘ P) 0 t := mul_le_mul' le_rfl (h3.trans (D.le_len _ ht.1))
    _ ≤ D.weightedLen w (D.val ∘ P) 0 t := ofReal_mul_curveLength_le_weightedLength ht.1 fun s hs => hm _ (hin hs).2
    _ ≤ D.weightedLen w (D.val ∘ P) 0 1 := weightedLength_mono_interval le_rfl ht.1 ht.2

/-! ### Numerical inequalities -/

/-- The inequalities between the constants: `b = e^{ξM}`, `B = a b`. -/
structure StabConst (L L' : ℕ) (M b B : ℝ) : Prop where
  one_le : 1 ≤ L
  le : L ≤ L'
  b_pos : 0 < b
  B_pos : 0 < B
  bound : (L : ℝ) + M ≤ L'
  mul : B * b * L ≤ L'
  pow : B ≤ (2 : ℝ) ^ ((L' : ℝ) - L)

theorem stabConst {L L' : ℕ} {a M ξ : ℝ} (hξ : 0 < ξ) (ha : 1 ≤ a) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (h : 1 * a ^ 2 * Real.exp (2 * ξ * M) * (L + M + 1) ≤ L') :
    StabConst L L' M (Real.exp (ξ * M)) (a * Real.exp (ξ * M)) := by
  set b := Real.exp (ξ * M) with hb
  have hb1 : 1 ≤ b := Real.one_le_exp (by positivity)
  have hbb : Real.exp (2 * ξ * M) = b * b := by rw [hb, ← Real.exp_add]; ring_nf
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [hbb, one_mul] at h
  have hB1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb1
  have hsq : a ^ 2 * (b * b) = (a * b) * (a * b) := by ring
  rw [hsq] at h
  have h1 : (a * b) ≤ (a * b) * (a * b) := le_mul_of_one_le_left (by linarith) hB1
  have h2 : (a * b) * (L + M + 1) ≤ L' := (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h
  have h3 : (L : ℝ) + M + (a * b) ≤ L' := by nlinarith [mul_nonneg (sub_nonneg.2 hB1) (by linarith : 0 ≤ (L : ℝ) + M)]
  have hLL : (L : ℝ) ≤ L' := by linarith
  refine ⟨hL, by exact_mod_cast hLL, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have h4 : a * b * b * L ≤ (a * b) * (a * b) * L := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by linarith)
      exact le_mul_of_one_le_left (by linarith) ha
    refine h4.trans (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)) h)
  · have h5 : (a * b) ≤ ((L' - L : ℕ) : ℝ) := by rw [Nat.cast_sub (by exact_mod_cast hLL)]; linarith
    have h6 : ((L' - L : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L' - L : ℕ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [← Nat.cast_sub (by exact_mod_cast hLL), Real.rpow_natCast]
    exact h5.trans h6

variable {ξ q M a c : ℝ} {η : ℕ → Space d → ℝ} {g : Space d → ℝ} {x y : Space d} {L L' l : ℕ} {n : ℕ∞} {b B : ℝ}

theorem weight_mem (hξ : 0 < ξ) (ha : 1 ≤ a) (hc : c ∈ Icc a⁻¹ a) (hx : |g x| ≤ M) :
    (a * Real.exp (ξ * M))⁻¹ ≤ c * Real.exp (ξ * g x) ∧ c * Real.exp (ξ * g x) ≤ a * Real.exp (ξ * M) := by
  have ha0 : 0 < a := by linarith
  have hx' := abs_le.1 hx
  constructor
  · rw [mul_inv, ← Real.exp_neg]
    exact mul_le_mul hc.1 (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le ((inv_pos.2 ha0).le.trans hc.1)
  · exact mul_le_mul hc.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx'.2 hξ.le)) (Real.exp_pos _).le ha0.le

theorem uFun_pos_all (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (x : Space d) : 0 < uFun ξ q η l x :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)

theorem uFun_shift_le (hξ : 0 < ξ) (hx : |g x| ≤ M) :
    uFun ξ q (fun l x => η l x + g x) l x ≤ Real.exp (ξ * M) * uFun ξ q η l x := by
  have h : Real.exp (ξ * (η l x + g x)) ≤ Real.exp (ξ * M) * Real.exp (ξ * η l x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [(abs_le.1 hx).2])
  calc _ ≤ (2 : ℝ) ^ (-(ξ * q + 1 / 40) * (l : ℝ)) * (Real.exp (ξ * M) * Real.exp (ξ * η l x)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos (by norm_num) _).le
    _ = _ := by rw [uFun]; ring

theorem gFun_le_shift (hξ : 0 < ξ) (hx : |g x| ≤ M) :
    gFun ξ q η n l x ≤ ENNReal.ofReal (Real.exp (ξ * M)) * gFun ξ q (fun l x => η l x + g x) n l x := by
  rw [gFun, gFun, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs with hi
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : Real.exp (ξ * η i x) ≤ Real.exp (ξ * M) * Real.exp (ξ * (η i x + g x)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [(abs_le.1 hx).1])
    calc _ ≤ (2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * (Real.exp (ξ * M) * Real.exp (ξ * (η i x + g x))) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = _ := by ring
  · simp

/-- The lower bound in (C2). -/
theorem StabConst.low (h : StabConst L L' M b B) {u u' : ℝ} (hu : 0 < u) (hu' : u' ≤ b * u) :
    ENNReal.ofReal ((L' : ℝ)⁻¹ * u') ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal ((L : ℝ)⁻¹ * u) := by
  have hB := h.B_pos
  have hL : (0 : ℝ) < L := by exact_mod_cast h.one_le
  have hL' : (0 : ℝ) < L' := by exact_mod_cast h.one_le.trans h.le
  rw [← ENNReal.ofReal_mul (inv_pos.2 hB).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hu' (inv_pos.2 hL').le).trans ?_)
  have h1 : (L' : ℝ)⁻¹ * b ≤ B⁻¹ * (L : ℝ)⁻¹ := by
    rw [← mul_inv, inv_mul_le_iff₀ hL', ← div_eq_mul_inv, le_div_iff₀ (mul_pos hB hL)]
    calc b * (B * L) = B * b * L := by ring
      _ ≤ L' := h.mul
  calc _ = (L' : ℝ)⁻¹ * b * u := by ring
    _ ≤ B⁻¹ * (L : ℝ)⁻¹ * u := mul_le_mul_of_nonneg_right h1 hu.le
    _ = _ := by ring

theorem StabConst.g_le (h : StabConst L L' M b B) {G G' : ℝ≥0∞} (hG : G ≤ ENNReal.ofReal b * G') :
    ENNReal.ofReal B * (L * G) ≤ L' * G' := by
  have h1 : ENNReal.ofReal B * ENNReal.ofReal b * L ≤ L' := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h.B_pos.le,
      ← ENNReal.ofReal_mul (mul_pos h.B_pos h.b_pos).le]
    exact ENNReal.ofReal_le_ofReal h.mul
  calc ENNReal.ofReal B * (L * G) ≤ ENNReal.ofReal B * (L * (ENNReal.ofReal b * G')) := by gcongr
    _ = ENNReal.ofReal B * ENNReal.ofReal b * L * G' := by ring
    _ ≤ L' * G' := mul_le_mul' h1 le_rfl

theorem StabConst.pow_le (h : StabConst L L' M b B) (hl : 1 ≤ l) :
    ENNReal.ofReal B * ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L' : ℝ) * l)) := by
  rw [← ENNReal.ofReal_mul h.B_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hLL : (L : ℝ) ≤ L' := by exact_mod_cast h.le
  calc B * (2 : ℝ) ^ ((L : ℝ) * l) ≤ (2 : ℝ) ^ ((L' : ℝ) - L) * (2 : ℝ) ^ ((L : ℝ) * l) :=
        mul_le_mul_of_nonneg_right h.pow (Real.rpow_pos_of_pos (by norm_num) _).le
    _ = (2 : ℝ) ^ ((L' : ℝ) - L + L * l) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- The upper bounds in (C3) and (C4). -/
theorem StabConst.up (h : StabConst L L' M b B) (hl : 1 ≤ l) {G G' H H' e : ℝ≥0∞} (hG : G ≤ ENNReal.ofReal b * G')
    (hH : H ≤ ENNReal.ofReal b * H') (he : e ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * (G + H)) :
    ENNReal.ofReal B * e ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L' : ℝ) * l)) + L' * (G' + H') := by
  refine (mul_le_mul' le_rfl he).trans ?_
  rw [mul_add]
  exact add_le_add (h.pow_le hl) (h.g_le (by rw [mul_add]; exact add_le_add hG hH))

end NonposCharge.Proofs
