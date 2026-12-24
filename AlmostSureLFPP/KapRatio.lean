import AlmostSureLFPP.KapCross

/-!
# Step KAP, part 2: two scales, one ratio

`(M₁,T₁)` is `(M₂,T₂)` seen at the scale `r`: `M₁(rx,ry) = u M₂(x,y)`, `T₁(rx,ry) = κ_n u T₂(x,y)`, `u` random, `κ_n` a number. If both pairs satisfy `Cmp`, then `κ_n ≤ e C²` for `n` large (`ratio_le`).

Proof. Among nested shells `(al k, be k)` two have crossing costs for `M₂` within the factor `e^{1/4}` (`exists_step`), because all costs are in `[c,T]`, `0 < c`, `T < ∞`. So one of countably many events, on which the index `k`, the cost and `u` are known up to `e^{1/8}`, has positive probability.
On it `M₁ ≤ a` gives `T₁ < a'`, `M₂ ≥ b` gives `T₂ > b'`, with `a'/(u b') = C² e^{7/8}`. No event has to be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Kap
variable {d : ℕ}

/-! ### The nested shells -/

def sh (k : ℕ) : ℝ := 1 / 8 + 1 / (5 + k)
def al (k : ℕ) : ℝ := 1 - sh k
def be (k : ℕ) : ℝ := 1 + sh k

theorem sh_mem (k : ℕ) : 1 / 8 < sh k ∧ sh k ≤ 1 / 3 := by
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : 1 / (5 + (k : ℝ)) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 0 < 1 / (5 + (k : ℝ)) := by positivity
  unfold sh
  constructor <;> linarith

theorem sh_lt (k : ℕ) : sh (k + 1) < sh k := by
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : 1 / (5 + ((k + 1 : ℕ) : ℝ)) < 1 / (5 + (k : ℝ)) := one_div_lt_one_div_of_lt (by linarith) (by push_cast; linarith)
  unfold sh; linarith

/-- what is used of the metric `D_h` -/
structure Nice (F : Space d × Space d → ℝ≥0∞) : Prop where
  mono : ∀ α α' β' β : ℝ, α ≤ α' → α' < β' → β' ≤ β → crossT F α' β' ≤ crossT F α β
  pos : 0 < crossT F (7 / 8) (9 / 8)
  fin : crossT F (2 / 3) (4 / 3) < ∞

variable {F : Space d × Space d → ℝ≥0∞}

theorem Nice.low (h : Nice F) (k : ℕ) : crossT F (7 / 8) (9 / 8) ≤ crossT F (al k) (be k) := by
  have := sh_mem k
  exact h.mono _ _ _ _ (by unfold al; linarith) (by norm_num) (by unfold be; linarith)

theorem Nice.up (h : Nice F) (k : ℕ) : crossT F (al k) (be k) ≤ crossT F (2 / 3) (4 / 3) := by
  have := sh_mem k
  exact h.mono _ _ _ _ (by unfold al; linarith) (by unfold al be; linarith) (by unfold be; linarith)

theorem Nice.ne_top (h : Nice F) (k : ℕ) : crossT F (al k) (be k) ≠ ∞ := ((h.up k).trans_lt h.fin).ne

theorem Nice.toReal_pos (h : Nice F) (k : ℕ) : 0 < (crossT F (al k) (be k)).toReal := ENNReal.toReal_pos (h.pos.trans_le (h.low k)).ne' (h.ne_top k)

theorem exists_step (h : Nice F) : ∃ k, (crossT F (al k) (be k)).toReal ≤ Real.exp (1 / 4) * (crossT F (al (k + 2)) (be (k + 2))).toReal := by
  by_contra hn
  push Not at hn
  set q : ℕ → ℝ := fun k => (crossT F (al k) (be k)).toReal with hq
  have h1 : ∀ m : ℕ, Real.exp (1 / 4) ^ m * q (2 * m) ≤ q 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hn (2 * m)).le (by positivity)
  have hc : 0 < (crossT F (7 / 8) (9 / 8)).toReal := ENNReal.toReal_pos h.pos.ne' ((h.low 0).trans_lt (h.ne_top 0).lt_top).ne
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (q 0 / (crossT F (7 / 8) (9 / 8)).toReal) (Real.one_lt_exp_iff.2 (by norm_num : (0 : ℝ) < 1 / 4))
  rw [div_lt_iff₀ hc] at hm
  have h2 : (crossT F (7 / 8) (9 / 8)).toReal ≤ q (2 * m) := ENNReal.toReal_mono (h.ne_top _) (h.low _)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.exp (1 / 4) ^ m)
  linarith [h1 m]

/-! ### Scaling -/

theorem crossT_scale {F G : Space d × Space d → ℝ≥0∞} {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (h : ∀ x y, F (r • x, r • y) = ENNReal.ofReal k * G (x, y)) (α β : ℝ) :
    crossT F (r * α) (r * β) = ENNReal.ofReal k * crossT G α β := by
  have hc : ∀ (t : ℝ) (x : Space d), r • x ∈ cbox 0 (r * t) ↔ x ∈ cbox 0 t := fun t x => forall_congr' fun i => by
    simp only [PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul, abs_of_pos hr, mul_le_mul_iff_right₀ hr]
  have ho : ∀ (t : ℝ) (x : Space d), r • x ∈ obox 0 (r * t) ↔ x ∈ obox 0 t := fun t x => forall_congr' fun i => by
    simp only [PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]
  have hs : ∀ (t : ℝ) (x : Space d), r • x ∈ lsph 0 (r * t) ↔ x ∈ lsph 0 t := fun t x => and_congr (hc t x) (not_congr (ho t x))
  have hi : ∀ x : Space d, r • r⁻¹ • x = x := fun x => smul_inv_smul₀ hr.ne' x
  rw [mul_crossT (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  apply le_antisymm
  · exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => (crossT_le ((hc _ _).2 hx) ((hs _ _).2 hy)).trans (h x y).le
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    rw [← hi x] at hx ⊢
    rw [← hi y] at hy ⊢
    rw [h]
    exact (iInf₂_le _ ((hc _ _).1 hx)).trans (iInf₂_le _ ((hs _ _).1 hy))

/-! ### The ratio -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- the event on which index, cost and `u` are known up to a small factor -/
def Evt (M : Ω → Space d × Space d → ℝ≥0∞) (u : Ω → ℝ) (t : ℕ × ℤ × ℤ) : Set Ω :=
  {ω | crossT (M ω) (al t.1) (be t.1) ≤ ENNReal.ofReal (Real.exp (1 / 4) * Real.exp ((t.2.1 + 1) / 8)) ∧ ENNReal.ofReal (Real.exp (t.2.1 / 8)) ≤ crossT (M ω) (al (t.1 + 2)) (be (t.1 + 2)) ∧
    Real.exp (t.2.2 / 8) ≤ u ω ∧ u ω ≤ Real.exp ((t.2.2 + 1) / 8)}

theorem exists_level {x : ℝ} (hx : 0 < x) : ∃ l : ℤ, Real.exp (l / 8) ≤ x ∧ x ≤ Real.exp ((l + 1) / 8) := by
  refine ⟨⌊8 * Real.log x⌋, ?_, ?_⟩
  · rw [← Real.le_log_iff_exp_le hx]; linarith [Int.floor_le (8 * Real.log x)]
  · rw [← Real.log_le_iff_le_exp hx]; linarith [Int.lt_floor_add_one (8 * Real.log x)]

omit [MeasurableSpace Ω] in
theorem exists_evt {M : Ω → Space d × Space d → ℝ≥0∞} {u : Ω → ℝ} {ω : Ω} (h : Nice (M ω)) (hu : 0 < u ω) : ∃ t, ω ∈ Evt M u t := by
  obtain ⟨k, hk⟩ := exists_step h
  obtain ⟨l, hl, hl'⟩ := exists_level (h.toReal_pos (k + 2))
  obtain ⟨l', h1, h2⟩ := exists_level hu
  refine ⟨(k, l, l'), ?_, (ENNReal.ofReal_le_iff_le_toReal (h.ne_top _)).2 hl, h1, h2⟩
  exact (ENNReal.le_ofReal_iff_toReal_le (h.ne_top _) (by positivity)).2 (hk.trans (mul_le_mul_of_nonneg_left hl' (Real.exp_pos _).le))

/-- **The ratio of two pairs which are comparable with the same constant.** -/
theorem ratio_le {P : Measure Ω} [IsProbabilityMeasure P] {C r : ℝ} (hC : 1 ≤ C) (hr : 0 < r) {M₁ M₂ : Ω → Space d × Space d → ℝ≥0∞} {T₁ T₂ : ℕ → Ω → Space d × Space d → ℝ≥0∞} {u : Ω → ℝ} (hu : ∀ ω, 0 < u ω) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (hM : ∀ᵐ ω ∂P, ∀ x y, M₁ ω (r • x, r • y) = ENNReal.ofReal (u ω) * M₂ ω (x, y)) (hT : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ x y, T₁ n ω (r • x, r • y) = ENNReal.ofReal (κ n * u ω) * T₂ n ω (x, y))
    (hN : ∀ᵐ ω ∂P, Nice (M₂ ω)) (h1 : Cmp P C (fun _ => M₁) T₁) (h2 : Cmp P C T₂ fun _ => M₂) : ∀ᶠ n in atTop, κ n ≤ C ^ 2 * Real.exp 1 := by
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨t, ht⟩ : ∃ t, P (Evt M₂ u t) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h3 : P (⋃ t, Evt M₂ u t)ᶜ = 0 := ae_iff.1 (hN.mono fun ω hω => mem_iUnion.2 (exists_evt hω (hu ω)))
    have h4 : P univ ≤ 0 := by
      rw [← union_compl_self (⋃ t, Evt M₂ u t)]
      exact (measure_union_le _ _).trans (by rw [measure_iUnion_null hn, h3, zero_add])
    simp at h4
  obtain ⟨k, l, l'⟩ := t
  set b : ℝ := Real.exp (l / 8) with hb
  set u₀ : ℝ := Real.exp (l' / 8) with hu₀
  have hb0 : 0 < b := Real.exp_pos _
  have hu0 : 0 < u₀ := Real.exp_pos _
  have hs0 := sh_mem k
  have hs1 := sh_lt k
  have hs2 := sh_lt (k + 1)
  have hs3 := sh_mem (k + 2)
  have hs3' := sh_mem (k + 1)
  have t1 := h1 (r * al k) (r * al (k + 1)) (r * be (k + 1)) (r * be k) (Real.exp (1 / 2) * (u₀ * b)) (C * (Real.exp (3 / 4) * (u₀ * b))) (mul_pos hr (by unfold al; linarith))
    (mul_lt_mul_of_pos_left (by unfold al; linarith) hr) (mul_lt_mul_of_pos_left (by unfold al be; linarith) hr) (mul_lt_mul_of_pos_left (by unfold be; linarith) hr) (by positivity)
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by norm_num)) (by positivity)) hC0)
  have t2 := h2 (al (k + 1)) (al (k + 2)) (be (k + 2)) (be (k + 1)) (C⁻¹ * (Real.exp (-(1 / 8)) * b)) b (by unfold al; linarith) (by unfold al; linarith [show sh (k + 2) < sh (k + 1) from hs2]) (by unfold al be; linarith)
    (by unfold be; linarith [show sh (k + 2) < sh (k + 1) from hs2]) (by positivity) (by
      rw [mul_inv_cancel_left₀ hC0.ne']
      exact mul_lt_of_lt_one_left hb0 (by rw [Real.exp_lt_one_iff]; norm_num))
  have t3 := t1.add t2
  rw [add_zero] at t3
  filter_upwards [hT, t3.eventually (gt_mem_nhds (pos_iff_ne_zero.2 ht))] with n hTn hn
  by_contra hκn
  push Not at hκn
  refine absurd hn (not_lt.2 (le_trans (measure_mono_ae ?_) (measure_union_le _ _)))
  filter_upwards [hM, hTn] with ω hMω hTω hω
  obtain ⟨e1, e2, e3, e4⟩ := hω
  have huω := hu ω
  by_cases hbad : ENNReal.ofReal b ≤ crossT (M₂ ω) (al (k + 2)) (be (k + 2)) ∧ crossT (T₂ n ω) (al (k + 1)) (be (k + 1)) ≤ ENNReal.ofReal (C⁻¹ * (Real.exp (-(1 / 8)) * b))
  · exact Or.inr ⟨hbad.2, hbad.1⟩
  refine Or.inl ⟨?_, ?_⟩
  · rw [crossT_scale hr huω hMω]
    refine (mul_le_mul_right e1 _).trans ?_
    rw [← ENNReal.ofReal_mul huω.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e5 : Real.exp (1 / 2) * (u₀ * b) = Real.exp ((l' + 1) / 8) * (Real.exp (1 / 4) * Real.exp ((l + 1) / 8)) := by
      rw [hb, hu₀, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right e4 (by positivity)).trans e5.ge
  · have e6 : ENNReal.ofReal (C⁻¹ * (Real.exp (-(1 / 8)) * b)) < crossT (T₂ n ω) (al (k + 1)) (be (k + 1)) := not_le.1 fun h => hbad ⟨e2, h⟩
    rw [crossT_scale hr (mul_pos (hκ n) huω) hTω]
    refine le_trans ?_ (mul_le_mul_right e6.le _)
    rw [← ENNReal.ofReal_mul (mul_pos (hκ n) huω).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e7 : C * (Real.exp (3 / 4) * (u₀ * b)) = C ^ 2 * Real.exp (7 / 8) * u₀ * (C⁻¹ * (Real.exp (-(1 / 8)) * b)) := by
      rw [show (3 / 4 : ℝ) = 7 / 8 + -(1 / 8) by norm_num, Real.exp_add]; field_simp
    rw [e7]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul (le_trans ?_ hκn.le) e3 hu0.le (hκ n).le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by norm_num)) (by positivity)

end AlmostSureLFPP.Kap
