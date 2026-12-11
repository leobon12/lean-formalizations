import PositiveQMetric.S09.PenaltyIncrement

/-!
# The penalty-coefficient clauses of `S09BlockAnalytic` (SV-09.10, (9.7); bridged)

Blueprint SV-09.10: the coefficient `P_S` collects the crossing amplitude of the replacement
section, `log A ≤ C[s_n + log⁺ Y_S + Z*_S] + c B_{i,S}` (SV-09.5 with the coarse shift
`level_tail_shift`), so `1 ≤ P_{i,S} ≤ c₁ (1 + s + log⁺Y_S + Z*_S + B_S)`.

`coefficient_clauses` proves the two clauses of `S09BlockAnalytic` on the common coefficient
maximum `M = max_{i,S} P_{i,S}`:
`∫ M² ≤ (A_co (K + s + L + 1))²` and `P_{i,S} ≤ M`, with `A_co` fixed before every cutoff, from
three fixed exponential moments:
* the core budget `log⁺Y_S` (Proposition 8.2, `∫ e^{a log⁺Y} ≤ e^{C_Y L}`; owner §8),
* the random-depth correction `Z*` (SV-09.4, uniform in the cutoff: `correction_exp_moment_sharp`),
* the coarse increments `B_S` over depths `m..K` (Lemma 2.5, `≤ e^{C_B (K+1)}`; E-21),
and the block count `≤ C_b 2^{dK}`. No independence is used (exponential union bound).
-/

noncomputable section

open MeasureTheory

namespace PositiveQMetric

/-- `e^{a+b+c} ≤ e^{3a} + e^{3b} + e^{3c}`. -/
theorem exp_add_three_le (a b c : ℝ) :
    Real.exp (a + b + c) ≤ Real.exp (3 * a) + Real.exp (3 * b) + Real.exp (3 * c) := by
  have hm : a + b + c ≤ 3 * max a (max b c) := by
    have := le_max_left a (max b c)
    have := le_max_right a (max b c)
    have := le_max_left b c
    have := le_max_right b c
    linarith
  calc Real.exp (a + b + c) ≤ Real.exp (3 * max a (max b c)) := Real.exp_le_exp.mpr hm
    _ ≤ _ := by
      rcases le_total a (max b c) with h | h
      · rw [max_eq_right h]
        rcases le_total b c with h' | h'
        · rw [max_eq_right h']
          linarith [Real.exp_pos (3 * a), Real.exp_pos (3 * b)]
        · rw [max_eq_left h']
          linarith [Real.exp_pos (3 * a), Real.exp_pos (3 * c)]
      · rw [max_eq_left h]
        linarith [Real.exp_pos (3 * b), Real.exp_pos (3 * c)]

/-- **The coefficient clauses (SV-09.10).** -/
theorem coefficient_clauses {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι] {q c₁ CY CB DZ Cb : ℝ} (hq : 0 < q)
    (hc₁ : 0 ≤ c₁) (hDZ : 0 ≤ DZ) (hCb : 1 ≤ Cb) (d : ℕ) :
    ∃ Aco : ℝ, 1 ≤ Aco ∧ ∀ (Pc : Fin 2 → ι → Ω → ℝ) (Yl Zs B : ι → Ω → ℝ) (K L : ℕ) (s : ℝ),
      0 ≤ s → (Fintype.card ι : ℝ) ≤ Cb * 2 ^ (d * K) →
      (∀ i S, Measurable (Pc i S)) → (∀ ω i S, 1 ≤ Pc i S ω) →
      (∀ S, Measurable (Yl S)) → (∀ S, Measurable (Zs S)) → (∀ S, Measurable (B S)) →
      (∀ ω i S, Pc i S ω ≤ c₁ * (1 + s + Yl S ω + Zs S ω + B S ω)) →
      (∀ S, Integrable (fun ω => Real.exp (3 * (q * c₁) * Yl S ω)) P ∧
        (∫ ω, Real.exp (3 * (q * c₁) * Yl S ω) ∂P) ≤ Real.exp (CY * L)) →
      (∀ S, Integrable (fun ω => Real.exp (3 * (q * c₁) * Zs S ω)) P ∧
        (∫ ω, Real.exp (3 * (q * c₁) * Zs S ω) ∂P) ≤ DZ) →
      (∀ S, Integrable (fun ω => Real.exp (3 * (q * c₁) * B S ω)) P ∧
        (∫ ω, Real.exp (3 * (q * c₁) * B S ω) ∂P) ≤ Real.exp (CB * ((K : ℝ) + 1))) →
      Integrable (fun ω => (Finset.univ.sup' Finset.univ_nonempty
          (fun p : Fin 2 × ι => Pc p.1 p.2 ω)) ^ 2) P ∧
        (∫ ω, (Finset.univ.sup' Finset.univ_nonempty
          (fun p : Fin 2 × ι => Pc p.1 p.2 ω)) ^ 2 ∂P) ≤
            (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
        ∀ ω i S, Pc i S ω ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun p : Fin 2 × ι => Pc p.1 p.2 ω) := by
  set Λ₀ : ℝ := q * c₁ + (max CY 0 + max CB 0 + Real.log (1 + DZ) + Real.log 3) with hΛ₀
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlD : 0 ≤ Real.log (1 + DZ) := Real.log_nonneg (by linarith)
  have hΛ₀0 : 0 ≤ Λ₀ := by
    have := le_max_right CY 0; have := le_max_right CB 0
    rw [hΛ₀]; positivity
  obtain ⟨C, hC, hmax⟩ := max_penalty_coefficient_sq_le (P := P) (ι := Fin 2 × ι) hq hΛ₀0
    (by linarith : (1 : ℝ) ≤ 2 * Cb) d
  refine ⟨max 1 (Real.sqrt C), le_max_left _ _, ?_⟩
  intro Pc Yl Zs B K L s hs hcard hPm hP1 hYm hZm hBm hPle hY hZ hB
  set u : ℝ := (K : ℝ) + s + L + 1 with hu
  have hu1 : 1 ≤ u := by have := Nat.cast_nonneg (α := ℝ) K; have := Nat.cast_nonneg (α := ℝ) L
                         linarith
  have hcard2 : ((Finset.univ : Finset (Fin 2 × ι)).card : ℝ) ≤ 2 * Cb * 2 ^ (d * K) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  -- exponential moment of every coefficient
  have hmom : ∀ p : Fin 2 × ι, Integrable (fun ω => Real.exp (q * Pc p.1 p.2 ω)) P ∧
      (∫ ω, Real.exp (q * Pc p.1 p.2 ω) ∂P) ≤ Real.exp (Λ₀ * u) := by
    rintro ⟨i, S⟩
    set g : Ω → ℝ := fun ω => Real.exp (q * c₁ * (1 + s)) *
      (Real.exp (3 * (q * c₁) * Yl S ω) + Real.exp (3 * (q * c₁) * Zs S ω) +
        Real.exp (3 * (q * c₁) * B S ω)) with hg
    have hgi : Integrable g P := (((hY S).1.add (hZ S).1).add (hB S).1).const_mul _
    have hpt : ∀ ω, Real.exp (q * Pc i S ω) ≤ g ω := by
      intro ω
      have h1 : q * Pc i S ω ≤ q * c₁ * (1 + s) +
          (q * c₁ * Yl S ω + q * c₁ * Zs S ω + q * c₁ * B S ω) := by
        have := mul_le_mul_of_nonneg_left (hPle ω i S) hq.le
        linarith
      calc Real.exp (q * Pc i S ω) ≤ Real.exp (q * c₁ * (1 + s) +
            (q * c₁ * Yl S ω + q * c₁ * Zs S ω + q * c₁ * B S ω)) := Real.exp_le_exp.mpr h1
        _ = Real.exp (q * c₁ * (1 + s)) *
            Real.exp (q * c₁ * Yl S ω + q * c₁ * Zs S ω + q * c₁ * B S ω) := Real.exp_add _ _
        _ ≤ g ω := by
            rw [hg]
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            have := exp_add_three_le (q * c₁ * Yl S ω) (q * c₁ * Zs S ω) (q * c₁ * B S ω)
            simpa only [mul_assoc] using this
    have hPmS : Measurable (fun ω => Real.exp (q * Pc i S ω)) :=
      ((hPm i S).const_mul q).exp
    refine ⟨hgi.mono' hPmS.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω
    · have hint := integral_mono_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le) hgi
        (ae_of_all _ hpt)
      refine hint.trans ?_
      have hgval : (∫ ω, g ω ∂P) ≤ Real.exp (q * c₁ * (1 + s)) *
          (Real.exp (CY * L) + DZ + Real.exp (CB * ((K : ℝ) + 1))) := by
        have hYZ : Integrable (fun ω => Real.exp (3 * (q * c₁) * Yl S ω) +
            Real.exp (3 * (q * c₁) * Zs S ω)) P := (hY S).1.add (hZ S).1
        rw [hg, integral_const_mul, integral_add hYZ (hB S).1,
          integral_add (hY S).1 (hZ S).1]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [(hY S).2, (hZ S).2, (hB S).2]
      refine hgval.trans ?_
      have hLu : (L : ℝ) ≤ u := by have := Nat.cast_nonneg (α := ℝ) K; linarith
      have hKu : (K : ℝ) + 1 ≤ u := by have := Nat.cast_nonneg (α := ℝ) L; linarith
      have hsu : 1 + s ≤ u := by
        have := Nat.cast_nonneg (α := ℝ) K; have := Nat.cast_nonneg (α := ℝ) L; linarith
      have e1 : Real.exp (CY * L) ≤ Real.exp (max CY 0 * u) := Real.exp_le_exp.mpr (by
        have := le_max_left CY 0; have := le_max_right CY 0
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith)
      have e2 : Real.exp (CB * ((K : ℝ) + 1)) ≤ Real.exp (max CB 0 * u) := Real.exp_le_exp.mpr (by
        have := le_max_left CB 0; have := le_max_right CB 0
        have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
        nlinarith)
      have e3 : DZ ≤ Real.exp (Real.log (1 + DZ) * u) := by
        have : DZ ≤ Real.exp (Real.log (1 + DZ)) := by
          rw [Real.exp_log (by linarith)]; linarith
        exact this.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right hlD hu1))
      set Mx : ℝ := max CY 0 + max CB 0 + Real.log (1 + DZ) with hMx
      have hMx0 : 0 ≤ Mx := by
        have := le_max_right CY 0; have := le_max_right CB 0; rw [hMx]; positivity
      have esum : Real.exp (CY * L) + DZ + Real.exp (CB * ((K : ℝ) + 1)) ≤
          3 * Real.exp (Mx * u) := by
        have f1 : Real.exp (max CY 0 * u) ≤ Real.exp (Mx * u) := Real.exp_le_exp.mpr (by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have := le_max_right CB 0; rw [hMx]; linarith)
        have f2 : Real.exp (max CB 0 * u) ≤ Real.exp (Mx * u) := Real.exp_le_exp.mpr (by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have := le_max_right CY 0; rw [hMx]; linarith)
        have f3 : Real.exp (Real.log (1 + DZ) * u) ≤ Real.exp (Mx * u) := Real.exp_le_exp.mpr (by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have := le_max_right CY 0; have := le_max_right CB 0; rw [hMx]; linarith)
        linarith
      have h3 : (3 : ℝ) ≤ Real.exp (Real.log 3 * u) := by
        calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right hl3 hu1)
      calc Real.exp (q * c₁ * (1 + s)) * (Real.exp (CY * L) + DZ + Real.exp (CB * ((K : ℝ) + 1)))
          ≤ Real.exp (q * c₁ * u) * (Real.exp (Real.log 3 * u) * Real.exp (Mx * u)) := by
            apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsu
              (mul_nonneg hq.le hc₁))) _ (by positivity) (Real.exp_pos _).le
            exact esum.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
        _ = Real.exp (Λ₀ * u) := by
            rw [← Real.exp_add, ← Real.exp_add, hΛ₀]
            congr 1
            rw [hMx]
            ring
  obtain ⟨hI, hbd⟩ := hmax Finset.univ Finset.univ_nonempty (fun p ω => Pc p.1 p.2 ω) K u
    (by linarith [show (K : ℝ) + 1 ≤ u by have := Nat.cast_nonneg (α := ℝ) L; linarith])
    hcard2 (fun p _ => hPm p.1 p.2) (fun p _ ω => le_trans zero_le_one (hP1 ω p.1 p.2))
    (fun p _ => (hmom p).1) (fun p _ => (hmom p).2)
  refine ⟨hI, hbd.trans ?_, fun ω i S => Finset.le_sup' (fun p : Fin 2 × ι => Pc p.1 p.2 ω)
    (Finset.mem_univ (i, S))⟩
  have hsq : C ≤ (max 1 (Real.sqrt C)) ^ 2 := by
    have := Real.sq_sqrt hC.le
    nlinarith [le_max_right 1 (Real.sqrt C), Real.sqrt_nonneg C]
  calc C * u ^ 2 ≤ (max 1 (Real.sqrt C)) ^ 2 * u ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.exp_add_three_le
#print axioms PositiveQMetric.coefficient_clauses
