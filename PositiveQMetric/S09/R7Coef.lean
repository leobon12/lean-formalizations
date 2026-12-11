import PositiveQMetric.S09.BridgedCoefficient

/-!
# Round 7: the coefficient bound with its constant chosen before the probability space

`max_penalty_coefficient_sq_le` (`PenaltyIncrement`) and `coefficient_clauses` (`BridgedCoefficient`) choose
their constant after the probability space `(Ω, P)`, although it depends only on `q, Λ₀, C₀, d` (resp.
`q, c₁, CY, CB, DZ, Cb, d`). The copy space changes with the depth `K`, and item 4 needs one constant for
all `K`. These are copies with the constant quantified first (proofs unchanged).
-/

noncomputable section

open Set MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

universe uΩ uι

/-- Copy of `max_penalty_coefficient_sq_le` with the constant chosen before `(Ω, P)`. -/
theorem r7_max_penalty_coefficient_sq_le_unif {q Λ₀ C₀ : ℝ} (hq : 0 < q) (hΛ₀ : 0 ≤ Λ₀)
    (hC₀ : 1 ≤ C₀) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type uΩ} {ι : Type uι} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (Pc : ι → Ω → ℝ) (K : ℕ) (u : ℝ),
      (K : ℝ) + 1 ≤ u → (s.card : ℝ) ≤ C₀ * 2 ^ (d * K) →
      (∀ S ∈ s, Measurable (Pc S)) → (∀ S ∈ s, ∀ ω, 0 ≤ Pc S ω) →
      (∀ S ∈ s, Integrable (fun ω => Real.exp (q * Pc S ω)) P) →
      (∀ S ∈ s, (∫ ω, Real.exp (q * Pc S ω) ∂P) ≤ Real.exp (Λ₀ * u)) →
      Integrable (fun ω => (s.sup' hs (fun S => Pc S ω)) ^ 2) P ∧
        (∫ ω, (s.sup' hs (fun S => Pc S ω)) ^ 2 ∂P) ≤ C * u ^ 2 := by
  set a := Real.log C₀ + d * Real.log 2 + Λ₀ with ha
  have ha0 : 0 ≤ a := by
    have := Real.log_nonneg hC₀
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  refine ⟨2 * (a / q) ^ 2 + 8 / q ^ 2, by positivity, ?_⟩
  intro Ω ι _ P _ s hs Pc K u hKu hcard hm h0 hint hmom
  have hu1 : 1 ≤ u := by have := Nat.cast_nonneg (α := ℝ) K; linarith
  have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hMsum : 1 ≤ ∑ S ∈ s, Real.exp (Λ₀ * u) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hcard1 (Real.one_le_exp (by positivity))
  obtain ⟨hI, hbound⟩ := sq_sup'_moment_le s hs Pc hm h0 hq (fun _ => Real.exp (Λ₀ * u))
    hint hmom hMsum
  refine ⟨hI, hbound.trans ?_⟩
  have hlog : Real.log (∑ S ∈ s, Real.exp (Λ₀ * u)) ≤ a * u := by
    rw [Finset.sum_const, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    have hc : Real.log (s.card : ℝ) ≤ Real.log C₀ + d * K * Real.log 2 := by
      have h2 : (0 : ℝ) < 2 ^ (d * K) := by positivity
      calc Real.log (s.card : ℝ) ≤ Real.log (C₀ * 2 ^ (d * K)) :=
            Real.log_le_log (by positivity) hcard
        _ = Real.log C₀ + d * K * Real.log 2 := by
            rw [Real.log_mul (by positivity) h2.ne', Real.log_pow]
            push_cast
            ring
    have hlC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hK : (K : ℝ) ≤ u := by linarith
    have hdK : (d : ℝ) * K * Real.log 2 ≤ d * u * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hl2
      exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
    have hlCu : Real.log C₀ ≤ Real.log C₀ * u := le_mul_of_one_le_right hlC hu1
    rw [ha]
    nlinarith
  have hlog0 : 0 ≤ Real.log (∑ S ∈ s, Real.exp (Λ₀ * u)) := Real.log_nonneg hMsum
  have hsq : (Real.log (∑ S ∈ s, Real.exp (Λ₀ * u)) / q) ^ 2 ≤ (a / q) ^ 2 * u ^ 2 := by
    rw [← mul_pow, div_mul_eq_mul_div]
    apply pow_le_pow_left₀ (div_nonneg hlog0 hq.le)
    exact div_le_div_of_nonneg_right hlog hq.le
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have h8 : 8 / q ^ 2 ≤ 8 / q ^ 2 * u ^ 2 := le_mul_of_one_le_right (by positivity) hu2
  nlinarith


/-- Copy of `coefficient_clauses` with `Aco` chosen before `(Ω, P)`. -/
theorem r7_coefficient_clauses_unif {q c₁ CY CB DZ Cb : ℝ} (hq : 0 < q)
    (hc₁ : 0 ≤ c₁) (hDZ : 0 ≤ DZ) (hCb : 1 ≤ Cb) (d : ℕ) :
    ∃ Aco : ℝ, 1 ≤ Aco ∧ ∀ {Ω : Type uΩ} {ι : Type uι} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι] (Pc : Fin 2 → ι → Ω → ℝ) (Yl Zs B : ι → Ω → ℝ) (K L : ℕ) (s : ℝ),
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
  obtain ⟨C, hC, hmax⟩ := r7_max_penalty_coefficient_sq_le_unif.{uΩ, uι} hq hΛ₀0
    (by linarith : (1 : ℝ) ≤ 2 * Cb) d
  refine ⟨max 1 (Real.sqrt C), le_max_left _ _, ?_⟩
  intro Ω ι _ P _ _ _ Pc Yl Zs B K L s hs hcard hPm hP1 hYm hZm hBm hPle hY hZ hB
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

#print axioms PositiveQMetric.r7_max_penalty_coefficient_sq_le_unif
#print axioms PositiveQMetric.r7_coefficient_clauses_unif
