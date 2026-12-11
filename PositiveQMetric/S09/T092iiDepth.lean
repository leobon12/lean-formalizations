import PositiveQMetric.S05.DepthEvents
import PositiveQMetric.S04.RandomCore
import PositiveQMetric.S09.Inputs

/-!
# T09-2ii (2): the first good depth and its tail (SV-09.3, first half)

Lemma 9.1, paper text lines 1787–1801: "use the simultaneous lower-shell and oscillation events from a
first good depth `M_N` onward. They satisfy `P[M_N > M] ≤ C exp[−cM²/log(M+2)]`."

* `t092ii_sq_div_log_mono`: `m²/log(m+2)` is nondecreasing on `ℕ`;
* `t092ii_weight_tail`: the per-depth failure weights of `t092ii_shell_lower_depth` (`1` below `k₁`,
  `C 2^{dk} e^{-ck²/log(k+2)}` above) have tail sums `Σ_{k=m}^N w_k ≤ C_d e^{-c_d m²/log(m+2)}`,
  uniformly in `N`;
* `t092iiDepth E N`: the least `M ≤ N` such that the events `E k N` hold for all `M ≤ k ≤ N`
  (`N+1` on terminal failure), measurable (`measurable_t092iiDepth`), with
  `t092iiDepth_good` and the tail `t092iiDepth_tail` (no independence of the depth events);
* `t092ii_firstGoodDepthTail`: hence §9's named input `S05FirstGoodDepthTailInput` for `t092iiDepth E`
  whenever the per-depth failures are bounded by those weights.
-/

noncomputable section

open MeasureTheory Set Filter

namespace PositiveQMetric

/-- `m²/log(m+2)` is nondecreasing on `ℕ`. -/
theorem t092ii_sq_div_log_mono {m k : ℕ} (h : m ≤ k) :
    (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) ≤ (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast h
  have hlm : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
  have hlk : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  rw [div_le_div_iff₀ hlm hlk]
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlm2 : Real.log 2 ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hdiff : Real.log ((k : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) + ((k : ℝ) - m) / ((m : ℝ) + 2) := by
    have h1 : Real.log (((k : ℝ) + 2) / ((m : ℝ) + 2)) =
        Real.log ((k : ℝ) + 2) - Real.log ((m : ℝ) + 2) :=
      Real.log_div (by linarith) (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 2) / ((m : ℝ) + 2) by positivity)
    have e : ((k : ℝ) + 2) / ((m : ℝ) + 2) - 1 = ((k : ℝ) - m) / ((m : ℝ) + 2) := by
      field_simp
      ring
    linarith
  have hfrac : (m : ℝ) ^ 2 * (((k : ℝ) - m) / ((m : ℝ) + 2)) ≤ (m : ℝ) * ((k : ℝ) - m) := by
    have hq : (m : ℝ) ^ 2 / ((m : ℝ) + 2) ≤ m := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have e : (m : ℝ) ^ 2 * (((k : ℝ) - m) / ((m : ℝ) + 2)) =
        (m : ℝ) ^ 2 / ((m : ℝ) + 2) * ((k : ℝ) - m) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hq (by linarith)
  have hA : (m : ℝ) ^ 2 * Real.log ((k : ℝ) + 2) ≤
      (m : ℝ) ^ 2 * Real.log ((m : ℝ) + 2) + (m : ℝ) * ((k : ℝ) - m) := by
    have := mul_le_mul_of_nonneg_left hdiff (sq_nonneg (m : ℝ))
    nlinarith
  have hmkm : 0 ≤ (m : ℝ) * ((k : ℝ) - m) := mul_nonneg hm0 (by linarith)
  have hB : (m : ℝ) ^ 2 * Real.log ((m : ℝ) + 2) + (m : ℝ) * ((k : ℝ) - m) ≤
      (k : ℝ) ^ 2 * Real.log ((m : ℝ) + 2) := by
    have hk2 : (k : ℝ) ^ 2 = (m : ℝ) ^ 2 + 2 * ((m : ℝ) * ((k : ℝ) - m)) + ((k : ℝ) - m) ^ 2 := by
      ring
    rw [hk2]
    have h3 : (m : ℝ) * ((k : ℝ) - m) ≤ 2 * ((m : ℝ) * ((k : ℝ) - m)) * Real.log ((m : ℝ) + 2) := by
      nlinarith
    have h4 : 0 ≤ ((k : ℝ) - m) ^ 2 * Real.log ((m : ℝ) + 2) := by positivity
    nlinarith
  linarith

/-- **Tail sums of the per-depth shell failure weights**, uniformly in the cutoff. -/
theorem t092ii_weight_tail (d : ℕ) {Cw cw : ℝ} (hCw : 0 ≤ Cw) (hcw : 0 < cw) (k₁ : ℕ) :
    ∃ Cd cd : ℝ, 0 < Cd ∧ 0 < cd ∧ ∀ m N : ℕ,
      ∑ k ∈ Finset.Icc m N, (if k < k₁ then (1 : ℝ) else shellFailureWeight d Cw cw k) ≤
        Cd * Real.exp (-cd * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) := by
  set a : ℝ := (d : ℝ) * Real.log 2 with ha
  set g : ℕ → ℝ := fun k => Real.exp (a * (k : ℝ) - (cw / 2) * (k : ℝ) ^ 2 /
    Real.log ((k : ℝ) + 2)) with hg
  have hgs : Summable g := summable_goodDepth_weight (C := a) (half_pos hcw)
  have hg0 : ∀ k, 0 ≤ g k := fun k => (Real.exp_pos _).le
  set S : ℝ := ∑' k, g k with hS
  have hS0 : 0 ≤ S := tsum_nonneg hg0
  set e₀ : ℝ := Real.exp (-(cw / 2) * (k₁ : ℝ) ^ 2 / Real.log 2) with he₀
  have he₀ : 0 < e₀ := Real.exp_pos _
  refine ⟨(k₁ : ℝ) / e₀ + Cw * S + 1, cw / 2, by positivity, half_pos hcw, fun m N => ?_⟩
  set em : ℝ := Real.exp (-(cw / 2) * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)) with hem
  have hem0 : 0 < em := Real.exp_pos _
  have hterm : ∀ k ∈ Finset.Icc m N,
      (if k < k₁ then (1 : ℝ) else shellFailureWeight d Cw cw k) ≤
        (if k < k₁ then em / e₀ else 0) + Cw * em * g k := by
    intro k hk
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk₁ : k < k₁
    · simp only [hk₁, ite_true]
      have hm₁ : m < k₁ := lt_of_le_of_lt hmk hk₁
      have hle : e₀ ≤ em := by
        apply Real.exp_le_exp.mpr
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlm : Real.log 2 ≤ Real.log ((m : ℝ) + 2) :=
          Real.log_le_log (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
        have hmm : (m : ℝ) ^ 2 ≤ (k₁ : ℝ) ^ 2 := by
          have : (m : ℝ) ≤ k₁ := by exact_mod_cast hm₁.le
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h1 : (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2) ≤ (k₁ : ℝ) ^ 2 / Real.log 2 :=
          div_le_div₀ (by positivity) hmm hl2 hlm
        have hc : 0 < cw / 2 := half_pos hcw
        rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 hc.le
      have h1 : 1 ≤ em / e₀ := (one_le_div he₀).mpr hle
      have h2 : 0 ≤ Cw * em * g k := by have := hg0 k; positivity
      linarith
    · simp only [hk₁, ite_false, zero_add]
      unfold shellFailureWeight
      have hmono := t092ii_sq_div_log_mono hmk
      have hsplit : Real.exp ((d : ℝ) * k * Real.log 2 - cw * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) =
          g k * Real.exp (-(cw / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) := by
        rw [hg]
        simp only
        rw [← Real.exp_add]
        congr 1
        rw [ha]
        ring
      rw [hsplit]
      have hle : Real.exp (-(cw / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)) ≤ em := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff, mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hmono (half_pos hcw).le
      have := hg0 k
      calc Cw * (g k * Real.exp (-(cw / 2) * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2)))
          ≤ Cw * (g k * em) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle this) hCw
        _ = Cw * em * g k := by ring
  have hsum1 : ∑ k ∈ Finset.Icc m N, (if k < k₁ then em / e₀ else 0) ≤ (k₁ : ℝ) * (em / e₀) := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc m N).filter (fun k => k < k₁) ⊆ Finset.range k₁ := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr hk.2
    calc ∑ k ∈ (Finset.Icc m N).filter (fun k => k < k₁), em / e₀
        ≤ ∑ k ∈ Finset.range k₁, em / e₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (k₁ : ℝ) * (em / e₀) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : ∑ k ∈ Finset.Icc m N, Cw * em * g k ≤ Cw * em * S := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hgs.sum_le_tsum _ (fun k _ => hg0 k)) (by positivity)
  calc ∑ k ∈ Finset.Icc m N, (if k < k₁ then (1 : ℝ) else shellFailureWeight d Cw cw k)
      ≤ ∑ k ∈ Finset.Icc m N, ((if k < k₁ then em / e₀ else 0) + Cw * em * g k) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.Icc m N, (if k < k₁ then em / e₀ else 0) +
          ∑ k ∈ Finset.Icc m N, Cw * em * g k := Finset.sum_add_distrib
    _ ≤ (k₁ : ℝ) * (em / e₀) + Cw * em * S := add_le_add hsum1 hsum2
    _ ≤ ((k₁ : ℝ) / e₀ + Cw * S + 1) * em := by
        have : (k₁ : ℝ) * (em / e₀) = (k₁ : ℝ) / e₀ * em := by ring
        nlinarith
    _ = _ := by rw [hem]

/-- The events `E k N` hold at every depth `M ≤ k ≤ N`. -/
def t092iiGoodFrom {Ω : Type*} (E : ℕ → ℕ → Set Ω) (N M : ℕ) : Set Ω :=
  ⋂ k ∈ Finset.Icc M N, E k N

/-- **The first good depth** (`N+1` on terminal failure). -/
def t092iiDepth {Ω : Type*} (E : ℕ → ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℕ :=
  firstGoodDepth 0 N (t092iiGoodFrom E N) ω

theorem measurableSet_t092iiGoodFrom {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → ℕ → Set Ω}
    (hE : ∀ k N, MeasurableSet (E k N)) (N M : ℕ) : MeasurableSet (t092iiGoodFrom E N M) :=
  Finset.measurableSet_biInter _ fun k _ => hE k N

theorem measurable_t092iiDepth {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → ℕ → Set Ω}
    (hE : ∀ k N, MeasurableSet (E k N)) (N : ℕ) : Measurable (t092iiDepth E N) :=
  measurable_firstGoodDepth 0 N (measurableSet_t092iiGoodFrom hE N)

theorem t092iiDepth_le {Ω : Type*} (E : ℕ → ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    t092iiDepth E N ω ≤ N + 1 :=
  firstGoodDepth_le_succ 0 N _ ω

/-- From the first good depth on, every depth is good. -/
theorem t092iiDepth_good {Ω : Type*} {E : ℕ → ℕ → Set Ω} {N k : ℕ} {ω : Ω}
    (h1 : t092iiDepth E N ω ≤ k) (h2 : k ≤ N) : ω ∈ E k N := by
  have hle : t092iiDepth E N ω ≤ N := h1.trans h2
  have hg := (firstGoodDepth_good hle).2
  have hmem : k ∈ Finset.Icc (t092iiDepth E N ω) N := Finset.mem_Icc.mpr ⟨h1, h2⟩
  exact Set.mem_iInter₂.mp hg k hmem

/-- **The tail of the first good depth** by a union bound (no independence). -/
theorem t092iiDepth_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E : ℕ → ℕ → Set Ω) (m N : ℕ) :
    P.real {ω | m < t092iiDepth E N ω} ≤ ∑ k ∈ Finset.Icc m N, P.real (E k N)ᶜ := by
  by_cases hmN : m ≤ N
  · have hsub : {ω | m < t092iiDepth E N ω} ⊆ ⋃ k ∈ Finset.Icc m N, (E k N)ᶜ := by
      intro ω hω
      have h1 := firstGoodDepth_tail_subset (E := t092iiGoodFrom E N) (Nat.zero_le m) hmN hω
      simp only [t092iiGoodFrom, Set.mem_compl_iff, Set.mem_iInter, not_forall] at h1
      obtain ⟨k, hk, hkE⟩ := h1
      exact Set.mem_iUnion₂.mpr ⟨k, hk, hkE⟩
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  · have hempty : {ω | m < t092iiDepth E N ω} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have := t092iiDepth_le E N ω
      simp only [Set.mem_ofPred_eq] at hω
      omega
    rw [hempty, measureReal_empty]
    exact Finset.sum_nonneg fun k _ => measureReal_nonneg

/-- **§9's input `S05FirstGoodDepthTailInput` for the first good depth** of per-depth events with the
failure weights of Lemma 5.2. -/
theorem t092ii_firstGoodDepthTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (d : ℕ) {E : ℕ → ℕ → Set Ω} {Cw cw : ℝ} (hCw : 0 ≤ Cw) (hcw : 0 < cw)
    {k₁ : ℕ}
    (hfail : ∀ k N, k ≤ N → P.real (E k N)ᶜ ≤
      (if k < k₁ then 1 else shellFailureWeight d Cw cw k)) :
    S05FirstGoodDepthTailInput P (t092iiDepth E) := by
  obtain ⟨Cd, cd, hCd, hcd, htail⟩ := t092ii_weight_tail d hCw hcw k₁
  refine ⟨Cd, cd, hCd, hcd, fun N m => ?_⟩
  refine (t092iiDepth_tail P E m N).trans ((Finset.sum_le_sum fun k hk => ?_).trans (htail m N))
  exact hfail k N (Finset.mem_Icc.mp hk).2

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_sq_div_log_mono
#print axioms PositiveQMetric.t092ii_weight_tail
#print axioms PositiveQMetric.t092iiDepth_good
#print axioms PositiveQMetric.t092iiDepth_tail
#print axioms PositiveQMetric.t092ii_firstGoodDepthTail
