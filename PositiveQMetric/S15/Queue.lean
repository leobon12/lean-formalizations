import Mathlib

/-!
# The logarithmic queue for span envelopes

SV-15.14, Lemma 13.14, paper text lines 3443–3451.  The queue and its
counting estimates are finite deterministic statements, before any use of
the annular Gaussian block inequality.
-/

noncomputable section

namespace PositiveQMetric.S15

/-- SV-15.14: taking logarithms turns the affine normalized envelope into
the maximum of a core arrival and a unit-ratio increment. -/
theorem log_envelope_le_max {A Aprev Y R a : ℝ}
    (hA : 0 ≤ A) (hprev : 0 ≤ Aprev) (hY : 0 ≤ Y) (hR : 0 < R)
    (hrec : A ≤ Y + Real.exp (-a) * R * Aprev) :
    Real.log (1 + A) ≤ max (Real.log (2 * (1 + Y)))
      (Real.log (1 + Aprev) - a + (Real.log R + Real.log 2)) := by
  let v := Real.exp (-a) * R * (1 + Aprev)
  have hv : 0 < v := by dsimp [v]; positivity
  have hsum : 1 + A ≤ (1 + Y) + v := by
    dsimp [v]
    nlinarith [mul_nonneg (Real.exp_pos (-a)).le hR.le]
  have hvlog : Real.log (2 * v) =
      Real.log (1 + Aprev) - a + (Real.log R + Real.log 2) := by
    dsimp [v]
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_ne_zero _) hR.ne', Real.log_exp]
    ring
  by_cases h : v ≤ 1 + Y
  · apply le_trans _ (le_max_left _ _)
    exact Real.log_le_log (by positivity) (by linarith)
  · rw [← hvlog]
    apply le_trans _ (le_max_right _ _)
    exact Real.log_le_log (by positivity) (by linarith)

/-- SV-15.14: the positive-part queue follows solely from the logarithmic
maximum bound.  The threshold is nonnegative as in the blueprint. -/
theorem queue_of_log_majorant {B Bprev W V a b : ℝ} (hb : 0 ≤ b)
    (hlog : B ≤ max W (Bprev - a + V)) :
    max (B - b) 0 ≤ max (W - b) 0 + max V 0 +
      max (max (Bprev - b) 0 - a) 0 := by
  have hW := le_max_left (W - b) 0
  have hV := le_max_left V 0
  have hP := le_max_left (Bprev - b) 0
  have hC := le_max_left (max (Bprev - b) 0 - a) 0
  have hW0 := le_max_right (W - b) 0
  have hV0 := le_max_right V 0
  have hC0 := le_max_right (max (Bprev - b) 0 - a) 0
  apply max_le _ (by linarith)
  have : max W (Bprev - a + V) ≤ b +
      (max (W - b) 0 + max V 0 + max (max (Bprev - b) 0 - a) 0) := by
    apply max_le <;> linarith
  linarith

/-- SV-15.14: the full displayed queue recurrence for the source variables. -/
theorem log_envelope_queue {A Aprev Y R a b : ℝ}
    (hA : 0 ≤ A) (hprev : 0 ≤ Aprev) (hY : 0 ≤ Y) (hR : 0 < R) (hb : 0 ≤ b)
    (hrec : A ≤ Y + Real.exp (-a) * R * Aprev) :
    max (Real.log (1 + A) - b) 0 ≤
      max (Real.log (2 * (1 + Y)) - b) 0 + max (Real.log R + Real.log 2) 0 +
        max (max (Real.log (1 + Aprev) - b) 0 - a) 0 :=
  queue_of_log_majorant hb (log_envelope_le_max hA hprev hY hR hrec)

/-- SV-15.14: a queue step spends `a` whenever the preceding state is at
least `a`.  Nonnegativity of that state also covers the other case. -/
theorem queue_step_charge {C Cnext Z a : ℝ} (hC : 0 ≤ C)
    (hrec : Cnext ≤ Z + max (C - a) 0) :
    Cnext + (if a ≤ C then a else 0) ≤ C + Z := by
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h)] at hrec
    linarith
  · rw [max_eq_right (by linarith)] at hrec
    linarith

/-- SV-15.14: the telescoped budget, retaining the nonnegative terminal
state rather than silently discarding it. -/
theorem queue_charge_budget {C Z : ℕ → ℝ} {a : ℝ}
    (hC : ∀ k, 0 ≤ C k)
    (hrec : ∀ k, C (k + 1) ≤ Z (k + 1) + max (C k - a) 0) (n : ℕ) :
    C n + ∑ k ∈ Finset.range n, (if a ≤ C k then a else 0) ≤
      C 0 + ∑ k ∈ Finset.range n, Z (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := queue_step_charge (hC n) (hrec n)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith

/-- SV-15.14: at most the initial mass plus total arrivals, divided by
`a`, can pay for states above the drift threshold. -/
theorem queue_high_state_count {C Z : ℕ → ℝ} {a : ℝ}
    (hC : ∀ k, 0 ≤ C k)
    (hrec : ∀ k, C (k + 1) ≤ Z (k + 1) + max (C k - a) 0) (n : ℕ) :
    a * ((Finset.range n).filter (fun k => a ≤ C k)).card ≤
      C 0 + ∑ k ∈ Finset.range n, Z (k + 1) := by
  classical
  have h := queue_charge_budget hC hrec n
  have heq : (∑ k ∈ Finset.range n, (if a ≤ C k then a else 0)) =
      a * (((Finset.range n).filter (fun k => a ≤ C k)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [heq] at h
  linarith [hC n]

/-- The shift from preceding queue states `0,…,n-1` to observed states
`1,…,n` costs at most one index. -/
theorem shifted_high_count_le (B : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    ((Finset.range n).filter (fun k => b + a < B (k + 1))).card ≤
      1 + ((Finset.range n).filter (fun k => a ≤ max (B k - b) 0)).card := by
  classical
  let source := (Finset.range n).filter (fun k => b + a < B (k + 1))
  let target := (Finset.range n).filter (fun k => a ≤ max (B k - b) 0)
  have hsub : (source.filter (fun k => k + 1 < n)).image (fun k => k + 1) ⊆ target := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hkS, hkn⟩ := Finset.mem_filter.mp hk
    have hkB := (Finset.mem_filter.mp hkS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,
      (show a ≤ B (k + 1) - b by linarith).trans (le_max_left _ _)⟩
  have hcard : (source.filter (fun k => k + 1 < n)).card ≤ target.card := by
    calc
      _ = ((source.filter (fun k => k + 1 < n)).image (fun k => k + 1)).card := by
        rw [Finset.card_image_of_injective _ (fun x y h => Nat.succ_injective h)]
      _ ≤ _ := Finset.card_le_card hsub
  have hlast : (source.filter (fun k => ¬ k + 1 < n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro k hk l hl
    have hk0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    have hl0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hk1 := (Finset.mem_filter.mp hk).2
    have hl1 := (Finset.mem_filter.mp hl).2
    simp only [Finset.mem_range] at hk0 hl0
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := source) (fun k => k + 1 < n)
  dsimp [source, target] at *
  omega

/-- SV-15.14: the observed logarithmic high states have the stated bound,
including the one-index shift. -/
theorem logarithmic_high_count {B Z : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hrec : ∀ k, max (B (k + 1) - b) 0 ≤
      Z (k + 1) + max (max (B k - b) 0 - a) 0) (n : ℕ) :
    (((Finset.range n).filter (fun k => b + a < B (k + 1))).card : ℝ) ≤
      1 + (max (B 0 - b) 0 + ∑ k ∈ Finset.range n, Z (k + 1)) / a := by
  have hbudget := queue_high_state_count (C := fun k => max (B k - b) 0)
    (fun k => le_max_right _ _) hrec n
  have hshift := shifted_high_count_le B a b n
  have hshift' : (((Finset.range n).filter (fun k => b + a < B (k + 1))).card : ℝ) ≤
      1 + (((Finset.range n).filter (fun k => a ≤ max (B k - b) 0)).card : ℝ) := by
    exact_mod_cast hshift
  apply hshift'.trans
  apply add_le_add le_rfl
  exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hbudget)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.log_envelope_queue
#print axioms PositiveQMetric.S15.queue_high_state_count
#print axioms PositiveQMetric.S15.logarithmic_high_count
