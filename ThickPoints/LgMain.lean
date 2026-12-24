import ThickPoints.LgChain
import ThickPoints.StatementBCheckPath

/-! # A short polygon from a crossing: the proof (step L7b) -/

set_option autoImplicit false
open Set PositiveQMetric HigherDimLQGMetric
open scoped unitInterval ENNReal

namespace ThickPoints.Lg

variable {d : ℕ}

/-- The closed grid cube of side `r` with the index `k`, in `Q_2`. -/
def cell (r : ℝ) (k : Fin d → ℕ) : Set (Space d) := {x | ∀ i, -2 + k i * r ≤ x i ∧ x i ≤ -2 + (k i + 1) * r}

theorem isClosed_cell (r : ℝ) (k : Fin d → ℕ) : IsClosed (cell r k) := by
  have : cell r k = ⋂ i, {x : Space d | -2 + k i * r ≤ x i} ∩ {x : Space d | x i ≤ -2 + (k i + 1) * r} := by ext; simp [cell]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem convex_cell (r : ℝ) (k : Fin d → ℕ) : Convex ℝ (cell r k) := by
  intro x hx y hy a b ha hb hab i
  have h : (a • x + b • y) i = a * x i + b * y i := by simp
  obtain rfl : b = 1 - a := by linarith
  rw [h]
  constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

theorem norm_sub_le_of_cell {r : ℝ} (hr : 0 ≤ r) {k : Fin d → ℕ} {x y : Space d} (hx : x ∈ cell r k) (hy : y ∈ cell r k) : ‖x - y‖ ≤ √d * r := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hr, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(x - y) i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
        have h1 := hx i; have h2 := hy i
        rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        exact sq_le_sq' (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
    _ = d * r ^ 2 := by simp

theorem cell_subset (n : ℕ) (k : Fin d → Fin (4 * 2 ^ n)) : cell ((2 : ℝ)⁻¹ ^ n) (fun i => (k i : ℕ)) ⊆ cube 2 := by
  intro x hx i
  have h := hx i
  have h1 : ((k i : ℕ) : ℝ) + 1 ≤ 4 * 2 ^ n := by exact_mod_cast (k i).2
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have h2 : (4 * 2 ^ n : ℝ) * (2 : ℝ)⁻¹ ^ n = 4 := by rw [mul_assoc, ← mul_pow]; norm_num
  have h3 := mul_le_mul_of_nonneg_right h1 hr.le
  have h4 : 0 ≤ ((k i : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n := by positivity
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem exists_cell (n : ℕ) {x : Space d} (hx : x ∈ cube 2) : ∃ k : Fin d → Fin (4 * 2 ^ n), x ∈ cell ((2 : ℝ)⁻¹ ^ n) (fun i => (k i : ℕ)) := by
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ i, ∃ k : Fin (4 * 2 ^ n), -2 + ((k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ x i ∧ x i ≤ -2 + (((k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := by
    intro i
    obtain ⟨h3, h4⟩ := abs_le.1 (hx i)
    have hx' : x i = -2 + ((x i + 2) * 2 ^ n) * (2 : ℝ)⁻¹ ^ n := by rw [mul_assoc, h2]; ring
    rcases eq_or_lt_of_le h4 with h | h
    · refine ⟨⟨4 * 2 ^ n - 1, by have : 0 < 2 ^ n := Nat.two_pow_pos n; omega⟩, ?_⟩
      have h5 : ((4 * 2 ^ n - 1 : ℕ) : ℝ) = 4 * 2 ^ n - 1 := by
        rw [Nat.cast_sub (by have : 0 < 2 ^ n := Nat.two_pow_pos n; omega)]; push_cast; ring
      simp only [h5, h]
      constructor <;> nlinarith
    · have h0 : 0 ≤ (x i + 2) * 2 ^ n := mul_nonneg (by linarith) hR.le
      refine ⟨⟨⌊(x i + 2) * 2 ^ n⌋₊, (Nat.floor_lt h0).2 ?_⟩, ?_, ?_⟩
      · push_cast; exact mul_lt_mul_of_pos_right (by linarith) hR
      · have := mul_le_mul_of_nonneg_right (Nat.floor_le h0) hr.le
        simp only; linarith
      · have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((x i + 2) * 2 ^ n)).le hr.le
        simp only; linarith
  choose k hk using key
  exact ⟨k, hk⟩

theorem height_le {f : Space d → ℝ} (hf : Continuous f) (P : Curve d) (t : I) : height f P ≤ f (P t) :=
  ciInf_le (isCompact_range (hf.comp P.continuous)).bddBelow t

theorem stL7bNear : StL7bNear := by
  intro d ξ hξ f hf P hP n o ho
  set r : ℝ := (2 : ℝ)⁻¹ ^ n with hr
  have hr0 : 0 ≤ r := by positivity
  set S : Set (Space d) := {z | z ∈ cube 2 ∧ ∃ s, ‖z - P s‖ ≤ √d * r} with hSdef
  set M : ℝ := Real.exp (-ξ * (height f P - o)) with hM
  have hlow : ∀ z ∈ S, height f P - o ≤ f z := by
    rintro z ⟨hz, s, hs⟩
    linarith [height_le hf P s, (abs_le.1 (ho z hz (P s) (hP s) hs)).1]
  have hw : ∀ z ∈ S, Real.exp (-ξ * f z) ≤ M := fun z hz => Real.exp_le_exp.2 (by nlinarith [hlow z hz])
  have hext : ∀ s : ℝ, IccExtend zero_le_one P s = P (projIcc 0 1 zero_le_one s) := fun s => rfl
  have hJ := chain (fun k : Fin d → Fin (4 * 2 ^ n) => cell r (fun i => (k i : ℕ))) (fun k => isClosed_cell _ _)
    (IccExtend zero_le_one P) (P.continuous.Icc_extend' (h := zero_le_one (α := ℝ)))
    (Joined (fun z => Real.exp (-ξ * f z)) S (ENNReal.ofReal (M * (√d * r)))) (fun _ _ _ _ h => Joined.mono h)
    (fun k s _ t _ h1 h2 => joined_segment (Real.exp_pos _).le (fun z hz => by
      have hz' := (convex_cell r _).segment_subset h1 h2 hz
      exact ⟨cell_subset n k hz', _, norm_sub_le_of_cell hr0 hz' h1⟩) hw (norm_sub_le_of_cell hr0 h1 h2))
    (fun _ _ _ _ _ => Joined.trans) _ Finset.univ rfl 0 ⟨le_rfl, zero_le_one⟩ (fun t _ => by
      obtain ⟨k, hk⟩ := exists_cell n (hP (projIcc 0 1 zero_le_one t))
      exact ⟨k, Finset.mem_univ _, hk⟩)
  obtain ⟨Q, hQ, hQ0, hQ1, hQS, hQl⟩ := hJ
  let P' : Curve d := ⟨fun t : I => Q t, continuousOn_iff_continuous_domRestrict.1 hQ⟩
  have hP' : ∀ t, P' t ∈ S := fun t => hQS t.2
  refine ⟨P', ?_, ?_, hP', le_ciInf fun t => hlow _ (hP' t), ?_⟩
  · exact hQ0.trans (IccExtend_left _ _)
  · exact hQ1.trans (IccExtend_right _ _)
  · have h1 : passageLength ξ f P' = weightedLength (fun z => Real.exp (-ξ * f z)) Q 0 1 :=
      weightedLength_congr fun s hs => IccExtend_of_mem zero_le_one _ hs
    rw [h1]
    refine hQl.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm n d]
    ring

/-- **L7b.** -/
theorem main_L7b : StL7b := by
  intro d _ ξ o n f hξ hf ho P hP
  obtain ⟨P', h0, h1, h2, -, h3⟩ := stL7bNear hξ.le f hf P hP.1 n o ho
  exact ⟨P', ⟨fun t => (h2 t).1, h0 ▸ hP.2.1, h1 ▸ hP.2.2⟩, h3⟩

/-- `A_n^ξ ≥ A_n - o - (d/ξ) t_n - ξ^{-1} log(√d 4^d)`. -/
theorem stL7bHeight : StL7bHeight := by
  intro d hd ξ hξ f hf n o ho
  suffices h : annularHeight f ≤ passageHeight ξ n f (crossings d) + o + d / ξ * bandTime n + ξ⁻¹ * Real.log (√d * 4 ^ d) by linarith
  refine (ST.annularHeight_le_iff hd hf).2 fun P hP => ?_
  obtain ⟨P', hP', hl⟩ := main_L7b hd n f hξ hf ho P hP
  obtain ⟨hpos, hfin⟩ := ST2.passageDist_crossings_pos_lt_top hd hf ξ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA : (0 : ℝ) < √d * 4 ^ d := by positivity
  have h1 : (passageDist ξ f (crossings d)).toReal ≤ √d * 4 ^ d * 2 ^ (d * n) * (2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (height f P - o)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((iInf₂_le P' hP').trans hl)
  have h2 := ST2.height_antitone hξ n (ENNReal.toReal_pos hpos.ne' hfin.ne) h1
  have h3 : (2 : ℝ) ^ n * (√d * 4 ^ d * 2 ^ (d * n) * (2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (height f P - o))) =
      √d * 4 ^ d * 2 ^ (d * n) * Real.exp (-ξ * (height f P - o)) := by
    have : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (√d * 4 ^ d * 2 ^ (d * n) * Real.exp (-ξ * (height f P - o))) * this
  rw [h3, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hA.ne' (by positivity), Real.log_exp, Real.log_pow] at h2
  have h4 : -ξ⁻¹ * (Real.log (√d * 4 ^ d) + ((d * n : ℕ) : ℝ) * Real.log 2 + -ξ * (height f P - o)) =
      height f P - o - d / ξ * bandTime n - ξ⁻¹ * Real.log (√d * 4 ^ d) := by
    unfold bandTime; push_cast; field_simp; ring
  rw [h4] at h2
  change _ ≤ passageHeight ξ n f (crossings d) at h2
  linarith

end ThickPoints.Lg
