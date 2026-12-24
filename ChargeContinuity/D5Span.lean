import Mathlib

/-!
# The span recursion (deterministic part of Lemma 4.4, p. 21-22 of the paper)

`s j > 0` are the local units, `G j` says that level `j` is good, `T j` are the spans of one path.
The set `goodIndices G s L n` of indices depends on the units and the good levels only, **not on the
path**: `n / 2 ≤ card` (`half_le_card`), all of them are good levels, and
`T i ≤ (θ ^ (-1/3) + 2 B) s i` for every path whose recursion holds on the levels `(i - n/3, i]`
(`span_le`, `span_le_ennreal`).  `span_recursion` has all constants in the order of use.
-/

open Finset

namespace ChargeContinuity.D5

open scoped Classical ENNReal

/-! ### The one-sided maximal inequality on the integers, with constant one -/

/-- The ends `i ≤ N` of an interval `(i - l, i]` with average `> c` have number `≤ (total mass) / c`. -/
theorem maximal {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    c * #{i ∈ Ioc 0 N | ∃ l ≤ i, c * l < ∑ j ∈ Ioc (i - l) i, a j} ≤ ∑ j ∈ Ioc 0 N, a j := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    by_cases hb : ∃ l ≤ N, c * l < ∑ j ∈ Ioc (N - l) N, a j
    · obtain ⟨l, hl, hlt⟩ := hb
      have hl0 : 0 < l := by
        rcases Nat.eq_zero_or_pos l with rfl | h
        · simp at hlt
        · exact h
      have h1 := ih (N - l) (by omega)
      have hsplit : Ioc 0 N = Ioc 0 (N - l) ∪ Ioc (N - l) N :=
        (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.sub_le _ _)).symm
      have hdisj : Disjoint (Ioc 0 (N - l)) (Ioc (N - l) N) := by
        rw [Finset.disjoint_left]; intro x; simp only [mem_Ioc]; omega
      have hcard : (#{i ∈ Ioc 0 N | ∃ l ≤ i, c * l < ∑ j ∈ Ioc (i - l) i, a j} : ℝ) ≤
          #{i ∈ Ioc 0 (N - l) | ∃ l ≤ i, c * l < ∑ j ∈ Ioc (i - l) i, a j} + l := by
        have h2 : #{i ∈ Ioc 0 N | ∃ l ≤ i, c * l < ∑ j ∈ Ioc (i - l) i, a j} ≤
            #{i ∈ Ioc 0 (N - l) | ∃ l ≤ i, c * l < ∑ j ∈ Ioc (i - l) i, a j} + l := by
          rw [hsplit, filter_union]
          refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
          refine (card_filter_le _ _).trans ?_
          rw [Nat.card_Ioc]; omega
        exact_mod_cast h2
      have h3 := mul_le_mul_of_nonneg_left hcard hc
      rw [hsplit, sum_union hdisj, ← hsplit]
      linarith
    · have h1 := ih (N - 1) (by omega)
      have hI : Ioc 0 N = insert N (Ioc 0 (N - 1)) := by
        ext x; simp only [mem_insert, mem_Ioc]; omega
      have hn : N ∉ Ioc 0 (N - 1) := by simp only [mem_Ioc]; omega
      rw [hI, filter_insert, ite_eq_right hb, sum_insert hn]
      linarith [ha N]

/-! ### The good indices -/

/-- `i` is a good level, and on every interval `(i - l, i]`, `l ≤ m`, at least half of the levels are
good and the logarithm of the unit has variation at most `L * l`. -/
def IsGoodIndex (G : ℕ → Prop) (s : ℕ → ℝ) (L : ℝ) (m i : ℕ) : Prop :=
  G i ∧ ∀ l ≤ m, 2 * #{j ∈ Ioc (i - l) i | ¬ G j} ≤ l ∧
    ∑ j ∈ Ioc (i - l) i, |Real.log (s j / s (j - 1))| ≤ L * l

/-- The good indices in `[n, 2n]`, with intervals of length up to `n / 3`. -/
noncomputable def goodIndices (G : ℕ → Prop) (s : ℕ → ℝ) (L : ℝ) (n : ℕ) : Finset ℕ :=
  {i ∈ Icc n (2 * n) | IsGoodIndex G s L (n / 3) i}

theorem goodIndices_subset (G : ℕ → Prop) (s : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    goodIndices G s L n ⊆ Icc n (2 * n) := filter_subset _ _

theorem good_of_mem {G : ℕ → Prop} {s : ℕ → ℝ} {L : ℝ} {n i : ℕ} (hi : i ∈ goodIndices G s L n) :
    G i := (mem_filter.1 hi).2.1

/-- **Number of good indices.** Bad levels in `[1, 2n]`: at most `α n`; variation as in (4.6). -/
theorem le_card {G : ℕ → Prop} {s : ℕ → ℝ} {L α C₆ : ℝ} (hL : 0 < L) (n : ℕ)
    (hbad : (#{j ∈ Icc 1 (2 * n) | ¬ G j} : ℝ) ≤ α * n)
    (hvar : ∑ j ∈ Icc 2 (2 * n), |Real.log (s j / s (j - 1))| ≤ C₆ * n) :
    (1 - 2 * α - C₆ / L) * n ≤ #(goodIndices G s L n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a : ℕ → ℝ := fun j => if ¬ G j then 1 else 0 with ha
  set b : ℕ → ℝ := fun j => if 2 ≤ j then |Real.log (s j / s (j - 1))| else 0 with hb
  have hsa : ∀ I : Finset ℕ, ∑ j ∈ I, a j = #{j ∈ I | ¬ G j} := fun I => by
    simp only [ha, sum_boole]
  have hA := maximal (a := a) (fun j => by simp only [ha]; split_ifs <;> norm_num)
    (c := 1 / 2) (by norm_num) (2 * n)
  have hB := maximal (a := b) (fun j => by simp only [hb]; split_ifs <;> positivity) hL.le (2 * n)
  set A := {i ∈ Ioc 0 (2 * n) | ∃ l : ℕ, l ≤ i ∧ 1 / 2 * (l : ℝ) < ∑ j ∈ Ioc (i - l) i, a j} with hAdef
  set B := {i ∈ Ioc 0 (2 * n) | ∃ l : ℕ, l ≤ i ∧ L * (l : ℝ) < ∑ j ∈ Ioc (i - l) i, b j} with hBdef
  have hI : Ioc 0 (2 * n) = Icc 1 (2 * n) := by ext x; simp only [mem_Ioc, mem_Icc]; omega
  have hA' : (#A : ℝ) ≤ 2 * α * n := by rw [hsa, hI] at hA; linarith
  have hbs : ∑ j ∈ Ioc 0 (2 * n), b j ≤ C₆ * n := by
    refine le_trans (le_of_eq ?_) hvar
    simp only [hb]
    rw [← sum_filter]
    congr 1
    ext x; simp only [mem_filter, mem_Ioc, mem_Icc]; omega
  have hB' : (#B : ℝ) ≤ C₆ / L * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; linarith
  have hcov : Icc n (2 * n) ⊆ goodIndices G s L n ∪ (A ∪ B) := by
    intro i hi
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    rw [mem_Icc] at hi
    have hi0 : i ∈ Ioc 0 (2 * n) := by rw [mem_Ioc]; omega
    have h2' : ∀ l : ℕ, l ≤ i → ∑ j ∈ Ioc (i - l) i, a j ≤ 1 / 2 * (l : ℝ) := by
      intro l hl; by_contra h; exact h2 (mem_filter.2 ⟨hi0, l, hl, not_le.1 h⟩)
    have h3' : ∀ l : ℕ, l ≤ i → ∑ j ∈ Ioc (i - l) i, b j ≤ L * (l : ℝ) := by
      intro l hl; by_contra h; exact h3 (mem_filter.2 ⟨hi0, l, hl, not_le.1 h⟩)
    refine h1 (mem_filter.2 ⟨mem_Icc.2 hi, ?_, fun l hl => ⟨?_, ?_⟩⟩)
    · by_contra hG
      have h4 := h2' 1 (by omega)
      have h5 : Ioc (i - 1) i = {i} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
      rw [h5, sum_singleton] at h4
      simp only [ha, hG, not_false_eq_true, ite_true] at h4
      norm_num at h4
    · have h4 := h2' l (by omega)
      rw [hsa] at h4
      have h5 : ((2 * #{j ∈ Ioc (i - l) i | ¬ G j} : ℕ) : ℝ) ≤ l := by push_cast; linarith
      exact_mod_cast h5
    · refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (h3' l (by omega))
      rw [mem_Ioc] at hj
      simp only [hb]
      rw [ite_eq_left (by omega)]
  have h6 := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [Nat.card_Icc] at h6
  have h7 : ((2 * n + 1 - n : ℕ) : ℝ) ≤ #(goodIndices G s L n) + (#A + #B) := by exact_mod_cast h6
  have h8 : ((2 * n + 1 - n : ℕ) : ℝ) = n + 1 := by
    rw [show 2 * n + 1 - n = n + 1 by omega]; push_cast; ring
  rw [h8] at h7
  nlinarith

/-- At least `n / 2` good indices if `α ≤ 1/8` and `L ≥ 4 C₆`. -/
theorem half_le_card {G : ℕ → Prop} {s : ℕ → ℝ} {L α C₆ : ℝ} (hL : 0 < L) (hα : α ≤ 1 / 8)
    (hLC : 4 * C₆ ≤ L) (n : ℕ)
    (hbad : (#{j ∈ Icc 1 (2 * n) | ¬ G j} : ℝ) ≤ α * n)
    (hvar : ∑ j ∈ Icc 2 (2 * n), |Real.log (s j / s (j - 1))| ≤ C₆ * n) :
    (n : ℝ) / 2 ≤ #(goodIndices G s L n) := by
  refine le_trans ?_ (le_card hL n hbad hvar)
  have h1 : C₆ / L ≤ 1 / 4 := by rw [div_le_iff₀ hL]; linarith
  have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-! ### The recursion -/

/-- The unit changes at most by the factor `e^{variation}`. -/
theorem unit_le {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (i l : ℕ) (hl : l ≤ i) :
    s (i - l) ≤ Real.exp (∑ j ∈ Ioc (i - l) i, |Real.log (s j / s (j - 1))|) * s i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := ih (by omega)
    have hI : Ioc (i - (l + 1)) i = insert (i - l) (Ioc (i - l) i) := by
      ext x; simp only [mem_insert, mem_Ioc]; omega
    have hn : i - l ∉ Ioc (i - l) i := by simp
    rw [hI, sum_insert hn, Real.exp_add, show i - (l + 1) = i - l - 1 by omega]
    have h2 : s (i - l - 1) ≤ Real.exp |Real.log (s (i - l) / s (i - l - 1))| * s (i - l) := by
      have h3 : s (i - l - 1) = Real.exp (-Real.log (s (i - l) / s (i - l - 1))) * s (i - l) := by
        rw [Real.exp_neg, Real.exp_log (div_pos (hs _) (hs _))]
        have := (hs (i - l)).ne'; have := (hs (i - l - 1)).ne'
        field_simp
      calc s (i - l - 1) = _ := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_abs _)) (hs _).le
    refine h2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

theorem card_good_add_card_bad (G : ℕ → Prop) {i l : ℕ} (hl : l ≤ i) :
    #{j ∈ Ioc (i - l) i | G j} + #{j ∈ Ioc (i - l) i | ¬ G j} = l := by
  have h := card_filter_add_card_filter_not (s := Ioc (i - l) i) G
  rw [Nat.card_Ioc] at h
  convert h using 1
  omega

/-- The recursion backwards from a good index, `l` steps. -/
theorem iterate {G : ℕ → Prop} {s T : ℕ → ℝ} {L θ B : ℝ} {m i : ℕ} (hs : ∀ j, 0 < s j)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hi : IsGoodIndex G s L m i) (hmi : m ≤ i)
    (hmono : ∀ j ∈ Ioc (i - m) i, T j ≤ T (j - 1))
    (hrec : ∀ j ∈ Ioc (i - m) i, G j → T j ≤ θ * T (j - 1) + B * s j) (l : ℕ) (hl : l ≤ m) :
    T i ≤ θ ^ #{j ∈ Ioc (i - l) i | G j} * T (i - l) +
      B * s i * ∑ k ∈ range l, (Real.exp L * √θ) ^ k := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := ih (by omega)
    obtain ⟨hhalf, hv⟩ := hi.2 l (by omega)
    have hI : Ioc (i - (l + 1)) i = insert (i - l) (Ioc (i - l) i) := by
      ext x; simp only [mem_insert, mem_Ioc]; omega
    have hn : i - l ∉ {j ∈ Ioc (i - l) i | G j} := by simp
    have hj : i - l ∈ Ioc (i - m) i := by rw [mem_Ioc]; omega
    have hq : 0 ≤ (Real.exp L * √θ) ^ l := by positivity
    have hsi := hs i
    rw [sum_range_succ, hI, filter_insert, show i - (l + 1) = i - l - 1 by omega]
    set g := #{j ∈ Ioc (i - l) i | G j} with hg
    have hP : 0 ≤ θ ^ g := by positivity
    by_cases hG : G (i - l)
    · rw [ite_eq_left hG, card_insert_of_notMem hn, ← hg, pow_succ]
      have h2 := mul_le_mul_of_nonneg_left (hrec _ hj hG) hP
      have hgl : l ≤ 2 * g := by
        have h3 := card_good_add_card_bad G (show l ≤ i by omega)
        omega
      have h4 : θ ^ g ≤ √θ ^ l := by
        calc θ ^ g = √θ ^ (2 * g) := by rw [pow_mul, Real.sq_sqrt hθ.le]
          _ ≤ √θ ^ l := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hθ1) hgl
      have h5 : s (i - l) ≤ Real.exp L ^ l * s i := by
        refine (unit_le hs i l (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hsi.le)
        rw [← Real.exp_nat_mul, mul_comm (l : ℝ)]
        exact Real.exp_le_exp.2 hv
      have h6 : θ ^ g * s (i - l) ≤ (Real.exp L * √θ) ^ l * s i := by
        calc θ ^ g * s (i - l) ≤ √θ ^ l * (Real.exp L ^ l * s i) :=
              mul_le_mul h4 h5 (hs _).le (by positivity)
          _ = _ := by rw [mul_pow]; ring
      have h7 := mul_le_mul_of_nonneg_left h6 hB
      nlinarith
    · rw [ite_eq_right hG, ← hg]
      have h2 := mul_le_mul_of_nonneg_left (hmono _ hj) hP
      have h3 : 0 ≤ B * s i * (Real.exp L * √θ) ^ l := by positivity
      nlinarith

/-- The terminal term: `e^{Cn} θ^{⌊n/3⌋/2} ≤ θ^{-1/3}` if `e^C θ^{1/6} ≤ 1`, for every `n`. -/
theorem terminal {θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hC : Real.exp C * θ ^ (1 / 6 : ℝ) ≤ 1) (n : ℕ) :
    √θ ^ (n / 3) * Real.exp (C * n) ≤ θ ^ (-(1 / 3) : ℝ) := by
  have h1 : (Real.exp C * θ ^ (1 / 6 : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by positivity) hC
  have h2 : √θ ^ (n / 3) = θ ^ ((1 / 2 : ℝ) * ((n / 3 : ℕ) : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_mul hθ.le, Real.rpow_natCast]
  have h3 : ((n : ℝ) - 2) / 3 ≤ ((n / 3 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 3) + 2 := by omega
    have : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
    linarith
  have h4 : θ ^ ((1 / 2 : ℝ) * ((n / 3 : ℕ) : ℝ)) ≤ θ ^ ((1 / 6 : ℝ) * n + -(1 / 3)) :=
    Real.rpow_le_rpow_of_exponent_ge hθ hθ1 (by linarith)
  have h5 : Real.exp (C * n) = Real.exp C ^ n := by rw [mul_comm, Real.exp_nat_mul]
  rw [mul_pow, ← Real.rpow_natCast (θ ^ (1 / 6 : ℝ)), ← Real.rpow_mul hθ.le] at h1
  rw [h2, h5]
  calc _ ≤ θ ^ ((1 / 6 : ℝ) * n + -(1 / 3)) * Real.exp C ^ n :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (Real.exp C ^ n * θ ^ ((1 / 6 : ℝ) * n)) * θ ^ (-(1 / 3) : ℝ) := by
        rw [Real.rpow_add hθ]; ring
    _ ≤ 1 * θ ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

/-- **Span bound at a good index**, real spans.  Only the levels in `(i - n/3, i]` are used. -/
theorem span_le {G : ℕ → Prop} {s T : ℕ → ℝ} {L θ B C₄ C₅ : ℝ} {n i : ℕ} (hs : ∀ j, 0 < s j)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hLθ : Real.exp L * √θ ≤ 1 / 2)
    (hCθ : Real.exp (C₄ + C₅) * θ ^ (1 / 6 : ℝ) ≤ 1) (hi : i ∈ goodIndices G s L n)
    (hlow : Real.exp (-(C₅ * n)) ≤ s i)
    (hT : ∀ j, 0 ≤ T j) (hmono : ∀ j ∈ Ioc (i - n / 3) i, T j ≤ T (j - 1))
    (hrec : ∀ j ∈ Ioc (i - n / 3) i, G j → T j ≤ θ * T (j - 1) + B * s j)
    (hstart : T (i - n / 3) ≤ Real.exp (C₄ * n)) :
    T i ≤ (θ ^ (-(1 / 3) : ℝ) + 2 * B) * s i := by
  obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
  rw [mem_Icc] at hi1
  have hmi : n / 3 ≤ i := by omega
  have hsi := hs i
  have h1 := iterate hs hθ hθ1 hB hi2 hmi hmono hrec (n / 3) le_rfl
  have hgeo : ∑ k ∈ range (n / 3), (Real.exp L * √θ) ^ k ≤ 2 := by
    have h2 : ∀ N : ℕ, ∑ k ∈ range N, (1 / 2 : ℝ) ^ k ≤ 2 := sum_geometric_two_le
    exact (sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) hLθ k).trans (h2 _)
  have hgl : n / 3 ≤ 2 * #{j ∈ Ioc (i - n / 3) i | G j} := by
    have h3 := card_good_add_card_bad G hmi
    have := (hi2.2 (n / 3) le_rfl).1
    omega
  have h4 : θ ^ #{j ∈ Ioc (i - n / 3) i | G j} ≤ √θ ^ (n / 3) := by
    calc θ ^ #{j ∈ Ioc (i - n / 3) i | G j} = √θ ^ (2 * #{j ∈ Ioc (i - n / 3) i | G j}) := by
          rw [pow_mul, Real.sq_sqrt hθ.le]
      _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hθ1) hgl
  have h5 : Real.exp (C₄ * n) ≤ Real.exp ((C₄ + C₅) * n) * s i := by
    calc Real.exp (C₄ * n) = Real.exp ((C₄ + C₅) * n) * Real.exp (-(C₅ * n)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have h6 : θ ^ #{j ∈ Ioc (i - n / 3) i | G j} * T (i - n / 3) ≤ θ ^ (-(1 / 3) : ℝ) * s i := by
    calc _ ≤ √θ ^ (n / 3) * (Real.exp ((C₄ + C₅) * n) * s i) :=
          mul_le_mul h4 (hstart.trans h5) (hT _) (by positivity)
      _ = √θ ^ (n / 3) * Real.exp ((C₄ + C₅) * n) * s i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (terminal hθ hθ1 hCθ n) hsi.le
  have h7 := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ B * s i by positivity)
  linarith

/-- **Span bound at a good index**, spans in `[0, ∞]`.  Above the level `i - n/3` they may be `∞`. -/
theorem span_le_ennreal {G : ℕ → Prop} {s : ℕ → ℝ} {T : ℕ → ℝ≥0∞} {L θ B C₄ C₅ : ℝ} {n i : ℕ}
    (hs : ∀ j, 0 < s j) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hLθ : Real.exp L * √θ ≤ 1 / 2) (hCθ : Real.exp (C₄ + C₅) * θ ^ (1 / 6 : ℝ) ≤ 1)
    (hi : i ∈ goodIndices G s L n) (hlow : Real.exp (-(C₅ * n)) ≤ s i)
    (hmono : ∀ j ∈ Ioc (i - n / 3) i, T j ≤ T (j - 1))
    (hrec : ∀ j ∈ Ioc (i - n / 3) i, G j →
      T j ≤ ENNReal.ofReal θ * T (j - 1) + ENNReal.ofReal (B * s j))
    (hstart : T (i - n / 3) ≤ ENNReal.ofReal (Real.exp (C₄ * n))) :
    T i ≤ ENNReal.ofReal ((θ ^ (-(1 / 3) : ℝ) + 2 * B) * s i) := by
  have hfin : ∀ k, i - n / 3 + k ≤ i → T (i - n / 3 + k) ≠ ⊤ := by
    intro k
    induction k with
    | zero => exact fun _ => (hstart.trans_lt ENNReal.ofReal_lt_top).ne
    | succ k ih =>
      intro hk
      have h1 := hmono (i - n / 3 + (k + 1)) (by rw [mem_Ioc]; omega)
      rw [show i - n / 3 + (k + 1) - 1 = i - n / 3 + k by omega] at h1
      exact (h1.trans_lt (lt_top_iff_ne_top.2 (ih (by omega)))).ne
  have hfin' : ∀ j, i - n / 3 ≤ j → j ≤ i → T j ≠ ⊤ := fun j h1 h2 => by
    have := hfin (j - (i - n / 3)) (by omega)
    rwa [show i - n / 3 + (j - (i - n / 3)) = j by omega] at this
  have key := span_le (T := fun j => (T j).toReal) hs hθ hθ1 hB hLθ hCθ hi hlow
    (fun _ => ENNReal.toReal_nonneg)
    (fun j hj => by
      have hj' := mem_Ioc.1 hj
      exact ENNReal.toReal_mono (hfin' _ (by omega) (by omega)) (hmono j hj))
    (fun j hj hG => by
      have hj' := mem_Ioc.1 hj
      have hf := hfin' (j - 1) (by omega) (by omega)
      have h1 : ENNReal.ofReal θ * T (j - 1) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩) (hrec j hj hG)
      rwa [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_ofReal (mul_nonneg hB (hs j).le)] at h2)
    (by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hstart
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this)
  rw [← ENNReal.ofReal_toReal (hfin' i (by omega) le_rfl)]
  exact ENNReal.ofReal_le_ofReal key

/-! ### The constants, and the step in the order of use -/

/-- A small `θ` exists for all `L`, `C = C₄ + C₅`. -/
theorem exists_theta (L C : ℝ) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.exp L * √θ ≤ 1 / 2 ∧
    Real.exp C * θ ^ (1 / 6 : ℝ) < 1 := by
  set θ := min (1 / 2) (min ((Real.exp (-L) / 2) ^ 2) (Real.exp (-(6 * C + 6)))) with h
  have h0 : 0 < θ := by positivity
  refine ⟨θ, h0, (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
  · have h1 : √θ ≤ Real.exp (-L) / 2 :=
      (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans
        (Real.sqrt_sq (by positivity)).le
    calc Real.exp L * √θ ≤ Real.exp L * (Real.exp (-L) / 2) := by gcongr
      _ = 1 / 2 := by rw [mul_div_assoc', ← Real.exp_add]; simp
  · have h1 : θ ^ (1 / 6 : ℝ) ≤ Real.exp (-C - 1) := by
      calc θ ^ (1 / 6 : ℝ) ≤ Real.exp (-(6 * C + 6)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow h0.le ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
        _ = _ := by rw [← Real.exp_mul]; congr 1; ring
    calc Real.exp C * θ ^ (1 / 6 : ℝ) ≤ Real.exp C * Real.exp (-C - 1) := by gcongr
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := by rw [Real.exp_lt_one_iff]; norm_num

/-- **`StD5`.** `θ` depends on `C₄, C₅, C₆` only, `M` on these and `B`.  For all `n`, units `s` and
good levels `G` with at most `n / 8` failures there is a set `I` of at least `n / 2` good levels in
`[n, 2n]`, the same for all paths, at which the span is at most `M s i`. -/
theorem span_recursion (C₄ C₅ C₆ : ℝ) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ B : ℝ, 0 ≤ B →
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (s : ℕ → ℝ) (G : ℕ → Prop), (∀ j, 0 < s j) →
      (#{j ∈ Icc 1 (2 * n) | ¬ G j} : ℝ) ≤ 1 / 8 * n →
      ∑ j ∈ Icc 2 (2 * n), |Real.log (s j / s (j - 1))| ≤ C₆ * n →
      (∀ i ∈ Icc n (2 * n), Real.exp (-(C₅ * n)) ≤ s i) →
      ∃ I : Finset ℕ, I ⊆ Icc n (2 * n) ∧ (n : ℝ) / 2 ≤ #I ∧ (∀ i ∈ I, G i) ∧
        ∀ i ∈ I, ∀ T : ℕ → ℝ≥0∞,
          (∀ j ∈ Ioc (i - n / 3) i, T j ≤ T (j - 1)) →
          (∀ j ∈ Ioc (i - n / 3) i, G j →
            T j ≤ ENNReal.ofReal θ * T (j - 1) + ENNReal.ofReal (B * s j)) →
          T (i - n / 3) ≤ ENNReal.ofReal (Real.exp (C₄ * n)) →
          T i ≤ ENNReal.ofReal (M * s i) := by
  set L := 4 * |C₆| + 1 with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨θ, h0, h1, h2, h3⟩ := exists_theta L (C₄ + C₅)
  refine ⟨θ, h0, h1, fun B hB => ⟨θ ^ (-(1 / 3) : ℝ) + 2 * B, by positivity, ?_⟩⟩
  intro n s G hs hbad hvar hlow
  refine ⟨goodIndices G s L n, goodIndices_subset _ _ _ _,
    half_le_card hL0 le_rfl (by linarith [le_abs_self C₆]) n hbad hvar, fun i => good_of_mem, ?_⟩
  intro i hi T hmono hrec hstart
  exact span_le_ennreal hs h0 h1.le hB h2 h3.le hi (hlow i (goodIndices_subset _ _ _ _ hi))
    hmono hrec hstart

end ChargeContinuity.D5
