import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# SV-18.16: almost all fixed-size inputs are mesoscopically separated

Proposition 13.31, the separated-input paragraph before (13.27), paper text
lines 4426–4431 (PDF p. 83): "Each visited label excludes at most
`H(ε^{νβ}+δ)/q` labels within the forbidden distance … a union bound over the
at most `k(k-1)/2` pairs in a uniformly sampled `k`-subset bounds the
forbidden fraction by `H_k(ε^{νβ}+δ)/v_ε → 0`. For small ε, `N ≥ 2k` and at
least half the `k`-subsets are allowed. This estimate is only for fixed `k`."

The forbidden relation `F i` (labels within the forbidden distance of `i`)
is arbitrary; only `|F i| ≤ X` is used. A `k`-subset is *allowed* if it
contains no forbidden pair. The exact double count is
`#bad ≤ N·X·C(N-2,k-2)` and `N(N-1)C(N-2,k-2) = k(k-1)C(N,k)`, so
`2Xk(k-1)+1 ≤ N` forces `C(N,k) ≤ 2·#allowed`. `allowed_of_real_scales`
converts the source's real-valued scale bounds into that hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

/-- The allowed (pairwise non-forbidden) `k`-subsets. -/
def allowedInputs {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (F : α → Finset α) : Finset (Finset α) :=
  (s.powersetCard k).filter (fun t => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ F i)

/-- Double count of the `k`-subsets containing a forbidden pair. -/
theorem card_bad_inputs_le {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (F : α → Finset α) (X : ℕ) (hF : ∀ i ∈ s, (F i).card ≤ X) :
    ((s.powersetCard k).filter (fun t => ¬ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ F i)).card ≤
      s.card * X * (s.card - 2).choose (k - 2) := by
  let T : α → α → Finset (Finset α) := fun i j => (s.powersetCard k).filter (({i, j} : Finset α) ⊆ ·)
  have hsub : ((s.powersetCard k).filter (fun t => ¬ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ F i)) ⊆
      s.biUnion (fun i => (((F i ∩ s).erase i)).biUnion (fun j => T i j)) := by
    intro t ht
    obtain ⟨htk, hbad⟩ := Finset.mem_filter.mp ht
    push Not at hbad
    obtain ⟨i, hi, j, hj, hij, hjF⟩ := hbad
    have hts := (Finset.mem_powersetCard.mp htk).1
    refine Finset.mem_biUnion.mpr ⟨i, hts hi, Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩⟩
    · exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_inter.mpr ⟨hjF, hts hj⟩⟩
    · refine Finset.mem_filter.mpr ⟨htk, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton.mp hx]; exact hj
  have hT : ∀ i ∈ s, ∀ j ∈ (F i ∩ s).erase i, (T i j).card ≤ (s.card - 2).choose (k - 2) := by
    intro i hi j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjs : j ∈ s := (Finset.mem_inter.mp (Finset.mem_of_mem_erase hj)).2
    have hpair : ({i, j} : Finset α).card = 2 := Finset.card_pair hji.symm
    by_cases hk : 2 ≤ k
    · have := Finset.card_filter_powersetCard_subset ({i, j} : Finset α) s k
        (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hi
            · rw [Finset.mem_singleton.mp hx]; exact hjs)
        (by rw [hpair]; exact hk)
      rw [hpair] at this
      exact this.le
    · have hempty : T i j = ∅ := by
        apply Finset.filter_false_of_mem
        intro t ht hsub
        have := Finset.card_le_card hsub
        rw [hpair, (Finset.mem_powersetCard.mp ht).2] at this
        exact hk this
      rw [hempty]
      exact Nat.zero_le _
  calc _ ≤ (s.biUnion (fun i => (((F i ∩ s).erase i)).biUnion (fun j => T i j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ s, ((((F i ∩ s).erase i)).biUnion (fun j => T i j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, ∑ j ∈ (F i ∩ s).erase i, (T i j).card :=
        Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, ∑ j ∈ (F i ∩ s).erase i, (s.card - 2).choose (k - 2) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hT i hi j hj
    _ ≤ ∑ i ∈ s, X * (s.card - 2).choose (k - 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        calc ((F i ∩ s).erase i).card ≤ (F i ∩ s).card := Finset.card_erase_le
          _ ≤ (F i).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ X := hF i hi
    _ = s.card * X * (s.card - 2).choose (k - 2) := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- `N(N-1)C(N-2,k-2) = k(k-1)C(N,k)` for `N,k ≥ 2`. -/
theorem choose_two_step (N k : ℕ) (hN : 2 ≤ N) (hk : 2 ≤ k) :
    N * (N - 1) * (N - 2).choose (k - 2) = k * (k - 1) * N.choose k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := Nat.add_one_mul_choose_eq n j
  have h2 := Nat.add_one_mul_choose_eq (n + 1) (j + 1)
  rw [show 2 + n - 1 = n + 1 by omega, show 2 + n - 2 = n by omega,
    show 2 + j - 1 = j + 1 by omega, show 2 + j - 2 = j by omega,
    show 2 + n = n + 1 + 1 by omega, show 2 + j = j + 1 + 1 by omega]
  calc (n + 1 + 1) * (n + 1) * n.choose j = (n + 1 + 1) * ((n + 1) * n.choose j) := by ring
    _ = (n + 1 + 1) * ((n + 1).choose (j + 1) * (j + 1)) := by rw [h1]
    _ = ((n + 1 + 1) * (n + 1).choose (j + 1)) * (j + 1) := by ring
    _ = ((n + 1 + 1).choose (j + 1 + 1) * (j + 1 + 1)) * (j + 1) := by rw [h2]
    _ = (j + 1 + 1) * (j + 1) * (n + 1 + 1).choose (j + 1 + 1) := by ring

/-- SV-18.16: at least half of the `k`-subsets are allowed once
`2Xk(k-1)+1 ≤ N`. -/
theorem card_allowed_inputs_ge_half {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ)
    (F : α → Finset α) (X : ℕ) (hF : ∀ i ∈ s, (F i).card ≤ X)
    (hN : 2 * X * (k * (k - 1)) + 1 ≤ s.card) :
    s.card.choose k ≤ 2 * (allowedInputs s k F).card := by
  set N := s.card
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s.powersetCard k) (fun t => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ F i)
  rw [Finset.card_powersetCard] at hsplit
  have hbad := card_bad_inputs_le s k F X hF
  set bad := ((s.powersetCard k).filter (fun t => ¬ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ F i)).card
  have hgood : (allowedInputs s k F).card + bad = N.choose k := hsplit
  by_cases hk : 2 ≤ k
  · by_cases hN2 : 2 ≤ N
    · have hid := choose_two_step N k hN2 hk
      -- (N-1) * bad ≤ X * k(k-1) * C(N,k)
      have h1 : N * (N - 1) * bad ≤ N * (X * (k * (k - 1) * N.choose k)) := by
        calc N * (N - 1) * bad ≤ N * (N - 1) * (N * X * (N - 2).choose (k - 2)) :=
              Nat.mul_le_mul_left _ hbad
          _ = N * (X * (N * (N - 1) * (N - 2).choose (k - 2))) := by ring
          _ = N * (X * (k * (k - 1) * N.choose k)) := by rw [hid]
      have hNpos : 0 < N := by omega
      have h2 : (N - 1) * bad ≤ X * (k * (k - 1) * N.choose k) := by
        have h1' : N * ((N - 1) * bad) ≤ N * (X * (k * (k - 1) * N.choose k)) := by
          rw [← mul_assoc]; exact h1
        exact Nat.le_of_mul_le_mul_left h1' hNpos
      have h3 : 2 * X * (k * (k - 1)) ≤ N - 1 := by omega
      have h4 : 2 * ((N - 1) * bad) ≤ (N - 1) * N.choose k := by
        calc 2 * ((N - 1) * bad) ≤ 2 * (X * (k * (k - 1) * N.choose k)) :=
              Nat.mul_le_mul_left _ h2
          _ = (2 * X * (k * (k - 1))) * N.choose k := by ring
          _ ≤ (N - 1) * N.choose k := Nat.mul_le_mul_right _ h3
      have hN1 : 0 < N - 1 := by omega
      have h5 : 2 * bad ≤ N.choose k := by
        have : (N - 1) * (2 * bad) ≤ (N - 1) * N.choose k := by
          calc (N - 1) * (2 * bad) = 2 * ((N - 1) * bad) := by ring
            _ ≤ _ := h4
        exact Nat.le_of_mul_le_mul_left this hN1
      omega
    · -- N ≤ 1 < k: no k-subsets at all
      have hzero : N.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega
  · -- k ≤ 1: every k-subset is allowed
    have hbad0 : bad = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_false_of_mem
      intro t ht hnot
      apply hnot
      intro i hi j hj hij
      have hcard := (Finset.mem_powersetCard.mp ht).2
      exact absurd (Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩) (by omega)
    omega

/-- The source's real-valued scale bounds imply the integer hypothesis of
`card_allowed_inputs_ge_half`: each label excludes at most `x/q` labels,
`Nq ≥ v`, and `2k²x + q ≤ v`. -/
theorem allowed_of_real_scales {N X k : ℕ} {q x v : ℝ} (hq : 0 < q)
    (hX : (X : ℝ) * q ≤ x) (hNq : v ≤ N * q) (hsmall : 2 * (k : ℝ) ^ 2 * x + q ≤ v) :
    2 * X * (k * (k - 1)) + 1 ≤ N := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hX
  have hkk : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : k * (k - 1) ≤ k ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast this
  have hreal : ((2 * X * (k * (k - 1)) + 1 : ℕ) : ℝ) * q ≤ (N : ℝ) * q := by
    push_cast [Nat.cast_mul]
    have h1 : 2 * (X : ℝ) * ((k * (k - 1) : ℕ) : ℝ) * q ≤ 2 * (k : ℝ) ^ 2 * x := by
      have := mul_le_mul_of_nonneg_left hkk (by positivity : (0 : ℝ) ≤ 2 * X * q)
      nlinarith [mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)]
    push_cast at h1
    nlinarith
  have := le_of_mul_le_mul_right hreal hq
  exact_mod_cast this

end PositiveQMetric

#print axioms PositiveQMetric.card_bad_inputs_le
#print axioms PositiveQMetric.choose_two_step
#print axioms PositiveQMetric.card_allowed_inputs_ge_half
#print axioms PositiveQMetric.allowed_of_real_scales
