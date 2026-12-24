import SubcriticalLimit.A04Skel

/-!
# Lists of edges

* `IsChainFrom.append`, `IsChainFrom.reverse`: chains of edges can be joined and reversed.
* `chain_of_route`: a nearest-neighbour route of one level as a chain of edges.
* `length_le_of_box`: a list of different vertices with points in a box of radius `R` has at most `(2R/s + 1)^d` members.
* `exp_le_two_msh`: `e^{-n} ≤ 2 · 2^{-λ(n)}`; `lam_succ_le`: `λ(n+1) ≤ λ(n) + 2`.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox)
open HigherDimLFPP.Perc (Zd LAdj)
open SubcriticalLimit.Skel

namespace SubcriticalLimit.A06

variable {d : ℕ}

/-! ### Chains -/

/-- the edge in the other direction -/
def rev (e : Edge d) : Edge d := ⟨e.l, e.v', e.v⟩

theorem chain_append {L L' : List (Edge d)} {p q r : Space d} (h : IsChainFrom L p q) (h' : IsChainFrom L' q r) : IsChainFrom (L ++ L') p r := by
  induction L generalizing p with
  | nil => cases (show p = q from h); exact h'
  | cons e L ih => exact ⟨h.1, ih h.2⟩

theorem chain_reverse {L : List (Edge d)} {p q : Space d} (h : IsChainFrom L p q) : IsChainFrom (L.reverse.map rev) q p := by
  induction L generalizing p with
  | nil => exact (show p = q from h).symm
  | cons e L ih =>
    rw [List.reverse_cons, List.map_append]
    exact chain_append (ih h.2) ⟨rfl, h.1.symm⟩

/-- A route of level `l` as a chain of edges. -/
theorem chain_of_route (l : ℕ) {γ : List (Zd d)} (hc : γ.IsChain LAdj) {a b : Zd d} (ha : γ.head? = some a) (hb : γ.getLast? = some b) :
    ∃ L : List (Edge d), IsChainFrom L (latPt (msh l) a) (latPt (msh l) b) ∧ L.length ≤ γ.length ∧ ∀ e ∈ L, e.l = l ∧ LAdj e.v e.v' ∧ e.v ∈ γ ∧ e.v' ∈ γ := by
  induction γ generalizing a with
  | nil => simp at ha
  | cons c t ih =>
    obtain rfl : c = a := by simpa using ha
    cases t with
    | nil =>
      obtain rfl : c = b := by simpa using hb
      exact ⟨[], rfl, Nat.zero_le _, by simp⟩
    | cons c' t' =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
      obtain ⟨L, h3, h4, h5⟩ := ih h2 (a := c') rfl (by simpa using hb)
      refine ⟨⟨l, c, c'⟩ :: L, ⟨rfl, h3⟩, Nat.succ_le_succ h4, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, h1, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨g1, g2, g3, g4⟩ := h5 e he
        exact ⟨g1, g2, List.mem_cons_of_mem _ g3, List.mem_cons_of_mem _ g4⟩

/-! ### Counting -/

/-- the number of integers in an interval of length `r` is at most `r + 1` -/
theorem card_Icc_le {a b r : ℝ} (hr : 0 ≤ r) (h : b - a ≤ r) : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ r + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.le_ceil a
  have h2 := Int.floor_le b
  have h3 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = max ((⌊b⌋ : ℝ) + 1 - ⌈a⌉) 0 := by rw [Int.toNat_eq_max]; push_cast; rfl
  rw [← Int.cast_natCast, h3]
  exact max_le (by linarith) (by linarith)

theorem length_le_of_box {γ : List (Zd d)} (hγ : γ.Nodup) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) {x : Space d} (h : ∀ y ∈ γ, latPt s y ∈ cbox x R) :
    (γ.length : ℝ) ≤ (2 * R / s + 1) ^ d := by
  classical
  have h1 : γ.toFinset ⊆ Fintype.piFinset fun i => Finset.Icc ⌈(x i - R) / s⌉ ⌊(x i + R) / s⌋ := fun y hy => by
    rw [Fintype.mem_piFinset]
    intro i
    have h2 := abs_le.1 (h y (List.mem_toFinset.1 hy) i)
    rw [latPt_apply] at h2
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hs, le_div_iff₀ hs]
    constructor <;> linarith [h2.1, h2.2, mul_comm s (y i : ℝ)]
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hγ, Fintype.card_piFinset] at h2
  calc (γ.length : ℝ) ≤ ∏ i : Fin d, ((Finset.Icc ⌈(x i - R) / s⌉ ⌊(x i + R) / s⌋).card : ℝ) := by exact_mod_cast h2
    _ ≤ ∏ _i : Fin d, (2 * R / s + 1) := by
        gcongr with i _
        exact card_Icc_le (div_nonneg (by linarith) hs.le) (by rw [← sub_div]; exact le_of_eq (by ring))
    _ = _ := by simp

/-! ### Numbers -/

theorem exp_le_two_msh (n : ℕ) : Real.exp (-n) ≤ 2 * msh (lam n) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := lam_lt n
  have h3 : (lam n : ℝ) - 1 < n / Real.log 2 := by linarith
  rw [lt_div_iff₀ h2] at h3
  calc Real.exp (-n) ≤ Real.exp (Real.log 2 * (1 + -(lam n : ℝ))) := Real.exp_le_exp.2 (by linarith)
    _ = 2 * msh (lam n) := by rw [← Real.rpow_def_of_pos two_pos, Real.rpow_add two_pos, Real.rpow_one, msh_eq_rpow]

theorem msh_le_exp (n : ℕ) : msh (lam n) ≤ Real.exp (-n) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [msh_eq_rpow, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
  linarith [(div_le_iff₀ h2).1 (le_lam n)]

theorem msh_add (a i : ℕ) : 2 ^ i * msh (a + i) = msh a := by
  rw [msh, msh, pow_add, mul_comm, mul_assoc, ← mul_pow]
  norm_num

theorem lam_mono {n n' : ℕ} (h : n ≤ n') : lam n ≤ lam n' :=
  Nat.ceil_le_ceil (div_le_div_of_nonneg_right (by exact_mod_cast h) (Real.log_nonneg one_le_two))

theorem lam_succ_le (n : ℕ) : lam (n + 1) ≤ lam n + 2 := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  refine Nat.ceil_le.2 ?_
  have h3 : (1 : ℝ) / Real.log 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  push_cast
  rw [add_div]
  linarith [le_lam n]

theorem exp_le_succ (n : ℕ) : Real.exp (-(n : ℝ)) ≤ 2.72 * Real.exp (-((n + 1 : ℕ) : ℝ)) := by
  have h : -(n : ℝ) = 1 + -((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

end SubcriticalLimit.A06
