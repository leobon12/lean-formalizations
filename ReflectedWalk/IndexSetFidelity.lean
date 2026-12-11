import ReflectedWalk.Coupling
import ReflectedWalk.Recurrence
import Mathlib.Util.AssertNoSorry

/-!
# The composite `J` is the paper's `J^{m,n}` of (3.9) (Gwynne–Sung, arXiv:2506.18827)

This file closes finding **F2** of the Section 3 fidelity audit.

`IndexSet.lean` builds the index set `Ξ` of (3.13) from the *one-level* coarsening times
`Jstep Gs Y n = coarsen (Gs n) (Y (n+1))` and defines the multi-level times as the composite

  `J Gs Y m d = Jstep (m+d-1) ∘ ⋯ ∘ Jstep m`,

whereas the paper defines `J^{m,n}` **directly** by (3.9) from the level-`n` path, i.e. as
`coarsen (Gs m) (Y n)` for a single `n ≥ m`.  The audit observed that the two were nowhere
identified, and that the identification is *not* a formal consequence of the coupling identity
(3.12) for consecutive levels (`IndexSet.Consistent`) together with `Monotone Gs`: it fails in
the fallback branch of (3.9) (the branch taken when the path never revisits `VG_m`, where
`coarsen` advances by one step by convention).  Recurrence of the chains `Yⁿ` to `VG_m` — which
is exactly Remark 3.1, available here as `Exhaustion.chainLaw_ae_exists_gt_eq` — rules that
branch out almost surely, and this file carries out the resulting proof.

## The deterministic core

`IndexSet.coarsen_comp_coarsen` is the paper's own one-line induction step (p. 20: "By the
definition (3.9), for each `n ≥ m' ≥ m ≥ n_z`, we have that `{J^{m,n}_k}` is given by the
formula (3.9) with `{Yⁿ_{J^{m',n}_j}}_j` in place of `{Yⁿ_j}`"), made precise:

  `S ⊆ T`, `q = p ∘ coarsen T p`, and `q` visits `S` at arbitrarily large times
   ⟹  `coarsen T p ∘ coarsen S q = coarsen S p`.

Both hypotheses are needed: without `S ⊆ T` the first branch of (3.9) breaks, and without the
recurrence hypothesis the two maps genuinely differ (see the module note below).

## Main results

* `IndexSet.coarsen_comp_coarsen` — the deterministic composition law above.
* `IndexSet.J_eq_coarsen_succ` — **the identification at non-consecutive levels**:
  under `Consistent Gs Y`, `Monotone Gs` and recurrence of every level-path to `Gs m`,
  `J Gs Y m (d+1) k = coarsen (Gs m) (Y (m+d+1)) k`, i.e. the composite equals the paper's
  (3.9) map for the path `Y^{m+d+1}`.
* `IndexSet.J_eq_coarsen` — the same for all `d`, including the paper's `J^{m,m}_k = k`
  (p. 20), which needs in addition that the level-`m` path never sits outside `Gs m` twice in
  a row (`coarsen_eq_self_of_reentry`).
* `IndexSet.addr_eq_iff_eq_coarsen` — consequently Lean's address equality *is* the paper's
  equivalence relation of p. 20: `addr (m+d) j = addr m k ↔ j = J^{m,m+d}_k` with the paper's
  `J^{m,m+d}`, so `IndexSet.Xi` is the paper's `Ξ`.
* `ConductanceGraph.Exhaustion.coupling_ae_J_eq_coarsen`,
  `coupling_ae_Y_coarsen` — the almost-sure forms under the coupling `P_z` of Lemma 3.4: the
  identification holds `P_z`-a.s. for all levels, and therefore **(3.12) holds `P_z`-a.s. at
  all pairs of levels with the paper's (3.9) times**, `Yⁿ_{J^{m,n}_k} = Y^m_k`, which is the
  statement of Lemma 3.4 as printed.
* `MarkovChain.chainLaw_ae_reentry`, `Exhaustion.chainLaw_ae_reentry` — the auxiliary fact
  that `Yⁿ` re-enters `VGₙ` immediately after leaving it (from `stepKernel_compl_of_not_mem`),
  which is the content of the paper's remark `J^{m,m}_k = k`.

## Why the recurrence hypothesis cannot be dropped

It is not an artefact of the proof: the negative half of F2 is proved too.
`IndexSet.F2Counterexample.not_imp_J_eq_coarsen` exhibits `Gs` and `Y` with
`Consistent Gs Y` and `Monotone Gs` for which `J Gs Y 0 2 2 = 3` while the paper's (3.9) map
gives `coarsen (Gs 0) (Y 2) 2 = 2`, and `not_imp_coarsen_comp_coarsen` is the same failure for
the one-step composition law.  So the docstring of `IndexSet.J` ("under the coupling of
Lemma 3.4 the two agree") is correct only in the almost-sure sense, which is the sense in
which the paper's (3.12) is asserted; the identification is not a deterministic consequence of
(3.12) at consecutive levels.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ReflectedWalk

namespace IndexSet

variable {V : Type*}

/-! ### Deterministic lemmas about a single coarsening -/

/-- If the path is outside `S` at the `k`-th coarsening time but visits `S` again later, then
the `(k+1)`-st coarsening time is a visit to `S`: the second branch of (3.9) is taken and is a
genuine hitting time. -/
lemma mem_coarsen_succ (S : Set V) (p : ℕ → V) {k : ℕ}
    (hk : p (coarsen S p k) ∉ S) (hex : ∃ j, coarsen S p k < j ∧ p j ∈ S) :
    p (coarsen S p (k + 1)) ∈ S := by
  classical
  rw [coarsen]
  split_ifs
  exact (Nat.find_spec hex).2

/-- **The fallback branch of `coarsen`**, the one the paper's (3.9) does not specify: if the
path is outside `S` at the `k`-th coarsening time and never returns to `S`, the `(k+1)`-st
coarsening time is one step later.  This is the branch in which the composite `J` of
`IndexSet.lean` and the paper's (3.9) can disagree (`not_imp_J_eq_coarsen`). -/
lemma coarsen_succ_of_not_exists (S : Set V) (p : ℕ → V) {k : ℕ}
    (hk : p (coarsen S p k) ∉ S) (hex : ¬ ∃ j, coarsen S p k < j ∧ p j ∈ S) :
    coarsen S p (k + 1) = coarsen S p k + 1 := by
  classical
  rw [coarsen, ite_eq_right hk, dite_eq_right hex]

/-- The paper's `J^{m,m}_k = k` (p. 20): if the path never sits outside `S` at two consecutive
times, the coarsening times along `S` are all the times.  For the chains `Yⁿ` of Section 3.1
with `S = VGₙ` the hypothesis holds a.s. (`Exhaustion.chainLaw_ae_reentry`), because from
outside `VGₙ` the chain jumps back into `VGₙ` in one step (3.3). -/
lemma coarsen_eq_self_of_reentry (S : Set V) (p : ℕ → V)
    (h : ∀ j, p j ∉ S → p (j + 1) ∈ S) (k : ℕ) : coarsen S p k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : p (coarsen S p k) ∈ S
    · rw [coarsen_succ_of_mem S p hk, ih]
    · have h1 : coarsen S p (k + 1) ≤ coarsen S p k + 1 :=
        coarsen_succ_le_of_mem S p (Nat.lt_succ_self _) (h _ hk)
      have h2 : coarsen S p k < coarsen S p (k + 1) := lt_coarsen_succ S p k
      omega

/-- The opposite degenerate case: if the path visits `S` at most at time `0`, then every time
is a coarsening time as well, because the fallback branch of `coarsen` always applies. -/
lemma coarsen_eq_self_of_forall_pos_not_mem (S : Set V) (p : ℕ → V)
    (h : ∀ j, 0 < j → p j ∉ S) (k : ℕ) : coarsen S p k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : p (coarsen S p k) ∈ S
    · rw [coarsen_succ_of_mem S p hk, ih]
    · have hex : ¬ ∃ j, coarsen S p k < j ∧ p j ∈ S := by
        rintro ⟨j, hj, hjS⟩
        rw [ih] at hj
        exact h j (by omega) hjS
      rw [coarsen_succ_of_not_exists S p hk hex, ih]

/-- **The composition law of (3.9)** (the paper's induction step on p. 20, made precise).
Let `S ⊆ T`, let `p` be a path, and let `q := p ∘ coarsen T p` be the path `p` observed along
its coarsening times for `T` (the relation that (3.12) asserts between two consecutive levels).
If `q` visits `S` at arbitrarily large times, then the coarsening times of `p` along `S` — the
paper's `J^{m,n}` computed directly by (3.9) from `p` — are obtained by composing the coarsening
times of `p` along `T` with the coarsening times of `q` along `S`. -/
theorem coarsen_comp_coarsen {S T : Set V} (hST : S ⊆ T) (p q : ℕ → V)
    (hq : ∀ k, q k = p (coarsen T p k)) (hrec : ∀ N, ∃ j, N < j ∧ q j ∈ S) (k : ℕ) :
    coarsen T p (coarsen S q k) = coarsen S p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkey : q (coarsen S q k) = p (coarsen S p k) := by rw [hq, ih]
    by_cases hmem : q (coarsen S q k) ∈ S
    · -- First branch of (3.9): both sides advance by exactly one step.
      have hb : coarsen S q (k + 1) = coarsen S q k + 1 := coarsen_succ_of_mem S q hmem
      have hA : coarsen S p (k + 1) = coarsen S p k + 1 := by
        refine coarsen_succ_of_mem S p ?_
        rw [← hkey]; exact hmem
      have hT : p (coarsen T p (coarsen S q k)) ∈ T := by
        refine hST ?_
        rw [← hq]; exact hmem
      rw [hb, coarsen_succ_of_mem T p hT, ih, hA]
    · -- Second branch of (3.9): both sides jump to the next visit to `S`.
      obtain ⟨j, hj, hjS⟩ := hrec (coarsen S q k)
      have hex : ∃ j, coarsen S q k < j ∧ q j ∈ S := ⟨j, hj, hjS⟩
      have hbS : q (coarsen S q (k + 1)) ∈ S := mem_coarsen_succ S q hmem hex
      have hpb : p (coarsen T p (coarsen S q (k + 1))) ∈ S := by rw [← hq]; exact hbS
      have hlt : coarsen S p k < coarsen T p (coarsen S q (k + 1)) := by
        rw [← ih]
        exact coarsen_strictMono T p (lt_coarsen_succ S q k)
      -- The direct time is at most the composite time.
      have h1 : coarsen S p (k + 1) ≤ coarsen T p (coarsen S q (k + 1)) :=
        coarsen_succ_le_of_mem S p hlt hpb
      -- Conversely the direct time is itself a `T`-coarsening time at which `q ∈ S`.
      have hpA : p (coarsen S p (k + 1)) ∈ S := by
        refine mem_coarsen_succ S p ?_ ⟨_, hlt, hpb⟩
        rw [← hkey]; exact hmem
      obtain ⟨i, hi⟩ := exists_coarsen_eq_of_mem T p (hST hpA)
      have hqi : q i ∈ S := by rw [hq i, hi]; exact hpA
      have hik : coarsen S q k < i := by
        refine (coarsen_strictMono T p).lt_iff_lt.mp ?_
        rw [ih, hi]
        exact lt_coarsen_succ S p k
      have h2 : coarsen T p (coarsen S q (k + 1)) ≤ coarsen S p (k + 1) := by
        rw [← hi]
        exact coarsen_mono T p (coarsen_succ_le_of_mem S q hik hqi)
      exact le_antisymm h2 h1

/-! ### The identification of the composite `J` with the paper's (3.9) -/

section levels

variable (Gs : ℕ → Set V) (Y : ℕ → ℕ → V)

/-- **F2, the identification at non-consecutive levels.**  Under the coupling identity (3.12)
for consecutive levels (`Consistent`), an increasing exhaustion, and recurrence of every
level-path to `Gs m`, the composite `J Gs Y m (d+1)` of `IndexSet.lean` *is* the paper's
`J^{m, m+d+1}` of (3.9), defined directly from the level-`(m+d+1)` path.

The recurrence hypothesis is exactly Remark 3.1 and holds a.s. under the coupling of Lemma 3.4
(`Exhaustion.coupling_ae_J_eq_coarsen`); it cannot be dropped (see the module docstring). -/
theorem J_eq_coarsen_succ (h : Consistent Gs Y) (hmono : Monotone Gs) (m : ℕ)
    (hrec : ∀ i N, ∃ j, N < j ∧ Y i j ∈ Gs m) (d : ℕ) :
    ∀ k, J Gs Y m (d + 1) k = coarsen (Gs m) (Y (m + d + 1)) k := by
  induction d with
  | zero => intro k; rfl
  | succ d ih =>
    intro k
    have key := coarsen_comp_coarsen (hmono (Nat.le_add_right m (d + 1)))
      (Y (m + d + 1 + 1)) (Y (m + d + 1)) (fun j => (h (m + d + 1) j).symm)
      (hrec (m + d + 1)) k
    calc J Gs Y m (d + 1 + 1) k = Jstep Gs Y (m + (d + 1)) (J Gs Y m (d + 1) k) :=
          J_succ Gs Y m (d + 1) k
      _ = Jstep Gs Y (m + (d + 1)) (coarsen (Gs m) (Y (m + d + 1)) k) := by rw [ih]
      _ = coarsen (Gs m) (Y (m + (d + 1) + 1)) k := key

/-- The identification of the previous theorem at **all** levels `m ≤ m + d`, including
`d = 0`, where it is the paper's remark `J^{m,m}_k = k` (p. 20) and needs the extra hypothesis
that the level-`m` path never sits outside `Gs m` twice in a row (a.s. true for the chains
`Yⁿ`: `Exhaustion.chainLaw_ae_reentry`). -/
theorem J_eq_coarsen (h : Consistent Gs Y) (hmono : Monotone Gs) (m : ℕ)
    (hrec : ∀ i N, ∃ j, N < j ∧ Y i j ∈ Gs m)
    (hre : ∀ j, Y m j ∉ Gs m → Y m (j + 1) ∈ Gs m) (d k : ℕ) :
    J Gs Y m d k = coarsen (Gs m) (Y (m + d)) k := by
  cases d with
  | zero => exact (coarsen_eq_self_of_reentry (Gs m) (Y m) hre k).symm
  | succ d => exact J_eq_coarsen_succ Gs Y h hmono m hrec d k

/-- (3.12) at non-consecutive levels with the paper's (3.9) times: `Yⁿ_{J^{m,n}_k} = Y^m_k`
for `n = m + d + 1`, where `J^{m,n}` is *defined directly from `Yⁿ`* as in (3.9). -/
theorem Y_coarsen_succ (h : Consistent Gs Y) (hmono : Monotone Gs) (m : ℕ)
    (hrec : ∀ i N, ∃ j, N < j ∧ Y i j ∈ Gs m) (d k : ℕ) :
    Y (m + d + 1) (coarsen (Gs m) (Y (m + d + 1)) k) = Y m k := by
  rw [← J_eq_coarsen_succ Gs Y h hmono m hrec d k]
  exact h.Y_J Gs Y m (d + 1) k

/-- The paper's equivalence relation of p. 20 is exactly equality of addresses: `(m, k)` and
`(m+d, j)` are identified by Lean's `addr` if and only if `j = J^{m,m+d}_k` **with the paper's
(3.9) times**.  Hence `IndexSet.Xi` is the paper's `Ξ`. -/
theorem addr_eq_iff_eq_coarsen (h : Consistent Gs Y) (hmono : Monotone Gs) (m : ℕ)
    (hrec : ∀ i N, ∃ j, N < j ∧ Y i j ∈ Gs m)
    (hre : ∀ j, Y m j ∉ Gs m → Y m (j + 1) ∈ Gs m) (d j k : ℕ) :
    addr Gs Y (m + d) j = addr Gs Y m k ↔ j = coarsen (Gs m) (Y (m + d)) k := by
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rw [J_eq_of_addr_eq Gs Y hj, J_eq_coarsen Gs Y h hmono m hrec hre d k]
  · rw [hj, ← J_eq_coarsen Gs Y h hmono m hrec hre d k]
    exact addr_J Gs Y m d k

end levels

/-! ### The recurrence hypothesis cannot be dropped

A three-point example showing that `Consistent Gs Y` together with `Monotone Gs` does **not**
imply the identification of the composite `J` with the paper's (3.9) — so the almost-sure form
above is the strongest form available, and the docstring claim of `IndexSet.J` ("under the
coupling of Lemma 3.4 the two agree") is correct only in the almost-sure sense.

The state space is `ℕ` with `S = {0} ⊆ T = {0, 1}`; the fine path is
`p = (0, 2, 2, 1, 2, 2, 2, …)`, which leaves `T` for *two* consecutive times and then never
returns to `S` after time `0`.  Its coarsening along `T` is `J^{T} = (0, 1, 3, 4, 5, …)`, so the
middle path is `q = p ∘ J^{T} = (0, 2, 1, 2, 2, …)`, and `q` never returns to `S` after time `0`
either.  Then the composite gives `J^T (coarsen S q 2) = J^T 2 = 3` while the paper's (3.9)
applied directly to `p` gives `coarsen S p 2 = 2`: both take their fallback branch, but in
different clocks. -/

namespace F2Counterexample

/-- The coarse set, the paper's `VG_m`. -/
def S : Set ℕ := {0}

/-- The middle set, the paper's `VG_{m+1}`; `S ⊆ T`. -/
def T : Set ℕ := {0, 1}

/-- The fine path, the paper's `Y^{m+2} = (0, 2, 2, 1, 2, 2, …)`. -/
def p : ℕ → ℕ := fun j => if j = 0 then 0 else if j = 3 then 1 else 2

/-- The middle path, the paper's `Y^{m+1}`, defined so that (3.12) holds between the two
finest levels *by construction*: `q = Y^{m+2} ∘ J^{m+1,m+2}`. -/
noncomputable def q : ℕ → ℕ := fun k => p (coarsen T p k)

lemma S_subset_T : S ⊆ T := by
  intro x hx
  have hx0 : x = 0 := hx
  simp [T, hx0]

lemma mem_S_iff (j : ℕ) : p j ∈ S ↔ j = 0 := by
  unfold p S
  split_ifs with h1 h2 <;> simp [h1]

lemma mem_T_iff (j : ℕ) : p j ∈ T ↔ j = 0 ∨ j = 3 := by
  unfold p T
  split_ifs with h1 h2 <;> simp_all

lemma coarsen_T_one : coarsen T p 1 = 1 := by
  have h : p (coarsen T p 0) ∈ T := by
    rw [coarsen_zero]
    exact (mem_T_iff 0).mpr (Or.inl rfl)
  rw [coarsen_succ_of_mem T p h, coarsen_zero]

lemma coarsen_T_two : coarsen T p 2 = 3 := by
  have h3 : p 3 ∈ T := (mem_T_iff 3).mpr (Or.inr rfl)
  have h1 : p (coarsen T p 1) ∉ T := by
    rw [coarsen_T_one, mem_T_iff]
    omega
  have hex : ∃ j, coarsen T p 1 < j ∧ p j ∈ T := ⟨3, by rw [coarsen_T_one]; omega, h3⟩
  have hmem : p (coarsen T p 2) ∈ T := mem_coarsen_succ T p h1 hex
  have hle : coarsen T p 2 ≤ 3 :=
    coarsen_succ_le_of_mem T p (by rw [coarsen_T_one]; omega) h3
  have hgt : 1 < coarsen T p 2 := by
    have h := lt_coarsen_succ T p 1
    rwa [coarsen_T_one] at h
  rcases (mem_T_iff (coarsen T p 2)).mp hmem with h | h
  · omega
  · exact h

lemma coarsen_S_one : coarsen S p 1 = 1 := by
  have h : p (coarsen S p 0) ∈ S := by
    rw [coarsen_zero]
    exact (mem_S_iff 0).mpr rfl
  rw [coarsen_succ_of_mem S p h, coarsen_zero]

/-- The paper's (3.9) applied directly to the fine path: its second coarsening time along `S`
is `2`, by the fallback branch. -/
lemma coarsen_S_two : coarsen S p 2 = 2 := by
  have h1 : p (coarsen S p 1) ∉ S := by
    rw [coarsen_S_one, mem_S_iff]
    omega
  have hex : ¬ ∃ j, coarsen S p 1 < j ∧ p j ∈ S := by
    rintro ⟨j, hj, hjS⟩
    rw [coarsen_S_one] at hj
    rw [mem_S_iff] at hjS
    omega
  rw [coarsen_succ_of_not_exists S p h1 hex, coarsen_S_one]

lemma q_never_returns (j : ℕ) (hj : 0 < j) : q j ∉ S := by
  intro hjS
  have h0 : coarsen T p j = 0 := (mem_S_iff _).mp hjS
  have hle := self_le_coarsen T p j
  omega

/-- The middle path's coarsening times along `S` are all the times, again by the fallback
branch: `coarsen S q = id`. -/
lemma coarsen_S_q (k : ℕ) : coarsen S q k = k :=
  coarsen_eq_self_of_forall_pos_not_mem S q q_never_returns k

/-- **The composition law of (3.9) fails without recurrence.**  There are `S ⊆ T` and paths
`p`, `q` with `q = p ∘ coarsen T p` — i.e. satisfying exactly what (3.12) provides between two
consecutive levels — for which the composite coarsening times differ from the times (3.9)
defines directly from the fine path.  Compare `IndexSet.coarsen_comp_coarsen`, which adds the
hypothesis that `q` visits `S` at arbitrarily large times. -/
theorem not_imp_coarsen_comp_coarsen :
    ¬ ∀ (W : Type) (A B : Set W) (r s : ℕ → W), A ⊆ B → (∀ k, s k = r (coarsen B r k)) →
        ∀ k, coarsen B r (coarsen A s k) = coarsen A r k := by
  intro h
  have hfail := h ℕ S T p q S_subset_T (fun _ => rfl) 2
  rw [coarsen_S_q, coarsen_T_two, coarsen_S_two] at hfail
  omega

/-! #### The same example as a full tower of levels -/

/-- The exhaustion `(S, T, univ, univ, …)`: increasing, as the paper's `VG_n` are. -/
def Gs : ℕ → Set ℕ := fun n => if n = 0 then S else if n = 1 then T else Set.univ

/-- The levels `(q, q, p, p, …)`: consistent in the sense of (3.12) at every pair of
consecutive levels. -/
noncomputable def Y : ℕ → ℕ → ℕ := fun n => if n ≤ 1 then q else p

lemma Gs_zero : Gs 0 = S := rfl

lemma Gs_one : Gs 1 = T := rfl

lemma Gs_of_two_le {n : ℕ} (h : 2 ≤ n) : Gs n = Set.univ := by
  unfold Gs
  rw [ite_eq_right (by omega : ¬ n = 0), ite_eq_right (by omega : ¬ n = 1)]

lemma Gs_monotone : Monotone Gs := by
  intro i j hij
  by_cases hj : 2 ≤ j
  · rw [Gs_of_two_le hj]
    exact Set.subset_univ _
  · have hcases : i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 1 := by omega
    rcases hcases with ⟨hi, hj'⟩ | ⟨hi, hj'⟩ | ⟨hi, hj'⟩ <;> subst hi <;> subst hj'
    · exact subset_rfl
    · rw [Gs_zero, Gs_one]
      exact S_subset_T
    · exact subset_rfl

/-- (3.12) holds at every pair of consecutive levels. -/
lemma consistent : Consistent Gs Y := by
  intro n k
  rcases n with _ | n
  · show q (coarsen S q k) = q k
    rw [coarsen_S_q]
  · rcases n with _ | n
    · show p (coarsen T p k) = q k
      rfl
    · show p (coarsen Set.univ p k) = p k
      rw [coarsen_eq_self_of_reentry Set.univ p fun j hj => absurd (Set.mem_univ (p j)) hj]

/-- **F2, the negative half.**  `Consistent Gs Y` and `Monotone Gs` do not imply that the
composite `J` of `IndexSet.lean` agrees with the paper's `J^{m,n}` of (3.9): here they differ
at `m = 0`, `n = 2`, `k = 2`.  The identification therefore genuinely needs the recurrence
input of `J_eq_coarsen`, and holds only almost surely under the coupling of Lemma 3.4
(`Exhaustion.coupling_ae_J_eq_coarsen`). -/
theorem not_imp_J_eq_coarsen :
    ¬ ∀ (W : Type) (Gs' : ℕ → Set W) (Y' : ℕ → ℕ → W), Consistent Gs' Y' → Monotone Gs' →
        ∀ m d k, J Gs' Y' m d k = coarsen (Gs' m) (Y' (m + d)) k := by
  intro h
  have hfail := h ℕ Gs Y consistent Gs_monotone 0 2 2
  have hJ : J Gs Y 0 2 2 = 3 := by
    show coarsen T p (coarsen S q 2) = 3
    rw [coarsen_S_q, coarsen_T_two]
  have hdirect : coarsen (Gs 0) (Y 2) 2 = 2 := by
    show coarsen S p 2 = 2
    exact coarsen_S_two
  rw [hJ, hdirect] at hfail
  omega

end F2Counterexample

end IndexSet

/-! ### The chains `Yⁿ` re-enter `VGₙ` immediately -/

namespace MarkovChain

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (κ : Kernel S S)
  [IsMarkovKernel κ]

/-- If the kernel jumps into `B` from every state outside `B`, then almost surely the chain is
in `B` at every time immediately after a time at which it is outside `B`.  (For `Yⁿ` and
`B = VGₙ` this is (3.3); it is the mechanism behind the paper's `J^{m,m}_k = k`.) -/
lemma chainLaw_ae_reentry {B : Set S} (hB : MeasurableSet B) (hjump : ∀ y ∉ B, κ y Bᶜ = 0)
    (z : S) : ∀ᵐ ω ∂chainLaw κ z, ∀ j, ω j ∉ B → ω (j + 1) ∈ B := by
  have hD : MeasurableSet {ω : ℕ → S | ω 0 ∉ B ∧ ω 1 ∉ B} := by
    have h0 : MeasurableSet ((fun ω : ℕ → S => ω 0) ⁻¹' Bᶜ) := (measurable_pi_apply 0) hB.compl
    have h1 : MeasurableSet ((fun ω : ℕ → S => ω 1) ⁻¹' Bᶜ) := (measurable_pi_apply 1) hB.compl
    exact h0.inter h1
  have hnull : ∀ x, chainLaw κ x {ω : ℕ → S | ω 0 ∉ B ∧ ω 1 ∉ B} = 0 := by
    intro x
    by_cases hx : x ∈ B
    · refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp (chainLaw_ae_start κ x))
      exact fun h0 => hω.1 (h0 ▸ hx)
    · refine measure_mono_null (fun ω hω => hω.2) ?_
      have h1 : (chainLaw κ x).map (fun ω => ω 1) Bᶜ = 0 := by
        rw [chainLaw_marginal_one]
        exact hjump x hx
      rwa [Measure.map_apply (measurable_pi_apply 1) hB.compl] at h1
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  have hsub : {ω : ℕ → S | ¬ (ω j ∉ B → ω (j + 1) ∈ B)} ⊆
      walkShift j ⁻¹' {ω : ℕ → S | ω 0 ∉ B ∧ ω 1 ∉ B} := by
    intro ω hω
    have hmem : ¬ (ω j ∉ B → ω (j + 1) ∈ B) := hω
    have h1 : ω j ∉ B := fun hj => hmem fun h => absurd hj h
    have h2 : ω (j + 1) ∉ B := fun hk => hmem fun _ => hk
    exact ⟨by simpa only [walkShift_apply, Nat.add_zero] using h1,
      by simpa only [walkShift_apply] using h2⟩
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_walkShift j) hD, chainLaw_map_walkShift,
    Measure.bind_apply hD (pathKernel κ).aemeasurable]
  simp_rw [pathKernel_apply, hnull, lintegral_zero]

end MarkovChain

/-! ### The almost-sure identification under the coupling `P_z` of Lemma 3.4 -/

namespace ConductanceGraph.Exhaustion

variable {V : Type*} {G : ConductanceGraph V} (E : G.Exhaustion)
  [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V] [Nontrivial V]
  (hG : G.toSimpleGraph.Connected)

/-- The chain `Yⁿ` re-enters `VGₙ` immediately after leaving it, almost surely: this is the
pathwise form of (3.3), and it is what makes the paper's `J^{m,m}_k = k` (p. 20) true. -/
theorem chainLaw_ae_reentry (n : ℕ) (x : V) :
    ∀ᵐ ω ∂E.chainLaw hG n x,
      ∀ j, ω j ∉ (E.Gsub n : Set V) → ω (j + 1) ∈ (E.Gsub n : Set V) :=
  MarkovChain.chainLaw_ae_reentry (E.stepKernel hG n) MeasurableSet.of_discrete
    (fun _ hx => G.stepKernel_compl_of_not_mem hG (E.nonempty n) hx) x

variable (n₀ : ℕ) {z : V}

/-- Recurrence of every level-path to every `VG_{n₀+m}`, a.s. under the coupling: from
`Exhaustion.chainLaw_ae_exists_gt_eq` (Remark 3.1) together with `z ∈ VG_{n₀}`. -/
theorem coupling_ae_exists_gt_mem (hz : z ∈ E.Gsub n₀) :
    ∀ᵐ ω ∂E.coupling hG n₀ z, ∀ m i N, ∃ j, N < j ∧ ω i j ∈ E.levelSets n₀ m := by
  have hrec : ∀ᵐ ω ∂E.coupling hG n₀ z, ∀ i N, ∃ j, N < j ∧ ω i j = z :=
    ae_all_iff.mpr fun i => E.coupling_ae_of_ae hG n₀ z i
      (E.chainLaw_ae_exists_gt_eq hG (n₀ + i)
        (E.mono (Nat.le_add_right n₀ i) hz) z)
  filter_upwards [hrec] with ω hω m i N
  obtain ⟨j, hj, hjz⟩ := hω i N
  refine ⟨j, hj, ?_⟩
  rw [hjz, levelSets_apply]
  exact Finset.mem_coe.mpr (E.mono (Nat.le_add_right n₀ m) hz)

/-- Every level-path re-enters its own `VG_{n₀+m}` immediately, a.s. under the coupling. -/
theorem coupling_ae_reentry :
    ∀ᵐ ω ∂E.coupling hG n₀ z, ∀ m j,
      ω m j ∉ E.levelSets n₀ m → ω m (j + 1) ∈ E.levelSets n₀ m :=
  ae_all_iff.mpr fun m =>
    E.coupling_ae_of_ae hG n₀ z m (E.chainLaw_ae_reentry hG (n₀ + m) z)

/-- **F2 closed.**  `P_z`-almost surely, the composite times `J^{m,m+d}` of `IndexSet.lean`
coincide at *all* pairs of levels with the paper's `J^{m,m+d}` of (3.9), defined directly from
the level-`(m+d)` path. -/
theorem coupling_ae_J_eq_coarsen (hz : z ∈ E.Gsub n₀) :
    ∀ᵐ ω ∂E.coupling hG n₀ z, ∀ m d k,
      IndexSet.J (E.levelSets n₀) ω m d k =
        IndexSet.coarsen (E.levelSets n₀ m) (ω (m + d)) k := by
  filter_upwards [E.coupling_ae_consistent hG n₀ z, E.coupling_ae_exists_gt_mem hG n₀ hz,
    E.coupling_ae_reentry hG n₀ (z := z)] with ω hcons hrec hre m d k
  exact IndexSet.J_eq_coarsen _ ω hcons (E.levelSets_mono n₀) m (hrec m) (hre m) d k

/-- **(3.12) of Lemma 3.4 exactly as printed**: `P_z`-almost surely
`Yⁿ_{J^{m,n}_k} = Y^m_k` for all `n ≥ m ≥ n₀` and all `k`, with `J^{m,n}` the times defined
directly from `Yⁿ` by (3.9). -/
theorem coupling_ae_Y_coarsen (hz : z ∈ E.Gsub n₀) :
    ∀ᵐ ω ∂E.coupling hG n₀ z, ∀ m d k,
      ω (m + d) (IndexSet.coarsen (E.levelSets n₀ m) (ω (m + d)) k) = ω m k := by
  filter_upwards [E.coupling_ae_Y_J hG n₀ z, E.coupling_ae_J_eq_coarsen hG n₀ hz]
    with ω hYJ hJ m d k
  rw [← hJ m d k]
  exact hYJ m d k

/-- The paper's `P_z` (base level `n_z`): the identification of (3.9) with the composite `J`,
and (3.12) at all pairs of levels in the paper's form. -/
theorem Pz_ae_J_eq_coarsen (z : V) :
    ∀ᵐ ω ∂E.Pz hG z, ∀ m d k,
      IndexSet.J (E.levelSets (E.nz z)) ω m d k =
        IndexSet.coarsen (E.levelSets (E.nz z) m) (ω (m + d)) k :=
  E.coupling_ae_J_eq_coarsen hG (E.nz z) (E.mem_Gsub_nz z)

/-- (3.12) as printed, under the paper's `P_z`. -/
theorem Pz_ae_Y_coarsen (z : V) :
    ∀ᵐ ω ∂E.Pz hG z, ∀ m d k,
      ω (m + d) (IndexSet.coarsen (E.levelSets (E.nz z) m) (ω (m + d)) k) = ω m k :=
  E.coupling_ae_Y_coarsen hG (E.nz z) (E.mem_Gsub_nz z)

end ConductanceGraph.Exhaustion

end ReflectedWalk

/-! ### Hygiene -/

assert_no_sorry ReflectedWalk.IndexSet.coarsen_comp_coarsen
assert_no_sorry ReflectedWalk.IndexSet.J_eq_coarsen_succ
assert_no_sorry ReflectedWalk.IndexSet.J_eq_coarsen
assert_no_sorry ReflectedWalk.IndexSet.addr_eq_iff_eq_coarsen
assert_no_sorry ReflectedWalk.IndexSet.F2Counterexample.not_imp_coarsen_comp_coarsen
assert_no_sorry ReflectedWalk.IndexSet.F2Counterexample.not_imp_J_eq_coarsen
assert_no_sorry ReflectedWalk.MarkovChain.chainLaw_ae_reentry
assert_no_sorry ReflectedWalk.ConductanceGraph.Exhaustion.coupling_ae_J_eq_coarsen
assert_no_sorry ReflectedWalk.ConductanceGraph.Exhaustion.coupling_ae_Y_coarsen

#print axioms ReflectedWalk.IndexSet.J_eq_coarsen
#print axioms ReflectedWalk.ConductanceGraph.Exhaustion.coupling_ae_J_eq_coarsen
#print axioms ReflectedWalk.ConductanceGraph.Exhaustion.coupling_ae_Y_coarsen
