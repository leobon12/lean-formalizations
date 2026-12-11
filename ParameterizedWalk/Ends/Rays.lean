import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite

/-!
# Rays and ends of a graph (revised paper, Definition 3.11; [GS25, Lemma 5.2]) — packet PW2-E

Revised paper (L. Bonanno, 7 Dec 2026), §3.5, PDF p. 24: "Let `𝒫` be the set of rays in `G`. We define an equivalence relation on
`𝒫` by saying `P ∼ Q` if there exists another ray `R` such that `R` contains infinitely many vertices from both `P` and `Q`. An
equivalence class of `𝒫` under this relation is called an end of `G`."

Everything here is pure graph theory, for an arbitrary simple graph `G` on a type `V`:

* `JoinedAvoiding G K a b`: `a` and `b` are joined by a walk of `G` avoiding `K` (for `a, b ∉ K`: the same connected component of
  `G - K`, the subgraph induced on `V \ K`; `joinedAvoiding_iff_reachable_induce`);
* `IsRay G P`: `P : ℕ → V` is a ray (an injective path, consecutive vertices adjacent);
* `ThirdRay G P Q`: the relation of Definition 3.11 (a third ray meeting both infinitely often), `SameTail G K P Q`: tails of `P`
  and `Q` in one component of `G - K` (the form of [GS25, Definition 5.1]);
* `IsRay.sameTail_of_thirdRay` and `IsRay.thirdRay_of_sameTail` (blueprint W2 Remark 3.J, the ray construction): the two
  relations agree, so the third-ray relation is an equivalence relation (`thirdRay_equivalence`);
* `Ends G`: the quotient (Definition 3.11); `endComponent G K ω`: the component `C(ω)` of `G - K` containing infinitely many
  vertices of the rays of `ω` (for finite `K`), with `endComponent_eq_iff` (an end is determined by its components);
* `IsDirection G D`: a compatible choice of components of `G - K` for all finite `K`; every direction is that of an end
  (`IsDirection.exists_isRay`, the surjectivity half of [GS25, Lemma 5.2], for countable `V`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set

namespace ParameterizedWalk.GraphEnds

universe u

variable {V : Type u} (G : SimpleGraph V)

/-! ## Walks avoiding a set -/

/-- `a` and `b` are joined by a walk of `G` none of whose vertices lies in `K`. For `a, b ∉ K` this says that `a` and `b` lie
in the same connected component of `G - K`, the subgraph induced on `V \ K` (`joinedAvoiding_iff_reachable_induce`). -/
def JoinedAvoiding (K : Set V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ K

variable {G}

namespace JoinedAvoiding

variable {K K' : Set V} {a b c : V}

lemma refl (ha : a ∉ K) : JoinedAvoiding G K a a :=
  ⟨SimpleGraph.Walk.nil, by simpa using ha⟩

lemma symm (h : JoinedAvoiding G K a b) : JoinedAvoiding G K b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun v hv => hp v (by simpa using hv)⟩

lemma trans (h₁ : JoinedAvoiding G K a b) (h₂ : JoinedAvoiding G K b c) : JoinedAvoiding G K a c := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, fun v hv => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · exact hq v hv

lemma mono (hKK' : K ⊆ K') (h : JoinedAvoiding G K' a b) : JoinedAvoiding G K a b := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv hvK => hp v hv (hKK' hvK)⟩

lemma left_notMem (h : JoinedAvoiding G K a b) : a ∉ K := by
  obtain ⟨p, hp⟩ := h
  exact hp a p.start_mem_support

lemma right_notMem (h : JoinedAvoiding G K a b) : b ∉ K := by
  obtain ⟨p, hp⟩ := h
  exact hp b p.end_mem_support

lemma of_adj (ha : a ∉ K) (hb : b ∉ K) (hab : G.Adj a b) : JoinedAvoiding G K a b := by
  refine ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, fun v hv => ?_⟩
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl
  · exact ha
  · exact hb

/-- Every vertex of a walk avoiding `K` is joined to its start avoiding `K`. -/
lemma of_mem_support [DecidableEq V] {p : G.Walk a b} (hp : ∀ v ∈ p.support, v ∉ K) {v : V}
    (hv : v ∈ p.support) : JoinedAvoiding G K a v :=
  ⟨p.takeUntil v hv, fun x hx => hp x (p.support_takeUntil_subset_support hv hx)⟩

end JoinedAvoiding

/-- `JoinedAvoiding G K a b` is reachability in the subgraph of `G` induced on `V \ K`. -/
theorem joinedAvoiding_iff_reachable_induce {K : Set V} {a b : V} :
    JoinedAvoiding G K a b ↔ ∃ (ha : a ∉ K) (hb : b ∉ K), (G.induce Kᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨hp a p.start_mem_support, hp b p.end_mem_support, ⟨p.induce Kᶜ hp⟩⟩
  · rintro ⟨ha, hb, ⟨q⟩⟩
    suffices H : ∀ (x y : (Kᶜ : Set V)) (_q : (G.induce Kᶜ).Walk x y), JoinedAvoiding G K x y from H _ _ q
    intro x y q
    induction q with
    | @nil x => exact JoinedAvoiding.refl x.2
    | @cons x x' _ h _ ih => exact (JoinedAvoiding.of_adj x.2 x'.2 (SimpleGraph.induce_adj.1 h)).trans ih

/-! ## Rays -/

variable (G) in
/-- **A ray** of `G`: a one-sided infinite simple path, i.e. an injective map `P : ℕ → V` with `P n ∼ P (n + 1)`. -/
structure IsRay (P : ℕ → V) : Prop where
  injective : Function.Injective P
  adj : ∀ n, G.Adj (P n) (P (n + 1))

namespace IsRay

variable {P Q : ℕ → V}

/-- The walk along a ray from `P i` to `P (i + k)`. -/
def walk (hP : IsRay G P) (i : ℕ) : (k : ℕ) → G.Walk (P i) (P (i + k))
  | 0 => SimpleGraph.Walk.nil
  | k + 1 => (walk hP i k).concat (hP.adj (i + k))

lemma mem_support_walk (hP : IsRay G P) (i k : ℕ) {v : V} (hv : v ∈ (hP.walk i k).support) :
    ∃ j ≤ k, v = P (i + j) := by
  induction k with
  | zero =>
    simp only [walk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨0, le_rfl, hv⟩
  | succ k ih =>
    simp only [walk, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := ih hv
      exact ⟨j, hj.trans (Nat.le_succ k), rfl⟩
    · exact ⟨k + 1, le_rfl, hv⟩

/-- Two vertices of a ray beyond an index after which the ray avoids `K` are joined avoiding `K`. -/
theorem joinedAvoiding (hP : IsRay G P) {K : Set V} {m : ℕ} (hm : ∀ n, m ≤ n → P n ∉ K) {i j : ℕ}
    (hi : m ≤ i) (hj : m ≤ j) : JoinedAvoiding G K (P i) (P j) := by
  have key : ∀ i j, m ≤ i → i ≤ j → JoinedAvoiding G K (P i) (P j) := by
    intro i j hi hij
    have he : i + (j - i) = j := Nat.add_sub_cancel' hij
    refine ⟨(hP.walk i (j - i)).copy rfl (by rw [he]), fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hv
    obtain ⟨l, -, rfl⟩ := hP.mem_support_walk i (j - i) hv
    exact hm _ (hi.trans (Nat.le_add_right i l))
  rcases le_total i j with hij | hji
  · exact key i j hi hij
  · exact (key j i hj hji).symm

/-- A ray eventually avoids every finite set. -/
theorem exists_forall_notMem (hP : IsRay G P) {K : Set V} (hK : K.Finite) : ∃ m, ∀ n, m ≤ n → P n ∉ K := by
  obtain ⟨M, hM⟩ := (hK.preimage hP.injective.injOn).bddAbove
  exact ⟨M + 1, fun n hn hnK => by have := hM hnK; omega⟩

/-- A ray has infinitely many vertices. -/
theorem infinite_range (hP : IsRay G P) : (range P).Infinite :=
  Set.infinite_range_of_injective hP.injective

end IsRay

/-! ## The relation of Definition 3.11 and the tail relation of [GS25, Definition 5.1] -/

variable (G) in
/-- **The relation of Definition 3.11**: there is a ray `R` containing infinitely many vertices from both `P` and `Q`. -/
def ThirdRay (P Q : ℕ → V) : Prop :=
  ∃ R : ℕ → V, IsRay G R ∧ (range R ∩ range P).Infinite ∧ (range R ∩ range Q).Infinite

variable (G) in
/-- Tails of `P` and `Q` lie in one connected component of `G - K` ([GS25, Definition 5.1] for one finite set `K`). -/
def SameTail (K : Set V) (P Q : ℕ → V) : Prop :=
  ∃ m, ∀ i, m ≤ i → ∀ j, m ≤ j → JoinedAvoiding G K (P i) (Q j)

lemma SameTail.symm {K : Set V} {P Q : ℕ → V} (h : SameTail G K P Q) : SameTail G K Q P := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, fun i hi j hj => (hm j hj i hi).symm⟩

lemma SameTail.trans {K : Set V} {P Q S : ℕ → V} (h₁ : SameTail G K P Q) (h₂ : SameTail G K Q S) :
    SameTail G K P S := by
  obtain ⟨m₁, hm₁⟩ := h₁
  obtain ⟨m₂, hm₂⟩ := h₂
  refine ⟨max m₁ m₂, fun i hi j hj => ?_⟩
  exact (hm₁ i (le_of_max_le_left hi) (max m₁ m₂) (le_max_left _ _)).trans
    (hm₂ (max m₁ m₂) (le_max_right _ _) j (le_of_max_le_right hj))

lemma IsRay.sameTail_self {P : ℕ → V} (hP : IsRay G P) {K : Set V} (hK : K.Finite) : SameTail G K P P := by
  obtain ⟨m, hm⟩ := hP.exists_forall_notMem hK
  exact ⟨m, fun i hi j hj => hP.joinedAvoiding hm hi hj⟩

/-- If infinitely many vertices of the ray `R` lie on the ray `P`, there are common vertices `R a = P b` with `a`, `b`
beyond any given indices. -/
lemma exists_common_ge {R P : ℕ → V} (h : (range R ∩ range P).Infinite) (mR mP : ℕ) :
    ∃ a b, mR ≤ a ∧ mP ≤ b ∧ R a = P b := by
  have hfin : (R '' Iio mR ∪ P '' Iio mP).Finite := ((finite_Iio mR).image R).union ((finite_Iio mP).image P)
  obtain ⟨x, ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩, hx⟩ := (h.sdiff hfin).nonempty
  refine ⟨a, b, ?_, ?_, hb.symm⟩
  · by_contra ha
    exact hx (Or.inl ⟨a, not_le.1 ha, rfl⟩)
  · by_contra hb'
    exact hx (Or.inr ⟨b, not_le.1 hb', hb⟩)

/-- **Definition 3.11 ⟹ [GS25, Definition 5.1]**: if a third ray meets both `P` and `Q` infinitely often, then for every finite
`K` tails of `P` and `Q` lie in one component of `G - K` (blueprint W2 Remark 3.J, first half). -/
theorem IsRay.sameTail_of_thirdRay {P Q : ℕ → V} (hP : IsRay G P) (hQ : IsRay G Q) (h : ThirdRay G P Q)
    {K : Set V} (hK : K.Finite) : SameTail G K P Q := by
  obtain ⟨R, hR, hRP, hRQ⟩ := h
  obtain ⟨mR, hmR⟩ := hR.exists_forall_notMem hK
  obtain ⟨mP, hmP⟩ := hP.exists_forall_notMem hK
  obtain ⟨mQ, hmQ⟩ := hQ.exists_forall_notMem hK
  obtain ⟨a, b, ha, hb, hab⟩ := exists_common_ge hRP mR mP
  obtain ⟨a', b', ha', hb', hab'⟩ := exists_common_ge hRQ mR mQ
  refine ⟨max mP mQ, fun i hi j hj => ?_⟩
  have h1 : JoinedAvoiding G K (P i) (P b) := hP.joinedAvoiding hmP (le_of_max_le_left hi) hb
  have h2 : JoinedAvoiding G K (R a) (R a') := hR.joinedAvoiding hmR ha ha'
  have h3 : JoinedAvoiding G K (Q b') (Q j) := hQ.joinedAvoiding hmQ hb' (le_of_max_le_right hj)
  rw [hab, hab'] at h2
  exact (h1.trans h2).trans h3

/-! ## Rays from growing paths -/

/-- An increasing sequence of finite paths (each a strict prefix of the next, without repeated vertices) defines a ray, whose
first `|L k|` vertices are those of `L k`. -/
theorem exists_isRay_of_prefix (L : ℕ → List V) (hpre : ∀ k, L k <+: L (k + 1))
    (hlen : ∀ k, (L k).length < (L (k + 1)).length) (hnd : ∀ k, (L k).Nodup) (hch : ∀ k, (L k).IsChain G.Adj) :
    ∃ Z : ℕ → V, IsRay G Z ∧ ∀ k i (hi : i < (L k).length), Z i = (L k)[i] := by
  have hmono : ∀ k k', k ≤ k' → L k <+: L k' := by
    intro k k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k' _ ih => exact ih.trans (hpre k')
  have hlenk : ∀ k, k ≤ (L k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlen k))
  have hlt : ∀ n, n < (L (n + 1)).length := fun n => lt_of_lt_of_le (Nat.lt_succ_self n) (hlenk (n + 1))
  set Z : ℕ → V := fun n => (L (n + 1))[n]'(hlt n) with hZ
  -- the entries of the `L k` agree with `Z`
  have hagree : ∀ k i (hi : i < (L k).length), Z i = (L k)[i] := by
    intro k i hi
    have h1 : L (i + 1) <+: L (max k (i + 1)) := hmono _ _ (le_max_right _ _)
    have h2 : L k <+: L (max k (i + 1)) := hmono _ _ (le_max_left _ _)
    rw [hZ]
    dsimp only
    rw [h1.getElem (hlt i), h2.getElem hi]
  refine ⟨Z, ⟨fun a b hab => ?_, fun n => ?_⟩, hagree⟩
  · -- injectivity, from `Nodup`
    set k := max a b + 1
    have ha : a < (L k).length := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left a b)) (hlenk k)
    have hb : b < (L k).length := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right a b)) (hlenk k)
    rw [hagree k a ha, hagree k b hb] at hab
    exact (hnd k).getElem_inj_iff.1 hab
  · -- adjacency, from the chain property
    have h1 : n + 1 < (L (n + 2)).length := hlt (n + 1)
    rw [hagree (n + 2) n (Nat.lt_of_succ_lt h1), hagree (n + 2) (n + 1) h1]
    exact (hch (n + 2)).getElem n h1

/-- The ray of `exists_isRay_of_prefix` contains infinitely many of the last vertices of the `L k`, along any infinite set of
stages. -/
lemma infinite_range_inter_of_prefix {L : ℕ → List V} {Z : ℕ → V} (hZ : Function.Injective Z)
    (hagree : ∀ k i (hi : i < (L k).length), Z i = (L k)[i]) (hlen : ∀ k, (L k).length < (L (k + 1)).length)
    {S : Set ℕ} (hS : S.Infinite) {W : Set V} (hW : ∀ k ∈ S, ∀ x ∈ (L k).getLast?, x ∈ W) :
    (range Z ∩ W).Infinite := by
  have hpos : ∀ k, 0 < (L (k + 1)).length := fun k => lt_of_le_of_lt (Nat.zero_le _) (hlen k)
  have hstrict : StrictMono fun k => (L (k + 1)).length := strictMono_nat_of_lt_succ fun k => hlen (k + 1)
  -- the positions of the last vertices of the `L (k + 1)`, `k + 1 ∈ S`
  set S' : Set ℕ := {k | k + 1 ∈ S} with hS'
  have hS'inf : S'.Infinite := by
    have : S ⊆ insert 0 ((fun k => k + 1) '' S') := by
      intro k hk
      rcases k with _ | k
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩
    by_contra hfin
    exact hS ((Set.Finite.insert 0 ((Set.not_infinite.1 hfin).image _)).subset this)
  set pos : ℕ → ℕ := fun k => (L (k + 1)).length - 1 with hpos'
  have hposinj : Function.Injective pos := by
    intro a b hab
    have ha := hpos a
    have hb := hpos b
    simp only [hpos'] at hab
    exact hstrict.injective (by omega)
  refine ((hS'inf.image hposinj.injOn).image hZ.injOn).mono ?_
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hlt : pos k < (L (k + 1)).length := by simp only [hpos']; have := hpos k; omega
  rw [hagree (k + 1) (pos k) hlt]
  refine hW (k + 1) hk _ ?_
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
  exact Option.mem_some_iff.2 rfl

/-! ## Definition 3.11 ⟸ [GS25, Definition 5.1]: the ray construction (blueprint W2 Remark 3.J) -/

/-- One step of the construction of blueprint W2 Remark 3.J: a simple path `L` ending at `R a` and disjoint from the part of
the ray `R` after `a` is extended to a simple path ending at a vertex `O j` of the other ray, disjoint from the part of `O`
after `j`. -/
lemma exists_step_of_sameTail [DecidableEq V] {R O : ℕ → V} (hR : IsRay G R) (hO : IsRay G O)
    (h : ∀ K : Set V, K.Finite → SameTail G K R O) {L : List V} {a : ℕ} (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hlast : L.getLast? = some (R a)) (hafter : ∀ i, a < i → R i ∉ L) :
    ∃ (L' : List V) (j : ℕ), L'.Nodup ∧ L'.IsChain G.Adj ∧ L'.getLast? = some (O j) ∧ (∀ i, j < i → O i ∉ L') ∧
      L <+: L' ∧ L.length < L'.length := by
  set K : Set V := {v | v ∈ L} with hK
  have hKfin : K.Finite := L.finite_toSet
  obtain ⟨m, hm⟩ := h K hKfin
  -- from `R (a + 1)` along `R`, then to `O m`, avoiding `L`
  have hRtail : ∀ n, a + 1 ≤ n → R n ∉ K := fun n hn => hafter n (by omega)
  set i₀ := max m (a + 1)
  have h1 : JoinedAvoiding G K (R (a + 1)) (R i₀) := hR.joinedAvoiding hRtail le_rfl (le_max_right _ _)
  have h2 : JoinedAvoiding G K (R i₀) (O m) := hm i₀ (le_max_left _ _) m le_rfl
  obtain ⟨p, hp⟩ := h1.trans h2
  set q := p.bypass with hqdef
  have hqpath : q.IsPath := p.bypass_isPath
  have hqK : ∀ v ∈ q.support, v ∉ K := fun v hv => hp v (p.support_bypass_subset_support hv)
  -- the last vertex of `O` on `q`
  set J : Set ℕ := {j | O j ∈ q.support} with hJ
  have hJfin : J.Finite := q.support.finite_toSet.preimage hO.injective.injOn
  have hmJ : m ∈ J := q.end_mem_support
  obtain ⟨jmax, hjJ, hjmax⟩ := Set.exists_max_image J id hJfin ⟨m, hmJ⟩
  set r := q.takeUntil (O jmax) hjJ with hrdef
  have hrpath : r.IsPath := hqpath.takeUntil hjJ
  have hrq : ∀ v ∈ r.support, v ∈ q.support := fun v hv => q.support_takeUntil_subset_support hjJ hv
  have hOtail : ∀ i, m ≤ i → O i ∉ K := fun i hi => (hm m le_rfl i hi).right_notMem
  refine ⟨L ++ r.support, jmax, ?_, ?_, ?_, ?_, List.prefix_append _ _, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hrpath.support_nodup, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact hqK x (hrq x hy) hx
  · refine List.IsChain.append hch r.isChain_adj_support fun x hx y hy => ?_
    rw [hlast, Option.mem_some_iff] at hx
    rw [← SimpleGraph.Walk.cons_tail_support, List.head?_cons, Option.mem_some_iff] at hy
    subst hx hy
    exact hR.adj a
  · rw [List.getLast?_append_of_ne_nil _ r.support_ne_nil, List.getLast?_eq_some_getLast r.support_ne_nil,
      SimpleGraph.Walk.getLast_support]
  · intro i hi hiL
    rw [List.mem_append] at hiL
    rcases hiL with hiL | hiL
    · exact hOtail i (le_trans (hjmax m hmJ) hi.le) hiL
    · have : i ≤ jmax := hjmax i (hrq _ hiL)
      omega
  · rw [List.length_append]
    have := List.length_pos_of_ne_nil r.support_ne_nil
    omega

/-- **Definition 3.11 ⟸ [GS25, Definition 5.1]** (blueprint W2 Remark 3.J, second half): if for every finite `K` tails of the
rays `P` and `Q` lie in one component of `G - K`, then some ray contains infinitely many vertices of both. The ray is built
as an increasing union of simple paths ending alternately on `P` and on `Q`. -/
theorem IsRay.thirdRay_of_sameTail {P Q : ℕ → V} (hP : IsRay G P) (hQ : IsRay G Q)
    (h : ∀ K : Set V, K.Finite → SameTail G K P Q) : ThirdRay G P Q := by
  classical
  set R : Bool → ℕ → V := fun b => cond b P Q with hRdef
  have hR : ∀ b, IsRay G (R b) := fun b => by cases b <;> assumption
  have hRO : ∀ b (K : Set V), K.Finite → SameTail G K (R b) (R !b) := by
    intro b K hK
    cases b
    · exact (h K hK).symm
    · exact h K hK
  -- states: a path, the current ray, the index of its last vertex on that ray
  let Inv : List V × Bool × ℕ → Prop := fun s =>
    s.1.Nodup ∧ s.1.IsChain G.Adj ∧ s.1.getLast? = some (R s.2.1 s.2.2) ∧ ∀ i, s.2.2 < i → R s.2.1 i ∉ s.1
  have hstep : ∀ s, Inv s → ∃ s', Inv s' ∧ s.1 <+: s'.1 ∧ s.1.length < s'.1.length ∧ s'.2.1 = !s.2.1 := by
    rintro ⟨L, b, a⟩ ⟨hnd, hch, hlast, hafter⟩
    obtain ⟨L', j, h1, h2, h3, h4, h5, h6⟩ :=
      exists_step_of_sameTail (hR b) (hR !b) (hRO b) hnd hch hlast hafter
    exact ⟨(L', !b, j), ⟨h1, h2, h3, h4⟩, h5, h6, rfl⟩
  have hinit : Inv ([P 0], true, 0) := by
    refine ⟨List.nodup_singleton _, List.isChain_singleton _, rfl, fun i hi hiL => ?_⟩
    rw [List.mem_singleton] at hiL
    exact absurd (hP.injective hiL) (by omega)
  let seq : ℕ → {s // Inv s} := fun k => Nat.rec ⟨_, hinit⟩ (fun _ s => ⟨_, (hstep s.1 s.2).choose_spec.1⟩) k
  have hseq_succ : ∀ k, seq (k + 1) = ⟨(hstep (seq k).1 (seq k).2).choose, (hstep (seq k).1 (seq k).2).choose_spec.1⟩ :=
    fun k => rfl
  set L : ℕ → List V := fun k => (seq k).1.1 with hL
  have hpre : ∀ k, L k <+: L (k + 1) := fun k => by
    simp only [hL, hseq_succ]; exact (hstep _ (seq k).2).choose_spec.2.1
  have hlen : ∀ k, (L k).length < (L (k + 1)).length := fun k => by
    simp only [hL, hseq_succ]; exact (hstep _ (seq k).2).choose_spec.2.2.1
  have hflip : ∀ k, (seq (k + 1)).1.2.1 = !(seq k).1.2.1 := fun k => by
    rw [hseq_succ]; exact (hstep _ (seq k).2).choose_spec.2.2.2
  have hparity : ∀ k, (seq (2 * k)).1.2.1 = true ∧ (seq (2 * k + 1)).1.2.1 = false := by
    intro k
    induction k with
    | zero =>
      have h0 : (seq 0).1.2.1 = true := rfl
      have h1 := hflip 0
      rw [h0] at h1
      exact ⟨h0, h1⟩
    | succ k ih =>
      have e1 := hflip (2 * k + 1)
      rw [ih.2, show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at e1
      have e2 := hflip (2 * (k + 1))
      rw [e1] at e2
      exact ⟨e1, e2⟩
  obtain ⟨Z, hZ, hagree⟩ := exists_isRay_of_prefix L hpre hlen (fun k => (seq k).2.1) (fun k => (seq k).2.2.1)
  refine ⟨Z, hZ, ?_, ?_⟩
  · refine infinite_range_inter_of_prefix hZ.injective hagree hlen (S := {k | (seq k).1.2.1 = true}) ?_ ?_
    · refine Set.infinite_of_injective_forall_mem (f := fun k => 2 * k) (fun a b hab => by simpa using hab) ?_
      intro k
      exact (hparity k).1
    · intro k hk x hx
      have h3 := (seq k).2.2.2.1
      have hb : (seq k).1.2.1 = true := hk
      simp only [hL] at hx
      rw [h3, Option.mem_some_iff] at hx
      rw [← hx, hRdef]
      dsimp only
      rw [hb]
      exact ⟨_, rfl⟩
  · refine infinite_range_inter_of_prefix hZ.injective hagree hlen (S := {k | (seq k).1.2.1 = false}) ?_ ?_
    · refine Set.infinite_of_injective_forall_mem (f := fun k => 2 * k + 1) (fun a b hab => by simpa using hab) ?_
      intro k
      exact (hparity k).2
    · intro k hk x hx
      have h3 := (seq k).2.2.2.1
      have hb : (seq k).1.2.1 = false := hk
      simp only [hL] at hx
      rw [h3, Option.mem_some_iff] at hx
      rw [← hx, hRdef]
      dsimp only
      rw [hb]
      exact ⟨_, rfl⟩

/-! ## The equivalence relation and the ends (Definition 3.11) -/

/-- The third-ray relation of Definition 3.11 is the tail relation of [GS25, Definition 5.1] (blueprint W2 Remark 3.J). -/
theorem IsRay.thirdRay_iff_sameTail {P Q : ℕ → V} (hP : IsRay G P) (hQ : IsRay G Q) :
    ThirdRay G P Q ↔ ∀ K : Set V, K.Finite → SameTail G K P Q :=
  ⟨fun h _ hK => hP.sameTail_of_thirdRay hQ h hK, hP.thirdRay_of_sameTail hQ⟩

variable (G) in
/-- The rays of `G`. -/
def Ray : Type u := {P : ℕ → V // IsRay G P}

/-- **The relation of Definition 3.11 is an equivalence relation** on the rays (the claim implicit in the definition):
reflexivity (`R = P`) and symmetry are immediate; transitivity goes through the tail relation (blueprint W2 Remark 3.J). -/
theorem thirdRay_equivalence : Equivalence fun P Q : Ray G => ThirdRay G P.1 Q.1 where
  refl P := ⟨P.1, P.2, by rw [inter_self]; exact P.2.infinite_range, by rw [inter_self]; exact P.2.infinite_range⟩
  symm := fun ⟨R, hR, h₁, h₂⟩ => ⟨R, hR, h₂, h₁⟩
  trans {P Q S} h₁ h₂ := P.2.thirdRay_of_sameTail S.2 fun _ hK =>
    (P.2.sameTail_of_thirdRay Q.2 h₁ hK).trans (Q.2.sameTail_of_thirdRay S.2 h₂ hK)

variable (G) in
/-- The setoid of Definition 3.11 on the rays of `G`. -/
def raySetoid : Setoid (Ray G) := ⟨fun P Q => ThirdRay G P.1 Q.1, thirdRay_equivalence⟩

variable (G) in
/-- **Definition 3.11**: the ends of `G`, the equivalence classes of rays under the third-ray relation. -/
def Ends : Type u := Quotient (raySetoid G)

/-- The end of a ray. -/
def Ends.mk (P : ℕ → V) (hP : IsRay G P) : Ends G := Quotient.mk (raySetoid G) ⟨P, hP⟩

lemma Ends.mk_eq_mk_iff {P Q : ℕ → V} (hP : IsRay G P) (hQ : IsRay G Q) :
    Ends.mk P hP = Ends.mk Q hQ ↔ ThirdRay G P Q :=
  Quotient.eq (r := raySetoid G)

lemma Ends.exists_rep (ω : Ends G) : ∃ (P : ℕ → V) (hP : IsRay G P), Ends.mk P hP = ω := by
  induction ω using Quotient.inductionOn with
  | h P => exact ⟨P.1, P.2, rfl⟩

/-! ## The component of an end in `G - K` -/

variable (G) in
/-- The vertices joined, by a walk avoiding `K`, to a tail of `P` that avoids `K`. For finite `K` this is the connected
component of `G - K` containing infinitely many vertices of the ray `P` (`IsRay.rayComponent_eq_supp`). -/
def rayComponent (K : Set V) (P : ℕ → V) : Set V :=
  {b | ∃ i, (∀ n, i ≤ n → P n ∉ K) ∧ JoinedAvoiding G K (P i) b}

lemma IsRay.mem_rayComponent_iff {P : ℕ → V} (hP : IsRay G P) {K : Set V} {i : ℕ} (hi : ∀ n, i ≤ n → P n ∉ K)
    {b : V} : b ∈ rayComponent G K P ↔ JoinedAvoiding G K (P i) b := by
  constructor
  · rintro ⟨j, hj, hjb⟩
    have hm : ∀ n, min i j ≤ n → P n ∉ K := fun n hn => by
      rcases le_total i j with h | h
      · exact hi n (by omega)
      · exact hj n (by omega)
    exact (hP.joinedAvoiding hm (min_le_left _ _) (min_le_right _ _)).trans hjb
  · exact fun h => ⟨i, hi, h⟩

/-- Equivalent rays have the same component in `G - K`, for finite `K`. -/
lemma IsRay.rayComponent_eq_of_sameTail {P Q : ℕ → V} (hP : IsRay G P) (hQ : IsRay G Q) {K : Set V}
    (h : SameTail G K P Q) : rayComponent G K P = rayComponent G K Q := by
  obtain ⟨m, hm⟩ := h
  have hPm : ∀ n, m ≤ n → P n ∉ K := fun n hn => (hm n hn m le_rfl).left_notMem
  have hQm : ∀ n, m ≤ n → Q n ∉ K := fun n hn => (hm m le_rfl n hn).right_notMem
  ext b
  rw [hP.mem_rayComponent_iff hPm, hQ.mem_rayComponent_iff hQm]
  have hPQ := hm m le_rfl m le_rfl
  exact ⟨fun h => hPQ.symm.trans h, fun h => hPQ.trans h⟩

open Classical in
variable (G) in
/-- **The component `C(ω)` of an end `ω` in `G - K`**: for finite `K`, the connected component of `G - K` (the subgraph induced
on `V \ K`) which contains infinitely many vertices of any ray of `ω` (the paper's `C_n(ω)` for `K = V_n`, PDF p. 24); junk
`∅` for infinite `K`. -/
def endComponent (K : Set V) : Ends G → Set V :=
  Quotient.lift (s := raySetoid G) (fun P => if K.Finite then rayComponent G K P.1 else ∅) fun P Q hPQ => by
    by_cases hK : K.Finite
    · simp only [hK, ↓reduceIte]
      exact P.2.rayComponent_eq_of_sameTail Q.2 (P.2.sameTail_of_thirdRay Q.2 hPQ hK)
    · simp only [hK, ↓reduceIte]

lemma endComponent_mk {K : Set V} (hK : K.Finite) {P : ℕ → V} (hP : IsRay G P) :
    endComponent G K (Ends.mk P hP) = rayComponent G K P := by
  simp only [endComponent, Ends.mk, hK, ↓reduceIte]
  rfl

/-- A tail of every ray of `ω` lies in `C(ω)`. -/
lemma eventually_mem_endComponent {K : Set V} (hK : K.Finite) {P : ℕ → V} (hP : IsRay G P) :
    ∃ m, (∀ n, m ≤ n → P n ∉ K) ∧ ∀ n, m ≤ n → P n ∈ endComponent G K (Ends.mk P hP) := by
  obtain ⟨m, hm⟩ := hP.exists_forall_notMem hK
  refine ⟨m, hm, fun n hn => ?_⟩
  rw [endComponent_mk hK, hP.mem_rayComponent_iff hm]
  exact hP.joinedAvoiding hm le_rfl hn

/-- `C(ω)` is a class of `JoinedAvoiding G K`: for `a ∈ C(ω)`, `b ∈ C(ω) ↔ a, b are joined avoiding K`. -/
lemma mem_endComponent_iff {K : Set V} (hK : K.Finite) {ω : Ends G} {a : V} (ha : a ∈ endComponent G K ω) (b : V) :
    b ∈ endComponent G K ω ↔ JoinedAvoiding G K a b := by
  obtain ⟨P, hP, rfl⟩ := ω.exists_rep
  obtain ⟨m, hm⟩ := hP.exists_forall_notMem hK
  rw [endComponent_mk hK, hP.mem_rayComponent_iff hm] at ha ⊢
  exact ⟨fun h => ha.symm.trans h, fun h => ha.trans h⟩

lemma endComponent_nonempty {K : Set V} (hK : K.Finite) (ω : Ends G) : (endComponent G K ω).Nonempty := by
  obtain ⟨P, hP, rfl⟩ := ω.exists_rep
  obtain ⟨m, -, hm⟩ := eventually_mem_endComponent hK hP
  exact ⟨P m, hm m le_rfl⟩

lemma notMem_of_mem_endComponent {K : Set V} (hK : K.Finite) {ω : Ends G} {a : V} (ha : a ∈ endComponent G K ω) :
    a ∉ K :=
  ((mem_endComponent_iff hK ha a).1 ha).left_notMem

/-- Two components of `G - K` are equal or disjoint. -/
lemma endComponent_eq_of_mem {K : Set V} (hK : K.Finite) {ω ω' : Ends G} {a : V} (ha : a ∈ endComponent G K ω)
    (ha' : a ∈ endComponent G K ω') : endComponent G K ω = endComponent G K ω' := by
  ext b
  rw [mem_endComponent_iff hK ha, mem_endComponent_iff hK ha']

/-- `C(ω)` shrinks as `K` grows. -/
lemma endComponent_antitone {K K' : Set V} (hK' : K'.Finite) (hKK' : K ⊆ K') (ω : Ends G) :
    endComponent G K' ω ⊆ endComponent G K ω := by
  obtain ⟨P, hP, rfl⟩ := ω.exists_rep
  have hK : K.Finite := hK'.subset hKK'
  obtain ⟨m, hm⟩ := hP.exists_forall_notMem hK'
  intro b hb
  rw [endComponent_mk hK', hP.mem_rayComponent_iff hm] at hb
  rw [endComponent_mk hK, hP.mem_rayComponent_iff (fun n hn hnK => hm n hn (hKK' hnK))]
  exact hb.mono hKK'

/-- **An end is determined by its components** (the injectivity half of [GS25, Lemma 5.2]): if for every finite `K` the
components of `ω` and `ω'` in `G - K` meet, then `ω = ω'`. -/
theorem Ends.eq_of_forall_inter_nonempty {ω ω' : Ends G}
    (h : ∀ K : Set V, K.Finite → (endComponent G K ω ∩ endComponent G K ω').Nonempty) : ω = ω' := by
  obtain ⟨P, hP, rfl⟩ := ω.exists_rep
  obtain ⟨Q, hQ, rfl⟩ := ω'.exists_rep
  refine (Ends.mk_eq_mk_iff hP hQ).2 (hP.thirdRay_of_sameTail hQ fun K hK => ?_)
  obtain ⟨a, haP, haQ⟩ := h K hK
  obtain ⟨mP, hmP⟩ := hP.exists_forall_notMem hK
  obtain ⟨mQ, hmQ⟩ := hQ.exists_forall_notMem hK
  rw [endComponent_mk hK, hP.mem_rayComponent_iff hmP] at haP
  rw [endComponent_mk hK, hQ.mem_rayComponent_iff hmQ] at haQ
  refine ⟨max mP mQ, fun i hi j hj => ?_⟩
  exact ((hP.joinedAvoiding hmP (le_of_max_le_left hi) le_rfl).trans (haP.trans haQ.symm)).trans
    (hQ.joinedAvoiding hmQ le_rfl (le_of_max_le_right hj))

/-- `endComponent` is a connected component of the subgraph induced on `V \ K` (Mathlib's `ConnectedComponent`), and it is
the only one containing infinitely many vertices of a ray of the end. -/
theorem IsRay.rayComponent_eq_supp {P : ℕ → V} (hP : IsRay G P) {K : Set V} (hK : K.Finite) :
    ∃ C : (G.induce Kᶜ).ConnectedComponent,
      rayComponent G K P = Subtype.val '' {x | (G.induce Kᶜ).connectedComponentMk x = C} ∧
      {n | ∃ h : P n ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨P n, h⟩ = C}.Infinite ∧
      ∀ C' : (G.induce Kᶜ).ConnectedComponent,
        {n | ∃ h : P n ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨P n, h⟩ = C'}.Infinite → C' = C := by
  obtain ⟨m, hm⟩ := hP.exists_forall_notMem hK
  set C := (G.induce Kᶜ).connectedComponentMk ⟨P m, hm m le_rfl⟩ with hC
  have hiff : ∀ (b : V) (hb : b ∉ K), (G.induce Kᶜ).connectedComponentMk ⟨b, hb⟩ = C ↔
      JoinedAvoiding G K (P m) b := by
    intro b hb
    rw [hC, SimpleGraph.ConnectedComponent.eq, joinedAvoiding_iff_reachable_induce]
    exact ⟨fun h => ⟨hm m le_rfl, hb, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  refine ⟨C, ?_, ?_, fun C' hC' => ?_⟩
  · ext b
    rw [hP.mem_rayComponent_iff hm]
    constructor
    · intro h
      exact ⟨⟨b, h.right_notMem⟩, (hiff b h.right_notMem).2 h, rfl⟩
    · rintro ⟨⟨b, hb⟩, hbC, rfl⟩
      exact (hiff b hb).1 hbC
  · refine (Set.Ici_infinite m).mono fun n hn => ⟨hm n hn, (hiff _ _).2 (hP.joinedAvoiding hm le_rfl hn)⟩
  · obtain ⟨n, ⟨hnK, hnC'⟩, hmn⟩ := (hC'.sdiff (Set.finite_Iio m)).nonempty
    rw [← hnC']
    exact (hiff _ _).2 (hP.joinedAvoiding hm le_rfl (not_lt.1 hmn))

/-! ## Directions and the surjectivity half of [GS25, Lemma 5.2] -/

/-- In a walk from a vertex with property `p` to one without, some vertex with `p` has a neighbour without. -/
lemma exists_mem_support_adj_of_walk (p : V → Prop) {a b : V} (w : G.Walk a b) (ha : p a) (hb : ¬ p b) :
    ∃ u ∈ w.support, p u ∧ ∃ v, G.Adj u v ∧ ¬ p v := by
  induction w with
  | nil => exact absurd ha hb
  | @cons a a' b h w ih =>
    by_cases ha' : p a'
    · obtain ⟨u, hu, hpu, v, huv, hpv⟩ := ih ha' hb
      exact ⟨u, List.mem_cons_of_mem _ hu, hpu, v, huv, hpv⟩
    · exact ⟨a, List.mem_cons_self .., ha, a', h, ha'⟩

variable (G) in
/-- **A direction** of `G`: for every finite `K`, a connected component `D K` of `G - K` (a non-empty class of
`JoinedAvoiding G K`), compatibly (`D K' ⊆ D K` for `K ⊆ K'`). This is the form of Mathlib's `SimpleGraph.end`; the components
of an end form a direction (`isDirection_endComponent`), and every direction is that of an end (`IsDirection.exists_end`). -/
structure IsDirection (D : Set V → Set V) : Prop where
  nonempty : ∀ K : Set V, K.Finite → (D K).Nonempty
  mem_iff : ∀ K : Set V, K.Finite → ∀ a ∈ D K, ∀ b, b ∈ D K ↔ JoinedAvoiding G K a b
  antitone : ∀ K K' : Set V, K'.Finite → K ⊆ K' → D K' ⊆ D K

lemma isDirection_endComponent (ω : Ends G) : IsDirection G fun K => endComponent G K ω :=
  ⟨fun _ hK => endComponent_nonempty hK ω, fun _ hK _ ha b => mem_endComponent_iff hK ha b,
    fun _ _ hK' hKK' => endComponent_antitone hK' hKK' ω⟩

namespace IsDirection

variable {D : Set V → Set V} (hD : IsDirection G D)
include hD

lemma notMem {K : Set V} (hK : K.Finite) {a : V} (ha : a ∈ D K) : a ∉ K :=
  ((hD.mem_iff K hK a ha a).1 ha).left_notMem

lemma joined {K : Set V} (hK : K.Finite) {a b : V} (ha : a ∈ D K) (hb : b ∈ D K) : JoinedAvoiding G K a b :=
  (hD.mem_iff K hK a ha b).1 hb

lemma mem_of_joined {K : Set V} (hK : K.Finite) {a b : V} (ha : a ∈ D K) (h : JoinedAvoiding G K a b) : b ∈ D K :=
  (hD.mem_iff K hK a ha b).2 h

lemma mem_of_mem_support [DecidableEq V] {K : Set V} (hK : K.Finite) {a b : V} (ha : a ∈ D K) {p : G.Walk a b}
    (hp : ∀ v ∈ p.support, v ∉ K) {v : V} (hv : v ∈ p.support) : v ∈ D K :=
  hD.mem_of_joined hK ha (JoinedAvoiding.of_mem_support hp hv)

/-- The boundary lemma of the ray construction: if `F ⊆ F'` are finite and `b ∈ D F ∩ F'`, some vertex `u ∈ D F ∩ F'` has a
neighbour in `D F'`. -/
lemma exists_adj [DecidableEq V] {F F' : Set V} (hF : F.Finite) (hF' : F'.Finite) (hFF' : F ⊆ F') {b : V}
    (hb : b ∈ D F) (hbF' : b ∈ F') : ∃ u ∈ D F, u ∈ F' ∧ ∃ v ∈ D F', G.Adj u v := by
  obtain ⟨c, hc⟩ := hD.nonempty F' hF'
  obtain ⟨p, hp⟩ := hD.joined hF hb (hD.antitone F F' hF' hFF' hc)
  obtain ⟨u, hu, huD, v, huv, hvD⟩ := exists_mem_support_adj_of_walk (fun x => x ∉ D F') p
    (fun h => hD.notMem hF' h hbF') (fun h => h hc)
  rw [not_not] at hvD
  refine ⟨u, hD.mem_of_mem_support hF hb hp hu, ?_, v, hvD, huv⟩
  by_contra huF'
  exact huD (hD.mem_of_joined hF' hvD (JoinedAvoiding.of_adj (hD.notMem hF' hvD) huF' huv.symm))

/-- **Every direction contains a ray** (the surjectivity half of [GS25, Lemma 5.2]; blueprint W2 Lemma 3.K), for a countable
vertex set: there is a ray with a tail in `D K` for every finite `K`. The ray is an increasing union of simple paths; at
stage `n` the path is extended inside `D (K_n ∪ L)` (`K_n` an exhaustion, `L` the current path) up to a vertex adjacent to the
component of the next stage. -/
theorem exists_isRay [Countable V] :
    ∃ P : ℕ → V, IsRay G P ∧ ∀ K : Set V, K.Finite → ∃ m, ∀ n, m ≤ n → P n ∈ D K := by
  classical
  obtain ⟨y₀, -⟩ := hD.nonempty ∅ finite_empty
  have : Nonempty V := ⟨y₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat V
  set Kn : ℕ → Set V := fun n => e '' Iio n with hKn
  have hKfin : ∀ n, (Kn n).Finite := fun n => (Set.finite_Iio n).image e
  have hKmono : Monotone Kn := fun m n hmn => image_mono (Iio_subset_Iio hmn)
  have hKcov : ∀ K : Set V, K.Finite → ∃ N, K ⊆ Kn N := by
    intro K hK
    have hpre : (e ⁻¹' K ∩ ⋃ x ∈ K, {(he x).choose}).Finite :=
      (hK.biUnion fun _ _ => finite_singleton _).subset inter_subset_right
    obtain ⟨M, hM⟩ := hpre.bddAbove
    refine ⟨M + 1, fun x hx => ⟨(he x).choose, ?_, (he x).choose_spec⟩⟩
    have : (he x).choose ≤ M := hM ⟨by rw [mem_preimage, (he x).choose_spec]; exact hx, mem_biUnion hx rfl⟩
    exact Nat.lt_succ_of_le this
  have hfin : ∀ (n : ℕ) (L : List V), (Kn n ∪ {x | x ∈ L}).Finite := fun n L => (hKfin n).union L.finite_toSet
  -- the invariant of a stage `(L, n)`
  let Inv : List V × ℕ → Prop := fun s => s.1.Nodup ∧ s.1.IsChain G.Adj ∧
    ∃ y, s.1.getLast? = some y ∧ ∃ z ∈ D (Kn s.2 ∪ {x | x ∈ s.1}), G.Adj y z
  have hstep : ∀ s, Inv s → ∃ s', Inv s' ∧ s'.2 = s.2 + 1 ∧ s.1 <+: s'.1 ∧ s.1.length < s'.1.length ∧
      ∀ i (hi : i < s'.1.length), s.1.length ≤ i → s'.1[i] ∈ D (Kn s.2) := by
    rintro ⟨L, n⟩ ⟨hnd, hch, y, hlast, z, hzD, hyz⟩
    set F := Kn n ∪ {x | x ∈ L} with hF
    set F' := Kn (n + 1) ∪ {x | x ∈ L} with hF'
    have hFF' : F ⊆ F' := union_subset_union_left _ (hKmono (Nat.le_succ n))
    obtain ⟨b, hbD⟩ := hD.nonempty F' (hfin _ _)
    obtain ⟨p, hp⟩ := hD.joined (hfin _ _) hzD (hD.antitone F F' (hfin _ _) hFF' hbD)
    set q := p.bypass with hqdef
    have hqpath : q.IsPath := p.bypass_isPath
    have hqF : ∀ v ∈ q.support, v ∉ F := fun v hv => hp v (p.support_bypass_subset_support hv)
    have hqD : ∀ v ∈ q.support, v ∈ D F := fun v hv => hD.mem_of_mem_support (hfin _ _) hzD hqF hv
    set F'' := F' ∪ {x | x ∈ q.support} with hF''
    have hF''fin : F''.Finite := (hfin _ _).union q.support.finite_toSet
    obtain ⟨u, huD, huF'', v, hvD, huv⟩ := hD.exists_adj (hfin _ _) hF''fin subset_union_left hbD
      (Or.inr q.end_mem_support)
    have huq : u ∈ q.support := by
      rcases huF'' with h | h
      · exact absurd h (hD.notMem (hfin _ _) huD)
      · exact h
    set r := q.takeUntil u huq with hrdef
    have hrpath : r.IsPath := hqpath.takeUntil huq
    have hrq : ∀ w ∈ r.support, w ∈ q.support := fun w hw => q.support_takeUntil_subset_support huq hw
    refine ⟨(L ++ r.support, n + 1), ⟨?_, ?_, u, ?_, v, ?_, huv⟩, rfl, List.prefix_append _ _, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, hrpath.support_nodup, fun x hx w hw hxw => ?_⟩
      subst hxw
      exact hqF x (hrq x hw) (Or.inr hx)
    · refine List.IsChain.append hch r.isChain_adj_support fun x hx w hw => ?_
      rw [hlast, Option.mem_some_iff] at hx
      rw [← SimpleGraph.Walk.cons_tail_support, List.head?_cons, Option.mem_some_iff] at hw
      subst hx hw
      exact hyz
    · rw [List.getLast?_append_of_ne_nil _ r.support_ne_nil, List.getLast?_eq_some_getLast r.support_ne_nil,
        SimpleGraph.Walk.getLast_support]
    · refine hD.antitone _ F'' hF''fin ?_ hvD
      rintro x (hx | hx)
      · exact Or.inl (Or.inl hx)
      · change x ∈ L ++ r.support at hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (hrq x hx)
    · change L.length < (L ++ r.support).length
      rw [List.length_append]
      have := List.length_pos_of_ne_nil r.support_ne_nil
      omega
    · intro i hi hLi
      change i < (L ++ r.support).length at hi
      change L.length ≤ i at hLi
      change (L ++ r.support)[i] ∈ _
      rw [List.getElem_append_right hLi]
      have hmem := List.getElem_mem (l := r.support) (n := i - L.length) (by
        rw [List.length_append] at hi; omega)
      exact hD.antitone _ F (hfin _ _) subset_union_left (hqD _ (hrq _ hmem))
  -- the first stage
  obtain ⟨y₀, hy₀⟩ := hD.nonempty (Kn 0) (hKfin 0)
  have hinit : Inv ([y₀], 0) := by
    refine ⟨List.nodup_singleton _, List.isChain_singleton _, y₀, rfl, ?_⟩
    have hset : Kn 0 ∪ {x | x ∈ [y₀]} = Kn 0 ∪ {y₀} := by
      congr 1
      ext x
      simp
    rw [hset]
    obtain ⟨u, huD, huF, v, hvD, huv⟩ := hD.exists_adj (hKfin 0) ((hKfin 0).union (finite_singleton y₀))
      subset_union_left hy₀ (Or.inr rfl)
    rcases huF with h | h
    · exact absurd h (hD.notMem (hKfin 0) huD)
    · rw [mem_singleton_iff] at h
      subst h
      exact ⟨v, hvD, huv⟩
  let seq : ℕ → {s // Inv s} := fun k => Nat.rec ⟨_, hinit⟩ (fun _ s => ⟨_, (hstep s.1 s.2).choose_spec.1⟩) k
  have hseq_succ : ∀ k, seq (k + 1) = ⟨(hstep (seq k).1 (seq k).2).choose,
      (hstep (seq k).1 (seq k).2).choose_spec.1⟩ := fun k => rfl
  have hstage : ∀ k, (seq k).1.2 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hseq_succ]
      exact (hstep _ (seq k).2).choose_spec.2.1.trans (by rw [ih])
  set L : ℕ → List V := fun k => (seq k).1.1 with hL
  have hpre : ∀ k, L k <+: L (k + 1) := fun k => by
    simp only [hL, hseq_succ]; exact (hstep _ (seq k).2).choose_spec.2.2.1
  have hlen : ∀ k, (L k).length < (L (k + 1)).length := fun k => by
    simp only [hL, hseq_succ]; exact (hstep _ (seq k).2).choose_spec.2.2.2.1
  have hnew : ∀ k i (hi : i < (L (k + 1)).length), (L k).length ≤ i → (L (k + 1))[i] ∈ D (Kn k) := by
    intro k i hi hki
    have h := (hstep _ (seq k).2).choose_spec.2.2.2.2 i (by simpa only [hL, hseq_succ] using hi) hki
    have h' : (L (k + 1))[i] ∈ D (Kn (seq k).1.2) := h
    have key : ∀ n, n = k → (L (k + 1))[i] ∈ D (Kn n) → (L (k + 1))[i] ∈ D (Kn k) := by
      rintro n rfl hn
      exact hn
    exact key _ (hstage k) h'
  obtain ⟨Z, hZ, hagree⟩ := exists_isRay_of_prefix L hpre hlen (fun k => (seq k).2.1) (fun k => (seq k).2.2.1)
  have hlenk : ∀ k, k ≤ (L k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlen k))
  -- the entries after stage `N` lie in `D (Kn N)`
  have htail : ∀ N k, N ≤ k → ∀ i (hi : i < (L k).length), (L N).length ≤ i → (L k)[i] ∈ D (Kn N) := by
    intro N k hNk
    induction k, hNk using Nat.le_induction with
    | base => exact fun i hi hNi => absurd hi (not_lt.2 hNi)
    | succ k hNk ih =>
      intro i hi hNi
      by_cases hik : i < (L k).length
      · rw [← (hpre k).getElem hik]
        exact ih i hik hNi
      · exact hD.antitone _ _ (hKfin k) (hKmono hNk) (hnew k i hi (not_lt.1 hik))
  refine ⟨Z, hZ, fun K hK => ?_⟩
  obtain ⟨N, hN⟩ := hKcov K hK
  refine ⟨(L N).length, fun n hn => ?_⟩
  have hk : n < (L (max N (n + 1))).length := lt_of_lt_of_le (Nat.lt_succ_self n)
    ((le_max_right N (n + 1)).trans (hlenk _))
  rw [hagree _ n hk]
  exact hD.antitone K (Kn N) (hKfin N) hN (htail N _ (le_max_left _ _) n hk hn)

/-- **Every direction is that of an end** ([GS25, Lemma 5.2], surjectivity), for a countable vertex set. -/
theorem exists_end [Countable V] : ∃ ω : Ends G, ∀ K : Set V, K.Finite → endComponent G K ω = D K := by
  obtain ⟨P, hP, hPD⟩ := hD.exists_isRay
  refine ⟨Ends.mk P hP, fun K hK => ?_⟩
  obtain ⟨m, hm, hmC⟩ := eventually_mem_endComponent hK hP
  obtain ⟨m', hm'⟩ := hPD K hK
  ext b
  rw [mem_endComponent_iff hK (hmC (max m m') (le_max_left _ _)),
    hD.mem_iff K hK _ (hm' (max m m') (le_max_right _ _))]

end IsDirection

/-! ## Countability -/

/-- A connected, locally finite graph has countably many vertices: the vertices within distance `n` of a base vertex are finitely
many. -/
theorem countable_of_connected_of_locallyFinite (hG : G.Connected) (hlf : ∀ v, {w | G.Adj v w}.Finite) : Countable V := by
  obtain ⟨v₀⟩ := hG.nonempty
  set S : ℕ → Set V := fun n => {v | ∃ p : G.Walk v₀ v, p.length ≤ n} with hS
  have hfin : ∀ n, (S n).Finite := by
    intro n
    induction n with
    | zero =>
      refine (finite_singleton v₀).subset fun v ⟨p, hp⟩ => ?_
      have h0 : p.length = 0 := Nat.le_zero.1 hp
      exact (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    | succ n ih =>
      refine (ih.union (ih.biUnion fun u _ => hlf u)).subset fun v ⟨p, hp⟩ => ?_
      by_cases hpn : p.length ≤ n
      · exact Or.inl ⟨p, hpn⟩
      · have hlen : p.reverse.length = n + 1 := by rw [SimpleGraph.Walk.length_reverse]; omega
        cases hq : p.reverse with
        | nil => rw [hq] at hlen; simp at hlen
        | @cons _ u _ hvu q =>
          rw [hq, SimpleGraph.Walk.length_cons] at hlen
          refine Or.inr (mem_biUnion (x := u) ⟨q.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩ ?_)
          exact hvu.symm
  have hcov : (univ : Set V) ⊆ ⋃ n, S n := fun v _ => by
    obtain ⟨p⟩ := hG.preconnected v₀ v
    exact mem_iUnion.2 ⟨p.length, p, le_rfl⟩
  exact countable_univ_iff.1 ((countable_iUnion fun n => (hfin n).countable).mono hcov)

end ParameterizedWalk.GraphEnds
