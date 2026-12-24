import StrongConfluence.LatRoute

/-!
# Routes in the infinite good component

* `latticeObservation`: for every `d ≥ 2`, with `C_d = 3 ^ d`.
* `clusterBound_of_connected_sets`, `clusterBound_of_diam`: two ways to its hypothesis.
* `exists_good_route_of_near`: two vertices of the infinite component at distance `≤ n` are joined by a
  good route with at most `3 ^ d * (d * n + 1) * (m + 1)` vertices, within distance `n + m`.
* `two_smul_mem_infComp`: the child of an infinite-component eligible vertex is in the infinite good
  component of the next level; eligibility is only used within distance `m + 1` of the vertex.
-/

set_option autoImplicit false

open Relation HigherDimLFPP.Perc

namespace StrongConfluence.Lat

variable {d : ℕ}

/-! ### The observation -/

/-- **Good routes.** Let all but finitely many vertices of `ℤ^d`, `d ≥ 2`, be good
(for example all vertices outside a finite box), and let every bad `*`-cluster have at most `m` vertices.
Then there is exactly one infinite good component; every vertex is within `m + 2` lattice units of it; and
two of its vertices joined by a lattice path of `l` steps are joined by a good path of at most
`C (l + 1) (m + 1)` steps within distance `m + 2` of the old path. Paths are lists of vertices, so a path
of `l` steps has length `l + 1`. -/
theorem latticeObservation (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ (O : Set (Zd d)) (m : ℕ), Oᶜ.Finite →
      (∀ K, IsClosedCluster O K → K.ncard ≤ m) →
      ∃ I : Set (Zd d),
        (I.Infinite ∧ I ⊆ O ∧ (∀ x ∈ I, {y | ReflTransGen (StepIn O LAdj) x y} = I) ∧
          ∀ x ∈ O, {y | ReflTransGen (StepIn O LAdj) x y}.Infinite → x ∈ I) ∧
        (∀ x, ∃ y ∈ I, WithinInf ((m : ℤ) + 2) x y) ∧
        ∀ (l : ℕ) (γ : List (Zd d)) (u v : Zd d), γ.IsChain LAdj → γ.length = l + 1 →
          γ.head? = some u → γ.getLast? = some v → u ∈ I → v ∈ I →
          ∃ (l' : ℕ) (γ' : List (Zd d)), γ'.IsChain LAdj ∧ γ'.length = l' + 1 ∧
            l' ≤ C * (l + 1) * (m + 1) ∧ γ'.head? = some u ∧ γ'.getLast? = some v ∧
            ∀ y ∈ γ', y ∈ O ∧ ∃ x ∈ γ, WithinInf ((m : ℤ) + 2) y x := by
  refine ⟨3 ^ d, fun O m hfin hm => ⟨infComp O, ⟨?_, infComp_subset O, fun x hx => ?_,
    fun x hxO hx => ⟨hxO, hx⟩⟩, fun x => ?_, ?_⟩⟩
  · obtain ⟨t, -, ht⟩ := exists_ray_infComp hd hfin hm 0 ⟨0, by omega⟩
    exact ht.2.mono fun y hy => mem_infComp_of_reflTransGen hy ht
  · ext y
    exact ⟨fun hy => mem_infComp_of_reflTransGen hy hx, fun hy => infComp_connected hd hfin hx hy⟩
  · obtain ⟨t, ht, h⟩ := exists_ray_infComp hd hfin hm x ⟨0, by omega⟩
    refine ⟨_, h, fun k => ?_⟩
    rw [add_single_apply, abs_le]
    split_ifs <;> constructor <;> omega
  · intro l γ u v hchain hlen hhead hlast hu hv
    obtain ⟨γ', h1, h2, h3, -, h5, h6⟩ := exists_good_route hd hfin hm hchain hhead hlast hu hv
    have hpos : 0 < γ'.length := by
      cases γ' with
      | nil => simp at h2
      | cons a t => simp
    refine ⟨γ'.length - 1, γ', h1, by omega, ?_, h2, h3, fun y hy => ⟨(h6 y hy).1.1, ?_⟩⟩
    · rw [hlen] at h5
      omega
    · obtain ⟨x, hx, hxy⟩ := (h6 y hy).2
      exact ⟨x, hx, hxy.mono (by omega)⟩

/-! ### Ways to the cluster bound -/

/-- A `*`-connected set contains `*`-connected subsets of every smaller positive size. -/
lemma exists_connected_subset {K : Set (Zd d)} (hK : ConnIn K SAdj) (n : ℕ) (hn : n + 1 ≤ K.ncard) :
    ∃ S : Finset (Zd d), (S : Set (Zd d)) ⊆ K ∧ ConnIn (S : Set (Zd d)) SAdj ∧ S.card = n + 1 := by
  classical
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (show K.ncard ≠ 0 by omega)
    refine ⟨{x}, by simpa using hx, ?_, by simp⟩
    intro a ha b hb
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  | succ n ih =>
    obtain ⟨S, hSK, hS, hcard⟩ := ih (by omega)
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hcK, hcS⟩ : ∃ c ∈ K, c ∉ S := by
      by_contra hcon
      push Not at hcon
      have := Set.ncard_le_ncard (t := (S : Set (Zd d))) hcon S.finite_toSet
      rw [Set.ncard_coe_finset] at this
      omega
    obtain ⟨a, b, haS, hbS, hbK, hab⟩ : ∃ a b, a ∈ S ∧ b ∉ S ∧ b ∈ K ∧ SAdj a b := by
      have h := hK s (hSK hs) c hcK
      induction h with
      | refl => exact absurd hs hcS
      | @tail b e _ hbe ih =>
        by_cases hb : b ∈ S
        · exact ⟨b, e, hb, hcS, hbe.2.1, hbe.2.2⟩
        · exact ih hbe.1 hb
    refine ⟨insert b S, ?_, ?_, by rw [Finset.card_insert_of_notMem hbS, hcard]⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hbK hSK
    · have hmono : (S : Set (Zd d)) ⊆ (insert b S : Finset (Zd d)) := by
        rw [Finset.coe_insert]; exact Set.subset_insert _ _
      have hto : ∀ z ∈ ((insert b S : Finset (Zd d)) : Set (Zd d)),
          ReflTransGen (StepIn ((insert b S : Finset (Zd d)) : Set (Zd d)) SAdj) z a := by
        intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
        · exact ReflTransGen.single ⟨hz, hmono haS, hab.symm⟩
        · exact reflTransGen_stepIn_mono hmono (hS z hz' a haS)
      exact fun x hx y hy => (hto x hx).trans (reflTransGen_sAdj_symm (hto y hy))

/-- The cluster bound: no `*`-connected set of exactly `m + 1` bad vertices. -/
theorem clusterBound_of_connected_sets {O : Set (Zd d)} {m : ℕ}
    (h : ∀ S : Finset (Zd d), (S : Set (Zd d)) ⊆ Oᶜ → ConnIn (S : Set (Zd d)) SAdj → S.card ≠ m + 1) :
    ClusterBound O m := by
  intro K hK
  by_contra hcon
  obtain ⟨S, hSK, hS, hcard⟩ := exists_connected_subset hK.2.2.1 m (by omega)
  exact h S (hSK.trans hK.2.1) hS hcard

/-- The cluster bound from a bound on the `ℓ^∞`-diameters, as given by `HigherDimLFPP.Perc.diameterBound`. -/
theorem clusterBound_of_diam {O : Set (Zd d)} {D : ℕ}
    (h : ∀ K, IsClosedCluster O K → ∀ x ∈ K, ∀ y ∈ K, WithinInf (D : ℤ) x y) :
    ClusterBound O ((2 * D + 1) ^ d) := by
  intro K hK
  obtain ⟨x, hx⟩ := hK.1
  have hsub : K ⊆ boxF x D := fun y hy => Finset.mem_coe.mpr (mem_boxF.mpr (h K hK y hy x hx))
  have := Set.ncard_le_ncard hsub (boxF x D).finite_toSet
  rwa [Set.ncard_coe_finset, card_boxF] at this

/-! ### Routes between near vertices -/

/-- A lattice path from `x` to `y` with `n = |x - y|₁` steps, inside the coordinate box spanned by them. -/
lemma exists_lattice_path (n : ℕ) : ∀ x y : Zd d, ∑ i, |x i - y i| = n →
    ∃ γ : List (Zd d), γ.IsChain LAdj ∧ γ.head? = some x ∧ γ.getLast? = some y ∧ γ.length = n + 1 ∧
      ∀ z ∈ γ, ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i) := by
  classical
  induction n with
  | zero =>
    intro x y h
    have hxy : x = y := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i - y i)).mp
        (by simpa using h) i (Finset.mem_univ i)
      rw [abs_eq_zero] at this
      omega
    subst hxy
    exact ⟨[x], .singleton _, rfl, rfl, rfl, by simp⟩
  | succ n ih =>
    intro x y h
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon
      push Not at hcon
      simp only [hcon, sub_self, abs_zero, Finset.sum_const_zero] at h
      omega
    obtain ⟨ε, hε, hstep⟩ : ∃ ε : ℤ, |ε| = 1 ∧ |x i + ε - y i| + 1 = |x i - y i| ∧
        min (x i) (y i) ≤ x i + ε ∧ x i + ε ≤ max (x i) (y i) := by
      rcases lt_or_gt_of_ne hi with h' | h'
      · refine ⟨1, by simp, ?_, by omega, by omega⟩
        rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; ring
      · refine ⟨-1, by simp, ?_, by omega, by omega⟩
        rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; ring
    set x' : Zd d := x + Pi.single i ε with hx'
    have hadj : LAdj x x' := by
      unfold LAdj
      rw [Finset.sum_eq_single i]
      · rw [hx', add_single_apply_self, sub_add_cancel_left, abs_neg, hε]
      · intro k _ hk
        rw [hx', add_single_apply_of_ne x hk, sub_self, abs_zero]
      · simp
    have hsum : ∑ k, |x' k - y k| = n := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h ⊢
      have hrest : ∑ k ∈ Finset.univ.erase i, |x' k - y k| =
          ∑ k ∈ Finset.univ.erase i, |x k - y k| :=
        Finset.sum_congr rfl fun k hk => by
          rw [hx', add_single_apply_of_ne x (Finset.ne_of_mem_erase hk)]
      rw [hrest, hx', add_single_apply_self]
      push_cast at h
      linarith [hstep.1]
    obtain ⟨γ, h1, h2, h3, h4, h5⟩ := ih x' y hsum
    obtain ⟨a, t, rfl⟩ : ∃ a t, γ = a :: t := by
      cases γ with
      | nil => simp at h2
      | cons a t => exact ⟨a, t, rfl⟩
    obtain rfl : a = x' := by simpa using h2
    refine ⟨x :: x' :: t, List.isChain_cons_cons.mpr ⟨hadj, h1⟩, rfl, by simpa using h3,
      by simpa using h4, fun z hz k => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have h6 := h5 z hz k
      by_cases hk : k = i
      · subst hk
        rw [hx', add_single_apply_self] at h6
        omega
      · rwa [hx', add_single_apply_of_ne x hk] at h6

/-- **Local routes**: two vertices of the infinite component at `ℓ^∞`-distance `≤ n` are joined by a simple
good path with at most `3 ^ d * (d * n + 1) * (m + 1)` vertices, within distance `n + m` of the first. -/
theorem exists_good_route_of_near (hd : 2 ≤ d) {O : Set (Zd d)} {m n : ℕ} (hfin : Oᶜ.Finite)
    (hm : ClusterBound O m) {u v : Zd d} (hu : u ∈ infComp O) (hv : v ∈ infComp O)
    (huv : WithinInf (n : ℤ) u v) :
    ∃ γ : List (Zd d), γ.IsChain LAdj ∧ γ.head? = some u ∧ γ.getLast? = some v ∧ γ.Nodup ∧
      γ.length ≤ 3 ^ d * (d * n + 1) * (m + 1) ∧
      ∀ y ∈ γ, y ∈ infComp O ∧ WithinInf ((n : ℤ) + m) y u := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑ i, |u i - v i| = N :=
    ⟨(∑ i, |u i - v i|).toNat,
      (Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm⟩
  have hNn : N ≤ d * n := by
    have : ∑ i, |u i - v i| ≤ ∑ _i : Fin d, (n : ℤ) := Finset.sum_le_sum fun i _ => huv i
    rw [hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_lattice_path N u v hN
  obtain ⟨γ', g1, g2, g3, g4, g5, g6⟩ := exists_good_route hd hfin hm h1 h2 h3 hu hv
  refine ⟨γ', g1, g2, g3, g4, g5.trans ?_, fun y hy => ⟨(g6 y hy).1, ?_⟩⟩
  · rw [h4]
    gcongr
  · obtain ⟨x, hx, hxy⟩ := (g6 y hy).2
    have hxu : WithinInf (n : ℤ) x u := by
      intro i
      have h6 := h5 x hx i
      have h7 := huv i
      rw [abs_le] at h7 ⊢
      constructor <;> omega
    exact (hxy.trans hxu).mono (by omega)

/-! ### Children of eligible vertices -/

/-- A path which leaves the box of radius `N` around its start has a part inside the box of radius `N + 1`
which already leaves the box of radius `N`. -/
lemma exists_first_exit {E : Set (Zd d)} {N : ℤ} (hN : 0 ≤ N) {x y : Zd d}
    (h : ReflTransGen (StepIn E LAdj) x y) (hy : ¬ WithinInf N y x) :
    ∃ z, ¬ WithinInf N z x ∧
      ReflTransGen (StepIn (E ∩ {w | WithinInf (N + 1) w x}) LAdj) x z := by
  have key : (∃ z, ¬ WithinInf N z x ∧
      ReflTransGen (StepIn (E ∩ {w | WithinInf (N + 1) w x}) LAdj) x z) ∨
      (WithinInf N y x ∧ ReflTransGen (StepIn (E ∩ {w | WithinInf (N + 1) w x}) LAdj) x y) := by
    clear hy
    induction h with
    | refl => exact Or.inr ⟨withinInf_refl hN x, ReflTransGen.refl⟩
    | @tail b e _ hbe ih =>
      rcases ih with ih | ⟨hb, hpath⟩
      · exact Or.inl ih
      · have he : WithinInf (N + 1) e x := by
          have := hbe.2.2.withinInf.symm.trans hb
          exact this.mono (by omega)
        have hpath' := hpath.tail ⟨⟨hbe.1, hb.mono (by omega)⟩, ⟨hbe.2.1, he⟩, hbe.2.2⟩
        by_cases hex : WithinInf N e x
        · exact Or.inr ⟨hex, hpath'⟩
        · exact Or.inl ⟨e, hex, hpath'⟩
  rcases key with h | h
  · exact h
  · exact absurd h.1 hy

/-- **Children**. `E` is the set of eligible vertices of one level, `O'` the set of good vertices of the
next (finer) level, whose bad `*`-clusters have at most `m` vertices; the child of `z` is `2 • z`. If `x` is
in the infinite eligible component and, for every eligible `z` within distance `m + 1` of `x`, the child of
`z` and its nearest neighbours are good, then the child of `x` is in the infinite good component. -/
theorem two_smul_mem_infComp (hd : 2 ≤ d) {E O' : Set (Zd d)} {m : ℕ} (hfin : O'ᶜ.Finite)
    (hm : ClusterBound O' m) {x : Zd d} (hx : x ∈ infComp E)
    (hchild : ∀ z ∈ E, WithinInf ((m : ℤ) + 1) z x →
      (2 : ℤ) • z ∈ O' ∧ ∀ w, LAdj ((2 : ℤ) • z) w → w ∈ O') :
    (2 : ℤ) • x ∈ infComp O' := by
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ goodComp E x, ¬ WithinInf (m : ℤ) y x := by
    by_contra hcon
    push Not at hcon
    refine hx.2 ((boxF x m).finite_toSet.subset fun y hy => ?_)
    exact Finset.mem_coe.mpr (mem_boxF.mpr (hcon y hy))
  obtain ⟨z, hz, hpath⟩ := exists_first_exit (by positivity) hy hyx
  have himg : ReflTransGen (StepIn O' LAdj) ((2 : ℤ) • x) ((2 : ℤ) • z) := by
    clear hz
    induction hpath with
    | refl => exact ReflTransGen.refl
    | @tail a b _ hab ih =>
      obtain ⟨ha, ha'⟩ := hchild a hab.1.1 hab.1.2
      obtain ⟨hb, -⟩ := hchild b hab.2.1.1 hab.2.1.2
      have h1 : LAdj ((2 : ℤ) • a) (a + b) := by
        have := hab.2.2
        unfold LAdj at this ⊢
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        congr 1; ring
      have h2 : LAdj (a + b) ((2 : ℤ) • b) := by
        have := hab.2.2
        unfold LAdj at this ⊢
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        congr 1; ring
      exact (ih.tail ⟨ha, ha' _ h1, h1⟩).tail ⟨ha' _ h1, hb, h2⟩
  refine mem_infComp_of_far hd hfin hm himg fun h => hz fun i => ?_
  have := h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [abs_le] at this ⊢
  constructor <;> omega

end StrongConfluence.Lat
