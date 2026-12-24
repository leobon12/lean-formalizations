import HigherDimLFPP.Perc.Clusters

/-!
# The infinite good component of a lattice labeling

`O ⊆ ℤ^d` is the set of good vertices, `Oᶜ` (the bad vertices) is finite, and every bad `*`-cluster has
at most `m` vertices (`ClusterBound O m`). Lattice notions (`Zd`, `LAdj`, `SAdj`, `WithinInf`, `StepIn`,
`ConnIn`, `Ext`, `IsClosedCluster`) are those of `HigherDimLFPP.Perc`; "closed" there means "bad" here.

* `infComp O`: the vertices whose good component is infinite.
* `infComp_connected`, `infComp_of_outside`: it is one component and contains everything outside a box
  containing the bad vertices.
* `mem_infComp_of_far`: a good component of extent larger than `m` is the infinite one.
* `exists_ray_infComp`: from every vertex, in every coordinate direction, at most `m` steps lead to it.
-/

set_option autoImplicit false

open Relation HigherDimLFPP.Perc

namespace StrongConfluence.Lat

variable {d : ℕ}

/-- The component of `x` in the set `O` of good vertices, for nearest-neighbour steps. -/
def goodComp (O : Set (Zd d)) (x : Zd d) : Set (Zd d) := {y | ReflTransGen (StepIn O LAdj) x y}

/-- The good vertices whose good component is infinite. -/
def infComp (O : Set (Zd d)) : Set (Zd d) := {x | x ∈ O ∧ (goodComp O x).Infinite}

/-- Every bad `*`-cluster has at most `m` vertices. -/
def ClusterBound (O : Set (Zd d)) (m : ℕ) : Prop := ∀ C, IsClosedCluster O C → C.ncard ≤ m

lemma infComp_subset (O : Set (Zd d)) : infComp O ⊆ O := fun _ h => h.1

lemma infComp_mono {O O' : Set (Zd d)} (h : O ⊆ O') : infComp O ⊆ infComp O' := fun _ hx =>
  ⟨h hx.1, hx.2.mono fun _ hy => reflTransGen_stepIn_mono h hy⟩

/-- A vertex joined to the infinite component by a good path belongs to it. -/
lemma mem_infComp_of_reflTransGen {O : Set (Zd d)} {x y : Zd d}
    (h : ReflTransGen (StepIn O LAdj) x y) (hx : x ∈ infComp O) : y ∈ infComp O :=
  ⟨mem_of_reflTransGen_stepIn h hx.1,
    hx.2.mono fun _ hz => (reflTransGen_lAdj_symm h).trans hz⟩

lemma exists_box {S : Set (Zd d)} (hS : S.Finite) : ∃ R : ℤ, ∀ x ∈ S, WithinInf R x 0 := by
  classical
  refine ⟨∑ x ∈ hS.toFinset, ∑ i, |x i|, fun x hx i => ?_⟩
  have h1 : |x i| ≤ ∑ i, |x i| :=
    Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ i, |x i| ≤ ∑ x ∈ hS.toFinset, ∑ i, |x i| :=
    Finset.single_le_sum (f := fun x : Zd d => ∑ i, |x i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (hS.mem_toFinset.mpr hx)
  simpa using h1.trans h2

lemma IsClosedCluster.box {O C : Set (Zd d)} {R : ℤ} (hR : ∀ x ∈ Oᶜ, WithinInf R x 0)
    (hC : IsClosedCluster O C) : ∀ x ∈ C, WithinInf R x 0 := fun x hx => hR x (hC.2.1 hx)

/-! ### One infinite component -/

/-- The infinite component lies in the exterior of every set of bad vertices. -/
lemma mem_ext_of_mem_infComp (hd : 2 ≤ d) {O C : Set (Zd d)} {R : ℤ} (hCO : C ⊆ Oᶜ)
    (hC : ∀ x ∈ C, WithinInf R x 0) {x : Zd d} (hx : x ∈ infComp O) : x ∈ Ext R C := by
  obtain ⟨y, hy, hyR⟩ : ∃ y ∈ goodComp O x, ¬ WithinInf R y 0 := by
    by_contra hcon
    push Not at hcon
    exact hx.2 (finite_of_withinInf hcon)
  have hOC : O ⊆ Cᶜ := fun z hz hzC => hCO hzC hz
  exact (reflTransGen_stepIn_mono hOC hy).trans (mem_ext_of_not_withinInf hd hC hyR)

/-- **Uniqueness**: two vertices of the infinite component are joined by a good path. -/
theorem infComp_connected (hd : 2 ≤ d) {O : Set (Zd d)} (hfin : Oᶜ.Finite) {x y : Zd d}
    (hx : x ∈ infComp O) (hy : y ∈ infComp O) : ReflTransGen (StepIn O LAdj) x y := by
  obtain ⟨R, hR⟩ := exists_box hfin
  have h1 := mem_ext_of_mem_infComp hd subset_rfl hR hx
  have h2 := mem_ext_of_mem_infComp hd subset_rfl hR hy
  simp only [Ext, compl_compl, Set.mem_ofPred_eq] at h1 h2
  exact h1.trans (reflTransGen_lAdj_symm h2)

/-- Everything outside a box containing the bad vertices is in the infinite component. -/
theorem infComp_of_outside (hd : 2 ≤ d) {O : Set (Zd d)} {R : ℤ}
    (hR : ∀ x ∈ Oᶜ, WithinInf R x 0) {x : Zd d} (hx : ¬ WithinInf R x 0) : x ∈ infComp O := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hfin : {y : Zd d | WithinInf R y 0}.Finite := finite_of_withinInf fun y hy => hy
  refine ⟨by_contra fun h => hx (hR x h), hfin.infinite_compl.mono fun y hy => ?_⟩
  have h1 := mem_ext_of_not_withinInf hd hR hx
  have h2 := mem_ext_of_not_withinInf hd hR (show ¬ WithinInf R y 0 from hy)
  simp only [Ext, compl_compl, Set.mem_ofPred_eq] at h1 h2
  exact h1.trans (reflTransGen_lAdj_symm h2)

lemma base_not_withinInf (hd : 2 ≤ d) (R : ℤ) : ¬ WithinInf R (fun _ => R + 1 : Zd d) 0 := by
  intro h
  have := h ⟨0, by omega⟩
  simp only [Pi.zero_apply, sub_zero, abs_le] at this
  omega

/-! ### Extent of a cluster -/

/-- A `*`-path takes every intermediate value of a coordinate. -/
lemma exists_coord_eq {C : Set (Zd d)} {x y : Zd d} (h : ReflTransGen (StepIn C SAdj) x y)
    (hx : x ∈ C) (i : Fin d) {t : ℤ} (h1 : x i ≤ t) (h2 : t ≤ y i) : ∃ z ∈ C, z i = t := by
  induction h with
  | refl => exact ⟨x, hx, le_antisymm h1 h2⟩
  | @tail b e _ hbe ih =>
    by_cases hb : t ≤ b i
    · exact ih hb
    · have := hbe.2.2.2 i
      rw [abs_le] at this
      exact ⟨e, hbe.2.1, by omega⟩

/-- Coordinates in a finite `*`-connected set differ by less than its number of vertices. -/
lemma coord_lt_ncard {C : Set (Zd d)} (hfin : C.Finite) (hC : ConnIn C SAdj) {x y : Zd d}
    (hx : x ∈ C) (hy : y ∈ C) (i : Fin d) : y i - x i + 1 ≤ C.ncard := by
  have hsub : (Finset.Icc (x i) (y i) : Set ℤ) ⊆ (fun z : Zd d => z i) '' C := by
    intro t ht
    rw [Finset.coe_Icc, Set.mem_Icc] at ht
    obtain ⟨z, hz, hzt⟩ := exists_coord_eq (hC x hx y hy) hx i ht.1 ht.2
    exact ⟨z, hz, hzt⟩
  have h1 := Set.ncard_le_ncard hsub (hfin.image _)
  rw [Set.ncard_coe_finset, Int.card_Icc] at h1
  have h2 := h1.trans (Set.ncard_image_le hfin)
  omega

lemma ncard_pos_of_cluster {O C : Set (Zd d)} (hfin : Oᶜ.Finite) (hC : IsClosedCluster O C) :
    0 < C.ncard := (Set.ncard_pos (hfin.subset hC.2.1)).mpr hC.1

lemma withinInf_of_cluster {O C : Set (Zd d)} {m : ℕ} (hfin : Oᶜ.Finite) (hm : ClusterBound O m)
    (hC : IsClosedCluster O C) {x y : Zd d} (hx : x ∈ C) (hy : y ∈ C) :
    WithinInf ((m : ℤ) - 1) x y := by
  intro i
  have h1 := coord_lt_ncard (hfin.subset hC.2.1) hC.2.2.1 hx hy i
  have h2 := coord_lt_ncard (hfin.subset hC.2.1) hC.2.2.1 hy hx i
  have h3 := hm C hC
  rw [abs_le]
  constructor <;> omega

/-! ### Vertices outside the infinite component are enclosed by a cluster -/

lemma exists_list_of_reflTransGen {S : Set (Zd d)} {u v : Zd d}
    (h : ReflTransGen (StepIn S LAdj) u v) :
    ∃ γ : List (Zd d), γ.IsChain LAdj ∧ γ.head? = some u ∧ γ.getLast? = some v := by
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  exact ⟨u :: l, hl.imp fun _ _ h => h.2.2, rfl,
    by rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _), hlast]⟩

/-- A vertex which is not in the infinite component is not in the exterior of some bad cluster. -/
theorem exists_enclosing_cluster (hd : 2 ≤ d) {O : Set (Zd d)} {R : ℤ}
    (hR : ∀ x ∈ Oᶜ, WithinInf R x 0) {x : Zd d} (hx : x ∉ infComp O) :
    ∃ C, IsClosedCluster O C ∧ x ∉ Ext R C := by
  by_cases hxO : x ∈ O
  swap
  · have hC := isClosedCluster_closedComp hxO
    exact ⟨_, hC, fun h =>
      notMem_of_mem_ext (IsClosedCluster.box hR hC) ⟨0, by omega⟩ h (mem_closedComp_self O x)⟩
  by_contra hcon
  push Not at hcon
  set v : Zd d := fun _ => R + 1 with hv
  have hvI : v ∈ infComp O := infComp_of_outside hd hR (base_not_withinInf hd R)
  obtain ⟨γ, hγ, hh, hl⟩ : ∃ γ : List (Zd d), γ.IsChain LAdj ∧ γ.head? = some x ∧
      γ.getLast? = some v := by
    have : x ∈ Ext R (∅ : Set (Zd d)) :=
      mem_ext_of_ray_add hd (by simp) x ⟨0, by omega⟩ (by simp)
    exact exists_list_of_reflTransGen this
  have key := surgeryLemma d O (2 * R).toNat R γ x v hγ hh hl hxO hvI.1 fun C hC _ => by
    refine ⟨fun a ha b hb i => ?_, IsClosedCluster.box hR hC, hcon C hC, ReflTransGen.refl⟩
    have h1 := IsClosedCluster.box hR hC a ha i
    have h2 := IsClosedCluster.box hR hC b hb i
    simp only [Pi.zero_apply, sub_zero, abs_le] at h1 h2
    rw [abs_le]
    constructor <;> omega
  exact hx (mem_infComp_of_reflTransGen (reflTransGen_lAdj_symm
    (reflTransGen_stepIn_mono (fun _ h => h.1) key)) hvI)

/-- **Extent of the finite good components**: if a good path from `x` reaches a vertex which is not
within `ℓ^∞`-distance `m` of `x`, then `x` is in the infinite component. -/
theorem mem_infComp_of_far (hd : 2 ≤ d) {O : Set (Zd d)} {m : ℕ} (hfin : Oᶜ.Finite)
    (hm : ClusterBound O m) {x y : Zd d} (h : ReflTransGen (StepIn O LAdj) x y)
    (hy : ¬ WithinInf (m : ℤ) y x) : x ∈ infComp O := by
  by_contra hx
  obtain ⟨R, hR⟩ := exists_box hfin
  obtain ⟨C, hC, hxE⟩ := exists_enclosing_cluster hd hR hx
  have hbox := IsClosedCluster.box hR hC
  have hOC : O ⊆ Cᶜ := fun z hz hzC => hC.2.1 hzC hz
  have hyE : y ∉ Ext R C := fun h' => hxE ((reflTransGen_stepIn_mono hOC h).trans h')
  apply hy
  intro i
  have ray : ∀ z, z ∉ Ext R C → (∃ a ∈ C, z i ≤ a i) ∧ ∃ b ∈ C, b i ≤ z i := by
    intro z hz
    constructor
    · by_contra hcon
      push Not at hcon
      refine hz (mem_ext_of_ray_add hd hbox z i fun j hj => ?_)
      have := hcon _ hj
      rw [add_single_apply_self] at this
      omega
    · by_contra hcon
      push Not at hcon
      refine hz (mem_ext_of_ray_sub hd hbox z i fun j hj => ?_)
      have := hcon _ hj
      rw [add_single_apply_self] at this
      omega
  obtain ⟨⟨a, ha, hxa⟩, b, hb, hbx⟩ := ray x hxE
  obtain ⟨⟨a', ha', hya⟩, b', hb', hby⟩ := ray y hyE
  have h1 := withinInf_of_cluster hfin hm hC ha' hb i
  have h2 := withinInf_of_cluster hfin hm hC ha hb' i
  rw [abs_le] at h1 h2 ⊢
  constructor <;> omega

/-! ### Proximity -/

/-- Two different clusters: one which meets the exterior of the other lies in it. -/
lemma cluster_subset_ext {O C C' : Set (Zd d)} {R : ℤ} (hC : IsClosedCluster O C)
    (hC' : IsClosedCluster O C') (hdisj : Disjoint C C') {f g : Zd d} (hf : f ∈ C) (hg : g ∈ C)
    (hgE : g ∈ Ext R C') : f ∈ Ext R C' := by
  have h := hC.2.2.1 f hf g hg
  induction h using ReflTransGen.head_induction_on with
  | refl => exact hgE
  | @head a b hab _ ih =>
    suffices hsub : cube a b ⊆ C'ᶜ from
      (reflTransGen_stepIn_mono hsub (reflTransGen_cube hab.2.2.withinInf)).trans (ih hab.2.1)
    intro z hz hzC'
    have hzO : z ∈ Oᶜ := hC'.2.1 hzC'
    have hzC : z ∈ C := by
      by_cases hza : a = z
      · exact hza ▸ hab.1
      · exact hC.2.2.2 a hab.1 z hzO
          (sAdj_of_withinInf hza (withinInf_of_mem_cube hab.2.2.withinInf hz).1.symm)
    exact Set.disjoint_left.mp hdisj hzC hzC'

/-- If `C` does not meet the exterior of `C'`, then this exterior lies in the exterior of `C`. -/
lemma ext_subset_ext {C C' : Set (Zd d)} {R : ℤ} (h : ∀ g ∈ C, g ∉ Ext R C') :
    Ext R C' ⊆ Ext R C := by
  intro x hx
  unfold Ext at hx
  induction hx using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head a b hab hb ih =>
    exact ReflTransGen.head
      ⟨fun ha => h a ha (ReflTransGen.head hab hb), fun hb' => h b hb' hb, hab.2.2⟩ ih

lemma cluster_subset_of_mem {O C C' : Set (Zd d)} (hC : IsClosedCluster O C)
    (hC' : IsClosedCluster O C') {z : Zd d} (hz : z ∈ C) (hz' : z ∈ C') : C ⊆ C' := by
  intro y hy
  have h := hC.2.2.1 z hz y hy
  induction h with
  | refl => exact hz'
  | @tail b e _ hbe ih => exact hC'.2.2.2 b (ih hbe.1) e (hC.2.1 hbe.2.1) hbe.2.2

/-- **Proximity**, strong form: from every vertex `x`, in every coordinate direction, the infinite
component is reached after `t ≤ m` steps. -/
theorem exists_ray_infComp (hd : 2 ≤ d) {O : Set (Zd d)} {m : ℕ} (hfin : Oᶜ.Finite)
    (hm : ClusterBound O m) (x : Zd d) (i : Fin d) :
    ∃ t : ℕ, t ≤ m ∧ x + Pi.single i (t : ℤ) ∈ infComp O := by
  classical
  by_cases hx : x ∈ infComp O
  · exact ⟨0, Nat.zero_le _, by simpa using hx⟩
  obtain ⟨R, hR⟩ := exists_box hfin
  set P : ℕ → Prop := fun t =>
    ∃ C, IsClosedCluster O C ∧ x ∉ Ext R C ∧ x + Pi.single i (t : ℤ) ∈ C with hP
  have hray : ∀ C, IsClosedCluster O C → ∀ z, z ∉ Ext R C → ∃ t : ℕ, z + Pi.single i (t : ℤ) ∈ C := by
    intro C hC z hz
    by_contra hcon
    push Not at hcon
    exact hz (mem_ext_of_ray_add hd (IsClosedCluster.box hR hC) z i hcon)
  have hPm : ∀ t, P t → t + 1 ≤ m := by
    rintro t ⟨C, hC, hxC, ht⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ, x + Pi.single i (-(s : ℤ)) ∈ C := by
      by_contra hcon
      push Not at hcon
      exact hxC (mem_ext_of_ray_sub hd (IsClosedCluster.box hR hC) x i hcon)
    have h1 := coord_lt_ncard (hfin.subset hC.2.1) hC.2.2.1 hs ht i
    rw [add_single_apply_self, add_single_apply_self] at h1
    have := hm C hC
    omega
  obtain ⟨t₀, ht₀⟩ : ∃ t, P t := by
    obtain ⟨C, hC, hxC⟩ := exists_enclosing_cluster hd hR hx
    obtain ⟨t, ht⟩ := hray C hC x hxC
    exact ⟨t, C, hC, hxC, ht⟩
  set T := Nat.findGreatest P m with hT
  have hPT : P T := Nat.findGreatest_spec (by have := hPm _ ht₀; omega) ht₀
  have hmax : ∀ t, T < t → ¬ P t := fun t h1 h2 =>
    Nat.findGreatest_is_greatest h1 (by have := hPm _ h2; omega) h2
  obtain ⟨C, hC, hxC, hTC⟩ := hPT
  refine ⟨T + 1, hPm T ⟨C, hC, hxC, hTC⟩, ?_⟩
  set p : Zd d := x + Pi.single i (T : ℤ) with hp
  set y : Zd d := x + Pi.single i ((T + 1 : ℕ) : ℤ) with hy
  have hyp : y = p + Pi.single i 1 := by
    rw [hy, hp, add_assoc, ← Pi.single_add]; push_cast; rfl
  have hpy : LAdj p y := hyp ▸ lAdj_add_single p i
  by_contra hyI
  obtain ⟨C', hC', hyC'⟩ := exists_enclosing_cluster hd hR hyI
  obtain ⟨s, hs⟩ := hray C' hC' y hyC'
  have hs' : x + Pi.single i ((T + 1 + s : ℕ) : ℤ) ∈ C' := by
    have : x + Pi.single i ((T + 1 + s : ℕ) : ℤ) = y + Pi.single i (s : ℤ) := by
      rw [hy, add_assoc x, ← Pi.single_add, Nat.cast_add (T + 1) s]
    rwa [this]
  -- the maximal choice of `T` puts `x` in the exterior of `C'`
  have hxC' : x ∈ Ext R C' := by
    by_contra h
    exact hmax (T + 1 + s) (by omega) ⟨C', hC', h, hs'⟩
  have hdisj : Disjoint C C' := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hmax (T + 1 + s) (by omega) ⟨C, hC, hxC, cluster_subset_of_mem hC' hC hz' hz hs'⟩
  -- the path from `x` to infinity off `C'` meets `C`
  obtain ⟨g, hg, hgE⟩ : ∃ g ∈ C, g ∈ Ext R C' := by
    by_contra hcon
    push Not at hcon
    exact hxC (ext_subset_ext hcon hxC')
  have hpE : p ∈ Ext R C' := cluster_subset_ext hC hC' hdisj hTC hg hgE
  refine hyC' (mem_ext_of_lAdj (fun h => ?_) (Set.disjoint_left.mp hdisj hTC) hpy.symm hpE)
  exact hmax (T + 1) (by omega)
    ⟨C, hC, hxC, hC.2.2.2 p hTC y (hC'.2.1 h) hpy.sAdj⟩

end StrongConfluence.Lat
