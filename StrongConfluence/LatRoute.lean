import StrongConfluence.LatComponent

/-!
# Good detours with a linear length bound

The new path runs in `detourSet O γ`: the good vertices of the old path `γ` and the vertices next to the
bad clusters which `γ` meets. This set has at most `3 ^ d * (m + 1)` vertices for every vertex of `γ`, so a
simple path in it has the claimed length. The rerouting is the extremal argument of
`HigherDimLFPP.Perc.surgeryLemma`, run in this smaller set.
-/

set_option autoImplicit false

open Relation HigherDimLFPP.Perc

namespace StrongConfluence.Lat

variable {d : ℕ}

/-- The good vertices of `γ`, and the good vertices which are `*`-adjacent to a bad cluster met by `γ`. -/
def detourSet (O : Set (Zd d)) (γ : List (Zd d)) : Set (Zd d) :=
  {y | y ∈ O ∧ (y ∈ γ ∨ ∃ x ∈ γ, x ∉ O ∧ ∃ f ∈ closedComp O x, SAdj y f)}

/-- **Rerouting**: `u` and `v` are joined inside `detourSet O γ`. -/
theorem detour {O : Set (Zd d)} {R : ℤ} {γ : List (Zd d)} {u v : Zd d}
    (hbox : ∀ x ∈ Oᶜ, WithinInf R x 0) (hchain : γ.IsChain LAdj) (hhead : γ.head? = some u)
    (hlast : γ.getLast? = some v) (hu : u ∈ O) (hv : v ∈ O)
    (hE : ∀ C, IsClosedCluster O C → u ∈ Ext R C ∧ v ∈ Ext R C) :
    ReflTransGen (StepIn (detourSet O γ) LAdj) u v := by
  classical
  set S := detourSet O γ with hSdef
  set A : Set (Zd d) := {y | ReflTransGen (StepIn S LAdj) u y} with hAdef
  have hlen : 0 < γ.length := by
    cases γ with
    | nil => simp at hhead
    | cons a t => simp
  set m := γ.length - 1 with hm
  set w : ℕ → Zd d := fun i => γ.getD i 0 with hwdef
  have hw0 : w 0 = u := getD_zero_of_head? hhead
  have hwm : w m = v := getD_last_of_getLast? hlast
  have hwmem : ∀ i, i ≤ m → w i ∈ γ := fun i hi => getD_mem (by omega)
  have hwadj : ∀ i, i < m → LAdj (w i) (w (i + 1)) := fun i hi => getD_chain hchain (by omega)
  have hwS : ∀ i, i ≤ m → w i ∈ O → w i ∈ S := fun i hi hO => ⟨hO, Or.inl (hwmem i hi)⟩
  have huS : u ∈ S := hw0 ▸ hwS 0 (Nat.zero_le _) (hw0 ▸ hu)
  have hAS : ∀ y ∈ A, y ∈ S := fun y hy => mem_of_reflTransGen_stepIn hy huS
  suffices hP : w m ∈ A by rwa [hwm] at hP
  by_contra hPm
  -- the last index `k` with `w k ∈ A`
  set k := Nat.findGreatest (fun i => w i ∈ A) m with hkdef
  have hk : w k ∈ A := Nat.findGreatest_spec (P := fun i => w i ∈ A) (Nat.zero_le m)
    (by rw [hw0]; exact ReflTransGen.refl)
  have hkm : k < m := lt_of_le_of_ne (Nat.findGreatest_le m) fun h => hPm (h ▸ hk)
  have hgreat : ∀ i, k < i → i ≤ m → w i ∉ A := fun i h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun i => w i ∈ A) h1 h2
  have hcO : w (k + 1) ∉ O := fun hO => hgreat (k + 1) (by omega) (by omega)
    (hk.tail ⟨hAS _ hk, hwS (k + 1) (by omega) hO, hwadj k hkm⟩)
  -- its cluster, and the last index `j` with `w j` in it
  set C := closedComp O (w (k + 1)) with hCdef
  have hCcl : IsClosedCluster O C := isClosedCluster_closedComp hcO
  have hCbox := IsClosedCluster.box hbox hCcl
  obtain ⟨huE, hvE⟩ := hE C hCcl
  set j := Nat.findGreatest (fun i => w i ∈ C) m with hjdef
  have hcC : w (k + 1) ∈ C := mem_closedComp_self O _
  have hj : w j ∈ C := Nat.findGreatest_spec (P := fun i => w i ∈ C) (show k + 1 ≤ m by omega) hcC
  have hkj : k + 1 ≤ j := Nat.le_findGreatest (P := fun i => w i ∈ C) (show k + 1 ≤ m by omega) hcC
  have hvC : v ∉ C := fun h => hCcl.2.1 h hv
  have hjm : j < m := lt_of_le_of_ne (Nat.findGreatest_le m) fun h => hvC (hwm ▸ h ▸ hj)
  have hjgreat : ∀ i, j < i → i ≤ m → w i ∉ C := fun i h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun i => w i ∈ C) h1 h2
  have hsuffix : ∀ t i, i + t = m → j + 1 ≤ i → w i ∈ Ext R C := by
    intro t
    induction t with
    | zero =>
      intro i hi _
      rw [show i = m by omega, hwm]
      exact hvE
    | succ t ih =>
      intro i hi hji
      exact mem_ext_of_lAdj (hjgreat i (by omega) (by omega))
        (hjgreat (i + 1) (by omega) (by omega)) (hwadj i (by omega)) (ih (i + 1) (by omega) (by omega))
  have heE : w (j + 1) ∈ Ext R C := hsuffix (m - (j + 1)) (j + 1) (by omega) le_rfl
  have hSC : S ⊆ Cᶜ := fun y hy hyC => hCcl.2.1 hyC hy.1
  have hkE : w k ∈ Ext R C :=
    (reflTransGen_stepIn_mono hSC (reflTransGen_lAdj_symm hk)).trans huE
  have hBconn := extBoundaryConn d R C (finite_of_withinInf hCbox) hCcl.1 hCbox hCcl.2.2.1
  have hBS : {y | y ∈ Ext R C ∧ ∃ f ∈ C, SAdj y f} ⊆ S := by
    rintro y ⟨hyE, f, hfC, hyf⟩
    refine ⟨?_, Or.inr ⟨w (k + 1), hwmem (k + 1) (by omega), hcO, f, hfC, hyf⟩⟩
    by_contra hyO
    exact notMem_of_mem_extBdry hCbox ⟨hyE, f, hfC, hyf⟩ (hCcl.2.2.2 f hfC y hyO hyf.symm)
  exact hgreat (j + 1) (by omega) (by omega) (hk.trans (reflTransGen_stepIn_mono hBS
    (hBconn _ ⟨hkE, w (k + 1), hcC, (hwadj k hkm).sAdj⟩
      _ ⟨heE, w j, hj, (hwadj j hjm).symm.sAdj⟩)))

/-- Every vertex of the detour set is within `ℓ^∞`-distance `m` of the old path. -/
lemma withinInf_of_mem_detourSet {O : Set (Zd d)} {m : ℕ} (hfin : Oᶜ.Finite)
    (hm : ClusterBound O m) {γ : List (Zd d)} {y : Zd d} (hy : y ∈ detourSet O γ) :
    ∃ x ∈ γ, WithinInf (m : ℤ) y x := by
  rcases hy.2 with h | ⟨x, hx, hxO, f, hf, hyf⟩
  · exact ⟨y, h, withinInf_refl (by positivity) y⟩
  · refine ⟨x, hx, ?_⟩
    have := hyf.withinInf.trans (withinInf_of_cluster hfin hm (isClosedCluster_closedComp hxO) hf
      (mem_closedComp_self O x))
    exact this.mono (by omega)

/-- The detour set has at most `3 ^ d * (m + 1)` vertices for every vertex of the old path. -/
lemma exists_finset_detourSet {O : Set (Zd d)} {m : ℕ} (hfin : Oᶜ.Finite)
    (hm : ClusterBound O m) (γ : List (Zd d)) :
    ∃ F : Finset (Zd d), detourSet O γ ⊆ F ∧ F.card ≤ 3 ^ d * γ.length * (m + 1) := by
  classical
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hloc : ∀ x : Zd d, ∃ F : Finset (Zd d), F.card ≤ 3 ^ d * (m + 1) ∧ (x ∈ O → x ∈ F) ∧
      (x ∉ O → ∀ y, ∀ f ∈ closedComp O x, SAdj y f → y ∈ F) := by
    intro x
    by_cases hx : x ∈ O
    · refine ⟨{x}, ?_, fun _ => by simp, fun h => absurd hx h⟩
      rw [Finset.card_singleton]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · have hC := isClosedCluster_closedComp hx
      have hCfin : (closedComp O x).Finite := hfin.subset hC.2.1
      refine ⟨hCfin.toFinset.biUnion sNbrs, ?_, fun h => absurd h hx, fun _ y f hf hyf =>
        Finset.mem_biUnion.mpr ⟨f, hCfin.mem_toFinset.mpr hf, mem_sNbrs hyf.symm⟩⟩
      refine (Finset.card_biUnion_le_card_mul _ _ (3 ^ d) fun a _ =>
        (card_sNbrs_le a).trans (Nat.sub_le _ _)).trans ?_
      rw [← Set.ncard_eq_toFinset_card _ hCfin, mul_comm]
      exact Nat.mul_le_mul_left _ ((hm _ hC).trans (Nat.le_succ m))
  choose F hF1 hF2 hF3 using hloc
  refine ⟨γ.toFinset.biUnion F, ?_, ?_⟩
  · rintro y ⟨hyO, h | ⟨x, hx, hxO, f, hf, hyf⟩⟩
    · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr h, hF2 y hyO⟩)
    · exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx, hF3 x hxO y f hf hyf⟩)
  · refine (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hF1 a).trans ?_
    calc γ.toFinset.card * (3 ^ d * (m + 1)) ≤ γ.length * (3 ^ d * (m + 1)) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le γ)
      _ = 3 ^ d * γ.length * (m + 1) := by ring

/-- A connection inside `S` contains a simple path inside `S`. -/
lemma exists_nodup_list {S : Set (Zd d)} {u v : Zd d} (hu : u ∈ S)
    (h : ReflTransGen (StepIn S LAdj) u v) :
    ∃ γ : List (Zd d), γ.IsChain LAdj ∧ γ.head? = some u ∧ γ.getLast? = some v ∧ γ.Nodup ∧
      ∀ y ∈ γ, y ∈ S := by
  classical
  let G : SimpleGraph (Zd d) :=
    { Adj := StepIn S LAdj
      symm := ⟨fun _ _ h => h.symm fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  have hR : G.Reachable u v := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact h
  obtain ⟨p⟩ := hR
  refine ⟨p.bypass.support, p.bypass.isChain_adj_support.imp fun _ _ h => h.2.2, ?_, ?_,
    p.bypass_isPath.support_nodup, walk_support_forall (fun {a b} (h : StepIn S LAdj a b) => ⟨h.1, h.2.1⟩) _ hu⟩
  · rw [← SimpleGraph.Walk.cons_tail_support]; rfl
  · rw [List.getLast?_eq_getLast_of_ne_nil (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]

/-- **The good route**, strong form: two vertices of the infinite component at the ends of a lattice path
`γ` are joined by a simple good path with at most `3 ^ d * |γ| * (m + 1)` vertices, inside the infinite
component and within `ℓ^∞`-distance `m` of `γ` (`|γ|` is the number of vertices of `γ`). -/
theorem exists_good_route (hd : 2 ≤ d) {O : Set (Zd d)} {m : ℕ} (hfin : Oᶜ.Finite)
    (hm : ClusterBound O m) {γ : List (Zd d)} {u v : Zd d} (hchain : γ.IsChain LAdj)
    (hhead : γ.head? = some u) (hlast : γ.getLast? = some v) (hu : u ∈ infComp O)
    (hv : v ∈ infComp O) :
    ∃ γ' : List (Zd d), γ'.IsChain LAdj ∧ γ'.head? = some u ∧ γ'.getLast? = some v ∧ γ'.Nodup ∧
      γ'.length ≤ 3 ^ d * γ.length * (m + 1) ∧
      ∀ y ∈ γ', y ∈ infComp O ∧ ∃ x ∈ γ, WithinInf (m : ℤ) y x := by
  classical
  obtain ⟨R, hR⟩ := exists_box hfin
  have key := detour hR hchain hhead hlast hu.1 hv.1 fun C hC =>
    ⟨mem_ext_of_mem_infComp hd hC.2.1 (IsClosedCluster.box hR hC) hu,
      mem_ext_of_mem_infComp hd hC.2.1 (IsClosedCluster.box hR hC) hv⟩
  have huS : u ∈ detourSet O γ := ⟨hu.1, Or.inl (List.mem_of_mem_head? hhead)⟩
  obtain ⟨γ', h1, h2, h3, h4, h5⟩ := exists_nodup_list huS key
  obtain ⟨F, hF, hFc⟩ := exists_finset_detourSet hfin hm γ
  refine ⟨γ', h1, h2, h3, h4, ?_, fun y hy => ⟨?_, withinInf_of_mem_detourSet hfin hm (h5 y hy)⟩⟩
  · rw [← List.toFinset_card_of_nodup h4]
    exact (Finset.card_le_card fun y hy =>
      Finset.mem_coe.mp (hF (h5 y (List.mem_toFinset.mp hy)))).trans hFc
  · obtain ⟨a, t, rfl⟩ : ∃ a t, γ' = a :: t := by
      cases γ' with
      | nil => simp at h2
      | cons a t => exact ⟨a, t, rfl⟩
    obtain rfl : a = u := by simpa using h2
    exact List.IsChain.induction (fun z => z ∈ infComp O) (a :: t)
      (isChain_and_of_forall h1 fun z hz => (h5 z hz).1)
      (fun _ _ hab ha => mem_infComp_of_reflTransGen (ReflTransGen.single ⟨hab.2.1, hab.2.2, hab.1⟩) ha)
      (fun _ => hu) y hy

end StrongConfluence.Lat
