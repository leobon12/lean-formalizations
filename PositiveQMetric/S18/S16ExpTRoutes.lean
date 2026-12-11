import PositiveQMetric.S16.CutFrame

/-!
# S16-Exp, part 1: routes descend past pendant pieces; the shape of S16's protected star

Lemma 13.17 (paper 3562–3600) and Prop. 13.19's stubs (3614: "disjoint initial leaf stubs … before every branch
and mark"). `s16_protected_star` (`S16/ProtectedStar.lean:252`) builds
`T = ⋃ leaf components ∪ {hub} ∪ joining arcs` and splits it at the bridge parameters `ς` into the central remainder
`S16CentralRemainder S e ς hub edges` and the leaf stubs `S16LeafStub Fa e σ ς i`. This file proves, for **every**
splitting parameter `ς'` with `0 < ς' i < 1` (not only the one `s16_protected_star` returns):
* `T = central remainder(ς') ∪ ⋃ stub(ς') i` (`s16t_T_split`);
* the central remainder misses every access arc (`s16t_central_access`), is compact (`s16t_central_compact`);
* a bridge point `e i t` (`0 < t ≤ 1`) lies in the central remainder iff `t ≤ ς' i` (`s16t_bridge_central`);
* the central remainder meets stub `i` in exactly the junction `e i (ς' i)` (`s16t_central_stub`);
* stubs are pairwise disjoint (`s16t_stub_disjoint`) and compact (`s16t_stub_compact`).

And one general metric fact (`s16t_carrierRoutes_of_pendants`): if `T = C ∪ ⋃ K i` with `C`, `K i` closed, the
`K i` pairwise disjoint and each meeting `C` in exactly one junction `x i`, then routes in `T` descend to routes in
`C` at the same budget. The route is the original one with every excursion into a pendant piece collapsed to its
junction; its length does not increase because it is the original path reparametrized by the monotone "last time in
`C`" map (`eVariationOn.comp_le_of_monotoneOn`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-! ## §1. Routes descend past pendant pieces -/

/-- **Routes descend past pendant pieces.** If `T = C ∪ ⋃ K i` (finitely many `K i`), with `C` and the `K i`
closed, the `K i` pairwise disjoint and `C ∩ K i = {x i}`, then every route budget of `T` is a route budget of
`C`. -/
theorem s16t_carrierRoutes_of_pendants {X : Type*} [TopologicalSpace X] (E : ExtMetric X)
    (hval : Continuous E.val) {ι : Type*} [Finite ι] {T C : Set X} (K : ι → Set X) (x : ι → X)
    {L : ℝ≥0∞} (hT : S16CarrierRoutes E T L) (hTeq : T = C ∪ ⋃ i, K i)
    (hC : IsClosed C) (hK : ∀ i, IsClosed (K i)) (hCK : ∀ i, C ∩ K i = {x i})
    (hKK : Pairwise fun i j => Disjoint (K i) (K j)) :
    S16CarrierRoutes E C L := by
  classical
  intro a ha b hb
  have hCT : C ⊆ T := fun y hy => hTeq ▸ Or.inl hy
  obtain ⟨P, hPT, hPL⟩ := hT a (hCT ha) b (hCT hb)
  have hxCK (i : ι) : x i ∈ C ∩ K i := by rw [hCK i]; exact mem_singleton _
  have hKeq {i j : ι} {y : X} (hi : y ∈ K i) (hj : y ∈ K j) : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hKK hij) hi hj
  -- the retraction onto `C`
  let r : X → X := fun y => if y ∈ C then y else if h : ∃ i, y ∈ K i then x h.choose else y
  have hrC {y : X} (hy : y ∈ C) : r y = y := by simp [r, hy]
  have hrK {i : ι} {y : X} (hy : y ∈ K i) : r y = x i := by
    by_cases hyC : y ∈ C
    · rw [hrC hyC]
      have : y ∈ C ∩ K i := ⟨hyC, hy⟩
      rw [hCK i] at this
      exact this
    · have h : ∃ i, y ∈ K i := ⟨i, hy⟩
      have h1 : r y = x h.choose := by simp [r, hyC, h]
      rw [h1, hKeq h.choose_spec hy]
  have hrT {y : X} (hy : y ∈ T) : r y ∈ C := by
    rw [hTeq] at hy
    rcases hy with hy | hy
    · rw [hrC hy]; exact hy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      rw [hrK hi]; exact (hxCK i).1
  let f : unitInterval → X := fun u => E.val (P u)
  have hf : Continuous f := hval.comp P.continuous
  have hfT (u : unitInterval) : f u ∈ T := hPT u
  -- the collapsed path
  let F : Option ι → Set unitInterval := fun o => Option.elim o (f ⁻¹' C) (fun i => f ⁻¹' K i)
  have hQcont : Continuous fun u : unitInterval => E.pt (r (f u)) := by
    refine (locallyFinite_of_finite F).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun u => ?_
      have hu := hfT u
      rw [hTeq] at hu
      rcases hu with hu | hu
      · exact mem_iUnion.mpr ⟨none, hu⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
        exact mem_iUnion.mpr ⟨some i, hi⟩
    · rintro (_ | i)
      · exact hC.preimage hf
      · exact (hK i).preimage hf
    · rintro (_ | i)
      · refine P.continuous.continuousOn.congr fun u hu => ?_
        rw [hrC hu]
        rfl
      · refine (continuousOn_const (c := E.pt (x i))).congr fun u hu => ?_
        change E.pt (r (f u)) = E.pt (x i)
        rw [hrK hu]
  let Q : Path (E.pt a) (E.pt b) :=
    { toFun := fun u => E.pt (r (f u))
      continuous_toFun := hQcont
      source' := by
        change E.pt (r (E.val (P 0))) = E.pt a
        rw [P.source]
        exact congrArg E.pt (hrC ha)
      target' := by
        change E.pt (r (E.val (P 1))) = E.pt b
        rw [P.target]
        exact congrArg E.pt (hrC hb) }
  refine ⟨Q, fun u => hrT (hfT u), le_trans ?_ hPL⟩
  -- the length: `Q` is `P` reparametrized by the last time in `C`
  let g : ℝ → X := fun t => E.val (P.extend t)
  have hg : Continuous g := hval.comp P.continuous_extend
  let A : ℝ → Set ℝ := fun t => Icc 0 t ∩ g ⁻¹' C
  let s : ℝ → ℝ := fun t => sSup (A t)
  have hg0 : g 0 ∈ C := by
    change E.val (P.extend 0) ∈ C
    rw [Path.extend_zero]; exact ha
  have hAne {t : ℝ} (ht : 0 ≤ t) : (A t).Nonempty := ⟨0, ⟨le_rfl, ht⟩, hg0⟩
  have hAbdd (t : ℝ) : BddAbove (A t) := ⟨t, fun u hu => hu.1.2⟩
  have hAcl (t : ℝ) : IsClosed (A t) := isClosed_Icc.inter (hC.preimage hg)
  have hsA {t : ℝ} (ht : 0 ≤ t) : s t ∈ A t := (hAcl t).csSup_mem (hAne ht) (hAbdd t)
  have hsmono : MonotoneOn s (Icc 0 1) := by
    intro t ht t' ht' htt'
    exact csSup_le_csSup (hAbdd t') (hAne ht.1) fun u hu => ⟨⟨hu.1.1, hu.1.2.trans htt'⟩, hu.2⟩
  have hsmaps : MapsTo s (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨(hsA ht.1).1.1, (hsA ht.1).1.2.trans ht.2⟩
  have hgT {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t ∈ T := by
    change E.val (P.extend t) ∈ T
    rw [Path.extend_apply P ht]
    exact hfT _
  have hkey {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : r (g t) = g (s t) := by
    have hst := hsA ht.1
    by_cases hgt : g t ∈ C
    · have hts : s t = t :=
        le_antisymm hst.1.2 (le_csSup (hAbdd t) ⟨⟨ht.1, le_rfl⟩, hgt⟩)
      rw [hrC hgt, hts]
    · have hgt' := hgT ht
      rw [hTeq] at hgt'
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hgt'.resolve_left hgt)
      rw [hrK hi]
      have hlt : s t < t := lt_of_le_of_ne hst.1.2 fun h => hgt (h ▸ hst.2)
      -- after the last time in `C`, the path stays in `K i`
      have hout {v : ℝ} (hv : v ∈ Ioc (s t) t) : g v ∉ C := fun hvC =>
        absurd (le_csSup (hAbdd t) ⟨⟨hst.1.1.trans hv.1.le, hv.2⟩, hvC⟩) (not_le.mpr hv.1)
      have hvI {v : ℝ} (hv : v ∈ Ioc (s t) t) : v ∈ Icc (0 : ℝ) 1 :=
        ⟨hst.1.1.trans hv.1.le, hv.2.trans ht.2⟩
      let V : Set X := ⋃ j : {j : ι // j ≠ i}, K j
      have hVc : IsClosed V := isClosed_iUnion_of_finite fun j => hK j
      have hcover : g '' Ioc (s t) t ⊆ K i ∪ V := by
        rintro _ ⟨v, hv, rfl⟩
        have h1 := hgT (hvI hv)
        rw [hTeq] at h1
        obtain ⟨j, hj⟩ := mem_iUnion.mp (h1.resolve_left (hout hv))
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
      have hdisj : g '' Ioc (s t) t ∩ (K i ∩ V) = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.mp hy.2.2
        exact Set.disjoint_left.mp (hKK (Ne.symm hji)) hy.2.1 hj
      have hpre : IsPreconnected (g '' Ioc (s t) t) :=
        isPreconnected_Ioc.image g hg.continuousOn
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hpre) (K i) V (hK i) hVc hcover
        hdisj with hsub | hsub
      · have hcl : s t ∈ closure (Ioc (s t) t) := by
          rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩
        have hmem : g (s t) ∈ closure (K i) :=
          map_mem_closure hg hcl fun v hv => hsub ⟨v, hv, rfl⟩
        rw [(hK i).closure_eq] at hmem
        have : g (s t) ∈ C ∩ K i := ⟨hst.2, hmem⟩
        rw [hCK i] at this
        exact this.symm
      · exfalso
        obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.mp (hsub ⟨t, ⟨hlt, le_rfl⟩, rfl⟩)
        exact Set.disjoint_left.mp (hKK (Ne.symm hji)) hi hj
  have heq : EqOn Q.extend (P.extend ∘ s) (Icc 0 1) := by
    intro t ht
    rw [Path.extend_apply Q ht, Function.comp_apply]
    have h1 : Q ⟨t, ht⟩ = E.pt (r (f ⟨t, ht⟩)) := rfl
    have h2 : f ⟨t, ht⟩ = g t := by
      change E.val (P ⟨t, ht⟩) = E.val (P.extend t)
      rw [Path.extend_apply P ht]
    rw [h1, h2, hkey ht]
    rfl
  change eVariationOn Q.extend (Icc 0 1) ≤ eVariationOn P.extend (Icc 0 1)
  rw [eVariationOn.eq_of_eqOn heq]
  exact eVariationOn.comp_le_of_monotoneOn _ s hsmono hsmaps

/-! ## §2. The shape of the protected star at any splitting parameter -/

section Star

open HigherDimLFPP

variable {d : ℕ} {E : ExtMetric (Rd d)} {I : Type*} {O : Set (Rd d)}
  {S Fa e : I → S16JoiningArc E} {α τ θ σ : I → ℝ}

/-- `T` splits at any bridge parameters `ς' ∈ [0,1]` into the central remainder and the leaf stubs. -/
theorem s16t_T_split {hub : Rd d} {edges : List (S16JoiningArc E)} {T : Set (Rd d)}
    (hTeq : T = (⋃ i, S16LeafComponent S Fa e σ i) ∪ ({hub} ∪ s16_arcListCarrier edges))
    (ς' : I → ℝ) (hς' : ∀ i, 0 ≤ ς' i ∧ ς' i ≤ 1) :
    T = S16CentralRemainder S e ς' hub edges ∪ ⋃ i, S16LeafStub Fa e σ ς' i := by
  have hsplit (i : I) : (e i).carrier =
      (e i).curve '' Icc 0 (ς' i) ∪ (e i).curve '' Icc (ς' i) 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc (hς' i).1 (hς' i).2]
    rfl
  rw [hTeq]
  ext x
  simp only [S16CentralRemainder, S16LeafStub, S16LeafComponent, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, (hx | hx) | hx⟩ | hx)
    · exact Or.inl (Or.inl ⟨i, Or.inl hx⟩)
    · rw [hsplit i] at hx
      rcases hx with hx | hx
      · exact Or.inl (Or.inl ⟨i, Or.inr hx⟩)
      · exact Or.inr ⟨i, Or.inr hx⟩
    · exact Or.inr ⟨i, Or.inl hx⟩
    · exact Or.inl (Or.inr hx)
  · rintro ((⟨i, hx | hx⟩ | hx) | ⟨i, hx | hx⟩)
    · exact Or.inl ⟨i, Or.inl (Or.inl hx)⟩
    · exact Or.inl ⟨i, Or.inl (Or.inr (image_mono (Icc_subset_Icc le_rfl (hς' i).2) hx))⟩
    · exact Or.inr hx
    · exact Or.inl ⟨i, Or.inr hx⟩
    · exact Or.inl ⟨i, Or.inl (Or.inr (image_mono (Icc_subset_Icc (hς' i).1 le_rfl) hx))⟩

/-- The hub and the joining arcs miss every access arc (from `s16_protected_star`'s last clause). -/
theorem s16t_hubArcs_access {hub : Rd d} {edges : List (S16JoiningArc E)} {ς : I → ℝ}
    (hCenF : Disjoint (S16CentralRemainder S e ς hub edges) (⋃ i, (Fa i).carrier)) :
    Disjoint ({hub} ∪ s16_arcListCarrier edges) (⋃ i, (Fa i).carrier) :=
  hCenF.mono_left fun _ hx => Or.inr hx

/-- The central remainder misses every access arc at any splitting parameter `ς' < 1`. -/
theorem s16t_central_access {hub : Rd d} {edges : List (S16JoiningArc E)}
    (hprops : ∀ i, S16AttachmentProps O S Fa α τ θ σ e i)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (hHF : Disjoint ({hub} ∪ s16_arcListCarrier edges) (⋃ i, (Fa i).carrier))
    (ς' : I → ℝ) (hς' : ∀ i, ς' i < 1) :
    Disjoint (S16CentralRemainder S e ς' hub edges) (⋃ i, (Fa i).carrier) := by
  classical
  rw [Set.disjoint_left]
  intro x hx hxF
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxF
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases hi with hi | ⟨t, ht, rfl⟩
    · exact Set.disjoint_left.mp (hSF i j) hi hj
    · by_cases hij : i = j
      · subst hij
        have ht1 := (hprops i).2.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans (hς' i).le⟩ hj
        linarith [ht.2, hς' i]
      · exact Set.disjoint_left.mp ((hprops i).2.2.2.2.2.2.2.2.2 j (Ne.symm hij)).2
          ⟨t, ⟨ht.1, ht.2.trans (hς' i).le⟩, rfl⟩ hj
  · exact Set.disjoint_left.mp hHF hx hxF

/-- A bridge point `e i t` with `0 < t ≤ 1` lies in the central remainder at `ς'` iff `t ≤ ς' i`. -/
theorem s16t_bridge_central {hub : Rd d} {edges : List (S16JoiningArc E)} {γ : I → ℝ}
    (hprops : ∀ i, S16AttachmentProps O S Fa α τ θ σ e i)
    (hedisj : Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier))
    (hprivate : ∀ i, Disjoint (S16LeafPrivate S Fa e σ γ i) ({hub} ∪ s16_arcListCarrier edges))
    (ς' : I → ℝ) (hς' : ∀ i, 0 ≤ ς' i ∧ ς' i ≤ 1) (i : I) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (e i).curve t ∈ S16CentralRemainder S e ς' hub edges ↔ t ≤ ς' i := by
  classical
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hmem : (e i).curve t ∈ (e i).carrier := ⟨t, htI, rfl⟩
  constructor
  · intro hx
    rcases hx with hx | hx
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases hj with hj | ⟨u, hu, hue⟩
      · by_cases hji : j = i
        · subst hji
          have := (hprops j).2.2.2.2.2.2.2.1 t htI hj
          linarith [ht.1]
        · exact absurd hj (Set.disjoint_left.mp
            ((hprops i).2.2.2.2.2.2.2.2.2 j hji).1 hmem)
      · by_cases hji : j = i
        · subst hji
          have := (e j).injective ⟨hu.1, hu.2.trans (hς' j).2⟩ htI hue
          linarith [hu.2]
        · exact absurd hmem (Set.disjoint_left.mp (hedisj hji)
            ⟨u, ⟨hu.1, hu.2.trans (hς' j).2⟩, hue⟩)
    · exact absurd hx (Set.disjoint_left.mp (hprivate i) (Or.inl (Or.inl hmem)))
  · intro htς
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr ⟨t, ⟨ht.1.le, htς⟩, rfl⟩⟩)

/-- **The junction**: at `0 < ς' i < 1`, the central remainder meets stub `i` exactly in `e i (ς' i)`. -/
theorem s16t_central_stub {hub : Rd d} {edges : List (S16JoiningArc E)} {γ : I → ℝ}
    (hprops : ∀ i, S16AttachmentProps O S Fa α τ θ σ e i)
    (hedisj : Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier))
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (hprivate : ∀ i, Disjoint (S16LeafPrivate S Fa e σ γ i) ({hub} ∪ s16_arcListCarrier edges))
    (hHF : Disjoint ({hub} ∪ s16_arcListCarrier edges) (⋃ i, (Fa i).carrier))
    (hσ0 : ∀ i, 0 ≤ σ i) (ς' : I → ℝ) (hς' : ∀ i, 0 < ς' i ∧ ς' i < 1) (i : I) :
    S16CentralRemainder S e ς' hub edges ∩ S16LeafStub Fa e σ ς' i = {(e i).curve (ς' i)} := by
  have hς'' : ∀ i, 0 ≤ ς' i ∧ ς' i ≤ 1 := fun i => ⟨(hς' i).1.le, (hς' i).2.le⟩
  have hacc := s16t_central_access hprops hSF hHF ς' fun i => (hς' i).2
  ext x
  constructor
  · rintro ⟨hxC, hx | ⟨u, hu, rfl⟩⟩
    · obtain ⟨u, hu, rfl⟩ := hx
      exact absurd (mem_iUnion.mpr ⟨i, (⟨u, ⟨(hσ0 i).trans hu.1, hu.2⟩, rfl⟩ :
        (Fa i).curve u ∈ (Fa i).carrier)⟩) (Set.disjoint_left.mp hacc hxC)
    · have hu0 : u ∈ Ioc (0 : ℝ) 1 := ⟨(hς' i).1.trans_le hu.1, hu.2⟩
      have hle := (s16t_bridge_central hprops hedisj hprivate ς' hς'' i hu0).mp hxC
      rw [le_antisymm hle hu.1]
      exact mem_singleton _
  · intro hx
    rw [mem_singleton_iff.mp hx]
    exact ⟨(s16t_bridge_central hprops hedisj hprivate ς' hς'' i ⟨(hς' i).1, (hς'' i).2⟩).mpr
      le_rfl, Or.inr ⟨ς' i, ⟨le_rfl, (hς'' i).2⟩, rfl⟩⟩

/-- The central remainder at `ς` misses the stubs at any larger splitting parameter `ς' ≤ 1`. -/
theorem s16t_central_stub_disjoint {hub : Rd d} {edges : List (S16JoiningArc E)} {γ : I → ℝ}
    (hprops : ∀ i, S16AttachmentProps O S Fa α τ θ σ e i)
    (hedisj : Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier))
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (hprivate : ∀ i, Disjoint (S16LeafPrivate S Fa e σ γ i) ({hub} ∪ s16_arcListCarrier edges))
    (hHF : Disjoint ({hub} ∪ s16_arcListCarrier edges) (⋃ i, (Fa i).carrier))
    (hσ0 : ∀ i, 0 ≤ σ i) (ς ς' : I → ℝ) (hς : ∀ i, 0 ≤ ς i) (hςς' : ∀ i, ς i < ς' i)
    (hς' : ∀ i, ς' i ≤ 1) (i : I) :
    Disjoint (S16CentralRemainder S e ς hub edges) (S16LeafStub Fa e σ ς' i) := by
  have hς'' : ∀ i, 0 ≤ ς i ∧ ς i ≤ 1 := fun i => ⟨hς i, (hςς' i).le.trans (hς' i)⟩
  have hacc := s16t_central_access hprops hSF hHF ς fun i => (hςς' i).trans_le (hς' i)
  rw [Set.disjoint_left]
  rintro x hxC (hx | ⟨u, hu, rfl⟩)
  · obtain ⟨u, hu, rfl⟩ := hx
    exact Set.disjoint_left.mp hacc hxC (mem_iUnion.mpr ⟨i, ⟨u, ⟨(hσ0 i).trans hu.1, hu.2⟩, rfl⟩⟩)
  · have hu0 : u ∈ Ioc (0 : ℝ) 1 := ⟨(hς i).trans_lt ((hςς' i).trans_le hu.1), hu.2⟩
    have hle := (s16t_bridge_central hprops hedisj hprivate ς hς'' i hu0).mp hxC
    linarith [hςς' i, hu.1]

/-- The leaf stubs at any `ς' ≥ 0` are pairwise disjoint (they lie in the disjoint leaf components). -/
theorem s16t_stub_disjoint
    (hprops : ∀ i, S16AttachmentProps O S Fa α τ θ σ e i) (hσ0 : ∀ i, 0 ≤ σ i)
    (hedisj : Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier))
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier) (ς' : I → ℝ) (hς' : ∀ i, 0 ≤ ς' i) :
    Pairwise fun i j => Disjoint (S16LeafStub Fa e σ ς' i) (S16LeafStub Fa e σ ς' j) := by
  intro i j hij
  have hLC (k : I) : S16LeafStub Fa e σ ς' k ⊆ S16LeafComponent S Fa e σ k := by
    rintro x (hx | hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr (image_mono (Icc_subset_Icc (hς' k) le_rfl) hx))
  exact (s16_leafComponent_disjoint hprops hσ0 hedisj hSS hFF hSF hij).mono (hLC i) (hLC j)

/-- The leaf stub at `σ, ς' ∈ [0,1]` is compact. -/
theorem s16t_stub_compact (hEuclidean : Continuous E.val)
    (hσ : ∀ i, 0 ≤ σ i) (ς' : I → ℝ) (hς' : ∀ i, 0 ≤ ς' i) (i : I) :
    IsCompact (S16LeafStub Fa e σ ς' i) :=
  (isCompact_Icc.image_of_continuousOn ((hEuclidean.comp_continuousOn
    (Fa i).isCurve.2).mono (Icc_subset_Icc (hσ i) le_rfl))).union
  (isCompact_Icc.image_of_continuousOn ((hEuclidean.comp_continuousOn
    (e i).isCurve.2).mono (Icc_subset_Icc (hς' i) le_rfl)))

end Star

end PositiveQMetric

#print axioms PositiveQMetric.s16t_carrierRoutes_of_pendants
#print axioms PositiveQMetric.s16t_T_split
#print axioms PositiveQMetric.s16t_central_access
#print axioms PositiveQMetric.s16t_bridge_central
#print axioms PositiveQMetric.s16t_central_stub
#print axioms PositiveQMetric.s16t_central_stub_disjoint
#print axioms PositiveQMetric.s16t_stub_disjoint
#print axioms PositiveQMetric.s16t_stub_compact
