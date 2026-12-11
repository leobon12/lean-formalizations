import PositiveQMetric.S16.PrivateAttachments

/-!
# Finite disjoint connectors through a missed mark

SV-20.6, Lemma 13.39, paper pp. 90–91, text lines 4751–4762.

The old trace is an arbitrary Euclidean-continuous curve `γ` on `[0,A]`; it is
only assumed injective at the times it spends in a closed buffer `K` containing
the routing region `Ω` (for an obstacle code this is the region where the cutoff
`χ` equals one, SV-20.3). Its windows are the open time intervals
`(t₋-h,t₋+h)` and `(t₊-h,t₊+h)`. The mark is an actual simple finite `E` arc
`m` on `[0,1]` with protected middle `m([u,v])`, `0<u<v<1`, lying in `Ω` and
missing the whole old trace.

Each side route forbids the old trace outside its own window, the protected and
opposite marked portion and (for the second route) the whole first connector.
These are relatively closed subsets of finitely many embedded interval subsets,
so Theorem B.8 (`intervalObstacle_complement_connected`) keeps the complement
open and connected. Intrinsic rational density/connectivity (Proposition 12.7,
the named SV-11/SV-12 inputs) gives a finite path from the mark endpoint to the
window anchor; `s16_normalized_bridge` reads its last mark contact before its
first trace contact and returns a simple bridge. Joining the two bridges with
the intervening marked subarc gives one simple arc.
-/

set_option autoImplicit false
noncomputable section
open Set Topology
open LQGMetric.MetricGeometry
open scoped ENNReal
open HigherDimLFPP (Rd)

namespace PositiveQMetric

/-- A continuous curve injective on a compact parameter set has an image that is
an embedded interval subset (the obstacle class of Theorem B.8). -/
theorem s20_isEmbeddedIntervalSubset_image {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → X} {S : Set ℝ} (hS : IsCompact S) (hγ : ContinuousOn γ S)
    (hinj : InjOn γ S) : Appendix.IsEmbeddedIntervalSubset (γ '' S) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f : C(S, X) := ⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.mp hγ⟩
  have hf : Function.Injective f := fun s t hst => Subtype.ext (hinj s.2 t.2 hst)
  have hrange : range f = γ '' S := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  exact ⟨S, hS, ⟨(f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)⟩⟩

/-- The empty set is an admissible (empty) B.8 obstacle. -/
theorem s20_isEmbeddedIntervalSubset_empty {X : Type*} [TopologicalSpace X] :
    Appendix.IsEmbeddedIntervalSubset (∅ : Set X) :=
  ⟨∅, isCompact_empty, ⟨Homeomorph.setCongr rfl |>.trans
    { toFun := fun t => absurd t.2 (notMem_empty _)
      invFun := fun t => absurd t.2 (notMem_empty _)
      left_inv := fun t => absurd t.2 (notMem_empty _)
      right_inv := fun t => absurd t.2 (notMem_empty _)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }⟩⟩

/-- One side route of SV-20.6. In the connected open complement of a compact
forbidden set made of three embedded interval subsets, a nonsingular anchor `x`
on a closed set `C` and a nonsingular point `y` of the closed set `M` are joined
by a simple finite `E` bridge from `M` to `C` whose interior misses both. -/
theorem s20_side_bridge {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (Z : Fin 3 → Set (Rd d)) (hZ : ∀ i, Appendix.IsEmbeddedIntervalSubset (Z i))
    {F : Set (Rd d)} (hF : IsClosed F) (hFZ : F ∩ Ω ⊆ ⋃ i, Z i)
    {M C : Set (Rd d)} (hM : IsClosed M) (hC : IsClosed C) (hMC : Disjoint M C)
    {x y : Rd d} (hxΩ : x ∈ Ω) (hxF : x ∉ F) (hyΩ : y ∈ Ω) (hyF : y ∉ F)
    (hxC : x ∈ C) (hyM : y ∈ M) (hx : E.Nonsingular x) (hy : E.Nonsingular y) :
    ∃ e : S16JoiningArc E, e.curve 0 ∈ M ∧ e.curve 1 ∈ C ∧ e.carrier ⊆ Ω \ F ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ M ∧ e.curve t ∉ C := by
  classical
  have hK : F ∩ Ω ⊆ (⋃ i ∈ (Finset.univ : Finset (Fin 3)), Z i) ∩ Ω := by
    intro z hz
    refine ⟨?_, hz.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hFZ hz)
    exact mem_biUnion (Finset.mem_univ i) hi
  have hKcl : IsClosed ((↑) ⁻¹' (F ∩ Ω) :
      Set ↥(Ω ∩ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), Z i)) := by
    have : ((↑) ⁻¹' (F ∩ Ω) : Set ↥(Ω ∩ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), Z i)) =
        (↑) ⁻¹' F := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, z.2.1⟩⟩
    rw [this]
    exact hF.preimage continuous_subtype_val
  obtain ⟨hGo, hGc⟩ := intervalObstacle_complement_connected hd hΩ hΩc Finset.univ Z
    (fun i _ => hZ i) hK hKcl
  have hGeq : Ω \ (F ∩ Ω) = Ω \ F := by
    ext z
    simp only [mem_sdiff, mem_inter_iff, not_and]
    exact ⟨fun h => ⟨h.1, fun hz => h.2 hz h.1⟩, fun h => ⟨h.1, fun hz _ => h.2 hz⟩⟩
  rw [hGeq] at hGo hGc
  obtain ⟨P, hPG, hPfin⟩ := s16_nonsingular_rectifiable_connected E hbox hdense hGo hGc
    ⟨y, hyΩ, hyF⟩ ⟨x, hxΩ, hxF⟩ hy hx
  let P' : ℝ → Rd d := fun t => E.val (P.extend t)
  have hP' : E.IsCurve P' 0 1 := ⟨zero_le_one, P.continuous_extend.continuousOn⟩
  have hP'fin : E.len P' 0 1 ≠ ∞ := hPfin
  have hP'0 : P' 0 = y := by simp [P']
  have hP'1 : P' 1 = x := by simp [P']
  obtain ⟨e, he0, he1, hecar, hemiss⟩ := s16_normalized_bridge E hEuclidean hP' hP'fin
    hM hC hMC (hP'0 ▸ hyM) (hP'1 ▸ hxC)
  refine ⟨e, he0, he1, ?_, hemiss⟩
  intro z hz
  obtain ⟨t, -, rfl⟩ := hecar hz
  exact hPG _

/-- Output of SV-20.6: a simple finite `E` arc from a left-window contact to a
right-window contact through the whole protected middle. -/
structure S20ProtectedReplacement {d : ℕ} (E : ExtMetric (Rd d)) (Ω : Set (Rd d))
    (γ : ℝ → Rd d) (A tm tp h : ℝ) (m : S16JoiningArc E) (u v : ℝ) where
  /-- The replacement arc, on `[0,1]`. -/
  arc : S16JoiningArc E
  /-- Contact time in the left window. -/
  sm : ℝ
  /-- Contact time in the right window. -/
  sp : ℝ
  /-- First and last mark parameters. -/
  σm : ℝ
  σp : ℝ
  sm_mem : sm ∈ Ioo (tm - h) (tm + h)
  sp_mem : sp ∈ Ioo (tp - h) (tp + h)
  start : arc.curve 0 = γ sm
  finish : arc.curve 1 = γ sp
  carrier_subset : arc.carrier ⊆ Ω
  /-- Its interior misses the entire old trace. -/
  interior_avoids : ∀ t ∈ Ioo (0 : ℝ) 1, arc.curve t ∉ γ '' Icc 0 A
  σm_mem : σm ∈ Ico 0 u
  σp_mem : σp ∈ Ioc v 1
  /-- Mark contacts form exactly the marked subarc between the two stub contacts. -/
  mark_contacts : arc.carrier ∩ m.carrier = m.curve '' Icc σm σp
  /-- The whole protected middle is traversed. -/
  middle_subset : m.curve '' Icc u v ⊆ arc.carrier

/-- SV-20.6 (Lemma 13.39, lines 4751–4762): finite disjoint connectors through a
missed mark. Inputs from other parts: intrinsic rational density/connectivity
(SV-11.16, SV-12.2) and the metric-to-Euclidean continuity of the canonical
metric; Theorem B.8 is used through its proved Lean form. -/
theorem exists_protected_replacement {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    {K : Set (Rd d)} (hK : IsClosed K) (hΩK : Ω ⊆ K)
    {γ : ℝ → Rd d} {A : ℝ} (hγ : ContinuousOn γ (Icc 0 A))
    (hγinj : InjOn γ (Icc 0 A ∩ γ ⁻¹' K))
    {tm tp h : ℝ} (hwin : 0 ≤ tm - h) (horder : tm + h ≤ tp - h) (hwinA : tp + h ≤ A)
    (hh : 0 < h) (hxm : γ tm ∈ Ω) (hxp : γ tp ∈ Ω)
    (hnsm : E.Nonsingular (γ tm)) (hnsp : E.Nonsingular (γ tp))
    (m : S16JoiningArc E) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hmΩ : m.carrier ⊆ Ω) (hmiss : Disjoint m.carrier (γ '' Icc 0 A)) :
    Nonempty (S20ProtectedReplacement E Ω γ A tm tp h m u v) := by
  classical
  -- common objects
  set Tr : Set (Rd d) := γ '' Icc 0 A with hTr
  have hTrc : IsCompact Tr := isCompact_Icc.image_of_continuousOn hγ
  have hMcl : IsClosed m.carrier := (m.isCompact hEuclidean).isClosed
  have hZγ : Appendix.IsEmbeddedIntervalSubset (γ '' (Icc 0 A ∩ γ ⁻¹' K)) :=
    s20_isEmbeddedIntervalSubset_image
      (isCompact_Icc.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed isClosed_Icc hK)
        inter_subset_left)
      (hγ.mono inter_subset_left) hγinj
  have hZm : Appendix.IsEmbeddedIntervalSubset m.carrier := by
    simpa [S16JoiningArc.carrier] using m.intervalObstacle hEuclidean le_rfl le_rfl
  have htm : tm ∈ Icc 0 A := ⟨by linarith, by linarith⟩
  have htp : tp ∈ Icc 0 A := ⟨by linarith, by linarith⟩
  have htmK : tm ∈ Icc 0 A ∩ γ ⁻¹' K := ⟨htm, hΩK hxm⟩
  have htpK : tp ∈ Icc 0 A ∩ γ ⁻¹' K := ⟨htp, hΩK hxp⟩
  -- every trace point in `Ω` has a unique time
  have hunique : ∀ {s t : ℝ}, s ∈ Icc 0 A → t ∈ Icc 0 A → γ t ∈ Ω → γ s = γ t → s = t :=
    fun {s t} hs ht hγt hst => hγinj ⟨hs, by rw [mem_preimage, hst]; exact hΩK hγt⟩
      ⟨ht, hΩK hγt⟩ hst
  have hmem_trace_window : ∀ {s : ℝ}, s ∈ Icc 0 A → γ s ∈ Ω → γ s ∈ Tr :=
    fun hs _ => mem_image_of_mem γ hs
  -- left route
  set Fm : Set (Rd d) := γ '' (Icc 0 A \ Ioo (tm - h) (tm + h)) ∪ m.curve '' Icc u 1
    with hFm
  have hFmcl : IsClosed Fm := by
    refine IsClosed.union ?_ ?_
    · exact ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
        (hγ.mono sdiff_subset)).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        ((hEuclidean.comp_continuousOn m.isCurve.2).mono
          (Icc_subset_Icc hu.le le_rfl))).isClosed
  have hFmZ : Fm ∩ Ω ⊆ ⋃ i, (![γ '' (Icc 0 A ∩ γ ⁻¹' K), m.carrier, ∅] : Fin 3 → Set (Rd d)) i := by
    rintro z ⟨hz | hz, hzΩ⟩
    · obtain ⟨t, ht, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨0, ⟨t, ⟨ht.1, hΩK hzΩ⟩, rfl⟩⟩
    · obtain ⟨t, ht, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨1, ⟨t, ⟨hu.le.trans ht.1, ht.2⟩, rfl⟩⟩
  have hm0 : m.curve 0 ∈ m.carrier := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hm1 : m.curve 1 ∈ m.carrier := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hnotTr_of_mark : ∀ {z}, z ∈ m.carrier → z ∉ Tr :=
    fun hz hzT => disjoint_left.mp hmiss hz hzT
  have hmark_param : ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 → m.curve σ ∈ m.carrier :=
    fun hσ => ⟨_, hσ, rfl⟩
  have hxmF : γ tm ∉ Fm := by
    rintro (⟨t, ht, hteq⟩ | hz)
    · have := hunique ht.1 htm hxm hteq
      exact ht.2 (this ▸ ⟨by linarith, by linarith⟩)
    · obtain ⟨σ, hσ, hσeq⟩ := hz
      exact hnotTr_of_mark (hσeq ▸ hmark_param ⟨hu.le.trans hσ.1, hσ.2⟩)
        (mem_image_of_mem γ htm)
  have hym : m.curve 0 ∉ Fm := by
    rintro (⟨t, ht, hteq⟩ | ⟨σ, hσ, hσeq⟩)
    · exact hnotTr_of_mark hm0 (hteq ▸ mem_image_of_mem γ ht.1)
    · have := m.injective ⟨hu.le.trans hσ.1, hσ.2⟩ ⟨le_rfl, zero_le_one⟩ hσeq
      linarith [hσ.1]
  obtain ⟨e₁, he₁0, he₁1, he₁G, he₁miss⟩ := s20_side_bridge hd E hEuclidean hbox hdense hΩ hΩc
    ![γ '' (Icc 0 A ∩ γ ⁻¹' K), m.carrier, ∅]
    (fun i => by fin_cases i <;> simp [hZγ, hZm, s20_isEmbeddedIntervalSubset_empty])
    hFmcl hFmZ hMcl hTrc.isClosed hmiss hxm hxmF (hmΩ hm0) hym
    (mem_image_of_mem γ htm) hm0 hnsm (m.nonsingular ⟨le_rfl, zero_le_one⟩)
  -- locate the endpoints of the first bridge
  have he₁0G := he₁G ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have he₁1G := he₁G ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨σm, hσm, hσmeq⟩ := he₁0
  obtain ⟨sm, hsm, hsmeq⟩ := he₁1
  have hσmu : σm < u := by
    by_contra hn
    exact he₁0G.2 (Or.inr ⟨σm, ⟨le_of_not_gt hn, hσm.2⟩, hσmeq⟩)
  have hsmW : sm ∈ Ioo (tm - h) (tm + h) := by
    by_contra hn
    exact he₁1G.2 (Or.inl ⟨sm, ⟨hsm, hn⟩, hsmeq⟩)
  -- right route
  set Fp : Set (Rd d) := γ '' (Icc 0 A \ Ioo (tp - h) (tp + h)) ∪ m.curve '' Icc 0 v ∪
    e₁.carrier with hFp
  have hFpcl : IsClosed Fp := by
    refine IsClosed.union (IsClosed.union ?_ ?_) (e₁.isCompact hEuclidean).isClosed
    · exact ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
        (hγ.mono sdiff_subset)).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        ((hEuclidean.comp_continuousOn m.isCurve.2).mono
          (Icc_subset_Icc le_rfl hv.le))).isClosed
  have hZe : Appendix.IsEmbeddedIntervalSubset e₁.carrier := by
    simpa [S16JoiningArc.carrier] using e₁.intervalObstacle hEuclidean le_rfl le_rfl
  have hFpZ : Fp ∩ Ω ⊆
      ⋃ i, (![γ '' (Icc 0 A ∩ γ ⁻¹' K), m.carrier, e₁.carrier] : Fin 3 → Set (Rd d)) i := by
    rintro z ⟨(hz | hz) | hz, hzΩ⟩
    · obtain ⟨t, ht, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨0, ⟨t, ⟨ht.1, hΩK hzΩ⟩, rfl⟩⟩
    · obtain ⟨t, ht, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨1, ⟨t, ⟨ht.1, ht.2.trans hv.le⟩, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨2, hz⟩
  -- the first bridge meets the trace only at its terminal point and the mark only at its start
  have he₁Tr : ∀ z ∈ e₁.carrier, z ∈ Tr → z = γ sm := by
    rintro z ⟨t, ht, rfl⟩ hzT
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      exact absurd (hσmeq ▸ hzT) (hnotTr_of_mark (hmark_param hσm))
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]; exact hsmeq.symm
    · exact absurd hzT (he₁miss t ⟨h0, h1⟩).2
  have he₁M : ∀ z ∈ e₁.carrier, z ∈ m.carrier → z = m.curve σm := by
    rintro z ⟨t, ht, rfl⟩ hzM
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; exact hσmeq.symm
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1] at hzM ⊢
      exact absurd (hsmeq ▸ mem_image_of_mem γ hsm) (hnotTr_of_mark hzM)
    · exact absurd hzM (he₁miss t ⟨h0, h1⟩).1
  have hxpF : γ tp ∉ Fp := by
    rintro ((⟨t, ht, hteq⟩ | ⟨σ, hσ, hσeq⟩) | hz)
    · have := hunique ht.1 htp hxp hteq
      exact ht.2 (this ▸ ⟨by linarith, by linarith⟩)
    · exact hnotTr_of_mark (hσeq ▸ hmark_param ⟨hσ.1, hσ.2.trans hv.le⟩)
        (mem_image_of_mem γ htp)
    · have h1 := he₁Tr _ hz (mem_image_of_mem γ htp)
      have := hunique hsm htp hxp h1.symm
      linarith [hsmW.2]
  have hyp : m.curve 1 ∉ Fp := by
    rintro ((⟨t, ht, hteq⟩ | ⟨σ, hσ, hσeq⟩) | hz)
    · exact hnotTr_of_mark hm1 (hteq ▸ mem_image_of_mem γ ht.1)
    · have := m.injective ⟨hσ.1, hσ.2.trans hv.le⟩ ⟨zero_le_one, le_rfl⟩ hσeq
      linarith [hσ.2]
    · have h1 := he₁M _ hz hm1
      have := m.injective ⟨zero_le_one, le_rfl⟩ hσm h1
      linarith
  obtain ⟨e₂, he₂0, he₂1, he₂G, he₂miss⟩ := s20_side_bridge hd E hEuclidean hbox hdense hΩ hΩc
    ![γ '' (Icc 0 A ∩ γ ⁻¹' K), m.carrier, e₁.carrier]
    (fun i => by fin_cases i <;> simp [hZγ, hZm, hZe])
    hFpcl hFpZ hMcl hTrc.isClosed hmiss hxp hxpF (hmΩ hm1) hyp
    (mem_image_of_mem γ htp) hm1 hnsp (m.nonsingular ⟨zero_le_one, le_rfl⟩)
  have he₂0G := he₂G ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have he₂1G := he₂G ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨σp, hσp, hσpeq⟩ := he₂0
  obtain ⟨sp, hsp, hspeq⟩ := he₂1
  have hvσp : v < σp := by
    by_contra hn
    exact he₂0G.2 (Or.inl (Or.inr ⟨σp, ⟨hσp.1, le_of_not_gt hn⟩, hσpeq⟩))
  have hspW : sp ∈ Ioo (tp - h) (tp + h) := by
    by_contra hn
    exact he₂1G.2 (Or.inl (Or.inl ⟨sp, ⟨hsp, hn⟩, hspeq⟩))
  have he₂Tr : ∀ z ∈ e₂.carrier, z ∈ Tr → z = γ sp := by
    rintro z ⟨t, ht, rfl⟩ hzT
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      exact absurd (hσpeq ▸ hzT) (hnotTr_of_mark (hmark_param hσp))
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]; exact hspeq.symm
    · exact absurd hzT (he₂miss t ⟨h0, h1⟩).2
  have he₂M : ∀ z ∈ e₂.carrier, z ∈ m.carrier → z = m.curve σp := by
    rintro z ⟨t, ht, rfl⟩ hzM
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; exact hσpeq.symm
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1] at hzM ⊢
      exact absurd (hspeq ▸ mem_image_of_mem γ hsp) (hnotTr_of_mark hzM)
    · exact absurd hzM (he₂miss t ⟨h0, h1⟩).1
  have he₁₂ : Disjoint e₁.carrier e₂.carrier := by
    rw [disjoint_left]
    intro z hz1 hz2
    exact (he₂G hz2).2 (Or.inr hz1)
  -- assemble the three pieces
  have hσσ : σm ≤ σp := by linarith
  let B₁ := e₁.subpath le_rfl le_rfl zero_le_one
  let A₁ : Path (E.pt (γ sm)) (E.pt (m.curve σm)) :=
    B₁.symm.cast (congrArg E.pt hsmeq) (congrArg E.pt hσmeq)
  let A₂ : Path (E.pt (m.curve σm)) (E.pt (m.curve σp)) := m.subpath hσm.1 hσp.2 hσσ
  let B₃ := e₂.subpath le_rfl le_rfl zero_le_one
  let A₃ : Path (E.pt (m.curve σp)) (E.pt (γ sp)) :=
    B₃.cast (congrArg E.pt hσpeq) (congrArg E.pt hspeq)
  have hA₁inj : Function.Injective A₁ :=
    (e₁.subpath_injective le_rfl le_rfl zero_lt_one).comp
      unitInterval.symm_involutive.injective
  have hA₂inj : Function.Injective A₂ := m.subpath_injective hσm.1 hσp.2 (by linarith)
  have hA₃inj : Function.Injective A₃ := e₂.subpath_injective le_rfl le_rfl zero_lt_one
  have hA₁r : E.val '' range A₁ = e₁.carrier := by
    change E.val '' range B₁.symm = _
    rw [Path.symm_range]
    exact e₁.subpath_range le_rfl le_rfl zero_le_one
  have hA₂r : E.val '' range A₂ = m.curve '' Icc σm σp := m.subpath_range _ _ _
  have hA₃r : E.val '' range A₃ = e₂.carrier := e₂.subpath_range le_rfl le_rfl zero_le_one
  have hA₂M : m.curve '' Icc σm σp ⊆ m.carrier :=
    image_mono (Icc_subset_Icc hσm.1 hσp.2)
  have hinj₂₃ : Function.Injective (A₂.trans A₃) := by
    apply s16_injective_path_trans A₂ A₃ hA₂inj hA₃inj
    intro s t hst
    have hzM : E.val (A₂ s) ∈ m.carrier :=
      hA₂M (hA₂r ▸ mem_image_of_mem E.val (mem_range_self s))
    have hze : E.val (A₂ s) ∈ e₂.carrier :=
      hst ▸ (hA₃r ▸ mem_image_of_mem E.val (mem_range_self t))
    exact congrArg E.pt (he₂M _ hze hzM)
  have hr₂₃ : E.val '' range (A₂.trans A₃) = m.curve '' Icc σm σp ∪ e₂.carrier := by
    rw [Path.trans_range, image_union, hA₂r, hA₃r]
  have hinj : Function.Injective (A₁.trans (A₂.trans A₃)) := by
    apply s16_injective_path_trans A₁ _ hA₁inj hinj₂₃
    intro s t hst
    have hz1 : E.val (A₁ s) ∈ e₁.carrier := hA₁r ▸ mem_image_of_mem E.val (mem_range_self s)
    have hz : E.val (A₁ s) ∈ m.curve '' Icc σm σp ∪ e₂.carrier :=
      hst ▸ (hr₂₃ ▸ mem_image_of_mem E.val (mem_range_self t))
    rcases hz with hzM | hz2
    · exact congrArg E.pt (he₁M _ hz1 (hA₂M hzM))
    · exact absurd hz2 (disjoint_left.mp he₁₂ hz1)
  have hfin : pathLength (A₁.trans (A₂.trans A₃)) ≠ ∞ := by
    rw [pathLength_trans, pathLength_trans]
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.add_ne_top.mpr ⟨?_, ?_⟩⟩
    · change pathLength B₁.symm ≠ ∞
      rw [pathLength_symm, S16JoiningArc.subpath_length]; exact e₁.finite
    · rw [S16JoiningArc.subpath_length]
      exact ne_top_of_le_ne_top m.finite (curveLength_mono _ hσm.1 hσp.2)
    · change pathLength B₃ ≠ ∞
      rw [S16JoiningArc.subpath_length]; exact e₂.finite
  let R := S16JoiningArc.ofPath (A₁.trans (A₂.trans A₃)) hinj hfin
  have hRcar : R.carrier = e₁.carrier ∪ (m.curve '' Icc σm σp ∪ e₂.carrier) := by
    rw [S16JoiningArc.ofPath_carrier, Path.trans_range, image_union, hA₁r, hr₂₃]
  have hR0 : R.curve 0 = γ sm := S16JoiningArc.ofPath_zero _ _ _
  have hR1 : R.curve 1 = γ sp := S16JoiningArc.ofPath_one _ _ _
  -- trace contacts of `R` are its endpoints
  have hRTr : ∀ z ∈ R.carrier, z ∈ Tr → z = γ sm ∨ z = γ sp := by
    intro z hz hzT
    rw [hRcar] at hz
    rcases hz with hz1 | hzM | hz2
    · exact Or.inl (he₁Tr z hz1 hzT)
    · exact absurd hzT (hnotTr_of_mark (hA₂M hzM))
    · exact Or.inr (he₂Tr z hz2 hzT)
  refine ⟨⟨R, sm, sp, σm, σp, hsmW, hspW, hR0, hR1, ?_, ?_, ⟨hσm.1, hσmu⟩,
    ⟨hvσp, hσp.2⟩, ?_, ?_⟩⟩
  · rw [hRcar]
    rintro z (hz | hz | hz)
    · exact (he₁G hz).1
    · exact hmΩ (hA₂M hz)
    · exact (he₂G hz).1
  · intro t ht hzT
    have hz : R.curve t ∈ R.carrier := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rcases hRTr _ hz hzT with h0 | h1
    · have := R.injective (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h0.trans hR0.symm)
      linarith [ht.1]
    · have := R.injective (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ (h1.trans hR1.symm)
      linarith [ht.2]
  · rw [hRcar]
    ext z
    constructor
    · rintro ⟨hz | hz | hz, hzM⟩
      · rw [he₁M z hz hzM]
        exact ⟨σm, ⟨le_rfl, hσσ⟩, rfl⟩
      · exact hz
      · rw [he₂M z hz hzM]
        exact ⟨σp, ⟨hσσ, le_rfl⟩, rfl⟩
    · intro hz
      exact ⟨Or.inr (Or.inl hz), hA₂M hz⟩
  · intro z hz
    rw [hRcar]
    exact Or.inr (Or.inl (image_mono (Icc_subset_Icc (by linarith) (by linarith)) hz))

#print axioms s20_side_bridge
#print axioms exists_protected_replacement

end PositiveQMetric
