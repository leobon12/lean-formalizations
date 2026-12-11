import PositiveQMetric.S16.TreeGluing
import PositiveQMetric.S16.BridgeInterval
import PositiveQMetric.S16.TreeRoutes

/-!
# Finite rectifiable forest joining (SV-16.6)

Paper Lemma 13.17, lines 3577–3597. The finite forest is a literal finite
family of disjoint embedded finite trees. New edges are simple actual finite
`E` arcs whose open interiors miss the entire current forest. Every edge stays
inside one of the supplied connecting routes, retaining fixed forbidden-set
avoidance without adding the growing forest to that forbidden set.
-/

set_option autoImplicit false
noncomputable section
open Set Topology
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- An actual injective finite `E` arc, with its unit parameter interval.
This records the literal joining-edge inventory; all lengths use `E.Space`. -/
structure S16JoiningArc {X : Type*} (E : ExtMetric X) where
  curve : ℝ → X
  isCurve : E.IsCurve curve 0 1
  injective : InjOn curve (Icc 0 1)
  finite : E.len curve 0 1 ≠ ∞

namespace S16JoiningArc
variable {X : Type*} {E : ExtMetric X}

/-- The full closed image of a joining edge. -/
def carrier (a : S16JoiningArc E) : Set X := a.curve '' Icc 0 1

/-- Its actual ambient continuous arc, using the metric-to-ambient bridge. -/
def continuousMap [TopologicalSpace X] (a : S16JoiningArc E)
    (hEuclidean : Continuous E.val) : C(unitInterval, X) :=
  ⟨fun t => a.curve t,
    continuousOn_iff_continuous_domRestrict.mp (hEuclidean.comp_continuousOn a.isCurve.2)⟩

theorem continuousMap_injective [TopologicalSpace X] (a : S16JoiningArc E)
    (hEuclidean : Continuous E.val) : Function.Injective (a.continuousMap hEuclidean) := by
  intro s t hst
  exact Subtype.ext (a.injective s.property t.property hst)

theorem range_continuousMap [TopologicalSpace X] (a : S16JoiningArc E)
    (hEuclidean : Continuous E.val) : range (a.continuousMap hEuclidean) = a.carrier := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

theorem isCompact [TopologicalSpace X] (a : S16JoiningArc E)
    (hEuclidean : Continuous E.val) : IsCompact a.carrier := by
  exact isCompact_Icc.image_of_continuousOn (hEuclidean.comp_continuousOn a.isCurve.2)

end S16JoiningArc

/-- Literal union of the current finite forest components. -/
def s16_forestCarrier {X : Type*} (F : Finset (Set X)) : Set X :=
  {x | ∃ A ∈ F, x ∈ A}

private theorem s16_forestCarrier_eq_iUnion {X : Type*} (F : Finset (Set X)) :
    s16_forestCarrier F = ⋃ A ∈ F, A := by
  ext x
  simp only [s16_forestCarrier, mem_ofPred_eq, mem_iUnion, exists_prop]

theorem s16_normalized_bridge {X : Type*} [TopologicalSpace X]
    (E : ExtMetric X) (hEuclidean : Continuous E.val) {P : ℝ → X}
    (hP : E.IsCurve P 0 1) (hfinite : E.len P 0 1 ≠ ∞)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hstart : P 0 ∈ A) (hend : P 1 ∈ B) :
    ∃ e : S16JoiningArc E, e.curve 0 ∈ A ∧ e.curve 1 ∈ B ∧
      e.carrier ⊆ P '' Icc 0 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ A ∧ e.curve t ∉ B := by
  obtain ⟨s, t, L, Q, hs, ht, hst, hL, hQ, hQi, hQ0, hQL,
    hsA, htB, hQr, hQlen, hQavoid⟩ := s16_exists_simple_bridge E hP
      (hEuclidean.comp_continuousOn hP.2) hfinite hA hB hAB hstart hend
  let φ : ℝ → ℝ := fun u => L * u
  have hφc : Continuous φ := continuous_const.mul continuous_id
  have hφmem : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 L) := fun u hu =>
    ⟨mul_nonneg hL.le hu.1, mul_le_of_le_one_right hL.le hu.2⟩
  let R : ℝ → X := Q ∘ φ
  have hR : E.IsCurve R 0 1 :=
    ⟨zero_le_one, hQ.2.comp hφc.continuousOn hφmem⟩
  have hRi : InjOn R (Icc (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact mul_left_cancel₀ hL.ne' (hQi (hφmem hu) (hφmem hv) huv)
  have hRlen : E.len R 0 1 = E.len Q 0 L := by
    change curveLength ((E.pt ∘ Q) ∘ φ) 0 1 = curveLength (E.pt ∘ Q) 0 L
    simpa only [φ, mul_zero, mul_one] using
      curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ Q) zero_le_one hφc.continuousOn
        (fun u _ v _ huv => mul_le_mul_of_nonneg_left huv hL.le)
  let e : S16JoiningArc E := ⟨R, hR, hRi, by
    rw [hRlen]
    exact ne_top_of_le_ne_top hfinite hQlen⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · simpa only [e, R, Function.comp_apply, φ, mul_zero, hQ0] using hsA
  · simpa only [e, R, Function.comp_apply, φ, mul_one, hQL] using htB
  · rintro z ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hvR⟩ := hQr (hφmem hu)
    exact ⟨v, ⟨hs.1.trans hv.1, hv.2.trans ht.2⟩, hvR⟩
  · intro u hu
    exact hQavoid (L * u) ⟨mul_pos hL hu.1, mul_lt_of_lt_one_right hL hu.2⟩

private theorem s16_forestCarrier_insert {X : Type*} (F : Finset (Set X)) (A : Set X) :
    s16_forestCarrier (insert A F) = A ∪ s16_forestCarrier F := by
  classical
  ext x
  simp only [s16_forestCarrier, mem_ofPred_eq, Finset.mem_insert]
  aesop

private theorem s16_forestCarrier_split {X : Type*} (F : Finset (Set X)) (A B : Set X)
    (hA : A ∈ F) (hB : B ∈ F) (_hAB : A ≠ B) :
    s16_forestCarrier F = A ∪ (B ∪ s16_forestCarrier ((F.erase A).erase B)) := by
  classical
  ext x
  constructor
  · rintro ⟨C, hCF, hxC⟩
    by_cases hCA : C = A
    · exact Or.inl (hCA ▸ hxC)
    by_cases hCB : C = B
    · exact Or.inr (Or.inl (hCB ▸ hxC))
    exact Or.inr (Or.inr ⟨C, Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hCF⟩⟩, hxC⟩)
  · rintro (hxA | hxB | ⟨C, hC, hxC⟩)
    · exact ⟨A, hA, hxA⟩
    · exact ⟨B, hB, hxB⟩
    · exact ⟨C, (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).2, hxC⟩

private theorem s16_forest_compact {X : Type*} [TopologicalSpace X]
    (F : Finset (Set X)) (htree : ∀ A ∈ F, Appendix.IsFiniteTopologicalTree A) :
    IsCompact (s16_forestCarrier F) := by
  rw [s16_forestCarrier_eq_iUnion]
  apply F.isCompact_biUnion
  intro A hA
  exact isCompact_iff_compactSpace.mpr (htree A hA).compactSpace

private theorem s16_merge_forest_step {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : ExtMetric X) (hEuclidean : Continuous E.val) (F : Finset (Set X))
    (htree : ∀ A ∈ F, Appendix.IsFiniteTopologicalTree A)
    (hpair : (F : Set (Set X)).Pairwise Disjoint)
    (A B : Set X) (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B)
    (e : S16JoiningArc E) (heA : e.curve 0 ∈ A) (heB : e.curve 1 ∈ B)
    (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ s16_forestCarrier F) :
    ∃ F' : Finset (Set X), F'.card < F.card ∧
      (∀ C ∈ F', Appendix.IsFiniteTopologicalTree C) ∧
      (F' : Set (Set X)).Pairwise Disjoint ∧
      s16_forestCarrier F' = s16_forestCarrier F ∪ e.carrier ∧
      (∀ C ∈ F', ∃ D ∈ F, D ⊆ C) ∧
      ∀ C ∈ F', C ∈ F ∨ C = (A ∪ e.carrier) ∪ B := by
  classical
  let C := (A ∪ e.carrier) ∪ B
  let rest := (F.erase A).erase B
  let F' := insert C rest
  have hleft : ∀ t : unitInterval, e.curve t ∈ A → t = 0 := by
    intro t htA
    by_cases ht0 : t = 0
    · exact ht0
    by_cases ht1 : t = 1
    · exact False.elim (Set.disjoint_left.mp (hpair hA hB hAB) htA (ht1.symm ▸ heB))
    have htint : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm)),
       lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))⟩
    exact False.elim (hmiss t htint ⟨A, hA, htA⟩)
  have hright : ∀ t : unitInterval, e.curve t ∈ B → t = 1 := by
    intro t htB
    by_cases ht1 : t = 1
    · exact ht1
    by_cases ht0 : t = 0
    · exact False.elim (Set.disjoint_left.mp (hpair hA hB hAB) (ht0.symm ▸ heA) htB)
    have htint : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm)),
       lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))⟩
    exact False.elim (hmiss t htint ⟨B, hB, htB⟩)
  have hCtree : Appendix.IsFiniteTopologicalTree C := by
    have h := s16_finiteTree_join_by_arc A B (htree A hA) (htree B hB)
      (hpair hA hB hAB) (e.continuousMap hEuclidean)
      (e.continuousMap_injective hEuclidean) heA heB hleft hright
    exact (congrArg (fun K : Set X => Appendix.IsFiniteTopologicalTree ↥((A ∪ K) ∪ B))
      (e.range_continuousMap hEuclidean)).mp h
  have hrest (D : Set X) (hD : D ∈ rest) : D ∈ F ∧ D ≠ A ∧ D ≠ B := by
    obtain ⟨hDB, hDA⟩ := Finset.mem_erase.mp hD
    obtain ⟨hDA, hDF⟩ := Finset.mem_erase.mp hDA
    exact ⟨hDF, hDA, hDB⟩
  have hCdisjoint : ∀ D ∈ rest, Disjoint C D := by
    intro D hD
    obtain ⟨hDF, hDA, hDB⟩ := hrest D hD
    have hAD := hpair hA hDF hDA.symm
    have hBD := hpair hB hDF hDB.symm
    apply Set.disjoint_left.mpr
    intro x hxC hxD
    rcases hxC with (hxA | ⟨t, ht, rfl⟩) | hxB
    · exact Set.disjoint_left.mp hAD hxA hxD
    · by_cases ht0 : t = 0
      · exact Set.disjoint_left.mp hAD (ht0.symm ▸ heA) hxD
      by_cases ht1 : t = 1
      · exact Set.disjoint_left.mp hBD (ht1.symm ▸ heB) hxD
      exact hmiss t ⟨lt_of_le_of_ne ht.1 (fun h => ht0 h.symm), lt_of_le_of_ne ht.2 ht1⟩ ⟨D, hDF, hxD⟩
    · exact Set.disjoint_left.mp hBD hxB hxD
  refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hBA : B ∈ F.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
    have h1 := Finset.card_erase_add_one hA
    have h2 := Finset.card_erase_add_one hBA
    have h3 := Finset.card_insert_le C ((F.erase A).erase B)
    change (insert C ((F.erase A).erase B)).card < F.card
    omega
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact hCtree
    · exact htree D (hrest D hD).1
  · intro D hD K hK hDK
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact hCdisjoint K ((Finset.mem_insert.mp hK).resolve_left hDK.symm)
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact (hCdisjoint D hD).symm
    · exact hpair (hrest D hD).1 (hrest K hK).1 hDK
  · change s16_forestCarrier (insert C rest) = _
    rw [s16_forestCarrier_insert, s16_forestCarrier_split F A B hA hB hAB]
    dsimp [C, rest]
    ext x
    simp only [mem_union]
    tauto
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact ⟨A, hA, fun x hx => Or.inl (Or.inl hx)⟩
    · exact ⟨D, (hrest D hD).1, subset_rfl⟩
  · intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact Or.inr rfl
    · exact Or.inl (hrest D hD).1

/-- The full closed images in a finite actual joining-edge inventory. -/
def s16_arcListCarrier {X : Type*} {E : ExtMetric X} (edges : List (S16JoiningArc E)) : Set X :=
  {x | ∃ e ∈ edges, x ∈ e.carrier}

private theorem s16_arcListCarrier_nil {X : Type*} (E : ExtMetric X) :
    s16_arcListCarrier ([] : List (S16JoiningArc E)) = ∅ := by
  ext x
  simp only [s16_arcListCarrier, mem_ofPred_eq, List.not_mem_nil, false_and, exists_false,
    mem_empty_iff_false]

private theorem s16_arcListCarrier_cons {X : Type*} {E : ExtMetric X}
    (e : S16JoiningArc E) (edges : List (S16JoiningArc E)) :
    s16_arcListCarrier (e :: edges) = e.carrier ∪ s16_arcListCarrier edges := by
  ext x
  simp only [s16_arcListCarrier, mem_ofPred_eq, List.mem_cons, mem_union]
  aesop

/-- SV-16.6, terminating finite-forest construction. The standing data are
literal disjoint finite embedded trees and actual finite `E` routes from one
point of each component to the common hub. Every added arc is retained in a
finite inventory and lies in the fixed union `R` of the original route images.
Thus a fixed forbidden-set avoidance property of those routes is preserved. -/
theorem s16_connect_finite_forest {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : ExtMetric X) (hEuclidean : Continuous E.val) (R : Set X) (hub : X)
    (F : Finset (Set X))
    (htree : ∀ A ∈ F, Appendix.IsFiniteTopologicalTree A)
    (hpair : (F : Set (Set X)).Pairwise Disjoint)
    (hHub : hub ∈ s16_forestCarrier F)
    (hroute : ∀ A ∈ F, ∃ P : ℝ → X, E.IsCurve P 0 1 ∧ E.len P 0 1 ≠ ∞ ∧
      P 0 ∈ A ∧ P 1 = hub ∧ MapsTo P (Icc 0 1) R) :
    ∃ T : Set X, Appendix.IsFiniteTopologicalTree T ∧
      ∃ edges : List (S16JoiningArc E),
        T = s16_forestCarrier F ∪ s16_arcListCarrier edges ∧
        ∀ e ∈ edges, e.carrier ⊆ R := by
  classical
  generalize hn : F.card = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    obtain ⟨H, hHF, hHubH⟩ := hHub
    by_cases hsingle : ∀ A ∈ F, A = H
    · have hcarrier : s16_forestCarrier F = H := by
        ext x
        constructor
        · rintro ⟨A, hAF, hxA⟩
          exact hsingle A hAF ▸ hxA
        · intro hxH
          exact ⟨H, hHF, hxH⟩
      refine ⟨H, htree H hHF, [], ?_, ?_⟩
      · rw [s16_arcListCarrier_nil, union_empty, hcarrier]
      · intro e he
        exact False.elim (List.not_mem_nil he)
    push Not at hsingle
    obtain ⟨A, hAF, hAH⟩ := hsingle
    let Bset := s16_forestCarrier (F.erase A)
    have hBclosed : IsClosed Bset := (s16_forest_compact (F.erase A)
      (fun C hC => htree C (Finset.mem_erase.mp hC).2)).isClosed
    have hAclosed : IsClosed A := by
      exact (isCompact_iff_compactSpace.mpr (htree A hAF).compactSpace).isClosed
    have hABset : Disjoint A Bset := by
      apply Set.disjoint_left.mpr
      rintro x hxA ⟨C, hC, hxC⟩
      exact Set.disjoint_left.mp (hpair hAF (Finset.mem_erase.mp hC).2
        (Finset.mem_erase.mp hC).1.symm) hxA hxC
    have hHubB : hub ∈ Bset := ⟨H, Finset.mem_erase.mpr ⟨hAH.symm, hHF⟩, hHubH⟩
    obtain ⟨P, hP, hPf, hP0, hP1, hPR⟩ := hroute A hAF
    obtain ⟨e, heA, heTail, heImage, heMiss⟩ := s16_normalized_bridge E hEuclidean hP hPf
      hAclosed hBclosed hABset hP0 (hP1.symm ▸ hHubB)
    obtain ⟨B, hBtail, heB⟩ := heTail
    have hBF : B ∈ F := (Finset.mem_erase.mp hBtail).2
    have hBA : B ≠ A := (Finset.mem_erase.mp hBtail).1
    have heR : e.carrier ⊆ R := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := heImage hx
      exact hux ▸ hPR hu
    have heMissF : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ s16_forestCarrier F := by
      intro t ht ⟨C, hCF, htC⟩
      by_cases hCA : C = A
      · exact (heMiss t ht).1 (hCA ▸ htC)
      · exact (heMiss t ht).2 ⟨C, Finset.mem_erase.mpr ⟨hCA, hCF⟩, htC⟩
    obtain ⟨F', hlt, htree', hpair', hcarrier', hinherit, -⟩ := s16_merge_forest_step
      E hEuclidean F htree hpair A B hAF hBF hBA.symm e heA heB heMissF
    have hHub' : hub ∈ s16_forestCarrier F' := hcarrier'.symm ▸ Or.inl ⟨H, hHF, hHubH⟩
    have hroute' : ∀ A ∈ F', ∃ P : ℝ → X, E.IsCurve P 0 1 ∧ E.len P 0 1 ≠ ∞ ∧
        P 0 ∈ A ∧ P 1 = hub ∧ MapsTo P (Icc 0 1) R := by
      intro C hC
      obtain ⟨D, hDF, hDC⟩ := hinherit C hC
      obtain ⟨Q, hQ, hQf, hQ0, hQ1, hQR⟩ := hroute D hDF
      exact ⟨Q, hQ, hQf, hDC hQ0, hQ1, hQR⟩
    obtain ⟨T, hTtree, edges, hTeq, hEdgesR⟩ := ih F'.card (hn ▸ hlt)
      F' htree' hpair' hHub' hroute' rfl
    refine ⟨T, hTtree, e :: edges, ?_, ?_⟩
    · rw [hTeq, hcarrier', s16_arcListCarrier_cons, union_assoc]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact heR
      · exact hEdgesR a ha

/-- Monotonicity of a uniform route budget. -/
theorem s16_carrierRoutes_mono {X : Type*} {E : ExtMetric X} {K : Set X}
    {L L' : ℝ≥0∞} (h : S16CarrierRoutes E K L) (hLL : L ≤ L') :
    S16CarrierRoutes E K L' := by
  intro x hx y hy
  obtain ⟨Q, hQ, hQL⟩ := h x hx y hy
  exact ⟨Q, hQ, hQL.trans hLL⟩

/-- SV-16.6, finite-forest joining with an actual finite route budget. The
same induction as `s16_connect_finite_forest`; in addition every merged
component carries actual routes inside itself, so the final tree has a finite
uniform route bound `Λ'`. This finite bound is the `L_T` of Proposition 13.19:
only its finiteness, fixed before `λ`, is used later. -/
theorem s16_connect_finite_forest_routes {X : Type*} [TopologicalSpace X] [T2Space X]
    (E : ExtMetric X) (hEuclidean : Continuous E.val) (R : Set X) (hub : X)
    (F : Finset (Set X))
    (htree : ∀ A ∈ F, Appendix.IsFiniteTopologicalTree A)
    (hpair : (F : Set (Set X)).Pairwise Disjoint)
    (hHub : hub ∈ s16_forestCarrier F)
    (hroute : ∀ A ∈ F, ∃ P : ℝ → X, E.IsCurve P 0 1 ∧ E.len P 0 1 ≠ ∞ ∧
      P 0 ∈ A ∧ P 1 = hub ∧ MapsTo P (Icc 0 1) R)
    (Λ : ℝ≥0∞) (hΛ : Λ ≠ ∞) (hroutes : ∀ A ∈ F, S16CarrierRoutes E A Λ) :
    ∃ T : Set X, Appendix.IsFiniteTopologicalTree T ∧
      ∃ edges : List (S16JoiningArc E),
        T = s16_forestCarrier F ∪ s16_arcListCarrier edges ∧
        (∀ e ∈ edges, e.carrier ⊆ R) ∧
        ∃ Λ' : ℝ≥0∞, Λ' ≠ ∞ ∧ S16CarrierRoutes E T Λ' := by
  classical
  generalize hn : F.card = n
  induction n using Nat.strong_induction_on generalizing F Λ with
  | h n ih =>
    obtain ⟨H, hHF, hHubH⟩ := hHub
    by_cases hsingle : ∀ A ∈ F, A = H
    · have hcarrier : s16_forestCarrier F = H := by
        ext x
        constructor
        · rintro ⟨A, hAF, hxA⟩
          exact hsingle A hAF ▸ hxA
        · intro hxH
          exact ⟨H, hHF, hxH⟩
      refine ⟨H, htree H hHF, [], ?_, ?_, Λ, hΛ, hroutes H hHF⟩
      · rw [s16_arcListCarrier_nil, union_empty, hcarrier]
      · intro e he
        exact False.elim (List.not_mem_nil he)
    push Not at hsingle
    obtain ⟨A, hAF, hAH⟩ := hsingle
    let Bset := s16_forestCarrier (F.erase A)
    have hBclosed : IsClosed Bset := (s16_forest_compact (F.erase A)
      (fun C hC => htree C (Finset.mem_erase.mp hC).2)).isClosed
    have hAclosed : IsClosed A := by
      exact (isCompact_iff_compactSpace.mpr (htree A hAF).compactSpace).isClosed
    have hABset : Disjoint A Bset := by
      apply Set.disjoint_left.mpr
      rintro x hxA ⟨C, hC, hxC⟩
      exact Set.disjoint_left.mp (hpair hAF (Finset.mem_erase.mp hC).2
        (Finset.mem_erase.mp hC).1.symm) hxA hxC
    have hHubB : hub ∈ Bset := ⟨H, Finset.mem_erase.mpr ⟨hAH.symm, hHF⟩, hHubH⟩
    obtain ⟨P, hP, hPf, hP0, hP1, hPR⟩ := hroute A hAF
    obtain ⟨e, heA, heTail, heImage, heMiss⟩ := s16_normalized_bridge E hEuclidean hP hPf
      hAclosed hBclosed hABset hP0 (hP1.symm ▸ hHubB)
    obtain ⟨B, hBtail, heB⟩ := heTail
    have hBF : B ∈ F := (Finset.mem_erase.mp hBtail).2
    have hBA : B ≠ A := (Finset.mem_erase.mp hBtail).1
    have heR : e.carrier ⊆ R := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := heImage hx
      exact hux ▸ hPR hu
    have heMissF : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t ∉ s16_forestCarrier F := by
      intro t ht ⟨C, hCF, htC⟩
      by_cases hCA : C = A
      · exact (heMiss t ht).1 (hCA ▸ htC)
      · exact (heMiss t ht).2 ⟨C, Finset.mem_erase.mpr ⟨hCA, hCF⟩, htC⟩
    obtain ⟨F', hlt, htree', hpair', hcarrier', hinherit, hshape⟩ := s16_merge_forest_step
      E hEuclidean F htree hpair A B hAF hBF hBA.symm e heA heB heMissF
    have hHub' : hub ∈ s16_forestCarrier F' := hcarrier'.symm ▸ Or.inl ⟨H, hHF, hHubH⟩
    have hroute' : ∀ A ∈ F', ∃ P : ℝ → X, E.IsCurve P 0 1 ∧ E.len P 0 1 ≠ ∞ ∧
        P 0 ∈ A ∧ P 1 = hub ∧ MapsTo P (Icc 0 1) R := by
      intro C hC
      obtain ⟨D, hDF, hDC⟩ := hinherit C hC
      obtain ⟨Q, hQ, hQf, hQ0, hQ1, hQR⟩ := hroute D hDF
      exact ⟨Q, hQ, hQf, hDC hQ0, hQ1, hQR⟩
    have heRoutes : S16CarrierRoutes E e.carrier (E.len e.curve 0 1) :=
      s16_curve_carrier_routes E e.isCurve
    have he0 : e.curve 0 ∈ e.carrier := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have he1 : e.curve 1 ∈ e.carrier := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hmerged : S16CarrierRoutes E ((A ∪ e.carrier) ∪ B) (Λ + E.len e.curve 0 1 + Λ) :=
      s16_union_carrier_routes E (s16_union_carrier_routes E (hroutes A hAF) heRoutes heA he0)
        (hroutes B hBF) (Or.inr he1) heB
    have hΛ' : Λ + E.len e.curve 0 1 + Λ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hΛ, e.finite⟩, hΛ⟩
    have hroutes' : ∀ C ∈ F', S16CarrierRoutes E C (Λ + E.len e.curve 0 1 + Λ) := by
      intro C hC
      rcases hshape C hC with hCF | rfl
      · exact s16_carrierRoutes_mono (hroutes C hCF)
          (le_add_right (le_add_right le_rfl))
      · exact hmerged
    obtain ⟨T, hTtree, edges, hTeq, hEdgesR, Λ', hΛ'fin, hTroutes⟩ := ih F'.card (hn ▸ hlt)
      F' htree' hpair' hHub' hroute' _ hΛ' hroutes' rfl
    refine ⟨T, hTtree, e :: edges, ?_, ?_, Λ', hΛ'fin, hTroutes⟩
    · rw [hTeq, hcarrier', s16_arcListCarrier_cons, union_assoc]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact heR
      · exact hEdgesR a ha

/-- Every finite joining-edge inventory has a finite total original `E`
length. Initial rectifiable edges may be added to this finite sum separately. -/
theorem s16_joining_arc_total_length_finite {X : Type*} (E : ExtMetric X)
    (edges : List (S16JoiningArc E)) :
    (edges.map (fun e => E.len e.curve 0 1)).sum ≠ ∞ := by
  induction edges with
  | nil => simp only [List.map_nil, List.sum_nil, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]
  | cons e edges ih =>
    simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.mpr ⟨e.finite, ih⟩

/-- A fixed data region or forbidden-set complement containing the original
routes also contains every added edge of the finite inventory. -/
theorem s16_arcListCarrier_subset {X : Type*} {E : ExtMetric X}
    (edges : List (S16JoiningArc E)) {R : Set X}
    (hR : ∀ e ∈ edges, e.carrier ⊆ R) : s16_arcListCarrier edges ⊆ R := by
  rintro x ⟨e, he, hx⟩
  exact hR e he hx

#print axioms s16_connect_finite_forest
#print axioms s16_joining_arc_total_length_finite

end PositiveQMetric
