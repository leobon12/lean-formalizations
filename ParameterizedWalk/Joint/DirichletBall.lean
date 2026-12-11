import ParameterizedWalk.LInfty.DiscreteSolutions
import ParameterizedWalk.Tiling.LinearEnergy

/-!
# Well-posedness and decoupling of the discrete Dirichlet problems (Paper Lemma 6.C)

For `A ⊆ T.V`, with `𝓔_A = cellEnergy T hfin b A` (edges with an endpoint in `A`, killing `b` on `A`):

* `exists_isCellMinimizer_of_lipschitz`: (a), existence for bounded Lipschitz data;
* `IsCellMinimizer.abs_sub_le`: (b), the sup-bound of the difference by the difference of the boundary data;
* `IsKilledMinimizer.touchingGraph_of_disjoint`: the decoupling, on an abstract graph;
* `IsCellMinimizer.restrict`: (c), `A ⊆ A'`;
* `IsKilledMinimizer.isCellMinimizer_extend`: (c), the whole reference graph in place of `A'`.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

section Abstract

variable {V : Type*} {G : ConductanceGraph V} {b : V → ℝ≥0} {B A : Set V} {φ u : V → ℝ}

/-- **The decoupling** (Paper Lemma 6.C(c), proof): a function changing a minimiser only on `A` changes only the terms of
the energy touching `A`. So a minimiser for the boundary `B`, restricted to the edges touching `A`, `A` disjoint from `B`,
minimises the energy with its own values off `A`. -/
theorem IsKilledMinimizer.touchingGraph_of_disjoint (hu : IsKilledMinimizer G b B φ u) (hAB : Disjoint A B) :
    IsKilledMinimizer (touchingGraph G A) b Aᶜ u u := by
  have hsub : A ⊆ Bᶜ := fun v hv hvB => Set.disjoint_left.1 hAB hv hvB
  obtain ⟨hfe, hki⟩ := killedEnergy_lt_top_iff.1 hu.lt_top
  refine isKilledMinimizer_of_killedForm_eq_zero (fun _ _ => rfl) ?_ fun g hg hg0 => ?_
  · refine killedEnergy_lt_top_iff.2 ⟨hasFiniteEnergy_touchingGraph hfe, ?_⟩
    refine Summable.of_nonneg_of_le (fun v => indicator_nonneg (fun v _ => by positivity) v) (fun v => ?_) hki
    by_cases hv : v ∈ A
    · rw [indicator_of_mem (by simpa using hv), indicator_of_mem (hsub hv)]
    · rw [indicator_of_notMem (by simpa using hv)]
      exact indicator_nonneg (fun v _ => by positivity) v
  · obtain ⟨hgfe, hgki⟩ := killedEnergy_lt_top_iff.1 hg
    -- `g` has finite energy for `G`, and its killing terms live on `A`
    have hind : ∀ {F : V → ℝ}, (∀ v, v ∉ A → F v = 0) → Bᶜ.indicator F = (Aᶜ)ᶜ.indicator F := by
      intro F hF
      funext v
      by_cases hv : v ∈ A
      · rw [indicator_of_mem (hsub hv), indicator_of_mem (by simpa using hv)]
      · have h0 : F v = 0 := hF v hv
        simp only [indicator, h0, ite_self]
    have hg0' : ∀ v, v ∉ A → g v = 0 := fun v hv => hg0 hv
    have hgE : killedEnergy G b B g < ⊤ := by
      refine killedEnergy_lt_top_iff.2 ⟨?_, ?_⟩
      · exact hgfe.congr fun p => gradSq_touchingGraph_of_eqOn hg0 p
      · rw [hind (F := fun v => (b v : ℝ) * g v ^ 2) fun v hv => by simp [hg0' v hv]]
        exact hgki
    have hzero := hu.killedForm_eq_zero hgE fun v hv => hg0' v (fun hvA => hsub hvA hv)
    rw [killedForm] at hzero ⊢
    rw [dirichletForm_touchingGraph hg0 u]
    rw [hind (F := fun v => (b v : ℝ) * (u v * g v)) fun v hv => by simp [hg0' v hv]] at hzero
    exact hzero

/-- `touchingGraph` of a `touchingGraph` for a smaller set. -/
lemma touchingGraph_touchingGraph {A' : Set V} (hA : A ⊆ A') (G : ConductanceGraph V) :
    touchingGraph (touchingGraph G A') A = touchingGraph G A := by
  have hc : (touchingGraph (touchingGraph G A') A).c = (touchingGraph G A).c := by
    funext x y
    by_cases h : x ∈ A ∨ y ∈ A
    · rw [touchingGraph_c_of_mem h, touchingGraph_c_of_mem h,
        touchingGraph_c_of_mem (h.imp (fun hx => hA hx) fun hy => hA hy)]
    · rw [touchingGraph_c_of_not_mem h, touchingGraph_c_of_not_mem h]
  cases h₁ : touchingGraph (touchingGraph G A') A
  cases h₂ : touchingGraph G A
  simp only [h₁, h₂] at hc
  simp only [ConductanceGraph.mk.injEq]
  exact hc

end Abstract

section Cells

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A A' : Set T.V}

/-- A killed minimiser for the edges `Ē[A]` is a cell minimiser with its own boundary values. -/
theorem IsCellMinimizer.of_isKilledMinimizer {u : T.V → ℝ}
    (hmin : IsKilledMinimizer (touchingCellGraph T hfin A) b Aᶜ u u) : IsCellMinimizer T hfin b A u u := by
  classical
  refine ⟨fun _ _ => rfl, hmin.lt_top, fun f hf => ?_⟩
  have hcongr : EqOn (A.piecewise f u) f (T.closedVertexSet A) := by
    rintro v (hv | hv)
    · exact Set.piecewise_eq_of_mem _ _ _ hv
    · rw [Set.piecewise_eq_of_notMem _ _ _ hv.1, hf v hv]
  rw [← cellEnergy_congr hcongr]
  exact hmin.le _ fun v hv => Set.piecewise_eq_of_notMem _ _ _ hv

/-- **Paper Lemma 6.C(a)**: bounded Lipschitz data on a tiling of bounded region, for `A` of accessible boundary and
`∑_A b < ∞`: the minimiser exists, and has finite energy. -/
theorem exists_isCellMinimizer_of_lipschitz (hd : 1 ≤ d) (hbd : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hacc : CellsAccessible T A) (hb : Summable (A.indicator fun v => (b v : ℝ))) {ψ : T.V → ℝ} {L M : ℝ}
    (hlip : ∀ v w, touchingEdge T A v w → |ψ w - ψ v| ≤ L * ‖T.pos w - T.pos v‖) (hval : ∀ v ∈ A, |ψ v| ≤ M) :
    ∃ u, IsCellMinimizer T hfin b A ψ u := by
  refine exists_isCellMinimizer hacc ⟨ψ, fun _ _ => rfl, ?_⟩
  have hM : ∀ v ∈ A, |ψ v| ≤ max L M := fun v hv => (hval v hv).trans (le_max_right _ _)
  have hL0 : ∀ {x y}, touchingEdge T A x y → |ψ y - ψ x| ≤ max L M * ‖T.pos y - T.pos x‖ := fun {x y} h =>
    (hlip x y h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine killedEnergy_lt_top_of_lipschitz (M := max L M) T.pos (fun x y hadj => ?_) ?_ (fun v hv => ?_) ?_
  · refine hL0 (?_ : touchingEdge T A x y)
    by_contra hcon
    have hc : (touchingCellGraph T hfin A).c x y = 0 := touchingCellGraph_c_of_not_touching hcon
    exact absurd hadj (by simp [ConductanceGraph.Adj, hc])
  · refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      (summable_conductance_mul_norm_sq hd hbd)
    · exact mul_nonneg ((touchingCellGraph T hfin A).c_nonneg _ _) (sq_nonneg _)
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hp : touchingEdge T A p.1 p.2
      · rw [touchingCellGraph_c_of_touching hp]
      · rw [touchingCellGraph_c_of_not_touching hp]
        exact T.conductanceReal_nonneg _ _
  · exact hM v (by simpa using hv)
  · simpa using hb

/-- **Paper Lemma 6.C(b)**: `|u₁ - u₂| ≤ sup_{∂A} |φ₁ - φ₂|`, on `B₁A`. -/
theorem IsCellMinimizer.abs_sub_le (hacc : CellsAccessible T A) {φ₁ φ₂ u₁ u₂ : T.V → ℝ}
    (h₁ : IsCellMinimizer T hfin b A φ₁ u₁) (h₂ : IsCellMinimizer T hfin b A φ₂ u₂) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ v ∈ T.vertexBoundary A, |φ₁ v - φ₂ v| ≤ M) {x : T.V} (hx : x ∈ T.closedVertexSet A) :
    |u₁ x - u₂ x| ≤ M := by
  have hsub := IsCellMinimizer.of_isKilledMinimizer (hfin := hfin) (b := b) (A := A) (u := u₁ - u₂)
    (h₁.isKilledMinimizer.sub h₂.isKilledMinimizer)
  rcases hx with hx | hx
  · refine hsub.abs_le hacc hM (fun v hv => ?_) hx
    simp only [Pi.sub_apply, h₁.boundary v hv, h₂.boundary v hv]
    exact hbd v hv
  · rw [h₁.boundary x hx, h₂.boundary x hx]
    exact hbd x hx

/-- **Paper Lemma 6.C(c)**: for `A ⊆ A'`, the minimiser of `𝓔_{A'}` restricted to `B₁A` minimises `𝓔_A` with its own values
on `∂A`. -/
theorem IsCellMinimizer.restrict {φ u : T.V → ℝ} (hu : IsCellMinimizer T hfin b A' φ u) (hA : A ⊆ A') :
    IsCellMinimizer T hfin b A u u := by
  have hmin := hu.isKilledMinimizer.touchingGraph_of_disjoint (A := A)
    (Set.disjoint_left.2 fun v hv hv' => hv' (hA hv))
  rw [touchingCellGraph, touchingGraph_touchingGraph hA] at hmin
  exact IsCellMinimizer.of_isKilledMinimizer hmin

end Cells

section RefGraph

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)} {A : Set T.V}
  {b : T.V → ℝ≥0}

/-- The extension by `0` of a function on `\overline{V[U]}` to all vertices. -/
noncomputable def extendCells (T : OrthogonalTiling d) (U : Set (Euc d)) (u : closedCellsMeeting T U → ℝ) : T.V → ℝ :=
  Function.extend Subtype.val u 0

@[simp] lemma extendCells_coe (u : closedCellsMeeting T U → ℝ) (v : closedCellsMeeting T U) :
    extendCells T U u v = u v :=
  Subtype.val_injective.extend_apply _ _ v

/-- The two graphs agree on the edges touching `A ⊆ V[U]`. -/
lemma touchingGraph_refGraph_c (hAU : A ⊆ cellsMeeting T U) (x y : closedCellsMeeting T U) :
    (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A)).c x y = (touchingCellGraph T hfin A).c x y := by
  by_cases h : (x : T.V) ∈ A ∨ (y : T.V) ∈ A
  · have h' : x ∈ Subtype.val ⁻¹' A ∨ y ∈ Subtype.val ⁻¹' A := h
    rw [touchingGraph_c_of_mem h', touchingCellGraph, touchingGraph_c_of_mem h,
      refGraph_c_eq hfin (h.imp (fun hx => hAU hx) fun hy => hAU hy)]
    rfl
  · have h' : ¬(x ∈ Subtype.val ⁻¹' A ∨ y ∈ Subtype.val ⁻¹' A) := h
    rw [touchingGraph_c_of_not_mem h', touchingCellGraph, touchingGraph_c_of_not_mem h]

/-- The pairs of a touching edge are pairs of vertices of `\overline{V[U]}`. -/
lemma support_subset_range_pairs (hAU : A ⊆ cellsMeeting T U) {α : Type*} [Zero α] {F : T.V × T.V → α}
    (hF : ∀ p, ¬ touchingEdge T A p.1 p.2 → F p = 0) :
    Function.support F ⊆ range fun q : closedCellsMeeting T U × closedCellsMeeting T U =>
      ((q.1 : T.V), (q.2 : T.V)) := by
  intro p hp
  have hmem : touchingEdge T A p.1 p.2 := by
    by_contra hcon
    exact hp (hF p hcon)
  obtain ⟨hadj, htouch⟩ := hmem
  rcases htouch with h | h
  · exact ⟨(⟨p.1, mem_closed_of_mem (hAU h)⟩, ⟨p.2, mem_closed_of_adj (hAU h) hadj⟩), rfl⟩
  · exact ⟨(⟨p.1, mem_closed_of_adj (hAU h) (T.adj_symm hadj)⟩, ⟨p.2, mem_closed_of_mem (hAU h)⟩), rfl⟩

lemma injective_pairs : Function.Injective fun q : closedCellsMeeting T U × closedCellsMeeting T U =>
    ((q.1 : T.V), (q.2 : T.V)) := fun a a' h => by
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- The energy `𝓔_A` read on `\overline{V[U]}`, `A ⊆ V[U]`. -/
theorem cellEnergy_eq_killedEnergy_refGraph (hAU : A ⊆ cellsMeeting T U) (f : T.V → ℝ) :
    cellEnergy T hfin b A f = killedEnergy (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A))
      (fun v => b v) (Subtype.val ⁻¹' A)ᶜ (fun v => f v) := by
  rw [cellEnergy, killedEnergy, killedEnergy, dirichletEnergy, dirichletEnergy, killingEnergy, killingEnergy]
  congr 1
  · congr 1
    rw [← (injective_pairs (T := T) (U := U)).tsum_eq (support_subset_range_pairs hAU fun p hp => ?_)]
    · refine tsum_congr fun q => ?_
      simp only [ConductanceGraph.gradSq, touchingGraph_refGraph_c hAU]
    · simp [ConductanceGraph.gradSq, touchingCellGraph_c_of_not_touching hp]
  · have hsupp : Function.support ((Aᶜ)ᶜ.indicator fun v => ENNReal.ofReal ((b v : ℝ) * f v ^ 2)) ⊆
        range (Subtype.val : closedCellsMeeting T U → T.V) := by
      intro v hv
      have hmem : v ∈ A := by
        by_contra hcon
        exact hv (indicator_of_notMem (by simpa using hcon) _)
      exact ⟨⟨v, mem_closed_of_mem (hAU hmem)⟩, rfl⟩
    rw [← Subtype.val_injective.tsum_eq hsupp]
    refine tsum_congr fun v => ?_
    by_cases hv : (v : T.V) ∈ A
    · rw [indicator_of_mem (by simpa using hv), indicator_of_mem (by simpa using hv)]
    · rw [indicator_of_notMem (by simpa using hv), indicator_of_notMem (by simpa using hv)]

/-- The form `𝓔_A(f,g)` read on `\overline{V[U]}`, `A ⊆ V[U]`. -/
theorem cellForm_eq_killedForm_refGraph (hAU : A ⊆ cellsMeeting T U) (f g : T.V → ℝ) :
    cellForm T hfin b A f g = killedForm (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A))
      (fun v => b v) (Subtype.val ⁻¹' A)ᶜ (fun v => f v) (fun v => g v) := by
  rw [cellForm, killedForm, killedForm]
  congr 1
  · simp only [ConductanceGraph.dirichletForm]
    congr 1
    rw [← (injective_pairs (T := T) (U := U)).tsum_eq (support_subset_range_pairs hAU fun p hp => ?_)]
    · refine tsum_congr fun q => ?_
      simp only [ConductanceGraph.gradProd, touchingGraph_refGraph_c hAU]
    · simp [ConductanceGraph.gradProd, touchingCellGraph_c_of_not_touching hp]
  · have hsupp : Function.support ((Aᶜ)ᶜ.indicator fun v => (b v : ℝ) * (f v * g v)) ⊆
        range (Subtype.val : closedCellsMeeting T U → T.V) := by
      intro v hv
      have hmem : v ∈ A := by
        by_contra hcon
        exact hv (indicator_of_notMem (by simpa using hcon) _)
      exact ⟨⟨v, mem_closed_of_mem (hAU hmem)⟩, rfl⟩
    rw [← Subtype.val_injective.tsum_eq hsupp]
    refine tsum_congr fun v => ?_
    by_cases hv : (v : T.V) ∈ A
    · rw [indicator_of_mem (by simpa using hv), indicator_of_mem (by simpa using hv)]
    · rw [indicator_of_notMem (by simpa using hv), indicator_of_notMem (by simpa using hv)]

/-- **Paper Lemma 6.C(c), the whole graph**: the minimiser on the whole reference graph `\overline{V[U]}` with boundary set
`B` disjoint from `A ⊆ V[U]` and killing `b` on the vertices off `B`, extended by `0`, is a minimiser of `𝓔_A` with its own
values on `∂A`. (Killing on `B` only adds a constant to the energy of the competitors.) -/
theorem IsKilledMinimizer.isCellMinimizer_extend (hAU : A ⊆ cellsMeeting T U) {B : Set (closedCellsMeeting T U)}
    (hAB : ∀ v ∈ B, (v : T.V) ∉ A) {φ u : closedCellsMeeting T U → ℝ}
    (hu : IsKilledMinimizer (refGraph T hfin U) (fun v => b v) B φ u) :
    IsCellMinimizer T hfin b A (extendCells T U u) (extendCells T U u) := by
  have hdisj : Disjoint (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U)) B :=
    Set.disjoint_left.2 fun v hv hvB => hAB v hvB hv
  have hmin := hu.touchingGraph_of_disjoint hdisj
  refine IsCellMinimizer.of_isKilledMinimizer ?_
  have hcomp : (fun v : closedCellsMeeting T U => extendCells T U u v) = u := by
    funext v
    exact extendCells_coe u v
  refine isKilledMinimizer_of_killedForm_eq_zero (fun _ _ => rfl) ?_ fun g hg hg0 => ?_
  · change cellEnergy T hfin b A _ < ⊤
    rw [cellEnergy_eq_killedEnergy_refGraph hAU, hcomp]
    exact hmin.lt_top
  · change cellForm T hfin b A _ g = 0
    rw [cellForm_eq_killedForm_refGraph hAU, hcomp]
    refine hmin.killedForm_eq_zero ?_ fun v hv => hg0 hv
    have hg' : cellEnergy T hfin b A g < ⊤ := hg
    rwa [cellEnergy_eq_killedEnergy_refGraph hAU] at hg'

end RefGraph

end ParameterizedWalk
