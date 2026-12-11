import PositiveQMetric.S11.B_Inputs

/-!+# Normalized finite network types

SV-11.21, Lemma 12.9, paper §12.4 p. 45, text lines 2392–2396.
This module places the proved reduction on a `Fin n` carrier and discharges
the precise reduction interface needed by the finite-family limit argument.
-/

noncomputable section
open Set Finset
open scoped ENNReal

namespace PositiveQMetric.S11
namespace FinitePathNetwork
variable {α V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {D : ExtMetric α} {K : Set α} {loc : V → α}

/-- The vertex injection obtained by labeling every active vertex once. -/
def normalizedVertex (N : FinitePathNetwork D K loc) (e : N.vertices ≃ W) : W ↪ V :=
  ⟨fun w => (e.symm w).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩

/-- The same network on a new finite carrier, retaining its original paths. -/
def normalize (N : FinitePathNetwork D K loc) (e : N.vertices ≃ W)
    (ha : N.graph.IsAcyclic) :
    FinitePathNetwork D K (fun w => loc (N.normalizedVertex e w)) where
  vertices := Finset.univ
  graph := N.graph.comap (N.normalizedVertex e)
  weight := fun edge => N.weight (edge.map (N.normalizedVertex e))
  support_subset := fun _ _ => Finset.mem_univ _
  joined := by
    intro x _ y _
    have hT := N.activeGraph_isTree ⟨(e.symm x).val, (e.symm x).prop⟩ ha
    let iso : (N.graph.comap (N.normalizedVertex e)) ≃g N.activeGraph := {
      toEquiv := e.symm
      map_rel_iff' := by intro u v; rfl }
    have h := (hT.connected (e.symm x) (e.symm y)).map iso.symm.toHom
    change (N.graph.comap (N.normalizedVertex e)).Reachable
      (e (e.symm x)) (e (e.symm y)) at h
    simpa only [Equiv.apply_symm_apply] using h
  vertex_mem := fun w _ => N.vertex_mem _ (e.symm w).prop
  connection := by
    intro x y hxy
    exact N.connection _ _ hxy

/-- The total budget is the sum over actual unoriented edges. -/
theorem total_eq_tsum (N : FinitePathNetwork D K loc) :
    N.total = ∑' edge : N.graph.edgeSet, N.weight edge := by
  classical
  rw [tsum_fintype]
  unfold total SimpleGraph.edgeFinset
  exact Finset.sum_toFinset_eq_subtype (fun edge : Sym2 V => edge ∈ N.graph.edgeSet) N.weight

/-- Relabeling does not increase the single network budget. -/
theorem normalize_total_le (N : FinitePathNetwork D K loc) (e : N.vertices ≃ W)
    (ha : N.graph.IsAcyclic) : (N.normalize e ha).total ≤ N.total := by
  classical
  let f := SimpleGraph.Embedding.comap (N.normalizedVertex e) N.graph
  rw [total_eq_tsum, total_eq_tsum]
  exact ENNReal.tsum_comp_le_tsum_of_injective f.mapEdgeSet.injective
    (fun edge : N.graph.edgeSet => N.weight edge)

theorem normalize_acyclic (N : FinitePathNetwork D K loc) (e : N.vertices ≃ W)
    (ha : N.graph.IsAcyclic) : (N.normalize e ha).graph.IsAcyclic :=
  ha.of_comap (N.normalizedVertex e)

theorem normalize_edgeCount_le (N : FinitePathNetwork D K loc) (e : N.vertices ≃ W)
    (ha : N.graph.IsAcyclic) : (N.normalize e ha).edgeCount ≤ N.edgeCount := by
  let f := SimpleGraph.Embedding.comap (N.normalizedVertex e) N.graph
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

end FinitePathNetwork

/-- The SV-11.21 predecessor is proved, including empty and singleton cases.
This discharges the reduction premise of the finite-family limiting argument. -/
theorem reduced_network_input {d : ℕ} : B_ReducedNetworkInput (d := d) := by
  classical
  intro D K v loc net k contact hc
  rcases k with _ | k
  · let loc' : Fin 0 → Space d := Fin.elim0
    let red := FinitePathNetwork.empty (D := D) (K := K) (loc := loc')
    let code : B_NetworkCode 0 := ⟨⟨0, by omega⟩, ⊥, Fin.elim0⟩
    refine ⟨code, loc', red, ?_, rfl, SimpleGraph.isAcyclic_bot, ?_, ?_, ?_, ?_, ?_⟩
    · simp [red, FinitePathNetwork.empty]
    · intro i
      exact Fin.elim0 i
    · simp [red]
    · intro h
      omega
    · intro _
      exact le_rfl
    · simp [code]
  rcases k with _ | k
  · let p : Fin v := contact 0
    let loc' : Fin 1 → Space d := fun _ => loc p
    let red := FinitePathNetwork.singleton (D := D) (loc := loc') 0 (net.vertex_mem p (hc 0))
    let code : B_NetworkCode 1 := ⟨⟨1, by omega⟩, ⊥, fun _ => 0⟩
    refine ⟨code, loc', red, ?_, rfl, SimpleGraph.isAcyclic_bot, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      simp [red, FinitePathNetwork.singleton]
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    · simp [red]
    · intro h
      omega
    · intro _
      exact le_rfl
    · decide
  have hk : 2 ≤ k + 1 + 1 := by omega
  obtain ⟨R, hRc, hRt, hRa, hRd⟩ := net.exists_reduced (by omega) contact hc
  obtain ⟨hb, hv, he⟩ := R.reduced_counts hk contact hRc hRa hRd
  let n := Fintype.card R.vertices
  have hn : n = R.vertices.card := Fintype.card_coe _
  let e : R.vertices ≃ Fin n := Fintype.equivFin R.vertices
  let loc' : Fin n → Space d := fun w => loc (R.normalizedVertex e w)
  let red := R.normalize e hRa
  let c : Fin (k + 1 + 1) → Fin n := fun i => e ⟨contact i, hRc i⟩
  have hcode : n < 2 * (k + 1 + 1) + 1 := by omega
  let code : B_NetworkCode (k + 1 + 1) := ⟨⟨n, hcode⟩, red.graph, c⟩
  have hm : (Finset.univ.image c).card = (Finset.univ.image contact).card := by
    have himage : (Finset.univ.image c).image (R.normalizedVertex e) =
        Finset.univ.image contact := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro i _
      change (e.symm (e ⟨contact i, hRc i⟩)).val = contact i
      simp only [Equiv.symm_apply_apply]
    rw [← himage]
    exact (Finset.card_image_of_injective _ (R.normalizedVertex e).injective).symm
  refine ⟨code, loc', red, rfl, rfl, R.normalize_acyclic e hRa, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change loc ((e.symm (e ⟨contact i, hRc i⟩)).val) = loc (contact i)
    simp
  · exact (R.normalize_total_le e hRa).trans hRt
  · intro _
    refine ⟨?_, ?_⟩
    · change n ≤ 2 * (k + 1 + 1) - 2
      omega
    · have hred := R.normalize_edgeCount_le e hRa
      have hred' : red.graph.edgeFinset.card ≤ R.edgeCount := by
        simpa only [FinitePathNetwork.edgeCount, SimpleGraph.edgeFinset_card,
          ← Nat.card_eq_fintype_card] using hred
      exact hred'.trans he
  · intro h
    omega
  · change (Finset.univ \ Finset.univ.image c).card ≤ k + 1 + 1 - 2
    simpa only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, hm, hn] using hb

end PositiveQMetric.S11
