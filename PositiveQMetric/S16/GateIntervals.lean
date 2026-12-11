import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# The finite original-time selection in SV-16.15

Proposition 13.19, paper p. 69, text lines 3672–3685. Compact original
contact sets and fresh original bracketing give ordered deletion intervals,
with each gate charged at most once. This purely chronological lemma does
not assume a restoration ledger or a bound on an inserted canonical path.
It keeps the local bracketing hypotheses explicit; their geometric proof
is the separate obligation of SV-16.12.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set

/-- A gate-labelled closed interval of the original parameter, with no
change of its time labels. Actual replacement paths are attached separately. -/
structure S16GateInterval (I : Type*) where
  gate : I
  start : ℝ
  stop : ℝ

private theorem s16_gate_intervals_aux {X I : Type*}
    (P : ℝ → X) (G : I → Set X) (C : I → Set ℝ) (B : Set ℝ) (label : B → I)
    {a b : ℝ} (_hB : B ⊆ Icc a b)
    (hC : ∀ i, IsCompact (C i)) (hCb : ∀ i, C i ⊆ Icc a b)
    (hCG : ∀ i t, t ∈ C i → P t ∈ G i)
    (hdisj : Pairwise (fun i j => Disjoint (G i) (G j)))
    (hpast : ∀ t : B, ∀ r ∈ Icc a (t : ℝ),
      (r = a ∨ ∃ j, j ≠ label t ∧ P r ∈ G j) →
      ∃ s ∈ C (label t), r ≤ s ∧ s ≤ (t : ℝ))
    (hfuture : ∀ t : B, ∃ s ∈ C (label t), (t : ℝ) ≤ s)
    (U : Finset I) (e : ℝ) (he : e ∈ Icc a b)
    (hout : ∀ i ∈ U, P e ∉ G i)
    (horigin : e = a ∨ ∃ j, P e ∈ G j ∧ j ∉ U)
    (hunused : ∀ t : B, e < (t : ℝ) → label t ∈ U) :
    ∃ L : List (S16GateInterval I),
      L.Pairwise (fun R S => R.stop ≤ S.start) ∧
      (L.map S16GateInterval.gate).Nodup ∧ L.length ≤ U.card ∧
      (∀ R ∈ L, R.gate ∈ U ∧ e < R.start ∧ R.start ≤ R.stop ∧
        R.start ∈ C R.gate ∧ R.stop ∈ C R.gate) ∧
      (∀ t : B, e < (t : ℝ) → ∃ R ∈ L, (t : ℝ) ∈ Icc R.start R.stop) := by
  classical
  revert e
  refine Finset.strongInductionOn U ?_
  intro U ih e he hout horigin hunused
  have hfresh (t : B) (hti : label t ∈ U) :
      e = a ∨ ∃ j, j ≠ label t ∧ P e ∈ G j := by
    rcases horigin with h | ⟨j, hjG, hjU⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, fun heq => hjU (heq ▸ hti), hjG⟩
  let S : Set ℝ := (⋃ i ∈ U, C i) ∩ Ici e
  have hS : IsCompact S :=
    (U.isCompact_biUnion fun i _ => hC i).inter_right isClosed_Ici
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨[], by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    have hti : label t ∈ U := hunused t ht
    obtain ⟨s, hs, hes, hst⟩ := hpast t e ⟨he.1, ht.le⟩ (hfresh t hti)
    exact (hSne ⟨s, ⟨mem_iUnion₂.mpr ⟨label t, hti, hs⟩, hes⟩⟩).elim
  obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn hSne continuousOn_id
  obtain ⟨i, hiU, hsi⟩ := mem_iUnion₂.mp hs.1
  have hes : e < s := lt_of_le_of_ne hs.2 fun h =>
    hout i hiU (h ▸ hCG i s hsi)
  obtain ⟨t, htC, hmax⟩ := (hC i).exists_isMaxOn ⟨s, hsi⟩ continuousOn_id
  have hst : s ≤ t := hmax hsi
  have het : e < t := hes.trans_le hst
  have ht : t ∈ Icc a b := hCb i htC
  have hout' : ∀ j ∈ U.erase i, P t ∉ G j := by
    intro j hj hPj
    exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hj).1.symm)
      (hCG i t htC) hPj
  have hunused' : ∀ r : B, t < (r : ℝ) → label r ∈ U.erase i := by
    intro r htr
    refine Finset.mem_erase.mpr ⟨?_, hunused r (het.trans htr)⟩
    intro hri
    obtain ⟨v, hvC, hrv⟩ := hfuture r
    rw [hri] at hvC
    exact (not_lt_of_ge (hmax hvC)) (htr.trans_le hrv)
  obtain ⟨L, horder, hnodup, hlen, hdata, hcover⟩ :=
    ih (U.erase i) (Finset.erase_ssubset hiU) t ht hout'
      (Or.inr ⟨i, hCG i t htC, Finset.notMem_erase i U⟩) hunused'
  let R : S16GateInterval I := ⟨i, s, t⟩
  have hnotmem : i ∉ L.map S16GateInterval.gate := by
    rintro h
    obtain ⟨Q, hQL, hQi⟩ := List.mem_map.mp h
    have hgate := (Finset.mem_erase.mp (hdata Q hQL).1).1
    exact hgate hQi
  refine ⟨R :: L, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.pairwise_cons.mpr
    exact ⟨fun Q hQL => (hdata Q hQL).2.1.le, horder⟩
  · exact List.nodup_cons.mpr ⟨hnotmem, hnodup⟩
  · have hcard := Finset.card_erase_add_one hiU
    simp only [List.length_cons]
    omega
  · intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQL
    · exact ⟨hiU, hes, hst, hsi, htC⟩
    · obtain ⟨hQU, htQ, hQle, hQs, hQt⟩ := hdata Q hQL
      exact ⟨Finset.mem_of_mem_erase hQU, het.trans htQ, hQle, hQs, hQt⟩
  · intro r her
    by_cases hrt : (r : ℝ) ≤ t
    · have hsr : s ≤ (r : ℝ) := by
        by_contra hnr
        have hri : label r ∈ U := hunused r her
        obtain ⟨v, hvC, hev, hvr⟩ := hpast r e ⟨he.1, her.le⟩ (hfresh r hri)
        have hvS : v ∈ S := ⟨mem_iUnion₂.mpr ⟨label r, hri, hvC⟩, hev⟩
        exact (not_lt_of_ge (hmin hvS)) (hvr.trans_lt (lt_of_not_ge hnr))
      exact ⟨R, List.mem_cons_self, hsr, hrt⟩
    · obtain ⟨Q, hQL, hrQ⟩ := hcover r (lt_of_not_ge hrt)
      exact ⟨Q, List.mem_cons_of_mem _ hQL, hrQ⟩

/-- The finite chronological consequence of inactive fresh bracketing:
at most one original interval per gate covers every carrier visit. Endpoints
are actual original contact times, and intervals are chronologically ordered.
The hypotheses concern individual actual contacts, not a restoration result. -/
theorem s16_exists_one_interval_per_gate {X I : Type*} [Fintype I]
    (P : ℝ → X) (G : I → Set X) (C : I → Set ℝ) (B : Set ℝ) (label : B → I)
    {a b : ℝ} (hab : a ≤ b) (hB : B ⊆ Icc a b)
    (hC : ∀ i, IsCompact (C i)) (hCb : ∀ i, C i ⊆ Icc a b)
    (hCG : ∀ i t, t ∈ C i → P t ∈ G i)
    (hdisj : Pairwise (fun i j => Disjoint (G i) (G j)))
    (hstart : ∀ i, P a ∉ G i)
    (hpast : ∀ t : B, ∀ r ∈ Icc a (t : ℝ),
      (r = a ∨ ∃ j, j ≠ label t ∧ P r ∈ G j) →
      ∃ s ∈ C (label t), r ≤ s ∧ s ≤ (t : ℝ))
    (hfuture : ∀ t : B, ∃ s ∈ C (label t), (t : ℝ) ≤ s) :
    ∃ L : List (S16GateInterval I),
      L.Pairwise (fun R S => R.stop ≤ S.start) ∧
      (L.map S16GateInterval.gate).Nodup ∧ L.length ≤ Fintype.card I ∧
      (∀ R ∈ L, R.start ≤ R.stop ∧ R.start ∈ C R.gate ∧ R.stop ∈ C R.gate) ∧
      (∀ t ∈ B, ∃ R ∈ L, t ∈ Icc R.start R.stop) := by
  classical
  obtain ⟨L, ho, hn, hl, hd, hc⟩ := s16_gate_intervals_aux P G C B label hB
    hC hCb hCG hdisj hpast hfuture Finset.univ a ⟨le_rfl, hab⟩
    (fun i _ => hstart i) (Or.inl rfl) (fun _ _ => Finset.mem_univ _)
  refine ⟨L, ho, hn, by simpa using hl, ?_, ?_⟩
  · intro R hR
    exact (hd R hR).2.2
  · intro t ht
    have hat : a < t := lt_of_le_of_ne (hB ht).1 fun h => by
      obtain ⟨s, hs, has, hst⟩ := hpast ⟨t, ht⟩ a ⟨le_rfl, h.le⟩ (Or.inl rfl)
      have hsa : s = a := le_antisymm (hst.trans h.symm.le) has
      exact hstart _ (hsa ▸ hCG _ s hs)
    exact hc ⟨t, ht⟩ hat

end PositiveQMetric
