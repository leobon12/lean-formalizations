import PositiveQMetric.S18.MicroscopicCover
import PositiveQMetric.S18.Pruning

/-!
# SV-18.17: chronological collector replacement

Proposition 13.31, (13.27), paper text lines 4432–4441 (PDF p. 83), blueprint
SV-18.17: "Perform collector replacement in time order along the original
D-geodesic. For a replacement remove a whole collector visit interval and use
the certified discounted route inside that collector. Every designated
crossing is either processed itself or swallowed whole by an earlier deletion.
Distinct working regions contain disjoint designated crossing images, so the
sum of their deleted original crossing charges is a lower bound on deleted
length. Each inserted route costs less than half its own charge; swallowed
labels incur no insertion cost. Outside the collectors all signed profiles
vanish."

Abstract parameter-time form. `δ x y` is the discounted constrained cost
between `P x` and `P y` (any cost with the triangle inequality on ordered
times). `V i ⊆ [0,L]` is the closed set of times at which the path is in
collector `i`; the `V i` are pairwise disjoint (disjoint working regions).
Gap pieces avoiding every collector cost at most their length (all signed
profiles vanish there; unit-speed parametrization). Between any two contacts
of collector `i` the certified route costs `ins i` (Proposition 13.19's
insertion guarantee, an input), and `2 ins i ≤ d i - c i`, where the
designated crossing `[c i, d i] ⊆ V i` has positive length.

`chronological_replacement`: `δ 0 L ≤ L - ½ Σ (d i - c i)`; with each charge
`≥ a q S` this is (13.27) via `signed_insertion_ledger`'s arithmetic.
The proof is the chronological induction: at the current time `x`, the next
collector entered is processed from its first entrance after `x` to its last
visit; crossings starting in between are swallowed (they cannot reach past the
last visit because the visit sets are disjoint).
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.17, the chronological replacement chain. -/
theorem chronological_replacement {α : Type*} [DecidableEq α] (I : Finset α)
    (δ : ℝ → ℝ → ℝ≥0∞) {L : ℝ} (hL : 0 ≤ L)
    (htri : ∀ x y z, 0 ≤ x → x ≤ y → y ≤ z → z ≤ L → δ x z ≤ δ x y + δ y z)
    (V : α → Set ℝ) (hVc : ∀ i ∈ I, IsClosed (V i)) (hVsub : ∀ i ∈ I, V i ⊆ Icc 0 L)
    (hVdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j))
    (hgap : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ i ∈ I, ∀ τ ∈ V i, τ ∉ Ioo x y) →
      δ x y ≤ ENNReal.ofReal (y - x))
    (ins : α → ℝ) (hins0 : ∀ i ∈ I, 0 ≤ ins i)
    (hins : ∀ i ∈ I, ∀ τ ∈ V i, ∀ τ' ∈ V i, τ ≤ τ' → δ τ τ' ≤ ENNReal.ofReal (ins i))
    (c d : α → ℝ) (hcd : ∀ i ∈ I, c i < d i) (hcross : ∀ i ∈ I, Icc (c i) (d i) ⊆ V i)
    (hcharge : ∀ i ∈ I, 2 * ins i ≤ d i - c i) :
    δ 0 L ≤ ENNReal.ofReal (L - (∑ i ∈ I, (d i - c i)) / 2) := by
  classical
  -- disjointness of the crossings
  have hcdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Icc (c i) (d i)) (Icc (c j) (d j)) :=
    fun i hi j hj hij => (hVdisj i hi j hj hij).mono (hcross i hi) (hcross j hj)
  -- active labels after time x
  let Act : ℝ → Finset α := fun x => I.filter fun i => (V i ∩ Ioc x L).Nonempty
  -- the inductive claim
  have key : ∀ n : ℕ, ∀ x, 0 ≤ x → x ≤ L → (Act x).card ≤ n →
      δ x L ≤ ENNReal.ofReal ((L - x) - ∑ i ∈ I.filter (fun i => x ≤ c i), (d i - c i) +
        ∑ i ∈ Act x, ins i) ∧
      ∑ i ∈ I.filter (fun i => x ≤ c i), (d i - c i) ≤ L - x := by
    intro n
    induction n with
    | zero =>
      intro x hx hxL hcard
      have hempty : Act x = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      -- no crossing starts at or after x
      have hnone : I.filter (fun i => x ≤ c i) = ∅ := by
        apply Finset.filter_false_of_mem
        intro i hi hxc
        have : i ∈ Act x := Finset.mem_filter.mpr ⟨hi, d i, hcross i hi
          ⟨(hcd i hi).le, le_rfl⟩, lt_of_le_of_lt hxc (hcd i hi),
          (hVsub i hi (hcross i hi ⟨(hcd i hi).le, le_rfl⟩)).2⟩
        rw [hempty] at this
        exact absurd this (Finset.notMem_empty i)
      rw [hnone, hempty, Finset.sum_empty, Finset.sum_empty, sub_zero, add_zero]
      refine ⟨hgap x L hx hxL le_rfl ?_, by linarith⟩
      intro i hi τ hτ hτI
      have : i ∈ Act x := Finset.mem_filter.mpr ⟨hi, τ, hτ, hτI.1, hτI.2.le⟩
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty i)
    | succ n ih =>
      intro x hx hxL hcard
      rcases (Act x).eq_empty_or_nonempty with hempty | hne
      · exact ih x hx hxL (by rw [hempty]; exact Nat.zero_le _)
      -- first entrance times after x
      have hfirst : ∀ i ∈ Act x, ∃ t ∈ V i ∩ Icc x L, ∀ τ ∈ V i ∩ Icc x L, t ≤ τ := by
        intro i hi
        obtain ⟨hiI, hne'⟩ := Finset.mem_filter.mp hi
        have hcl : IsClosed (V i ∩ Icc x L) := (hVc i hiI).inter isClosed_Icc
        have hne2 : (V i ∩ Icc x L).Nonempty := by
          obtain ⟨τ, hτV, hτ⟩ := hne'
          exact ⟨τ, hτV, hτ.1.le, hτ.2⟩
        have hbdd : BddBelow (V i ∩ Icc x L) := ⟨x, fun τ hτ => hτ.2.1⟩
        exact ⟨sInf (V i ∩ Icc x L), hcl.csInf_mem hne2 hbdd, fun τ hτ => csInf_le hbdd hτ⟩
      choose tf htf hmin using hfirst
      obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image (Act x).attach
        (fun i => tf i.1 i.2) (Finset.attach_nonempty_iff.mpr hne)
      set i := i₀.1 with hidef
      have hiA : i ∈ Act x := i₀.2
      have hiI : i ∈ I := (Finset.mem_filter.mp hiA).1
      set t := tf i hiA with htdef
      have htV : t ∈ V i := (htf i hiA).1
      have htx : x ≤ t := (htf i hiA).2.1
      have htL : t ≤ L := (htf i hiA).2.2
      -- last visit of collector i
      have hViL : V i ⊆ Icc 0 L := hVsub i hiI
      have hbddA : BddAbove (V i) := ⟨L, fun τ hτ => (hViL hτ).2⟩
      have hVne : (V i).Nonempty := ⟨t, htV⟩
      set β := sSup (V i) with hβdef
      have hβV : β ∈ V i := (hVc i hiI).csSup_mem hVne hbddA
      have htβ : t ≤ β := le_csSup hbddA htV
      have hβL : β ≤ L := (hViL hβV).2
      have hβmax : ∀ τ ∈ V i, τ ≤ β := fun τ hτ => le_csSup hbddA hτ
      have hxβ : x < β := by
        obtain ⟨τ, hτV, hτ⟩ := (Finset.mem_filter.mp hiA).2
        exact lt_of_lt_of_le hτ.1 (hβmax τ hτV)
      -- the gap before t avoids all collectors
      have hgapxt : δ x t ≤ ENNReal.ofReal (t - x) := by
        apply hgap x t hx htx htL
        intro j hj τ hτ hτI
        have hjA : j ∈ Act x := Finset.mem_filter.mpr ⟨hj, τ, hτ, hτI.1,
          (hτI.2.trans_le htL).le⟩
        have h1 := hmin j hjA τ ⟨hτ, hτI.1.le, (hτI.2.trans_le htL).le⟩
        have h2 : tf i hiA ≤ tf j hjA := hi₀min ⟨j, hjA⟩ (Finset.mem_attach _ _)
        linarith [hτI.2]
      have hins_i := hins i hiI t htV β hβV htβ
      -- the induction at β
      have hActsub : Act β ⊆ (Act x).erase i := by
        intro j hj
        obtain ⟨hjI, τ, hτV, hτ⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hjI, τ, hτV, hxβ.trans hτ.1, hτ.2⟩⟩
        rintro rfl
        exact absurd (hβmax τ hτV) (not_le.mpr hτ.1)
      have hcardβ : (Act β).card ≤ n := by
        have := Finset.card_le_card hActsub
        rw [Finset.card_erase_of_mem hiA] at this
        omega
      obtain ⟨ihδ, ihsum⟩ := ih β (hx.trans hxβ.le) hβL hcardβ
      -- crossings starting in [x, β) lie in [t, β]
      have hmid : ∀ j ∈ I.filter (fun j => x ≤ c j ∧ c j < β), t ≤ c j ∧ d j ≤ β := by
        intro j hj
        obtain ⟨hjI, hxc, hcβ⟩ := Finset.mem_filter.mp hj
        have hjA : j ∈ Act x := Finset.mem_filter.mpr ⟨hjI, d j,
          hcross j hjI ⟨(hcd j hjI).le, le_rfl⟩, lt_of_le_of_lt hxc (hcd j hjI),
          (hVsub j hjI (hcross j hjI ⟨(hcd j hjI).le, le_rfl⟩)).2⟩
        have hcV : c j ∈ V j := hcross j hjI ⟨le_rfl, (hcd j hjI).le⟩
        have h1 := hmin j hjA (c j) ⟨hcV, hxc, (hcβ.trans_le hβL).le⟩
        have h2 : tf i hiA ≤ tf j hjA := hi₀min ⟨j, hjA⟩ (Finset.mem_attach _ _)
        refine ⟨by linarith, ?_⟩
        by_contra hdβ
        push Not at hdβ
        have hβj : β ∈ V j := hcross j hjI ⟨hcβ.le, hdβ.le⟩
        by_cases hji : j = i
        · have hdV : d j ∈ V i := hji ▸ hcross j hjI ⟨(hcd j hjI).le, le_rfl⟩
          exact absurd (hβmax _ hdV) (not_le.mpr hdβ)
        · exact Set.disjoint_left.mp (hVdisj j hjI i hiI hji) hβj hβV
      have hmidsum : ∑ j ∈ I.filter (fun j => x ≤ c j ∧ c j < β), (d j - c j) ≤ β - t :=
        sum_length_disjoint_Icc_le _ c d (fun j hj => (hcd j (Finset.mem_filter.mp hj).1).le)
          hmid (fun j hj k hk hjk => hcdisj j (Finset.mem_filter.mp hj).1 k
            (Finset.mem_filter.mp hk).1 hjk) htβ
      have hsplit : ∑ j ∈ I.filter (fun j => x ≤ c j), (d j - c j) =
          ∑ j ∈ I.filter (fun j => x ≤ c j ∧ c j < β), (d j - c j) +
            ∑ j ∈ I.filter (fun j => β ≤ c j), (d j - c j) := by
        rw [← Finset.sum_union]
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hj, hxc⟩
            by_cases hcβ : c j < β
            · exact Or.inl ⟨hj, hxc, hcβ⟩
            · exact Or.inr ⟨hj, not_lt.mp hcβ⟩
          · rintro (⟨hj, hxc, -⟩ | ⟨hj, hβc⟩)
            · exact ⟨hj, hxc⟩
            · exact ⟨hj, hxβ.le.trans hβc⟩
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact absurd (Finset.mem_filter.mp hj2).2 (not_le.mpr (Finset.mem_filter.mp hj1).2.2)
      have hinsplit : ∑ j ∈ Act β, ins j + ins i ≤ ∑ j ∈ Act x, ins j := by
        have h1 : ∑ j ∈ Act β, ins j ≤ ∑ j ∈ (Act x).erase i, ins j :=
          Finset.sum_le_sum_of_subset_of_nonneg hActsub fun j hj _ =>
            hins0 j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
        have h2 := Finset.add_sum_erase (Act x) ins hiA
        linarith
      have hins_nonneg : 0 ≤ ∑ j ∈ Act β, ins j :=
        Finset.sum_nonneg fun j hj => hins0 j (Finset.mem_filter.mp hj).1
      have hRβ : 0 ≤ (L - β) - ∑ j ∈ I.filter (fun j => β ≤ c j), (d j - c j) +
          ∑ j ∈ Act β, ins j := by linarith
      refine ⟨?_, by rw [hsplit]; linarith⟩
      calc δ x L ≤ δ x t + δ t L := htri x t L hx htx htL le_rfl
        _ ≤ δ x t + (δ t β + δ β L) :=
            add_le_add le_rfl (htri t β L (hx.trans htx) htβ hβL le_rfl)
        _ ≤ ENNReal.ofReal (t - x) + (ENNReal.ofReal (ins i) +
            ENNReal.ofReal ((L - β) - ∑ j ∈ I.filter (fun j => β ≤ c j), (d j - c j) +
              ∑ j ∈ Act β, ins j)) := add_le_add hgapxt (add_le_add hins_i ihδ)
        _ = ENNReal.ofReal ((t - x) + (ins i + ((L - β) -
              ∑ j ∈ I.filter (fun j => β ≤ c j), (d j - c j) + ∑ j ∈ Act β, ins j))) := by
            rw [← ENNReal.ofReal_add (hins0 i hiI) hRβ,
              ← ENNReal.ofReal_add (by linarith) (by linarith [hins0 i hiI])]
        _ ≤ ENNReal.ofReal ((L - x) - ∑ j ∈ I.filter (fun j => x ≤ c j), (d j - c j) +
              ∑ j ∈ Act x, ins j) := by
            apply ENNReal.ofReal_le_ofReal
            rw [hsplit]
            linarith
  obtain ⟨hδ, hsum⟩ := key (Act 0).card 0 le_rfl hL le_rfl
  have hall : I.filter (fun i => (0 : ℝ) ≤ c i) = I := by
    apply Finset.filter_true_of_mem
    intro i hi
    exact (hVsub i hi (hcross i hi ⟨le_rfl, (hcd i hi).le⟩)).1
  rw [hall] at hδ hsum
  refine hδ.trans (ENNReal.ofReal_le_ofReal ?_)
  have hinsle : ∑ i ∈ Act 0, ins i ≤ ∑ i ∈ I, (d i - c i) / 2 := by
    calc ∑ i ∈ Act 0, ins i ≤ ∑ i ∈ I, ins i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ => hins0 i hi
      _ ≤ ∑ i ∈ I, (d i - c i) / 2 :=
          Finset.sum_le_sum fun i hi => by linarith [hcharge i hi]
  rw [← Finset.sum_div] at hinsle
  linarith

/-- SV-18.17, (13.27) on the actual discounted metric: the chronological
replacement on the original unit-speed `D`-geodesic, with the discounted
weighted constrained distance `D[K]_{h-f_I}` (`weightedDistOn` with the
discount weight `w`). On gap pieces (no collector visit inside) the weight
is `≤ 1` (all signed profiles vanish outside the collectors); between two
contacts of collector `i` the certified route costs `ins i ≤ charge/2`
(Proposition 13.19's insertion guarantee). -/
theorem signed_insertion_drop {X α : Type*} [DecidableEq α] (D : ExtMetric X) (K : Set X)
    (w : X → ℝ) (P : ℝ → X) {L : ℝ} (hL : 0 ≤ L) (hP : D.IsCurve P 0 L)
    (hPK : MapsTo P (Icc 0 L) K)
    (hunit : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L))
    (I : Finset α) (V : α → Set ℝ) (hVc : ∀ i ∈ I, IsClosed (V i))
    (hVsub : ∀ i ∈ I, V i ⊆ Icc 0 L)
    (hVdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (V i) (V j))
    (hweight : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ i ∈ I, ∀ τ ∈ V i, τ ∉ Ioo x y) →
      ∀ τ ∈ Icc x y, w (P τ) ≤ 1)
    (ins : α → ℝ) (hins0 : ∀ i ∈ I, 0 ≤ ins i)
    (hins : ∀ i ∈ I, ∀ τ ∈ V i, ∀ τ' ∈ V i, τ ≤ τ' →
      D.weightedDistOn w K (P τ, P τ') ≤ ENNReal.ofReal (ins i))
    (c d : α → ℝ) (hcd : ∀ i ∈ I, c i < d i) (hcross : ∀ i ∈ I, Icc (c i) (d i) ⊆ V i)
    (hcharge : ∀ i ∈ I, 2 * ins i ≤ d i - c i) :
    D.weightedDistOn w K (P 0, P L) ≤ ENNReal.ofReal (L - (∑ i ∈ I, (d i - c i)) / 2) := by
  refine chronological_replacement I (fun x y => D.weightedDistOn w K (P x, P y)) hL ?_ V hVc
    hVsub hVdisj ?_ ins hins0 hins c d hcd hcross hcharge
  · intro x y z _ _ _ _
    exact HigherDimLQGMetric.weylDistOn_triangle (D.pt (P x)) (D.pt (P y)) (D.pt (P z))
  · intro x y hx hxy hyL hgapxy
    have hcurve : D.IsCurve P x y := ⟨hxy, hP.2.mono (Icc_subset_Icc hx hyL)⟩
    have hmaps : MapsTo P (Icc x y) K := hPK.mono_left (Icc_subset_Icc hx hyL)
    calc D.weightedDistOn w K (P x, P y) ≤ D.weightedLen w P x y :=
          D.weightedDistOn_le_weightedLen w K hcurve hmaps
      _ ≤ ENNReal.ofReal 1 * curveLength (D.pt ∘ P) x y :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            (fun τ hτ => hweight x y hx hxy hyL hgapxy τ hτ)
      _ = ENNReal.ofReal (y - x) := by
          rw [ENNReal.ofReal_one, one_mul,
            curveLength_of_hasUnitSpeedOn hunit ⟨hx, hxy.trans hyL⟩ ⟨hx.trans hxy, hyL⟩]

end PositiveQMetric

#print axioms PositiveQMetric.chronological_replacement
#print axioms PositiveQMetric.signed_insertion_drop
