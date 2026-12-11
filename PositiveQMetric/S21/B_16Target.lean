import PositiveQMetric.S21.B_16Count
import PositiveQMetric.S21.B_12Ledger

/-!
# SV-21.16 in the target field's canonical metric

Theorem 13.46, paper p. 97, text lines 5116–5124 (SV-21.16 of the blueprint, third paragraph):
"Compare to the target field `H₀ = h + f_{Z₀}`. The inserted images are outside its supports, so
their canonical cost remains the original `E_h` cost. Restore target discounts on this hybrid using
13.37 […]".

`B_16Ledger.lean` runs the surgery in the base canonical metric `E_h` and reads the target cost
through a weight. Here the whole surgery runs in **the target field's canonical metric** `E` (any
extended metric): the shortcut costs are bounded in `E` (their images avoid the target supports, so
this is their `E_h` cost), the SV-19.19 restoration inputs are those of the target field, and the
upper comparison `E ≤ C × (original time)` is required only on retained original pieces that avoid
every target support (`hpiece`) — exactly as in SV-21.12. The final hybrid avoids the target
supports, so this suffices. This is the form in which the shifted output event of the target
supplies its inputs.

* `s21B_active_surgery_cost_target`: `E[K](K₁,K₂) ≤ C T - (C - c₁) Σ_L (b - a) + Σ_Z A∗ s_j`;
* `s21B_active_universe_card_le_target`: the active-universe bound from it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19 S19.HybridCurve

variable {X : Type*} [TopologicalSpace X] {D : ExtMetric X}

/-- **SV-21.16 surgery in the target canonical metric.** -/
theorem s21B_active_surgery_cost_target (O : OriginalPath D) (E : ExtMetric X) (K K₁ K₂ : Set X)
    {C c₁ c q H : ℝ} (hC : 0 ≤ C) (hc₁ : 0 ≤ c₁) (hc : 0 < c) (hcC : c < C) (hq : q < 1)
    (hH : 0 ≤ H)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} (a b : ι → ℝ) (γ : ι → ℝ → X) (W : ι → Set X) (L : List ι)
    (hint : ∀ i ∈ L, 0 ≤ a i ∧ a i < b i ∧ b i ≤ O.duration)
    (hcurve : ∀ i ∈ L, E.IsCurve (γ i) (a i) (b i) ∧ ContinuousOn (γ i) (Icc (a i) (b i)))
    (hmatch : ∀ i ∈ L, γ i (a i) = O.curve (a i) ∧ γ i (b i) = O.curve (b i))
    (hinside : ∀ i ∈ L, MapsTo (γ i) (Icc (a i) (b i)) (W i))
    (hcost : ∀ i ∈ L, E.len (γ i) (a i) (b i) ≤ ENNReal.ofReal (c₁ * (b i - a i)))
    (hdisjI : L.Pairwise (fun i j => b i ≤ a j ∨ b j ≤ a i))
    (hdisjW : L.Pairwise (fun i j => Disjoint (W i) (W j)))
    (hWK : ∀ i ∈ L, W i ⊆ K)
    {κ : Type*} (U supp : κ → Set X) (s : κ → ℝ) (Z : List κ)
    (hs : ∀ j ∈ Z, 0 < s j)
    (hdisjU : Z.Pairwise (fun i j => Disjoint (U i) (U j)))
    (hWU : ∀ i ∈ L, ∀ j ∈ Z, Disjoint (W i) (U j)) (hUK : ∀ j ∈ Z, U j ⊆ K)
    (hinput : ∀ j ∈ Z, S21BRestorationAvail O E c q H (s j) (U j) (supp j))
    (hpiece : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z, O.curve t ∉ supp j) →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u))) :
    s21SetDist E K K₁ K₂ ≤
      ENNReal.ofReal (C * O.duration - (C - c₁) * (L.map (fun i => b i - a i)).sum +
        (Z.map (fun j => (1 + (1 - q) * H) * s j)).sum) := by
  obtain ⟨hy1, hled1, hdel1, hreg1, h01, hT1, hpt1⟩ :=
    s21B_shortcut_phase O E C hc₁ a b γ W L hint hcurve hmatch hinside hcost hdisjI hdisjW
  have hfresh0 : ∀ j ∈ Z, hy1.Fresh (U j) := by
    intro j hj p hp
    obtain ⟨i, hi, hpi⟩ := hreg1 p hp
    rw [hpi]
    exact hWU i hi j hj
  obtain ⟨hy2, hled2, -, havoid, -, h02, hT2, hpt2⟩ :=
    s21B_restoration_phase O E C U supp (fun j => (1 + (1 - q) * H) * s j) Z hdisjU hy1 hfresh0
      h01 hT1
      (fun j hj hy hf hy0 hyT =>
        s21B_restored_of_avail hy hf hy0 hyT hc hcC hq hH (hs j hj) (hinput j hj))
  have horig : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      Icc u v ⊆ retainedTimes 0 O.duration hy2.original_deleted →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)) :=
    fun u v hu huv hv hsub => hpiece u v hu huv hv fun t ht j hj => havoid j hj t (hsub ht)
  have hcurve2 := s21B_hybrid_isCurve hy2 hC horig
  have hlen2 := s21B_hybrid_len_le_ledger hy2 hC horig
  have hK : MapsTo hy2.curve (Icc 0 O.duration) K := by
    intro t ht
    rcases hpt2 t with he | ⟨j, hj, hjU⟩
    · rw [he]
      rcases hpt1 t with he1 | ⟨i, hi, hiW⟩
      · rw [he1]; exact hOK t ht
      · exact hWK i hi hiW
    · exact hUK j hj hjU
  have h0 : hy2.curve 0 ∈ K₁ := by rw [h02, h01]; exact hO₁
  have hT : hy2.curve O.duration ∈ K₂ := by rw [hT2, hT1]; exact hO₂
  calc s21SetDist E K K₁ K₂
      ≤ internalEDist (E.pt '' K) (E.pt (hy2.curve 0)) (E.pt (hy2.curve O.duration)) :=
        (iInf₂_le _ h0).trans (iInf₂_le _ hT)
    _ ≤ E.len hy2.curve 0 O.duration :=
        internalEDist_le_curveLength hcurve2.1 hcurve2.2 fun t ht => ⟨hy2.curve t, hK ht, rfl⟩
    _ ≤ ENNReal.ofReal (hy2.ledger C) := hlen2
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **SV-21.16, active-universe bound in the target canonical metric.** As
`s21B_active_universe_card_le_of_surgery`, with the surgery run in the target field's canonical
metric `E`: shortcut costs, restoration inputs and the target lower bound
`C L_h - δS ≤ E[K](K₁,K₂)` all refer to `E`, and `E ≤ C × time` is needed only on retained
original pieces avoiding the target supports. -/
theorem s21B_active_universe_card_le_target (O : OriginalPath D) (E : ExtMetric X)
    (K K₁ K₂ : Set X) {C c₁ c qR Hr b₀ q S δ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} [DecidableEq ι] (act Z₀ : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hZ₀ : Z₀.card ≤ k)
    (a b : ι → ℝ) (Hc : ι → Set ℝ) (γ : ι → ℝ → X) (R supp : ι → Set X) (s : ι → ℝ)
    (hinside : ∀ i ∈ act \ Z₀, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ O.duration)
    (hHm : ∀ i ∈ act \ Z₀, MeasurableSet (Hc i))
    (hHJ : ∀ i ∈ act \ Z₀, Hc i ⊆ Icc (a i) (b i))
    (hdisjH : (↑(act \ Z₀) : Set ι).PairwiseDisjoint Hc)
    (hcharge : ∀ i ∈ act \ Z₀, ENNReal.ofReal (b₀ * q * S) ≤ volume (Hc i))
    (hcurve : ∀ i ∈ act \ Z₀, E.IsCurve (γ i) (a i) (b i) ∧
      ContinuousOn (γ i) (Icc (a i) (b i)))
    (hmatch : ∀ i ∈ act \ Z₀, γ i (a i) = O.curve (a i) ∧ γ i (b i) = O.curve (b i))
    (hshort : ∀ i ∈ act \ Z₀, MapsTo (γ i) (Icc (a i) (b i)) (R i))
    (hcost : ∀ i ∈ act \ Z₀, E.len (γ i) (a i) (b i) ≤ ENNReal.ofReal (c₁ * (b i - a i)))
    (hRdisj : (↑(act ∪ Z₀) : Set ι).PairwiseDisjoint R)
    (hRK : ∀ i ∈ act ∪ Z₀, R i ⊆ K)
    (hs : ∀ j ∈ Z₀, 0 < s j) (hs2 : ∀ j ∈ Z₀, s j ≤ 2 * q * S)
    (hinput : ∀ j ∈ Z₀, S21BRestorationAvail O E c qR Hr (s j) (R j) (supp j))
    (hpiece : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z₀, O.curve t ∉ supp j) →
      E.len O.curve u v ≤ ENNReal.ofReal ((C) * (v - u)))
    (hlower : ENNReal.ofReal (C * O.duration - δ * S) ≤ s21SetDist E K K₁ K₂) :
    (act.card : ℝ) ≤ (1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k := by
  classical
  set A : ℝ := 1 + (1 - qR) * Hr with hA_def
  have hA : 0 ≤ A := by
    have : 0 ≤ (1 - qR) * Hr := mul_nonneg (by linarith) hHr
    linarith
  have hC : 0 ≤ C := hc₁.trans hc₁C.le
  have hT : 0 ≤ O.duration := O.duration_nonneg
  have hlt : ∀ i ∈ act \ Z₀, a i < b i := by
    intro i hi
    by_contra hle
    push Not at hle
    have hvol : volume (Hc i) = 0 := by
      apply measure_mono_null (hHJ i hi)
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    have := hcharge i hi
    rw [hvol, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    have : 0 < b₀ * q * S := by positivity
    linarith
  have hmemZ : ∀ j ∈ Z₀.toList, j ∈ Z₀ := fun j hj => Finset.mem_toList.mp hj
  have hRdisj' : ∀ i ∈ act ∪ Z₀, ∀ j ∈ act ∪ Z₀, i ≠ j → Disjoint (R i) (R j) :=
    fun i hi j hj hij => hRdisj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
  have hactU : ∀ i ∈ act \ Z₀, i ∈ act ∪ Z₀ :=
    fun i hi => Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1
  have hZU : ∀ j ∈ Z₀, j ∈ act ∪ Z₀ := fun j hj => Finset.mem_union_right _ hj
  have hZdisj : Z₀.toList.Pairwise (fun i j => Disjoint (R i) (R j)) :=
    (Finset.nodup_toList Z₀).pairwise_of_forall_ne fun i hi j hj hij =>
      hRdisj' i (hZU i (hmemZ i hi)) j (hZU j (hmemZ j hj)) hij
  have hpiece' : ∀ u v, 0 ≤ u → u ≤ v → v ≤ O.duration →
      (∀ t ∈ Icc u v, ∀ j ∈ Z₀.toList, O.curve t ∉ supp j) →
      E.len O.curve u v ≤ ENNReal.ofReal (C * (v - u)) :=
    fun u v hu huv hv h => hpiece u v hu huv hv fun t ht j hj =>
      h t ht j (Finset.mem_toList.mpr hj)
  have hcostE : ∀ G ⊆ act \ Z₀, (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      s21SetDist E K K₁ K₂ ≤ ENNReal.ofReal (C * O.duration -
        (C - c₁) * ∑ i ∈ G, (b i - a i) + ∑ j ∈ Z₀, A * s j) := by
    intro G hG hGdisj
    have hmemG : ∀ i ∈ G.toList, i ∈ act \ Z₀ := fun i hi => hG (Finset.mem_toList.mp hi)
    have h := s21B_active_surgery_cost_target O E K K₁ K₂ hC hc₁ hc hcC hqR hHr hOK hO₁ hO₂
      a b γ R G.toList
      (fun i hi => ⟨(hinside i (hmemG i hi)).1, hlt i (hmemG i hi), (hinside i (hmemG i hi)).2.2⟩)
      (fun i hi => hcurve i (hmemG i hi)) (fun i hi => hmatch i (hmemG i hi))
      (fun i hi => hshort i (hmemG i hi)) (fun i hi => hcost i (hmemG i hi))
      ((Finset.nodup_toList G).pairwise_of_forall_ne fun i hi j hj hij =>
        hGdisj i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij)
      ((Finset.nodup_toList G).pairwise_of_forall_ne fun i hi j hj hij =>
        hRdisj' i (hactU i (hmemG i hi)) j (hactU j (hmemG j hj)) hij)
      (fun i hi => hRK i (hactU i (hmemG i hi)))
      R supp s Z₀.toList (fun j hj => hs j (hmemZ j hj)) hZdisj
      (fun i hi j hj => hRdisj' i (hactU i (hmemG i hi)) j (hZU j (hmemZ j hj)) (by
        rintro rfl
        exact (Finset.mem_sdiff.mp (hmemG i hi)).2 (hmemZ i hj)))
      (fun j hj => hRK j (hZU j (hmemZ j hj)))
      (fun j hj => hinput j (hmemZ j hj)) hpiece'
    rwa [Finset.sum_map_toList, Finset.sum_map_toList] at h
  have hZsum : ∑ j ∈ Z₀, A * s j ≤ 2 * A * k * q * S := by
    calc ∑ j ∈ Z₀, A * s j ≤ ∑ _j ∈ Z₀, A * (2 * q * S) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hs2 j hj) hA
      _ = Z₀.card * (A * (2 * q * S)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (A * (2 * q * S)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hZ₀)
          positivity
      _ = 2 * A * k * q * S := by ring
  have hledger : ∀ G ⊆ act \ Z₀,
      (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        (s21SetDist E K K₁ K₂).toReal ≤ C * O.duration - (C - c₁) * ∑ i ∈ G, (b i - a i) +
          2 * A * k * q * S := by
    intro G hG hGdisj
    have hsumT : ∑ i ∈ G, (b i - a i) ≤ O.duration := by
      apply sum_length_disjoint_Ioo_le G a b (fun i hi => (hinside i (hG hi)).2.1)
        (fun i hi => ⟨(hinside i (hG hi)).1, (hinside i (hG hi)).2.2⟩) _ hT
      intro i hi j hj hij
      rcases hGdisj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij with h | h
      · exact Set.disjoint_left.mpr fun x hx hx' => absurd (hx.2.trans (h.trans_lt hx'.1))
          (lt_irrefl x)
      · exact Set.disjoint_left.mpr fun x hx hx' => absurd (hx'.2.trans (h.trans_lt hx.1))
          (lt_irrefl x)
    have hnonneg : 0 ≤ C * O.duration - (C - c₁) * ∑ i ∈ G, (b i - a i) +
        2 * A * k * q * S := by
      have h1 : (C - c₁) * ∑ i ∈ G, (b i - a i) ≤ (C - c₁) * O.duration :=
        mul_le_mul_of_nonneg_left hsumT (by linarith)
      have h2 : 0 ≤ 2 * A * k * q * S := by positivity
      nlinarith
    apply ENNReal.toReal_le_of_le_ofReal hnonneg
    refine (hcostE G hG hGdisj).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  have hfin : s21SetDist E K K₁ K₂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcostE ∅ (Finset.empty_subset _) (by simp))
  have hlowR : C * O.duration - δ * S ≤ (s21SetDist E K K₁ K₂).toReal := by
    have := ENNReal.toReal_mono hfin hlower
    exact (le_max_left _ _).trans (by rwa [ENNReal.toReal_ofReal'] at this)
  exact s21_active_universe_card_le act Z₀ k hk hZ₀ a b Hc hc₁C hb₀ hA hq hS herror
    hinside hHm hHJ hdisjH hcharge hledger hlowR

end PositiveQMetric

#print axioms PositiveQMetric.s21B_active_surgery_cost_target
#print axioms PositiveQMetric.s21B_active_universe_card_le_target
