import PositiveQMetric.S21.B_16Active
import PositiveQMetric.S20.B_Inputs

/-!
# SV-21.16: shortcut and charge data from the active contract of Proposition 13.42

Theorem 13.46, paper p. 97, text lines 5110–5118 (SV-21.16 of the blueprint, first two
paragraphs): "Active intervals need not remain inside their working regions. Their shortcut images
do, and each interval contains an own-region charge of length at least `bqS` by Proposition 13.42.
Charges at distinct labels are disjoint." and "The active contract at the shifted field gives a
shortcut whose original shifted canonical length is below `c₁` times the common path interval
length. Since `f_Z ≥ 0`, canonical Weyl monotonicity gives `E_h ≤ E_{h+f_Z}`."

Proposition 13.42's active alternative is S20's literal predicate `S20.ActiveWithOwnCharge E w W c b
P μ` on the path `P` on `[0,1]` with chronological measure `μ`. Along the common selected `D_h`
path `O` (unit speed on `[0,T]`), rescaled to `P t = O(T t)` with `μ [a,b] = T (b - a)`, and at the
shifted field (`E_{h+f_Z}` = `E_h` weighted by `w = exp(ξ f_Z) ≥ 1`), it yields exactly the data
consumed by `s21B_active_universe_card_le_of_surgery`:

* `s21B_curve_of_weightedDistOn_lt`: an actual curve below a weighted constrained distance;
* `s21B_reparam_curve`: affine reparametrization of a curve on `[0,1]` to `[a,b]`;
* `s21B_shortcut_of_active`: the active interval `[a', b'] ⊆ [0,T]` with its own-region charge
  `[u', v']` (`O([u',v']) ⊆ W`, length `> b`), and an `E_h` shortcut on `[a',b']` from `O a'` to
  `O b'` inside `W`, Euclidean continuous, of `E_h`-length `≤ c (b' - a')`;
* `s21B_charges_disjoint`: charges mapped into disjoint working regions are disjoint.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X : Type*}

/-- A curve on `[0,1]` below a weighted constrained distance. -/
theorem s21B_curve_of_weightedDistOn_lt (E : ExtMetric X) (w : X → ℝ) (W : Set X) {x y : X}
    {B : ℝ≥0∞} (hlt : E.weightedDistOn w W (x, y) < B) :
    ∃ γ : ℝ → X, E.IsCurve γ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) W ∧
      E.weightedLen w γ 0 1 < B := by
  unfold ExtMetric.weightedDistOn HigherDimLQGMetric.weylDistOn at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨P, hc, h0, h1, hS, hlen⟩ := hlt
  refine ⟨E.val ∘ P, ⟨zero_le_one, hc⟩, ?_, ?_, ?_, hlen⟩
  · change E.val (P 0) = x; rw [h0]; rfl
  · change E.val (P 1) = y; rw [h1]; rfl
  · intro t ht
    obtain ⟨z, hz, hzP⟩ := hS ht
    change E.val (P t) ∈ W
    rw [← hzP]; exact hz

/-- Affine reparametrization of a curve on `[0,1]` onto `[a,b]`. -/
theorem s21B_reparam_curve [TopologicalSpace X] (E : ExtMetric X) (hval : Continuous E.val)
    (γ : ℝ → X) (hγ : E.IsCurve γ 0 1) {a b : ℝ} (hab : a < b) {W : Set X}
    (hW : MapsTo γ (Icc 0 1) W) :
    let γ' : ℝ → X := fun s => γ ((s - a) / (b - a))
    E.IsCurve γ' a b ∧ ContinuousOn γ' (Icc a b) ∧ γ' a = γ 0 ∧ γ' b = γ 1 ∧
      MapsTo γ' (Icc a b) W ∧ E.len γ' a b = E.len γ 0 1 := by
  intro γ'
  have hd : 0 < b - a := sub_pos.mpr hab
  have hmaps : MapsTo (fun s : ℝ => (s - a) / (b - a)) (Icc a b) (Icc 0 1) := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).mpr (by linarith [hs.2])⟩
  have hφc : ContinuousOn (fun s : ℝ => (s - a) / (b - a)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).div_const _
  have hcE : ContinuousOn (E.pt ∘ γ') (Icc a b) := hγ.2.comp hφc hmaps
  refine ⟨⟨hab.le, hcE⟩, (hval.comp_continuousOn hγ.2).comp hφc hmaps, ?_, ?_,
    fun s hs => hW (hmaps hs), ?_⟩
  · simp [γ']
  · simp [γ', div_self hd.ne']
  · have hmono : MonotoneOn (fun s : ℝ => (s - a) / (b - a)) (Icc a b) :=
      fun x _ y _ hxy => div_le_div_of_nonneg_right (by linarith) hd.le
    have hrep := curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ γ)
      (φ := fun s : ℝ => (s - a) / (b - a)) hab.le hφc hmono
    change curveLength ((E.pt ∘ γ) ∘ fun s => (s - a) / (b - a)) a b = curveLength (E.pt ∘ γ) 0 1
    rw [hrep]
    simp [div_self hd.ne']

/-- **13.42's active contract → SV-21.16's shortcut and charge.** -/
theorem s21B_shortcut_of_active [TopologicalSpace X] (E : ExtMetric X) (hval : Continuous E.val)
    (w : X → ℝ) (hw1 : ∀ x, 1 ≤ w x) (W : Set X) {c b T : ℝ} (hc : 0 ≤ c) (hT : 0 < T)
    (Oc : ℝ → X) (μ : Measure ℝ)
    (hμ : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → μ (Icc u v) = ENNReal.ofReal (T * (v - u)))
    (hact : S20.ActiveWithOwnCharge E w W c b (fun t => Oc (T * t)) μ) :
    ∃ a' b' u' v' : ℝ, 0 ≤ a' ∧ a' < b' ∧ b' ≤ T ∧ a' ≤ u' ∧ u' ≤ v' ∧ v' ≤ b' ∧
      MapsTo Oc (Icc u' v') W ∧ ENNReal.ofReal b < volume (Icc u' v') ∧
      ∃ γ : ℝ → X, E.IsCurve γ a' b' ∧ ContinuousOn γ (Icc a' b') ∧ γ a' = Oc a' ∧
        γ b' = Oc b' ∧ MapsTo γ (Icc a' b') W ∧
        E.len γ a' b' ≤ ENNReal.ofReal (c * (b' - a')) := by
  obtain ⟨a, t, ha, hat, ht, haW, htW, -, hshort, u, v, hau, huv, hvt, hmaps, hmass⟩ := hact
  have hμat := hμ a t ha hat.le ht
  rw [hμat, ← ENNReal.ofReal_mul hc] at hshort
  obtain ⟨γ₀, hγ₀, h0, h1, hW, hlen⟩ := s21B_curve_of_weightedDistOn_lt E w W hshort
  have hlenE : E.len γ₀ 0 1 ≤ ENNReal.ofReal (c * (T * (t - a))) :=
    ((s21B_len_le_weightedLen E w γ₀ zero_le_one fun s _ => hw1 _).trans hlen.le)
  have hTa : T * a < T * t := mul_lt_mul_of_pos_left hat hT
  obtain ⟨hcur, hcont, hγa, hγb, hmapsγ, hlenγ⟩ :=
    s21B_reparam_curve E hval γ₀ hγ₀ hTa hW
  refine ⟨T * a, T * t, T * u, T * v, mul_nonneg hT.le ha, hTa, ?_,
    mul_le_mul_of_nonneg_left hau hT.le, mul_le_mul_of_nonneg_left huv hT.le,
    mul_le_mul_of_nonneg_left hvt hT.le, ?_, ?_, _, hcur, hcont, ?_, ?_, hmapsγ, ?_⟩
  · calc T * t ≤ T * 1 := mul_le_mul_of_nonneg_left ht hT.le
      _ = T := mul_one T
  · intro s hs
    have hs' : s / T ∈ Icc u v := ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]),
      (div_le_iff₀ hT).mpr (by linarith [hs.2])⟩
    have := hmaps hs'
    simp only at this
    rwa [mul_div_cancel₀ s hT.ne'] at this
  · rw [Real.volume_Icc]
    rw [hμ u v (ha.trans hau) huv (hvt.trans ht)] at hmass
    convert hmass using 2
    ring
  · rw [sub_self, zero_div]; exact h0
  · rw [div_self (sub_pos.mpr hTa).ne']; exact h1
  · rw [hlenγ]
    refine hlenE.trans (le_of_eq ?_)
    congr 1
    ring

/-- Charges whose images lie in pairwise disjoint working regions are pairwise disjoint. -/
theorem s21B_charges_disjoint {ι : Type*} (F : Finset ι) (Oc : ℝ → X) (H : ι → Set ℝ)
    (R : ι → Set X) (hRdisj : (↑F : Set ι).PairwiseDisjoint R)
    (hmaps : ∀ i ∈ F, MapsTo Oc (H i) (R i)) :
    (↑F : Set ι).PairwiseDisjoint H := by
  intro i hi j hj hij
  refine Set.disjoint_left.mpr fun t hti htj => ?_
  exact Set.disjoint_left.mp (hRdisj hi hj hij) (hmaps i hi hti) (hmaps j hj htj)

/-- **SV-21.16 from the literal active contracts.** Every label `i ∈ act \ Z₀` is active (13.42,
`S20.ActiveWithOwnCharge` with threshold `b₀ q S` and ratio `c₁`) along the common selected path
`O` rescaled to `[0,1]` (chronological measure `μ [u,v] = T (v - u)`), at a shifted field whose
canonical metric is `E` weighted by some `w i ≥ 1`. With the target restoration inputs (SV-19.19)
and the target lower bound, `|act| ≤ (1 + 5(2A∗+1)/((C - c₁) b₀)) k`. -/
theorem s21B_active_universe_card_le_of_contracts {D : ExtMetric X} [TopologicalSpace X]
    (O : S19.OriginalPath D) (E : ExtMetric X) (hval : Continuous E.val)
    (K K₁ K₂ : Set X) {C c₁ c qR Hr b₀ q S δ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1) (hT : 0 < O.duration)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K)
    (hO₁ : O.curve 0 ∈ K₁) (hO₂ : O.curve O.duration ∈ K₂)
    {ι : Type*} [DecidableEq ι] (act Z₀ : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hZ₀ : Z₀.card ≤ k)
    (R supp : ι → Set X) (s : ι → ℝ) (μ : Measure ℝ)
    (hμ : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → μ (Icc u v) = ENNReal.ofReal (O.duration * (v - u)))
    (wsh : ι → X → ℝ) (hwsh : ∀ i x, 1 ≤ wsh i x)
    (hactive : ∀ i ∈ act \ Z₀, S20.ActiveWithOwnCharge E (wsh i) (R i) c₁ (b₀ * q * S)
      (fun t => O.curve (O.duration * t)) μ)
    (hRdisj : (↑(act ∪ Z₀) : Set ι).PairwiseDisjoint R)
    (hRK : ∀ i ∈ act ∪ Z₀, R i ⊆ K)
    (hs : ∀ j ∈ Z₀, 0 < s j) (hs2 : ∀ j ∈ Z₀, s j ≤ 2 * q * S)
    (hsupp : ∀ j ∈ Z₀, supp j ⊆ R j)
    (hinput : ∀ j ∈ Z₀, S21BRestorationAvail O E c qR Hr (s j) (R j) (supp j))
    (w : X → ℝ) (hw : ∀ x, (∀ j ∈ Z₀, x ∉ supp j) → w x = 1)
    (hlower : ENNReal.ofReal (C * O.duration - δ * S) ≤
      ⨅ x ∈ K₁, ⨅ y ∈ K₂, E.weightedDistOn w K (x, y)) :
    (act.card : ℝ) ≤ (1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k := by
  classical
  have hex : ∀ i, ∃ a' b' u' v' : ℝ, ∃ γ : ℝ → X, i ∈ act \ Z₀ →
      0 ≤ a' ∧ a' < b' ∧ b' ≤ O.duration ∧ a' ≤ u' ∧ u' ≤ v' ∧ v' ≤ b' ∧
      MapsTo O.curve (Icc u' v') (R i) ∧ ENNReal.ofReal (b₀ * q * S) < volume (Icc u' v') ∧
      E.IsCurve γ a' b' ∧ ContinuousOn γ (Icc a' b') ∧ γ a' = O.curve a' ∧
      γ b' = O.curve b' ∧ MapsTo γ (Icc a' b') (R i) ∧
      E.len γ a' b' ≤ ENNReal.ofReal (c₁ * (b' - a')) := by
    intro i
    by_cases hi : i ∈ act \ Z₀
    · obtain ⟨a', b', u', v', h1, h2, h3, h4, h5, h6, h7, h8, γ, h9, h10, h11, h12, h13, h14⟩ :=
        s21B_shortcut_of_active E hval (wsh i) (hwsh i) (R i) hc₁ hT O.curve μ hμ (hactive i hi)
      exact ⟨a', b', u', v', γ, fun _ =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩
    · exact ⟨0, 0, 0, 0, fun _ => O.curve 0, fun h => absurd h hi⟩
  choose a b u v γ hprop using hex
  have hactU : ∀ i ∈ act \ Z₀, i ∈ act ∪ Z₀ :=
    fun i hi => Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1
  refine s21B_active_universe_card_le_of_surgery O E K K₁ K₂ hc₁ hc₁C hc hcC hqR hHr hb₀ hq hS
    herror hCE hOK hO₁ hO₂ act Z₀ k hk hZ₀ a b (fun i => Icc (u i) (v i)) γ R supp s
    (fun i hi => ⟨(hprop i hi).1, (hprop i hi).2.1.le, (hprop i hi).2.2.1⟩)
    (fun i _ => measurableSet_Icc)
    (fun i hi => Icc_subset_Icc (hprop i hi).2.2.2.1 (hprop i hi).2.2.2.2.2.1)
    (s21B_charges_disjoint (act \ Z₀) O.curve (fun i => Icc (u i) (v i)) R
      (hRdisj.subset (by
        intro i hi
        exact Finset.mem_coe.mpr (hactU i (Finset.mem_coe.mp hi))))
      (fun i hi => (hprop i hi).2.2.2.2.2.2.1))
    (fun i hi => (hprop i hi).2.2.2.2.2.2.2.1.le)
    (fun i hi => ⟨(hprop i hi).2.2.2.2.2.2.2.2.1, (hprop i hi).2.2.2.2.2.2.2.2.2.1⟩)
    (fun i hi => ⟨(hprop i hi).2.2.2.2.2.2.2.2.2.2.1, (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun i hi => (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun i hi => (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.2.2)
    hRdisj hRK hs hs2 hsupp hinput w hw hlower

end PositiveQMetric

#print axioms PositiveQMetric.s21B_curve_of_weightedDistOn_lt
#print axioms PositiveQMetric.s21B_reparam_curve
#print axioms PositiveQMetric.s21B_shortcut_of_active
#print axioms PositiveQMetric.s21B_charges_disjoint
#print axioms PositiveQMetric.s21B_active_universe_card_le_of_contracts
