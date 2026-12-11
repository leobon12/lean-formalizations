import PositiveQMetric.S21.B_13All
import PositiveQMetric.S21.B_16Target
import PositiveQMetric.S21.B_16Contract

/-!
# SV-21.13: the selector-free output event on metric data, lower-count side

Theorem 13.46, paper p. 96, text lines 5104–5106 (SV-21.13 of the blueprint): "Let `A_Z(h)` be the
necessary output event: (13.38), valid local contracts and bounds, visits to all supports, at
least `κ₂|Z|` active labels, and `D_{h−f_Z}[K](K₁,K₂) ≤ D_h[K](K₁,K₂) − g|Z|qS`."

`S21BOutputPred` is this event evaluated on the metric data of one field `G`:
`Dz = D_{G - f_Z}` (discounted competitor), `Ec = E_G` (canonical), `Df = D_G` (competitor), and the
endpoint sets. It is **selector-free**: the path conditions are required for every minimizing
unit-speed original path of `Dz` (see `B_13All.lean`, SIMPLER). Active labels are those satisfying
Proposition 13.42's literal active alternative `S20.ActiveWithOwnCharge` with the canonical metric
`Ec`, the label's own discount `exp(-ξ f_i)`, the own region `R i`, ratio `c₁`, threshold `b`, along
the path rescaled to `[0,1]` with its time measure (`s21BChrono`).

* `s21BChrono`, `s21BChrono_Icc`: the time measure of a unit-speed path rescaled to `[0,1]`;
* `s21B_active_transfer`: the active alternative at a Weyl-shifted canonical metric whose total
  weight is one on the region is the unweighted active alternative of the base metric;
* `s21BActiveSet`, `S21BOutputPred`;
* `s21B_outputPred_of_subset`: on the lower-count side (SV-21.13), the output of every input set
  satisfies the event at the base field, with `|Z| ≥ κk`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*}

/-- The time measure of a unit-speed path of duration `T`, rescaled to `[0,1]`. -/
def s21BChrono (T : ℝ) : Measure ℝ := ENNReal.ofReal T • volume.restrict (Icc (0 : ℝ) 1)

theorem s21BChrono_Icc {T : ℝ} (hT : 0 ≤ T) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) : s21BChrono T (Icc u v) = ENNReal.ofReal (T * (v - u)) := by
  rw [s21BChrono, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc hu hv), Real.volume_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul hT]

/-- **Transfer of the active alternative through a Weyl factor.** If `Ec = E.weighted w` and the
active alternative of `Ec` is evaluated with the weight `v`, where `v·w = 1` on the region `W`,
it is the unweighted active alternative of `E` on `W`. -/
theorem s21B_active_transfer (E : ExtMetric X) (w v : X → ℝ) (hw : Continuous (w ∘ E.val))
    (hv : Continuous (v ∘ E.val)) (hposw : ∀ x, 0 < w x) (hposv : ∀ x, 0 < v x)
    {W : Set X} (hone : ∀ x ∈ W, v x * w x = 1) {c b : ℝ} {P : ℝ → X} {μ : Measure ℝ}
    (hact : S20.ActiveWithOwnCharge (E.weighted w hw hposw) v W c b P μ) :
    S20.ActiveWithOwnCharge E (fun _ => 1) W c b P μ := by
  obtain ⟨a, t, ha, hat, ht, haW, htW, hmass, hshort, rest⟩ := hact
  refine ⟨a, t, ha, hat, ht, haW, htW, hmass, ?_, rest⟩
  have hv' : Continuous (v ∘ (E.weighted w hw hposw).val) :=
    hv.comp (E.continuous_from_weighted w hw hposw)
  have h1 : (E.weighted w hw hposw).weightedDistOn v W (P a, P t) =
      E.weightedDistOn (fun _ => 1) W (P a, P t) := by
    rw [← (E.weighted w hw hposw).internal_weighted v hv' hposv W ⟨P a, haW⟩ ⟨P t, htW⟩,
      E.weighted_comp w v hw hv hposw hposv,
      E.internal_weighted (fun z => v z * w z) (hv.mul hw) (fun z => mul_pos (hposv z) (hposw z)) W
        ⟨P a, haW⟩ ⟨P t, htW⟩]
    exact E.weightedDistOn_congr_weight W hone _
  rw [← h1]
  exact hshort

open Classical in
/-- The active labels of `Z` along a path `P` on `[0,T]`: Proposition 13.42's active alternative
with the canonical metric `Ec`, each label's own discount, its own region, ratio `c₁` and
threshold `b`, along `P` rescaled to `[0,1]` with the time measure. -/
def s21BActiveSet {ι : Type*} (Ec : ExtMetric X) (ξ c₁ b : ℝ) (f : ι → X → ℝ)
    (R : ι → Set X) (Z : Finset ι) (P : ℝ → X) (T : ℝ) : Finset ι :=
  Z.filter (fun i => S20.ActiveWithOwnCharge Ec (S20.discount ξ (f i)) (R i) c₁ b
    (fun t => P (T * t)) (s21BChrono T))

open Classical in
theorem s21BActiveSet_subset {ι : Type*} (Ec : ExtMetric X) (ξ c₁ b : ℝ) (f : ι → X → ℝ)
    (R : ι → Set X) (Z : Finset ι) (P : ℝ → X) (T : ℝ) :
    s21BActiveSet Ec ξ c₁ b f R Z P T ⊆ Z := Finset.filter_subset _ _

/-- **The selector-free output event of SV-21.13 on the metric data of one field.** -/
def S21BOutputPred [TopologicalSpace X] {ι : Type*} (Dz Ec Df : ExtMetric X)
    (K K₁ K₂ : Set X) (ξ C c₁ b g q S δ κ c qR Hr : ℝ) (f : ι → X → ℝ) (R : ι → Set X)
    (s : ι → ℝ) (Z : Finset ι) : Prop :=
  ENNReal.ofReal (C * (s21SetDist Df K K₁ K₂).toReal - δ * S) ≤ s21SetDist Ec K K₁ K₂ ∧
  (s21SetDist Dz K K₁ K₂).toReal ≤ (s21SetDist Df K K₁ K₂).toReal - g * Z.card * q * S ∧
  ∀ O : OriginalPath Dz, O.duration = (s21SetDist Dz K K₁ K₂).toReal →
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
    O.curve O.duration ∈ K₂ →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
    κ * Z.card ≤ (s21BActiveSet Ec ξ c₁ b f R Z O.curve O.duration).card ∧
    (∀ j ∈ Z, S21BRestorationAvail O Ec c qR Hr (s j) (R j) (s21BSupp f j))

variable [MetricSpace X]

/-- **SV-21.13, lower-count side.** Under the hypotheses of `s21B_output_of_subset_all` (with the
active classification `s21BActiveSet` at the base canonical metric, the Lemma 13.37 restoration
inputs for every label, and SV-21.11's fresh contacts for the inactive ones), every input set `I`
of at most `k` labels has an output `Z ⊆ I` with `|Z| ≥ κk` satisfying the output event at the
base field: `S21BOutputPred (D_{h-f_Z}) E_h D_h …`. -/
theorem s21B_outputPred_of_subset (D E : ExtMetric X) (hval : Continuous D.val) {C : ℝ}
    (hC : 0 < C) (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (hξ : 0 ≤ ξ) (f : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hw : ∀ J, Continuous (s21DiscountWeight ξ f J ∘ D.val))
    (DJ : Finset ι → LSCMetric X)
    (hDJ : ∀ J, (DJ J).toExtMetric =
      D.weighted (s21DiscountWeight ξ f J) (hw J) (fun _ => Real.exp_pos _))
    {K K₁ K₂ : Set X} (hK : IsCompact K) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ K) (hK₂K : K₂ ⊆ K) (hfin : s21DiscountedDist D ξ f K K₁ K₂ ∅ < ⊤)
    (I : Finset ι) {k : ℕ} (hIk : I.card ≤ k) (hk : 1 ≤ k)
    {g q S δ c qR Hr ε₀ c₁ b : ℝ}
    (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr) (hε₀0 : 0 ≤ ε₀) (hg : 0 < g)
    (hA : C * g ≤ 1 + (1 - qR) * Hr) (hε₀ : ε₀ < C * g / 16) (hq : 0 < q) (hS : 0 < S)
    (herror : δ / q ≤ C * g / 4)
    (hgainI : (s21DiscountedDist D ξ f K K₁ K₂ I).toReal ≤
      (s21SetDist D K K₁ K₂).toReal - g * k * q * S)
    (hposZ : ∀ Z ⊆ I, 0 < (s21DiscountedDist D ξ f K K₁ K₂ Z).toReal)
    (R : ι → Set X) (s : ι → ℝ) (hs : ∀ j ∈ I, 0 < s j) (hs2 : ∀ j ∈ I, s j ≤ 2 * q * S)
    (hRdisj : (↑I : Set ι).PairwiseDisjoint R) (hRK : ∀ j ∈ I, R j ⊆ K)
    (hSV19 : ∀ Z ⊆ I, ∀ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      ∀ j ∈ Z, S21BRestorationAvail O E c qR Hr (s j) (R j) (s21BSupp f j))
    (hSV2111 : ∀ Z ⊆ I, ∀ O : OriginalPath
        (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) → O.curve 0 ∈ K₁ →
      O.curve O.duration ∈ K₂ →
      ∀ j ∈ Z \ s21BActiveSet E ξ c₁ b f R Z O.curve O.duration,
        ∀ hy : HybridCurve O E, hy.Fresh (R j) →
          S21_11FreshContactsInput E hy.curve O.duration ε₀ (s j) (R j) (s21BSupp f j))
    (h1338 : ENNReal.ofReal (C * (s21SetDist D K K₁ K₂).toReal - δ * S) ≤
      s21SetDist E K K₁ K₂) :
    ∃ Z ⊆ I, C * g / (4 * (1 + (1 - qR) * Hr)) * k ≤ Z.card ∧
      S21BOutputPred (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _))
        E D K K₁ K₂ ξ C c₁ b g q S δ (C * g / (4 * (1 + (1 - qR) * Hr))) c qR Hr f R s Z := by
  obtain ⟨Z, hZI, hgainZ, hκk, -, hall⟩ := s21B_output_of_subset_all D E hval hC hCE hξ f hf hw
    DJ hDJ hK hK₁ hK₂ hK₁K hK₂K hfin I hIk hk hc hcC hqR hHr hε₀0 hg hA hε₀ hq hS herror hgainI
    hposZ R s hs hs2 hRdisj hRK (fun Z P T => s21BActiveSet E ξ c₁ b f R Z P T)
    (fun Z hZ O hOK hO0 hOT => ⟨s21BActiveSet_subset _ _ _ _ _ _ _ _ _,
      fun j hj => hSV19 Z hZ O hOK hO0 hOT j (s21BActiveSet_subset _ _ _ _ _ _ _ _ _ hj),
      hSV2111 Z hZ O hOK hO0 hOT⟩) h1338
  have hset : s21SetDist (D.weighted (s21DiscountWeight ξ f Z) (hw Z) (fun _ => Real.exp_pos _))
      K K₁ K₂ = s21DiscountedDist D ξ f K K₁ K₂ Z :=
    s21B_setDist_weighted D _ (hw Z) (fun _ => Real.exp_pos _) hK₁K hK₂K
  have hZk : (Z.card : ℝ) ≤ k := by exact_mod_cast (Finset.card_le_card hZI).trans hIk
  refine ⟨Z, hZI, hκk, h1338, ?_, ?_⟩
  · rw [hset]
    refine hgainZ.trans ?_
    have : g * Z.card * q * S ≤ g * k * q * S := by
      have hgqS : 0 ≤ g * q * S := by positivity
      nlinarith
    linarith
  · intro O hdur hOK hO0 hOT
    rw [hset] at hdur
    obtain ⟨hvis, hact⟩ := hall O hdur hOK hO0 hOT
    exact ⟨hvis, hact, hSV19 Z hZI O hOK hO0 hOT⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21BChrono_Icc
#print axioms PositiveQMetric.s21B_active_transfer
#print axioms PositiveQMetric.s21B_outputPred_of_subset
