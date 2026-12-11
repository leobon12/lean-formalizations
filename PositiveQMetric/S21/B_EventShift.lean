import PositiveQMetric.S21.B_EventPred

/-!
# SV-21.14/16: the shifted output events on one common path

Theorem 13.46, paper p. 97, text lines 5108–5124 (SV-21.14 and SV-21.16 of the blueprint). For one
target field `h`, the shifted event `B_Z(h) = A_Z(h + f_Z)` is the output event
`S21BOutputPred` at the field `h + f_Z`, whose discounted competitor is `D_{(h+f_Z)-f_Z} = D_h`,
whose canonical metric is `E_h` weighted by `exp(ξ f_Z)` (Definition 1.1(iii)), and whose endpoint
sets are those of `h` (SV-21.14, forward prover's `ShiftInvariance.lean`). These identities are
the hypotheses `hEZ` and the common `Dh`, `K₁`, `K₂` below.

Because the event is selector-free, all shifted outputs apply to **one** fixed minimizing
unit-speed original path `O` of the common `D_h` problem (SIMPLER; no selector, SV-21.14's selector
identity is not needed). Then:

* `s21B_active_universe_card_le_of_preds`: the active universe (labels active in some shifted
  output, along `O`) has at most `A_act k` labels — the active alternative of 13.42 at the shifted
  canonical metric is transferred to `E_h` on the label's own region (`s21B_active_transfer`),
  converted into a shortcut and a charge (`s21B_shortcut_of_active`), transported into the target
  canonical metric (weight one on the region), and fed to the target-metric surgery
  (`s21B_active_universe_card_le_target`) with the target's own restoration inputs and its
  (13.38) lower bound; `L_{H₀} ≥ L_h` comes from the target event's own gain clause;
* `s21B_shifted_count_of_preds`: the size-`m` shifted outputs number at most
  `2^{⌊A_act k⌋} A_V^{m-r} q^{-(m-r)}`, `r = ⌈κ m⌉`, given the visited-universe bound
  `|V(h)| ≤ A_V/q` (SV-21.14's charge count).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open S19

variable {X : Type*} [TopologicalSpace X]

/-- The shifted canonical weight `exp(ξ f_Z)`. -/
def s21BShiftWeight {ι : Type*} (ξ : ℝ) (f : ι → X → ℝ) (Z : Finset ι) (x : X) : ℝ :=
  Real.exp (ξ * ∑ i ∈ Z, f i x)

/-- Profiles vanish outside their own regions (supports inside disjoint regions). -/
theorem s21B_profile_zero_off {ι : Type*} {f : ι → X → ℝ} (hf : ∀ i x, 0 ≤ f i x)
    {R : ι → Set X} (hsuppR : ∀ i, s21BSupp f i ⊆ R i) {i : ι} {x : X} (hx : x ∉ R i) :
    f i x = 0 :=
  le_antisymm (not_lt.mp fun h => hx (hsuppR i h)) (hf i x)

/-- On a region of a label outside `Z`, the shifted weight of `Z` is one. -/
theorem s21B_shiftWeight_eq_one_of_not_mem {ι : Type*} {ξ : ℝ} {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) {R : ι → Set X} (hsuppR : ∀ i, s21BSupp f i ⊆ R i)
    {U : Finset ι} (hRdisj : (↑U : Set ι).PairwiseDisjoint R) {Z : Finset ι} (hZU : Z ⊆ U)
    {i : ι} (hiU : i ∈ U) (hiZ : i ∉ Z) {x : X} (hx : x ∈ R i) :
    s21BShiftWeight ξ f Z x = 1 := by
  have hzero : ∀ j ∈ Z, f j x = 0 := by
    intro j hj
    have hji : j ≠ i := fun h => hiZ (h ▸ hj)
    exact s21B_profile_zero_off hf hsuppR fun hxj =>
      Set.disjoint_left.mp (hRdisj (Finset.mem_coe.mpr (hZU hj)) (Finset.mem_coe.mpr hiU) hji)
        hxj hx
  simp [s21BShiftWeight, Finset.sum_eq_zero hzero]

/-- On the region of a label of `Z`, the shifted weight of `Z` times the label's own discount is
one. -/
theorem s21B_discount_mul_shiftWeight {ι : Type*} [DecidableEq ι] {ξ : ℝ} {f : ι → X → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) {R : ι → Set X} (hsuppR : ∀ i, s21BSupp f i ⊆ R i)
    {U : Finset ι} (hRdisj : (↑U : Set ι).PairwiseDisjoint R) {Z : Finset ι} (hZU : Z ⊆ U)
    {i : ι} (hiZ : i ∈ Z) {x : X} (hx : x ∈ R i) :
    S20.discount ξ (f i) x * s21BShiftWeight ξ f Z x = 1 := by
  have hsum : ∑ j ∈ Z, f j x = f i x := by
    rw [← Finset.add_sum_erase Z _ hiZ, Finset.sum_eq_zero, add_zero]
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjZ : j ∈ Z := (Finset.mem_erase.mp hj).2
    exact s21B_profile_zero_off hf hsuppR fun hxj =>
      Set.disjoint_left.mp (hRdisj (Finset.mem_coe.mpr (hZU hjZ)) (Finset.mem_coe.mpr (hZU hiZ))
        hji) hxj hx
  simp only [S20.discount, s21BShiftWeight, hsum, ← Real.exp_add]
  ring_nf
  simp

open Classical in
/-- **SV-21.16 from the shifted output events.** -/
theorem s21B_active_universe_card_le_of_preds (Dh Eh : ExtMetric X) (hvalE : Continuous Eh.val)
    {C : ℝ} (hCE : ∀ x y, Eh (x, y) ≤ ENNReal.ofReal C * Dh (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (f : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (R : ι → Set X) (hsuppR : ∀ i, s21BSupp f i ⊆ R i) (U : Finset ι)
    (hRdisj : (↑U : Set ι).PairwiseDisjoint R)
    (hwZ : ∀ Z, Continuous (s21BShiftWeight ξ f Z ∘ Eh.val))
    (hdisc : ∀ i, Continuous (S20.discount ξ (f i) ∘ Eh.val))
    (EZ DZ : Finset ι → ExtMetric X)
    (hEZ : ∀ Z, EZ Z = Eh.weighted (s21BShiftWeight ξ f Z) (hwZ Z) (fun _ => Real.exp_pos _))
    (K K₁ K₂ : Set X) (hRK : ∀ i ∈ U, R i ⊆ K)
    (O : OriginalPath Dh) (hdur : O.duration = (s21SetDist Dh K K₁ K₂).toReal)
    (hTpos : 0 < O.duration)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) (hO₁ : O.curve 0 ∈ K₁)
    (hO₂ : O.curve O.duration ∈ K₂)
    {c₁ c qR Hr b₀ q S δ g κ : ℝ} (s : ι → ℝ)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1) (hg : 0 ≤ g)
    (hs : ∀ j ∈ U, 0 < s j) (hs2 : ∀ j ∈ U, s j ≤ 2 * q * S)
    (F : Finset (Finset ι)) (hFU : ∀ Z ∈ F, Z ⊆ U) (k : ℕ) (hk : 1 ≤ k)
    (Z₀ : Finset ι) (hZ₀F : Z₀ ∈ F) (hZ₀k : Z₀.card ≤ k)
    (hpred : ∀ Z ∈ F, S21BOutputPred Dh (EZ Z) (DZ Z) K K₁ K₂ ξ C c₁ (b₀ * q * S) g q S δ κ c
      qR Hr f R s Z) :
    ((F.biUnion fun Z => s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration).card
        : ℝ) ≤ (1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k := by
  set act := F.biUnion fun Z => s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration
    with hact
  set T := O.duration with hTdef
  have hC : 0 ≤ C := hc₁.trans hc₁C.le
  have hZ₀U : Z₀ ⊆ U := hFU Z₀ hZ₀F
  have hactU : act ⊆ U := by
    intro i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    exact hFU Z hZ (s21BActiveSet_subset _ _ _ _ _ _ _ _ _ hiZ)
  have hunion : act ∪ Z₀ ⊆ U := Finset.union_subset hactU hZ₀U
  -- the active alternative of every label of `act \ Z₀`, transferred to `E_h` on its region
  have hEcont : Continuous (Eh.pt ∘ Dh.val) :=
    (ExtMetric.lipschitz_identity_of_dist_le (k := C.toNNReal) (fun x y => hCE x y)).continuous
  have hactive : ∀ i ∈ act \ Z₀, S20.ActiveWithOwnCharge Eh (fun _ => 1) (R i) c₁ (b₀ * q * S)
      (fun t => O.curve (T * t)) (s21BChrono T) := by
    intro i hi
    obtain ⟨Z, hZF, hiZ⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hi).1
    have hiZ' : i ∈ Z := s21BActiveSet_subset _ _ _ _ _ _ _ _ _ hiZ
    have hA := (Finset.mem_filter.mp hiZ).2
    rw [hEZ Z] at hA
    exact s21B_active_transfer Eh (s21BShiftWeight ξ f Z) (S20.discount ξ (f i)) (hwZ Z)
      (hdisc i) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
      (fun x hx => s21B_discount_mul_shiftWeight hf hsuppR hRdisj (hFU Z hZF) hiZ' hx) hA
  -- shortcut and charge data
  have hex : ∀ i, ∃ a' b' u' v' : ℝ, ∃ γ : ℝ → X, i ∈ act \ Z₀ →
      0 ≤ a' ∧ a' < b' ∧ b' ≤ T ∧ a' ≤ u' ∧ u' ≤ v' ∧ v' ≤ b' ∧
      MapsTo O.curve (Icc u' v') (R i) ∧ ENNReal.ofReal (b₀ * q * S) < volume (Icc u' v') ∧
      Eh.IsCurve γ a' b' ∧ ContinuousOn γ (Icc a' b') ∧ γ a' = O.curve a' ∧
      γ b' = O.curve b' ∧ MapsTo γ (Icc a' b') (R i) ∧
      Eh.len γ a' b' ≤ ENNReal.ofReal (c₁ * (b' - a')) := by
    intro i
    by_cases hi : i ∈ act \ Z₀
    · obtain ⟨a', b', u', v', h1, h2, h3, h4, h5, h6, h7, h8, γ, h9, h10, h11, h12, h13, h14⟩ :=
        s21B_shortcut_of_active Eh hvalE (fun _ => 1) (fun _ => le_rfl) (R i) hc₁ hTpos O.curve
          (s21BChrono T) (fun u v hu huv hv => s21BChrono_Icc hTpos.le hu huv hv) (hactive i hi)
      exact ⟨a', b', u', v', γ, fun _ =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩
    · exact ⟨0, 0, 0, 0, fun _ => O.curve 0, fun h => absurd h hi⟩
  choose a b u v γ hprop using hex
  -- transport the shortcuts into the target canonical metric (weight one on their regions)
  have hone : ∀ i ∈ act \ Z₀, ∀ x ∈ R i, s21BShiftWeight ξ f Z₀ x = 1 := fun i hi x hx =>
    s21B_shiftWeight_eq_one_of_not_mem hf hsuppR hRdisj hZ₀U (hactU (Finset.mem_sdiff.mp hi).1)
      (Finset.mem_sdiff.mp hi).2 hx
  have hlenZ₀ : ∀ i ∈ act \ Z₀, (EZ Z₀).len (γ i) (a i) (b i) = Eh.len (γ i) (a i) (b i) := by
    intro i hi
    rw [hEZ Z₀, Eh.len_weighted _ (hwZ Z₀) (fun _ => Real.exp_pos _) (hprop i hi).2.2.2.2.2.2.2.2.1.2,
      Eh.weightedLen_congr_weight (v := fun _ => 1) (fun t ht =>
        hone i hi _ ((hprop i hi).2.2.2.2.2.2.2.2.2.2.2.2.1 ht))]
    exact HigherDimLQGMetric.sec8_weightedLength_one _ (hprop i hi).2.1.le
  have hcurveZ₀ : ∀ i ∈ act \ Z₀, (EZ Z₀).IsCurve (γ i) (a i) (b i) := by
    intro i hi
    have hfin : Eh.len (γ i) (a i) (b i) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hEZ Z₀]
    exact ⟨(hprop i hi).2.1.le, Eh.continuousOn_weighted_of_len_ne_top _ (hwZ Z₀)
      (fun _ => Real.exp_pos _) (hprop i hi).2.1.le (hprop i hi).2.2.2.2.2.2.2.2.1.2 hfin⟩
  -- the target event
  obtain ⟨h1338, hgain0, hpath0⟩ := hpred Z₀ hZ₀F
  obtain ⟨-, -, hinput⟩ := hpath0 O hdur hOK hO₁ hO₂
  have hpiece : ∀ u' v', 0 ≤ u' → u' ≤ v' → v' ≤ T →
      (∀ t ∈ Icc u' v', ∀ j ∈ Z₀, O.curve t ∉ s21BSupp f j) →
      (EZ Z₀).len O.curve u' v' ≤ ENNReal.ofReal (C * (v' - u')) := by
    intro u' v' hu huv hv hout
    have hcE : ContinuousOn (Eh.pt ∘ O.curve) (Icc u' v') :=
      hEcont.comp_continuousOn (O.metric_curve.2.mono (Icc_subset_Icc hu hv))
    rw [hEZ Z₀, Eh.len_weighted _ (hwZ Z₀) (fun _ => Real.exp_pos _) hcE,
      Eh.weightedLen_congr_weight (v := fun _ => 1) (fun t ht => by
        have hzero : ∀ j ∈ Z₀, f j (O.curve t) = 0 := fun j hj =>
          le_antisymm (not_lt.mp fun hlt => hout t ht j hj hlt) (hf j _)
        simp [s21BShiftWeight, Finset.sum_eq_zero hzero])]
    have h1 : Eh.weightedLen (fun _ => (1 : ℝ)) O.curve u' v' = Eh.len O.curve u' v' :=
      HigherDimLQGMetric.sec8_weightedLength_one (Eh.pt ∘ O.curve) huv
    rw [h1, ENNReal.ofReal_mul hC, ← O.arclength u' v' hu huv hv]
    exact ExtMetric.len_le_mul_of_dist_le hCE O.curve u' v'
  have hlower : ENNReal.ofReal (C * T - δ * S) ≤ s21SetDist (EZ Z₀) K K₁ K₂ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1338
    have hL : T ≤ (s21SetDist (DZ Z₀) K K₁ K₂).toReal := by
      rw [hdur]
      have : 0 ≤ g * Z₀.card * q * S := by positivity
      linarith
    nlinarith
  exact s21B_active_universe_card_le_target O (EZ Z₀) K K₁ K₂ hc₁ hc₁C hc hcC hqR hHr hb₀ hq hS
    herror hOK hO₁ hO₂ act Z₀ k hk hZ₀k a b (fun i => Icc (u i) (v i)) γ R (s21BSupp f) s
    (fun i hi => ⟨(hprop i hi).1, (hprop i hi).2.1.le, (hprop i hi).2.2.1⟩)
    (fun i _ => measurableSet_Icc)
    (fun i hi => Icc_subset_Icc (hprop i hi).2.2.2.1 (hprop i hi).2.2.2.2.2.1)
    (s21B_charges_disjoint (act \ Z₀) O.curve (fun i => Icc (u i) (v i)) R
      (hRdisj.subset (by
        intro i hi
        exact Finset.mem_coe.mpr (hactU (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi)).1)))
      (fun i hi => (hprop i hi).2.2.2.2.2.2.1))
    (fun i hi => (hprop i hi).2.2.2.2.2.2.2.1.le)
    (fun i hi => ⟨hcurveZ₀ i hi, (hprop i hi).2.2.2.2.2.2.2.2.2.1⟩)
    (fun i hi => ⟨(hprop i hi).2.2.2.2.2.2.2.2.2.2.1, (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun i hi => (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun i hi => (hlenZ₀ i hi).trans_le (hprop i hi).2.2.2.2.2.2.2.2.2.2.2.2.2)
    (hRdisj.subset (by exact_mod_cast hunion)) (fun i hi => hRK i (hunion hi))
    (fun j hj => hs j (hZ₀U hj)) (fun j hj => hs2 j (hZ₀U hj)) hinput hpiece hlower

open Classical in
/-- **SV-21.16, the shifted count from the shifted output events.** The size-`m` members of the
family of shifted outputs number at most `2^{⌊A_act k⌋} A_V^{m-r} q^{-(m-r)}`, `r = ⌈κ m⌉`,
where `V(h)` is the set of labels whose supports the common path visits. -/
theorem s21B_shifted_count_of_preds (Dh Eh : ExtMetric X) (hvalE : Continuous Eh.val)
    {C : ℝ} (hCE : ∀ x y, Eh (x, y) ≤ ENNReal.ofReal C * Dh (x, y))
    {ι : Type*} [DecidableEq ι] {ξ : ℝ} (f : ι → X → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (R : ι → Set X) (hsuppR : ∀ i, s21BSupp f i ⊆ R i) (U : Finset ι)
    (hRdisj : (↑U : Set ι).PairwiseDisjoint R)
    (hwZ : ∀ Z, Continuous (s21BShiftWeight ξ f Z ∘ Eh.val))
    (hdisc : ∀ i, Continuous (S20.discount ξ (f i) ∘ Eh.val))
    (EZ DZ : Finset ι → ExtMetric X)
    (hEZ : ∀ Z, EZ Z = Eh.weighted (s21BShiftWeight ξ f Z) (hwZ Z) (fun _ => Real.exp_pos _))
    (K K₁ K₂ : Set X) (hRK : ∀ i ∈ U, R i ⊆ K)
    (O : OriginalPath Dh) (hdur : O.duration = (s21SetDist Dh K K₁ K₂).toReal)
    (hTpos : 0 < O.duration)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) (hO₁ : O.curve 0 ∈ K₁)
    (hO₂ : O.curve O.duration ∈ K₂)
    {c₁ c qR Hr b₀ q S δ g κ AV : ℝ} (s : ι → ℝ)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hS : 0 < S) (herror : δ / q ≤ 1) (hg : 0 ≤ g)
    (hs : ∀ j ∈ U, 0 < s j) (hs2 : ∀ j ∈ U, s j ≤ 2 * q * S)
    (F : Finset (Finset ι)) (hFU : ∀ Z ∈ F, Z ⊆ U) (k : ℕ) (hk : 1 ≤ k)
    (hFk : ∀ Z ∈ F, Z.card ≤ k) (hFne : F.Nonempty)
    (hpred : ∀ Z ∈ F, S21BOutputPred Dh (EZ Z) (DZ Z) K K₁ K₂ ξ C c₁ (b₀ * q * S) g q S δ κ c
      qR Hr f R s Z)
    (hV : ((U.filter fun i => ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)).card : ℝ) ≤
      AV / q)
    (m : ℕ) (hκm : ⌈κ * m⌉₊ ≤ m) :
    (((F.filter fun Z => Z.card = m).card : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        AV ^ (m - ⌈κ * m⌉₊)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
  obtain ⟨Z₀, hZ₀F⟩ := hFne
  set act := F.biUnion fun Z => s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration
    with hact
  have hactcard := s21B_active_universe_card_le_of_preds Dh Eh hvalE hCE f hf R hsuppR U hRdisj
    hwZ hdisc EZ DZ hEZ K K₁ K₂ hRK O hdur hTpos hOK hO₁ hO₂ s hc₁ hc₁C hc hcC hqR hHr hb₀ hq
    hS herror hg hs hs2 F hFU k hk Z₀ hZ₀F (hFk Z₀ hZ₀F) hpred
  have hactN : act.card ≤
      ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ := Nat.le_floor hactcard
  set Vh := U.filter fun i => ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)
  apply s21_shifted_output_count_le act Vh (F.filter fun Z => Z.card = m) m ⌈κ * m⌉₊ _ hq hκm
    _ (fun Z hZ => (Finset.mem_filter.mp hZ).2) _ hactN hV
  · intro Z hZ i hi
    obtain ⟨hZF, -⟩ := Finset.mem_filter.mp hZ
    obtain ⟨-, -, hpath⟩ := hpred Z hZF
    obtain ⟨hvis, -, -⟩ := hpath O hdur hOK hO₁ hO₂
    exact Finset.mem_filter.mpr ⟨hFU Z hZF hi, hvis i hi⟩
  · intro Z hZ
    obtain ⟨hZF, hZm⟩ := Finset.mem_filter.mp hZ
    obtain ⟨-, -, hpath⟩ := hpred Z hZF
    obtain ⟨-, hκ, -⟩ := hpath O hdur hOK hO₁ hO₂
    have hsub : s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration ⊆ Z ∩ act :=
      Finset.subset_inter (s21BActiveSet_subset _ _ _ _ _ _ _ _ _)
        (Finset.subset_biUnion_of_mem
          (fun Z => s21BActiveSet (EZ Z) ξ c₁ (b₀ * q * S) f R Z O.curve O.duration) hZF)
    have hcard := Finset.card_le_card hsub
    rw [hZm] at hκ
    exact Nat.ceil_le.mpr (hκ.trans (by exact_mod_cast hcard))

end PositiveQMetric

#print axioms PositiveQMetric.s21B_shiftWeight_eq_one_of_not_mem
#print axioms PositiveQMetric.s21B_discount_mul_shiftWeight
#print axioms PositiveQMetric.s21B_active_universe_card_le_of_preds
#print axioms PositiveQMetric.s21B_shifted_count_of_preds
