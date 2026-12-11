import PositiveQMetric.S21.B_EventShift
import PositiveQMetric.S21.B_18Assembly

/-!
# SV-21.13/14/16 at the level of fields: the literal shifted count

Theorem 13.46, paper p. 97, text lines 5108–5124. The output event of one endpoint-menu pair and
bin is a set of fields,

  `s21BOutputEvent … Z = {G | S21BOutputPred (D_{G-f_Z}) E_G D_G K K₁(G) K₂(G) … S(G) … Z}`,

built from field-indexed metric data: the competitor `Dm G`, the canonical metric `Em G`, the
discounted competitors `Dz Z G = D_{G - f_Z}`, the endpoint sets `K₁f G`, `K₂f G`, the macro unit
`Sf G` and the local units `sf i G`. At a shifted field `h + f_Z` these data satisfy SV-21.14's
identities (forward prover's `ShiftInvariance.lean` and Definition 1.1(iii)): `Dz Z (h+f_Z) = D_h`,
`E_{h+f_Z} = E_h` weighted by `exp(ξ f_Z)`, unchanged endpoint sets and units.

* `s21B_shifted_count_field`: for one field `h` satisfying these identities, the literal count
  `#{Z ⊆ U : |Z| = m, h + f_Z ∈ A_Z}` is at most `2^{⌊A_act k⌋} A_V^{m-r} q^{-(m-r)}`;
* `s21B_shifted_count_uniform_const`: the constant made uniform in `m ≤ k`,
  `K = 2^{⌊A_act k⌋} max(1,A_V)^k` — the shape of `hshift` in `s21B_suppressionData_of_steps`;
* `s21B_output_map_field`: the lower-count side in the shape of `hout` there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open S19 HigherDimLQGMetric

variable {d : ℕ}

/-- The field-level selector-free output event of one endpoint-menu pair and bin. -/
def s21BOutputEvent {ι : Type*} (Dm Em : DistRd d → ExtMetric (Space d))
    (Dz : Finset ι → DistRd d → ExtMetric (Space d)) (K : Set (Space d))
    (K₁f K₂f : DistRd d → Set (Space d)) (Sf : DistRd d → ℝ) (sf : ι → DistRd d → ℝ)
    (ξ C c₁ b₀ g q δ κ c qR Hr : ℝ) (f : ι → Space d → ℝ) (R : ι → Set (Space d))
    (Z : Finset ι) : Set (DistRd d) :=
  {G | S21BOutputPred (Dz Z G) (Em G) (Dm G) K (K₁f G) (K₂f G) ξ C c₁ (b₀ * q * Sf G) g q
    (Sf G) δ κ c qR Hr f R (fun i => sf i G) Z}

open Classical in
/-- **SV-21.16 at one field, for the literal shifted events.** -/
theorem s21B_shifted_count_field {ι : Type*} [DecidableEq ι]
    (Dm Em : DistRd d → ExtMetric (Space d)) (Dz : Finset ι → DistRd d → ExtMetric (Space d))
    (K : Set (Space d)) (K₁f K₂f : DistRd d → Set (Space d)) (Sf : DistRd d → ℝ)
    (sf : ι → DistRd d → ℝ) {ξ C c₁ b₀ g q δ κ c qR Hr AV : ℝ} (f : ι → Space d → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (R : ι → Set (Space d)) (hsuppR : ∀ i, s21BSupp f i ⊆ R i)
    (U : Finset ι) (hRdisj : (↑U : Set ι).PairwiseDisjoint R) (hRK : ∀ i ∈ U, R i ⊆ K)
    (Fz : Finset ι → C(Space d, ℝ)) (h : DistRd d)
    (hvalE : Continuous (Em h).val)
    (hCE : ∀ x y, Em h (x, y) ≤ ENNReal.ofReal C * Dm h (x, y))
    (hwZ : ∀ Z, Continuous (s21BShiftWeight ξ f Z ∘ (Em h).val))
    (hdisc : ∀ i, Continuous (S20.discount ξ (f i) ∘ (Em h).val))
    (hDz : ∀ Z ⊆ U, Dz Z (addFun h (Fz Z)) = Dm h)
    (hEm : ∀ Z, Em (addFun h (Fz Z)) =
      (Em h).weighted (s21BShiftWeight ξ f Z) (hwZ Z) (fun _ => Real.exp_pos _))
    (hK₁ : ∀ Z ⊆ U, K₁f (addFun h (Fz Z)) = K₁f h)
    (hK₂ : ∀ Z ⊆ U, K₂f (addFun h (Fz Z)) = K₂f h)
    (hS : ∀ Z ⊆ U, Sf (addFun h (Fz Z)) = Sf h)
    (hs : ∀ Z ⊆ U, ∀ i, sf i (addFun h (Fz Z)) = sf i h)
    (O : OriginalPath (Dm h)) (hdur : O.duration = (s21SetDist (Dm h) K (K₁f h) (K₂f h)).toReal)
    (hTpos : 0 < O.duration)
    (hOK : ∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ K) (hO₁ : O.curve 0 ∈ K₁f h)
    (hO₂ : O.curve O.duration ∈ K₂f h)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < c) (hcC : c < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hSpos : 0 < Sf h) (herror : δ / q ≤ 1) (hg : 0 ≤ g)
    (hsU : ∀ j ∈ U, 0 < sf j h) (hs2 : ∀ j ∈ U, sf j h ≤ 2 * q * Sf h)
    (k m : ℕ) (hk : 1 ≤ k) (hmk : m ≤ k) (hκm : ⌈κ * m⌉₊ ≤ m)
    (hV : ((U.filter fun i => ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)).card : ℝ) ≤
      AV / q) :
    ((((U.powersetCard m).filter fun Z => addFun h (Fz Z) ∈
        s21BOutputEvent Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c qR Hr f R Z).card : ℕ)
        : ℝ) ≤
      ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        AV ^ (m - ⌈κ * m⌉₊)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
  set Fam := (U.powersetCard m).filter fun Z => addFun h (Fz Z) ∈
    s21BOutputEvent Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c qR Hr f R Z with hFam
  have hAV : 0 ≤ AV := by
    have h0 : (0 : ℝ) ≤ AV / q := (Nat.cast_nonneg _).trans hV
    have := mul_nonneg h0 hq.le
    rwa [div_mul_cancel₀ _ hq.ne'] at this
  rcases Fam.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hFU : ∀ Z ∈ Fam, Z ⊆ U := fun Z hZ =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1
  have hFm : ∀ Z ∈ Fam, Z.card = m := fun Z hZ =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).2
  have hpred : ∀ Z ∈ Fam, S21BOutputPred (Dm h) (Em (addFun h (Fz Z))) (Dm (addFun h (Fz Z)))
      K (K₁f h) (K₂f h) ξ C c₁ (b₀ * q * Sf h) g q (Sf h) δ κ c qR Hr f R (fun i => sf i h) Z := by
    intro Z hZ
    have hmem := (Finset.mem_filter.mp hZ).2
    have hZU := hFU Z hZ
    change S21BOutputPred (Dz Z (addFun h (Fz Z))) (Em (addFun h (Fz Z)))
      (Dm (addFun h (Fz Z))) K (K₁f (addFun h (Fz Z))) (K₂f (addFun h (Fz Z))) ξ C c₁
      (b₀ * q * Sf (addFun h (Fz Z))) g q (Sf (addFun h (Fz Z))) δ κ c qR Hr f R
      (fun i => sf i (addFun h (Fz Z))) Z at hmem
    rw [hDz Z hZU, hK₁ Z hZU, hK₂ Z hZU, hS Z hZU] at hmem
    have hsfun : (fun i => sf i (addFun h (Fz Z))) = fun i => sf i h :=
      funext fun i => hs Z hZU i
    rw [hsfun] at hmem
    exact hmem
  have hfilt : Fam.filter (fun Z => Z.card = m) = Fam :=
    Finset.filter_true_of_mem fun Z hZ => hFm Z hZ
  have hres := s21B_shifted_count_of_preds (Dm h) (Em h) hvalE hCE f hf R hsuppR U hRdisj hwZ
    hdisc (fun Z => Em (addFun h (Fz Z))) (fun Z => Dm (addFun h (Fz Z)))
    hEm
    K (K₁f h) (K₂f h) hRK O hdur hTpos hOK hO₁ hO₂ (fun i => sf i h) hc₁ hc₁C hc hcC hqR hHr
    hb₀ hq hSpos herror hg hsU hs2 Fam hFU k hk (fun Z hZ => (hFm Z hZ).trans_le hmk) hne hpred
    hV m hκm
  rwa [hfilt] at hres

/-- The constant of the shifted count made uniform in `m ≤ k` (the shape of `hshift` in
`s21B_suppressionData_of_steps`). -/
theorem s21B_shifted_count_uniform_const {n m r k : ℕ} {AV q B : ℝ} (hq : 0 < q) (hAV : 0 ≤ AV)
    (hmk : m ≤ k) (hB : B ≤ ((2 : ℝ) ^ n * AV ^ (m - r)) * q ^ (-((m : ℝ) - r))) :
    B ≤ ((2 : ℝ) ^ n * (max 1 AV) ^ k) * q ^ (-((m : ℝ) - r)) := by
  refine hB.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq.le _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc AV ^ (m - r) ≤ (max 1 AV) ^ (m - r) := pow_le_pow_left₀ hAV (le_max_right _ _) _
    _ ≤ (max 1 AV) ^ k := pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le m r).trans hmk)

/-- **SV-21.13 at one field, for the literal output events (the `hout` shape).** At the base field
`h`, if every `k`-subset `I` of the visited set `V` has an output `Z ⊆ I` with `|Z| ≥ κ k` whose
discounted competitor and base data satisfy the output predicate (`s21B_outputPred_of_subset`,
with `D_{h-f_Z} = Dz Z h` by Definition 1.1(iii)), then there is an output map on all `k`-subsets of
`V` with `out I ⊆ I`, `⌈κ k⌉ ≤ |out I|` and `h ∈ A_{out I}`. -/
theorem s21B_output_map_field {ι : Type*} [DecidableEq ι]
    (Dm Em : DistRd d → ExtMetric (Space d)) (Dz : Finset ι → DistRd d → ExtMetric (Space d))
    (K : Set (Space d)) (K₁f K₂f : DistRd d → Set (Space d)) (Sf : DistRd d → ℝ)
    (sf : ι → DistRd d → ℝ) {ξ C c₁ b₀ g q δ κ c qR Hr : ℝ} (f : ι → Space d → ℝ)
    (R : ι → Set (Space d)) (h : DistRd d) (V : Finset ι) (k : ℕ) (hκ : 0 ≤ κ)
    (hout : ∀ I ∈ V.powersetCard k, ∃ Z ⊆ I, κ * k ≤ Z.card ∧
      S21BOutputPred (Dz Z h) (Em h) (Dm h) K (K₁f h) (K₂f h) ξ C c₁ (b₀ * q * Sf h) g q
        (Sf h) δ κ c qR Hr f R (fun i => sf i h) Z) :
    ∃ out : Finset ι → Finset ι, ∀ I ∈ V.powersetCard k,
      out I ⊆ I ∧ ⌈κ * k⌉₊ ≤ (out I).card ∧
      h ∈ s21BOutputEvent Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c qR Hr f R (out I) := by
  classical
  have hex : ∀ I, ∃ Z : Finset ι, I ∈ V.powersetCard k → Z ⊆ I ∧ κ * k ≤ Z.card ∧
      S21BOutputPred (Dz Z h) (Em h) (Dm h) K (K₁f h) (K₂f h) ξ C c₁ (b₀ * q * Sf h) g q
        (Sf h) δ κ c qR Hr f R (fun i => sf i h) Z := by
    intro I
    by_cases hI : I ∈ V.powersetCard k
    · obtain ⟨Z, hZ, hc, hp⟩ := hout I hI
      exact ⟨Z, fun _ => ⟨hZ, hc, hp⟩⟩
    · exact ⟨∅, fun h' => absurd h' hI⟩
  choose out hprop using hex
  refine ⟨out, fun I hI => ⟨(hprop I hI).1, Nat.ceil_le.mpr (hprop I hI).2.1, ?_⟩⟩
  exact (hprop I hI).2.2

end PositiveQMetric

#print axioms PositiveQMetric.s21B_shifted_count_field
#print axioms PositiveQMetric.s21B_shifted_count_uniform_const
#print axioms PositiveQMetric.s21B_output_map_field
