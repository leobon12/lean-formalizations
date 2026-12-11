import PositiveQMetric.S21.T21R5R4StepsShell

/-!
# T5-R4Chain, part 2: the charged shifted count and the step clauses from field-level outputs

R4 copies of T21-R5c's counting layer (`S21/T21R5c.lean`), with the retyped event
`T21R5cFieldData.event'` (shell contract + own-region charge), the charged visited count of
`T21R5cShiftRest'` (through `s21B_shifted_count_of_preds'`) and the output map's premise
`T21R5SaBinDataM` (R1′):

* `T21R5R4ShiftAt` (copy of `T21R5cShiftAt`) and `t21r5r4_shiftAt_of_rest` (copy of
  `t21r5c_shiftAt_of_rest`, from `T21R5cShiftRest'`);
* `t21r5r4_outputPred'_congr_s` (copy of `t21r5c_outputPred_congr_s`);
* `t21r5r4_shifted_count_field` (copy of `s21B_shifted_count_field`): the retyped predicate at a
  shifted field gives the old one (`t21r5r4_outputPred_of_shell`, side conditions only for labels
  with a nonempty support) and its charge conjunct gives `hcharge` of `s21B_shifted_count_of_preds'`;
* `t21r5r4_coloured_count` (copy of `t21r5c_coloured_count`);
* `T21R5R4Steps`: the step clauses of `T21R5R4Tail` (verbatim; `t21r5r4_tail_of_steps` checks it);
* `T21R5R4FieldOutputs`, `t21r5r4_steps_of_fieldOutputs` (copies of `T21R5cFieldOutputs`,
  `t21r5c_steps_of_fieldOutputs`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric.DGZ (linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S19 LQGMetric.MetricGeometry

/-! ### SV-21.14 with the retyped event and the charged visited count -/

/-- The step part's output events on the R4 bundle: the exceptional set together with the
retyped coloured output event. -/
def T21R5cFieldData.eventN' {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD : ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  X.N ∪ X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z

open Classical in
/-- **`T21R5cShiftAt` with the retyped event and the charged visited count** (copy,
`S21/T21R5c.lean:1289`). -/
def T21R5R4ShiftAt {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr AV : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD : ℝ)
    (U : Finset (Space d)) (h : DistRd d) : Prop :=
  Continuous (X.Em h).val ∧
  (∀ x y, X.Em h (x, y) ≤ ENNReal.ofReal C * X.Dm h (x, y)) ∧
  (∀ i, Continuous (S20.discount X.ξ (X.f i) ∘ (X.Em h).val)) ∧
  (∃ hwZ : ∀ Z, Continuous (s21BShiftWeight X.ξ X.f Z ∘ (X.Em h).val),
    ∀ Z, X.Em (addFun h (X.Fz Z)) =
      (X.Em h).weighted (s21BShiftWeight X.ξ X.f Z) (hwZ Z) (fun _ => Real.exp_pos _)) ∧
  (∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
    X.Dz Z (addFun h (X.Fz Z)) = X.Dm h ∧ X.K₁f (addFun h (X.Fz Z)) = X.K₁f h ∧
    X.K₂f (addFun h (X.Fz Z)) = X.K₂f h ∧ X.Sf (addFun h (X.Fz Z)) = X.Sf h ∧
    ∀ j ∈ Z, X.sf j (addFun h (X.Fz Z)) = X.sf j h) ∧
  0 < X.Sf h ∧ (∀ j ∈ U, 0 < X.sf j h) ∧ (∀ j ∈ U, X.sf j h ≤ 2 * q * X.Sf h) ∧
  ((∃ Z ⊆ U, Z.Nonempty ∧
      addFun h (X.Fz Z) ∈ X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z) →
  ∃ O : OriginalPath (X.Dm h),
    O.duration = (s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h)).toReal ∧ 0 < O.duration ∧
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) ∧ O.curve 0 ∈ X.K₁f h ∧
    O.curve O.duration ∈ X.K₂f h ∧
    ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
        S21BOwnCharge (X.Dm h) i (rad i) ρ₁ ρ₂ (aD * q * X.Sf h) (X.R i)).card : ℝ) ≤ AV / q)

/-- **SV-21.14's rule-level clauses for the R4 bundle** (copy of `t21r5c_shiftAt_of_rest`,
`S21/T21R5c.lean:1337`): `T21R5cShiftRest'` at a field `h` where `E ≤ C D`, the Weyl identity of
`Ecan` holds for every continuous perturbation and the sphere averages of the units converge gives
`T21R5R4ShiftAt` at `h`. The units' radius is `rad`, the charge radius `radC`. -/
theorem t21r5r4_shiftAt_of_rest (p : Parameters) (Ecan Dcomp : Rule p) (X : T21R5cFieldData p.d)
    {C c₁ b₀ q κ cR εA qR Hr AV ρ₁ ρ₂ aD : ℝ} {Rsh : Space p.d → ℕ → ℝ} {radC : Space p.d → ℝ}
    (U : Finset (Space p.d)) (h : DistRd p.d)
    (hDm : ∀ G, X.Dm G = (Dcomp G).toExtMetric) (hEm : ∀ G, X.Em G = (Ecan G).toExtMetric)
    (hDz : ∀ Z G, X.Dz Z G = (Dcomp (addFun G (-(X.Fz Z)))).toExtMetric)
    (hSf : ∀ G, X.Sf G = s21Unit p 1 0 G) (hξ : X.ξ = p.ξ.1)
    (hfc : ∀ i, Continuous (X.f i)) (hFz : ∀ Z x, X.Fz Z x = ∑ i ∈ Z, X.f i x)
    (hmean : ∀ Z ⊆ U, ∫ u, X.Fz Z u ∂(unitSphereProb p.d) = 0)
    (hq : 0 < q) (rad : Space p.d → ℝ) (hrad : ∀ j ∈ U, 0 < rad j)
    (hsf : ∀ j G, X.sf j G = min (s21Unit p (rad j) j G) (2 * q * X.Sf G))
    (hmeanL : ∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
      ∀ j ∈ Z, ∫ u, X.Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0)
    (hrest : T21R5cShiftRest' X C c₁ b₀ q κ cR εA qR Hr AV Rsh radC ρ₁ ρ₂ aD U h)
    (hcomp : ∀ x y,
      (Ecan h).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp h).toExtMetric (x, y))
    (hweyl : ∀ f : C(Space p.d, ℝ), ∀ x y, Ecan (addFun h f) (x, y) =
      (Ecan h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y))
    (hconv : h ∈ convSet p.d)
    (hconvL : ∀ j ∈ U, ∃ a, Tendsto (sphereAvgSeq h (rad j) j) atTop (nhds a)) :
    T21R5R4ShiftAt X C c₁ b₀ q κ cR εA qR Hr AV Rsh radC ρ₁ ρ₂ aD U h := by
  obtain ⟨hvalE, hid, hgeo⟩ := hrest
  have hSpos : 0 < X.Sf h := by
    rw [hSf]
    simp only [s21Unit, abs_one, Real.one_rpow, one_mul]
    exact Real.exp_pos _
  have hsU : ∀ j ∈ U, 0 < X.sf j h := fun j hj => by
    rw [hsf]
    exact lt_min (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hrad j hj).ne') _)
      (Real.exp_pos _)) (by positivity)
  have hs2 : ∀ j ∈ U, X.sf j h ≤ 2 * q * X.Sf h := fun j _ => by
    rw [hsf]
    exact min_le_right _ _
  have hdisc : ∀ i, Continuous (S20.discount X.ξ (X.f i) ∘ (X.Em h).val) := fun i =>
    (Real.continuous_exp.comp (continuous_const.mul (hfc i))).comp hvalE
  obtain ⟨a, ha⟩ := hconv
  have hwZ : ∀ Z, Continuous (s21BShiftWeight X.ξ X.f Z ∘ (X.Em h).val) := fun Z =>
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ => hfc i))).comp hvalE
  have hwfun : ∀ Z, s21BShiftWeight X.ξ X.f Z = fun z => Real.exp (p.ξ.1 * X.Fz Z z) :=
    fun Z => funext fun z => by simp only [s21BShiftWeight, hξ, hFz]
  refine ⟨hvalE, fun x y => ?_, hdisc, ⟨hwZ, fun Z => ?_⟩, fun Z hZ hmono => ?_, ?_, hsU, hs2,
    hgeo⟩
  · rw [hEm, hDm]; exact hcomp x y
  · refine ExtMetric.ext fun pr => ?_
    change (X.Em (addFun h (X.Fz Z))).dist pr =
      (X.Em h).weightedDistOn (s21BShiftWeight X.ξ X.f Z) univ pr
    rw [hwfun Z, hEm, hEm]
    obtain ⟨x, y⟩ := pr
    exact hweyl (X.Fz Z) x y
  · obtain ⟨h2, h3⟩ := hid Z hZ hmono
    have hSZ : X.Sf (addFun h (X.Fz Z)) = X.Sf h := by
      rw [hSf, hSf]
      simp only [s21Unit]
      rw [sphereAvg_addFun_of_tendsto ha]
      simp only [zero_add, one_smul, hmean Z hZ, add_zero]
    refine ⟨by rw [hDz, addFun_neg, hDm], h2, h3, hSZ, fun j hj => ?_⟩
    obtain ⟨a', ha'⟩ := hconvL j (hZ hj)
    rw [hsf, hsf, hSZ]
    simp only [s21Unit]
    rw [sphereAvg_addFun_of_tendsto ha', hmeanL Z hZ hmono j hj, add_zero]
  · exact hSpos

/-- The retyped output predicate depends on the local units only through the labels of `Z`
(copy of `t21r5c_outputPred_congr_s`, `S21/T21R5c.lean:1399`). -/
theorem t21r5r4_outputPred'_congr_s {d : ℕ} {ι : Type*}
    {Dz Ec Df : ExtMetric (Space d)} {K K₁ K₂ : Set (Space d)}
    {ξ C c₁ b g q S δ κ c εA qR Hr ρ₁ ρ₂ aD : ℝ}
    {f : ι → Space d → ℝ} {R : ι → Set (Space d)} {s s' : ι → ℝ} {zc : ι → Space d}
    {Rsh : ι → ℕ → ℝ} {rad : ι → ℝ} {Z : Finset ι} (hs : ∀ j ∈ Z, s j = s' j)
    (h : S21BOutputPred' Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c εA qR Hr f R s zc Rsh rad ρ₁ ρ₂ aD
      Z) :
    S21BOutputPred' Dz Ec Df K K₁ K₂ ξ C c₁ b g q S δ κ c εA qR Hr f R s' zc Rsh rad ρ₁ ρ₂ aD
      Z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, fun j hj => hs j hj ▸ h3 j hj, h4, h5⟩

open Classical in
/-- **SV-21.16 at one field for the retyped events** (copy of `s21B_shifted_count_field`,
`S21/B_EventField.lean:47`): at every shifted field in the retyped event, the retyped predicate
gives the old one (`t21r5r4_outputPred_of_shell`; the shell side conditions are asked only of the
labels with a nonempty support) and its charge conjunct, at `D_{(h+f_Z)-f_Z} = D_h`, is
`hcharge` of `s21B_shifted_count_of_preds'`; the visited count is the charged one. -/
theorem t21r5r4_shifted_count_field {d : ℕ} {ι : Type*} [DecidableEq ι]
    (Dm Em : DistRd d → ExtMetric (Space d)) (Dz : Finset ι → DistRd d → ExtMetric (Space d))
    (K : Set (Space d)) (K₁f K₂f : DistRd d → Set (Space d)) (Sf : DistRd d → ℝ)
    (sf : ι → DistRd d → ℝ) {ξ C c₁ b₀ g q δ κ c εA qR Hr AV ρ₁ ρ₂ aD : ℝ}
    (f : ι → Space d → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (R : ι → Set (Space d)) (hsuppR : ∀ i, s21BSupp f i ⊆ R i)
    (U : Finset ι) (hRdisj : (↑U : Set ι).PairwiseDisjoint R) (hRK : ∀ i ∈ U, R i ⊆ K)
    (Fz : Finset ι → C(Space d, ℝ)) (h : DistRd d)
    (zc : ι → Space d) (Rsh : ι → ℕ → ℝ) (rad Rinf : ι → ℝ)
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
    -- the shell side conditions (`t21r5r4_outputPred_of_shell`)
    (hElsc : ∀ Z ⊆ U, LowerSemicontinuous (fun xy : Space d × Space d => Em (addFun h (Fz Z)) xy))
    (hεA : 0 < εA) (hqRe : qR = εA / (c + εA))
    (hRsh : ∀ j ∈ U, StrictMono (Rsh j)) (hRinf : ∀ j ∈ U, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ U, (s21BSupp f j).Nonempty →
      ∀ x, Rsh j 0 ≤ linfDist (zc j) x → linfDist (zc j) x < Rinf j → x ∈ R j)
    (hsupp : ∀ j ∈ U, ∀ x ∈ s21BSupp f j, linfDist (zc j) x < Rsh j 0)
    (hend : ∀ j ∈ U, (s21BSupp f j).Nonempty →
      ∀ x ∈ K₁f h ∪ K₂f h, Rinf j < linfDist (zc j) x)
    (k m : ℕ) (hk : 1 ≤ k) (hmk : m ≤ k) (hκm : ⌈κ * m⌉₊ ≤ m)
    (hV : ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < f i (O.curve t)) ∧
        S21BOwnCharge (Dm h) (zc i) (rad i) ρ₁ ρ₂ (aD * q * Sf h) (R i)).card : ℝ) ≤ AV / q) :
    ((((U.powersetCard m).filter fun Z => addFun h (Fz Z) ∈
        s21BOutputEvent' Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c εA qR Hr f R zc Rsh rad
          ρ₁ ρ₂ aD Z).card : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        AV ^ (m - ⌈κ * m⌉₊)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
  set Fam := (U.powersetCard m).filter fun Z => addFun h (Fz Z) ∈
    s21BOutputEvent' Dm Em Dz K K₁f K₂f Sf sf ξ C c₁ b₀ g q δ κ c εA qR Hr f R zc Rsh rad
      ρ₁ ρ₂ aD Z with hFam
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
  have hpred' : ∀ Z ∈ Fam, S21BOutputPred' (Dm h) (Em (addFun h (Fz Z)))
      (Dm (addFun h (Fz Z))) K (K₁f h) (K₂f h) ξ C c₁ (b₀ * q * Sf h) g q (Sf h) δ κ c εA qR Hr
      f R (fun i => sf i h) zc Rsh rad ρ₁ ρ₂ aD Z := by
    intro Z hZ
    have hmem := (Finset.mem_filter.mp hZ).2
    have hZU := hFU Z hZ
    change S21BOutputPred' (Dz Z (addFun h (Fz Z))) (Em (addFun h (Fz Z)))
      (Dm (addFun h (Fz Z))) K (K₁f (addFun h (Fz Z))) (K₂f (addFun h (Fz Z))) ξ C c₁
      (b₀ * q * Sf (addFun h (Fz Z))) g q (Sf (addFun h (Fz Z))) δ κ c εA qR Hr f R
      (fun i => sf i (addFun h (Fz Z))) zc Rsh rad ρ₁ ρ₂ aD Z at hmem
    rw [hDz Z hZU, hK₁ Z hZU, hK₂ Z hZU, hS Z hZU] at hmem
    have hsfun : (fun i => sf i (addFun h (Fz Z))) = fun i => sf i h :=
      funext fun i => hs Z hZU i
    rw [hsfun] at hmem
    exact hmem
  have hpred : ∀ Z ∈ Fam, S21BOutputPred (Dm h) (Em (addFun h (Fz Z))) (Dm (addFun h (Fz Z)))
      K (K₁f h) (K₂f h) ξ C c₁ (b₀ * q * Sf h) g q (Sf h) δ κ c qR Hr f R (fun i => sf i h) Z :=
    fun Z hZ => t21r5r4_outputPred_of_shell (Rinf := Rinf) (hElsc Z (hFU Z hZ))
      (fun j hj => hsU j (hFU Z hZ hj)) hεA hc hqRe hHr (fun j hj => hRsh j (hFU Z hZ hj))
      (fun j hj => hRinf j (hFU Z hZ hj)) (fun j hj => hwork j (hFU Z hZ hj))
      (fun j hj => hsupp j (hFU Z hZ hj)) (fun j hj => hend j (hFU Z hZ hj)) (hpred' Z hZ)
  have hcharge : ∀ Z ∈ Fam, ∀ j ∈ Z,
      S21BOwnCharge (Dm h) (zc j) (rad j) ρ₁ ρ₂ (aD * q * Sf h) (R j) :=
    fun Z hZ => (hpred' Z hZ).2.2.2.1
  have hfilt : Fam.filter (fun Z => Z.card = m) = Fam :=
    Finset.filter_true_of_mem fun Z hZ => hFm Z hZ
  have hres := s21B_shifted_count_of_preds' (Dm h) (Em h) hvalE hCE f hf R hsuppR U hRdisj hwZ
    hdisc (fun Z => Em (addFun h (Fz Z))) (fun Z => Dm (addFun h (Fz Z)))
    hEm
    K (K₁f h) (K₂f h) hRK O hdur hTpos hOK hO₁ hO₂ (fun i => sf i h) hc₁ hc₁C hc hcC hqR hHr
    hb₀ hq hSpos herror hg hsU hs2 Fam hFU k hk (fun Z hZ => (hFm Z hZ).trans_le hmk) hne hpred
    zc rad hcharge hV m hκm
  rwa [hfilt] at hres

open Classical in
/-- **The coloured charged shifted count at one field** (copy of `t21r5c_coloured_count`,
`S21/T21R5c.lean:1462`): summing `t21r5r4_shifted_count_field` over the colour classes; the
labels are the sites (`zc = id`). -/
theorem t21r5r4_coloured_count {d : ℕ} (X : T21R5cFieldData d)
    {C c₁ b₀ q κ cR εA qR Hr AV ρ₁ ρ₂ aD : ℝ} {Rsh : Space d → ℕ → ℝ} {rad Rinf : Space d → ℝ}
    (U : Finset (Space d)) (L : ℕ) (hcol : ∀ i ∈ U, X.col i < L)
    (hf : ∀ i x, 0 ≤ X.f i x) (hsuppR : ∀ i, s21BSupp X.f i ⊆ X.R i)
    (hRK : ∀ i ∈ U, X.R i ⊆ X.K)
    (hRdisj : ∀ c, (↑(U.filter fun x => X.col x = c) : Set (Space d)).PairwiseDisjoint X.R)
    (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hc : 0 < cR) (hcC : cR < C) (hqR : qR < 1) (hHr : 0 ≤ Hr)
    (hb₀ : 0 < b₀) (hq : 0 < q) (hκ1 : κ ≤ 1) (hAV : 0 ≤ AV)
    (herror : X.δ / q ≤ 1) (hg : 0 ≤ X.gain)
    (hElsc : ∀ G, LowerSemicontinuous (fun xy : Space d × Space d => X.Em G xy))
    (hεA : 0 < εA) (hqRe : qR = εA / (cR + εA))
    (hRsh : ∀ j ∈ U, StrictMono (Rsh j)) (hRinf : ∀ j ∈ U, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ U, (s21BSupp X.f j).Nonempty →
      ∀ x, Rsh j 0 ≤ linfDist j x → linfDist j x < Rinf j → x ∈ X.R j)
    (hsupp : ∀ j ∈ U, ∀ x ∈ s21BSupp X.f j, linfDist j x < Rsh j 0)
    (hend : ∀ G, ∀ j ∈ U, (s21BSupp X.f j).Nonempty →
      ∀ x ∈ X.K₁f G ∪ X.K₂f G, Rinf j < linfDist j x)
    (h : DistRd d)
    (hh : T21R5R4ShiftAt X C c₁ b₀ q κ cR εA qR Hr AV Rsh rad ρ₁ ρ₂ aD U h) (k m : ℕ)
    (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ((((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
        X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z).card : ℕ) : ℝ) ≤
      (L * ((2 : ℝ) ^ ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ *
        (max 1 AV) ^ k)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
  obtain ⟨hvalE, hCE, hdisc, ⟨hwZ, hEm⟩, hid, hSpos, hsU, hs2, hgeo⟩ := hh
  rcases ((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
      X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z).eq_empty_or_nonempty with hemp | ⟨Z₀, hZ₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))) (Real.rpow_nonneg hq.le _)
  obtain ⟨⟨hZ₀U, hZ₀m⟩, hZ₀mem⟩ := And.imp_left Finset.mem_powersetCard.mp
    (Finset.mem_filter.mp hZ₀)
  obtain ⟨O, hdur, hTpos, hOK, hO₁, hO₂, hV⟩ :=
    hgeo ⟨Z₀, hZ₀U, Finset.card_pos.mp (by omega), hZ₀mem⟩
  set n := ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((C - c₁) * b₀)) * k⌋₊ with hn
  set Uc : ℕ → Finset (Space d) := fun c => U.filter fun x => X.col x = c with hUc
  -- the output events with the endpoint sets and units frozen at `h`
  set Ev := fun Z => s21BOutputEvent' X.Dm X.Em X.Dz X.K (fun _ => X.K₁f h) (fun _ => X.K₂f h)
    (fun _ => X.Sf h) (fun i _ => X.sf i h) X.ξ C c₁ b₀ X.gain q X.δ κ cR εA qR Hr X.f X.R id
    Rsh rad ρ₁ ρ₂ aD Z with hEv
  have hκm : ⌈κ * m⌉₊ ≤ m := Nat.ceil_le.mpr (by
    have : κ * (m : ℝ) ≤ 1 * m := mul_le_mul_of_nonneg_right hκ1 (Nat.cast_nonneg _)
    linarith)
  have hmonoc : ∀ c, ∀ Z ⊆ Uc c, ∃ c', ∀ x ∈ Z, X.col x = c' := fun c Z hZ =>
    ⟨c, fun x hx => (Finset.mem_filter.mp (hZ hx)).2⟩
  -- the per-colour bound
  have hper : ∀ c, ((((Uc c).powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈ Ev Z).card
      : ℝ) ≤ ((2 : ℝ) ^ n * (max 1 AV) ^ k) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
    intro c
    have hUcU : Uc c ⊆ U := Finset.filter_subset _ _
    have hVc : (((Uc c).filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
        S21BOwnCharge (X.Dm h) (id i) (rad i) ρ₁ ρ₂ (aD * q * X.Sf h) (X.R i)).card : ℝ) ≤
        AV / q :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUcU)) hV
    have := t21r5r4_shifted_count_field X.Dm X.Em X.Dz X.K (fun _ => X.K₁f h)
      (fun _ => X.K₂f h) (fun _ => X.Sf h) (fun i _ => X.sf i h) (ξ := X.ξ)
      (C := C) (c₁ := c₁) (b₀ := b₀) (g := X.gain) (q := q) (δ := X.δ) (κ := κ) (c := cR)
      (εA := εA) (qR := qR) (Hr := Hr) (AV := AV) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (aD := aD)
      X.f hf X.R hsuppR (Uc c) (hRdisj c)
      (fun i hi => hRK i (hUcU hi)) X.Fz h id Rsh rad Rinf hvalE hCE hwZ hdisc
      (fun Z hZ => (hid Z (hZ.trans hUcU) (hmonoc c Z hZ)).1) hEm (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) O hdur hTpos hOK hO₁ hO₂ hc₁ hc₁C hc
      hcC hqR hHr hb₀ hq hSpos herror hg (fun j hj => hsU j (hUcU hj))
      (fun j hj => hs2 j (hUcU hj)) (fun _ _ => hElsc _) hεA hqRe
      (fun j hj => hRsh j (hUcU hj)) (fun j hj => hRinf j (hUcU hj))
      (fun j hj => hwork j (hUcU hj)) (fun j hj => hsupp j (hUcU hj))
      (fun j hj => hend h j (hUcU hj)) k m hk hmk hκm hVc
    exact s21B_shifted_count_uniform_const hq hAV hmk this
  -- the coloured family is covered by the per-colour families
  have hsub : ((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
      X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z) ⊆
      (Finset.range L).biUnion fun c =>
        ((Uc c).powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈ Ev Z := by
    intro Z hZ
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hZ
    obtain ⟨⟨hZU, hZm⟩, ⟨c, hc'⟩, hmem⟩ := hZ
    have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨-, hK₁, hK₂, hS, hs⟩ := hid Z hZU ⟨c, hc'⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_range, ← hc' x₀ hx₀]; exact hcol x₀ (hZU hx₀)
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun x hx => ?_, hZm⟩, ?_⟩
      · rw [hUc, Finset.mem_filter]
        exact ⟨hZU hx, hc' x hx⟩
      · change S21BOutputPred' (X.Dz Z (addFun h (X.Fz Z))) (X.Em (addFun h (X.Fz Z)))
          (X.Dm (addFun h (X.Fz Z))) X.K (X.K₁f (addFun h (X.Fz Z))) (X.K₂f (addFun h (X.Fz Z)))
          X.ξ C c₁ (b₀ * q * X.Sf (addFun h (X.Fz Z))) X.gain q (X.Sf (addFun h (X.Fz Z))) X.δ κ
          cR εA qR Hr X.f X.R (fun i => X.sf i (addFun h (X.Fz Z))) id Rsh rad ρ₁ ρ₂ aD Z at hmem
        rw [hK₁, hK₂, hS] at hmem
        exact t21r5r4_outputPred'_congr_s hs hmem
  have hcard := Finset.card_le_card hsub
  calc ((((U.powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈
        X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z).card : ℕ) : ℝ)
      ≤ ∑ c ∈ Finset.range L,
          ((((Uc c).powersetCard m).filter fun Z => addFun h (X.Fz Z) ∈ Ev Z).card : ℝ) := by
        exact_mod_cast hcard.trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ Finset.range L, ((2 : ℝ) ^ n * (max 1 AV) ^ k) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) :=
        Finset.sum_le_sum fun c _ => hper c
    _ = (L * ((2 : ℝ) ^ n * (max 1 AV) ^ k)) * q ^ (-((m : ℝ) - ⌈κ * m⌉₊)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### The step clauses of `T21R5R4Tail` -/

open Classical in
/-- **The step clauses of `T21R5R4Tail`** (verbatim; `T21R5cSteps`, `S21/T21R5c.lean:804`, with the
output map's premise `T21R5SaBinDataM` at the middle shell `(r₁, r₂)`, R1′). -/
def T21R5R4Steps (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (r k : ℕ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
    0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
      2 * (p.d : ℝ) * (1 - α) ∧
    Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
      2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
    -- SV-21.10–.13: the output map on the full bin data (T21-R5c, (13.25) on hand)
    (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε →
      b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
      T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
        (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
    -- SV-21.17: null-measurability of the output events
    (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
    -- SV-21.17: invariance of the output events under the pinning constant
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
      ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
          addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
    -- SV-21.17: Cameron–Martin bound of the counting shifts
    (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
    -- SV-21.14–.16: the shifted count
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **`T21R5R4Steps` is the step part of `T21R5R4Tail`** (definitional): the tail from its
working objects, certificate, window, grid, envelope and step clauses. -/
theorem t21r5r4_tail_of_steps {p : Parameters} {Ecan Dcomp : Rule p} {C AH γ₁ γ₂ : ℝ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {κ lam a bexp : ℝ} {P : T21R5ProfileShape p.d}
    {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (h : ∀ (ℓ₀ ρm Ecost r₁ r₂ : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric g
          aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) ∧
        T21R5R4Steps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
          εS) :
    T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀
      Rsh := h

/-! ### The step clauses from field-level outputs -/

open Classical in
/-- **`T21R5cFieldOutputs` on the R4 bundle** (copy, `S21/T21R5c.lean:1423`): the output events
are `N ∪ event'` (shells `Rs b`, charge radius `radC b`, charge annulus `(ρ₁, ρ₂)`, charge
constant `aD`, arm charge `εA` with `qR = εA/(cR + εA)`), SV-21.14 is `T21R5R4ShiftAt` (charged
visited count), the insertion premise is `T21R5SaBinDataM` (R1′), and the shell side conditions
of `t21r5r4_outputPred_of_shell` are new range clauses (lower semicontinuity of `E`, shells
increasing below `Rinf`, hollow band inside the region, support inside the first shell, endpoint
sets outside the limiting cube; the last three only for labels with a nonempty support). -/
def T21R5R4FieldOutputs (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (L k₀ : ℕ) (Cb c₁ b₀ κo cR εA qR Hr AV κi ρ₁ ρ₂ aD : ℝ)
    (Rs : ℕ × ℤ → Space p.d → ℕ → ℝ) (radC Rinf : ℕ × ℤ → Space p.d → ℝ),
    0 ≤ c₁ ∧ c₁ < Cb ∧ 0 < cR ∧ cR < Cb ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧ 0 < κo ∧ κo ≤ 1 ∧
    0 < κi ∧ κi ≤ 1 ∧ 0 ≤ AV ∧ 0 < εA ∧ qR = εA / (cR + εA) ∧
    (∀ ε e b Z, NullMeasurableSet
      ((X ε e b).eventN' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD Z)
      ((normLGFLaw p.d).map id)) ∧
    (∀ k : ℕ, ∃ M, 0 ≤ M ∧ ∀ ε e b Z, Z.card ≤ k → IsCMBounded ((X ε e b).Fz Z) M) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      (∀ c, (↑((s21BinUniverse p.d b).filter fun x => (X ε e b).col x = c) :
        Set (Space p.d)).PairwiseDisjoint (X ε e b).R) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).col i < L) ∧
      0 ≤ (X ε e b).gain ∧ (X ε e b).δ / (2 : ℝ)⁻¹ ^ b.1 ≤ 1 ∧
      -- the shell side conditions (`t21r5r4_outputPred_of_shell`)
      (∀ G, LowerSemicontinuous (fun xy : Space p.d × Space p.d => (X ε e b).Em G xy)) ∧
      (∀ j ∈ s21BinUniverse p.d b, StrictMono (Rs b j)) ∧
      (∀ j ∈ s21BinUniverse p.d b, ∀ k, Rs b j k < Rinf b j) ∧
      (∀ j ∈ s21BinUniverse p.d b, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x, Rs b j 0 ≤ linfDist j x → linfDist j x < Rinf b j → x ∈ (X ε e b).R j) ∧
      (∀ j ∈ s21BinUniverse p.d b, ∀ x ∈ s21BSupp (X ε e b).f j, linfDist j x < Rs b j 0) ∧
      (∀ G, ∀ j ∈ s21BinUniverse p.d b, (s21BSupp (X ε e b).f j).Nonempty →
        ∀ x ∈ (X ε e b).K₁f G ∪ (X ε e b).K₂f G, Rinf b j < linfDist j x) ∧
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5R4ShiftAt (X ε e b) Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr AV (Rs b) (radC b)
          ρ₁ ρ₂ aD (s21BinUniverse p.d b) h) ∧
      (∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        addFun (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N ∧
          shiftNorm (id g) ((X ε e b).Fz Z) ∉ (X ε e b).N) ∧
      (∀ m, ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) ((X ε e b).Fz Z) ∈
            (X ε e b).event' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD
              Z ↔
          addFun (id g) ((X ε e b).Fz Z) ∈
            (X ε e b).event' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD
              Z)) ∧
      (∀ k, k₀ ≤ k → ∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
          id g ∉ (X ε e b).N →
        ∀ I ∈ V.powersetCard k, ∃ Z ⊆ I, κi * k ≤ Z.card ∧
          id g ∈ (X ε e b).event' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂
            aD Z)

open Classical in
/-- **`T21R5R4Steps` from the field-level outputs** (copy of `t21r5c_steps_of_fieldOutputs`,
`S21/T21R5c.lean:1557`): the output events `N ∪ event'`, the same `r, k, α, κ₂`, and
`K = L·2^{⌊A k⌋}·max(1,A_V)^k` from `t21r5r4_coloured_count`. -/
theorem t21r5r4_steps_of_fieldOutputs (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ)
    (hθ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2)
    (h : T21R5R4FieldOutputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf
      εS) :
    T21R5R4Steps p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  obtain ⟨X, L, k₀, Cb, c₁, b₀, κo, cR, εA, qR, Hr, AV, κi, ρ₁, ρ₂, aD, Rs, radC, Rinf, hc₁,
    hc₁C, hc, hcC, hqR, hHr, hb₀, hκo0, hκo1, hκi, hκi1, hAV, hεA, hqRe, hEv, hF, hrange⟩ := h
  set θ₀ := Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 with hθ₀
  set dd : ℝ := (p.d : ℝ) with hdd
  have hdd0 : 0 ≤ dd := Nat.cast_nonneg _
  have hκθ : 0 < κo * θ₀ := mul_pos hκo0 hθ
  have hden : 0 < κo * θ₀ + 2 * dd := by positivity
  have hfrac : 2 * dd / (κo * θ₀ + 2 * dd) < 1 := (div_lt_one hden).mpr (by linarith)
  have hfrac0 : 0 ≤ 2 * dd / (κo * θ₀ + 2 * dd) := div_nonneg (by positivity) hden.le
  set α := (1 + 2 * dd / (κo * θ₀ + 2 * dd)) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have hα1 : α < 1 := by rw [hα]; linarith
  have hγpos : 0 < α * κo * θ₀ - 2 * dd * (1 - α) := by
    have h1 : 2 * dd / (κo * θ₀ + 2 * dd) < α := by rw [hα]; linarith
    have h2 := (div_lt_iff₀ hden).mp h1
    have h3 : α * κo * θ₀ - 2 * dd * (1 - α) = α * (κo * θ₀ + 2 * dd) - 2 * dd := by ring
    rw [h3]; linarith
  set γ := α * κo * θ₀ - 2 * dd * (1 - α) with hγ
  set k : ℕ := max (max k₀ 1) ⌈(Ecost / γ + 1) / κi⌉₊ with hk
  set r : ℕ := ⌈κi * k⌉₊ with hr
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hκik : Ecost / γ + 1 ≤ κi * k := by
    have h1 : (Ecost / γ + 1) / κi ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hκi] at h1; linarith
  have hrk : κi * k ≤ r := Nat.le_ceil _
  have hrk' : r ≤ k := Nat.ceil_le.mpr (by
    have : κi * (k : ℝ) ≤ 1 * k := mul_le_mul_of_nonneg_right hκi1 (Nat.cast_nonneg _)
    linarith)
  have hr1 : 1 ≤ r := by
    have hpos : 0 < κi * k := mul_pos hκi (by exact_mod_cast hk1)
    have : (0 : ℝ) < r := lt_of_lt_of_le hpos hrk
    exact_mod_cast this
  have hdecay : Ecost < γ * (r : ℝ) := by
    have : Ecost / γ < r := by linarith
    rwa [div_lt_iff₀ hγpos, mul_comm] at this
  set n := ⌊(1 + 5 * (2 * (1 + (1 - qR) * Hr) + 1) / ((Cb - c₁) * b₀)) * k⌋₊ with hn
  obtain ⟨M, hM0, hMb⟩ := hF k
  -- the counting shifts, truncated to at most `k` labels
  refine ⟨r, k,
    fun ε e b Z =>
      (X ε e b).eventN' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD Z,
    fun ε e b Z => if Z.card ≤ k then (X ε e b).Fz Z else 0, M, α, (37 : ℝ) ^ p.d,
    L * ((2 : ℝ) ^ n * (max 1 AV) ^ k), κo, hk1, hα0, hα1, by positivity, hκo0.le, le_rfl,
    hγpos.le, hdecay, ?_, hEv, ?_, ?_, ?_⟩
  · -- SV-21.10–.13: the output map, from the insertion clause on the full bin data
    intro ε hε g e b V he hb hVU h2k hbin
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hins⟩ := hrange ε hε e he b hb
    by_cases hN : id g ∈ (X ε e b).N
    · -- on the exceptional set every input set is its own output
      exact ⟨id, fun I hI => ⟨subset_rfl, (Finset.mem_powersetCard.mp hI).2 ▸ hrk', Or.inl hN⟩⟩
    have hI := hins k hk0 g V hVU h2k hbin hN
    choose! out hsub hcard hmem using hI
    exact ⟨out, fun I hI => ⟨hsub I hI, Nat.ceil_le.mpr (hcard I hI), Or.inr (hmem I hI)⟩⟩
  · -- pinning invariance
    intro ε hε e he b hb m hm
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, hinv, -⟩ := hrange ε hε e he b hb
    filter_upwards [hinv m, hav m] with g hg hav' Z hZ
    have hZk : Z.card ≤ k := (Finset.mem_powersetCard.mp hZ).2.trans_le (Finset.mem_Icc.mp hm).2
    simp only [hZk, ↓reduceIte, T21R5cFieldData.eventN', Set.mem_union, (hav' Z hZ).1,
      (hav' Z hZ).2, false_or]
    exact hg Z hZ
  · -- Cameron–Martin bounds of the truncated shifts
    intro ε e b Z
    by_cases hZ : Z.card ≤ k
    · simp only [hZ, ↓reduceIte]
      exact hMb ε e b Z hZ
    · simp only [hZ, ↓reduceIte]
      intro φ
      simp only [ContinuousMap.coe_zero, Pi.zero_apply, zero_mul, MeasureTheory.integral_zero,
        abs_zero]
      exact mul_nonneg hM0 (logNorm_nonneg _)
  · -- SV-21.14–.16: the charged shifted count, summed over colour classes
    intro ε hε e he b hb m hm
    obtain ⟨hf, hsuppR, hRK, hRdisj, hcol, hg, herror, hElsc, hRsh, hRinf, hwork, hsupp, hend,
      hae, hav, -, -⟩ := hrange ε hε e he b hb
    obtain ⟨hrm, hmk⟩ := Finset.mem_Icc.mp hm
    filter_upwards [hae, hav m] with g hg' hav'
    have hcongr : ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (addFun (id g) (if Z.card ≤ k then (X ε e b).Fz Z else 0) ∈
          (X ε e b).eventN' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD Z ↔
        addFun (id g) ((X ε e b).Fz Z) ∈
          (X ε e b).event' Cb c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) κo cR εA qR Hr (Rs b) (radC b) ρ₁ ρ₂ aD
            Z) := fun Z hZ => by
      simp only [(Finset.mem_powersetCard.mp hZ).2.trans_le hmk, ↓reduceIte,
        T21R5cFieldData.eventN', Set.mem_union, (hav' Z hZ).1, false_or]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (t21r5r4_coloured_count (X ε e b) (s21BinUniverse p.d b) L hcol hf hsuppR hRK hRdisj
        hc₁ hc₁C hc hcC hqR hHr hb₀ (by positivity) hκo1 hAV herror hg hElsc hεA hqRe hRsh
        hRinf hwork hsupp hend (id g) hg' k m hk1 (hr1.trans hrm) hmk)
    intro Z hZ
    rw [Finset.mem_filter] at hZ ⊢
    exact ⟨hZ.1, (hcongr Z hZ.1).mp hZ.2⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_shiftAt_of_rest
#print axioms PositiveQMetric.t21r5r4_outputPred'_congr_s
#print axioms PositiveQMetric.t21r5r4_shifted_count_field
#print axioms PositiveQMetric.t21r5r4_coloured_count
#print axioms PositiveQMetric.t21r5r4_tail_of_steps
#print axioms PositiveQMetric.t21r5r4_steps_of_fieldOutputs
