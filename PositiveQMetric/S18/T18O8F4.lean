import PositiveQMetric.S18.T18SpanAnnular
import PositiveQMetric.S18.AssemblyRecordCoreR

/-!
# O8-F4: field 4 obligation O8, the annular core recurrence at a discounted geodesic

QAUDIT-9 §I10, obligation O8 (ruling Q50). The statement there is

```
theorem t18_discountedGeodesic_coreSpan_ann (p : Parameters) (D : Rule p) (hD : Canonical p D)
    (h : Distribution p.d) (F : C(Space p.d, ℝ)) (Kg : Set (Space p.d)) (hKg : IsClosed Kg) …
```

with the cores of the survivor metric `D h` on the annular working sets `U k` and a constrained
unit-speed geodesic `P` of the discounted metric `D (h − F)`.

* The name `t18_discountedGeodesic_coreSpan_ann` is already taken in `PositiveQMetric` by
  L3b-Annular (`S18/T18SpanAnnular.lean:290`, the `Sel`-path, `[0,1]`/`D_h`-length form), so the
  obligation is stated here under the `t18o8_` prefix.
* **As typed, O8 has no hypothesis linking `D h` to `D (h − F)`.** `Canonical p D` is an
  almost-sure statement about `D` at the pinned field (`Assembly/Vocab.lean`: "This imposes no
  condition on the rule at perturbed inputs"), so at a fixed `h` the two metrics `D h` and
  `D (h − F)` are unrelated, and the cores of `D h` say nothing about geodesics of `D (h − F)`.
  The step "`localRho (D h) (U k) = localRho (D (h − F)) (U k)` by `hF0` and rule locality" of §I10
  needs the deterministic Weyl identity at `h`, which is the first clause of `s18GoodField p D`
  (L3 and L3b take `hg : h ∈ s18GoodField p D` for exactly this). The as-typed statement is refuted
  below (`t18o8_asTyped_false`): for any canonical rule, a null-set modification of it is canonical
  and violates the conclusion.
* **`t18o8_discountedGeodesic_coreSpan_ann`**: O8 word for word with one added hypothesis
  `hg : h ∈ s18GoodField p D` (a.s. true: `s18GoodField_ae`; the survivor cores of the C4/C5 chain
  already quantify `∀ ω ∈ s18GoodField p D`). Proof: `D (h − F) = (D h)^{e^{−ξF}}`
  (`s18_baseField_eq_weighted`), the weight is `1` on `U k` (`hF0`), so the annular intrinsic cores
  agree (`t18sd_localCoreExcess_weighted_eq`), and L3b's nested annular recurrence
  `t18sa_core_nested_ann` applies to `D (h − F)` (whose `val` is continuous by
  `continuous_from_weighted`). `hD`, `hKg`, `hρ0` are not used.
  `t18o8_discountedGeodesic_coreSpan_ann_goodSet`: the same with `h ∈ s18GoodSet p D E C`, the
  hypothesis the C4 survivor lemma (`t18pdc3c_survivorEvent3_of_buildC4`) already carries.
* **`T18O8AsTyped p`** is §I10's O8 verbatim as a proposition (`{ε} {P} {L}` made explicit), and
  **`t18o8_asTyped_false`**: `Canonical p D → ¬ T18O8AsTyped p`. The witness: `t18o8Modify D`
  equals `D` off the level sets `h₁(0) = 5` and `h₁(0) = 4` of the unit sphere average (null, as
  the normalized field has `h₁(0) = 0` a.s.; `t18o8Modify_canonical` through
  `i10_canonical_of_ae_eq`); on them it is the discrete `⊤`-metric `t18o8DiscreteMetric` and the
  Euclidean metric `t18o8EuclidMetric`. At `h = 5` (constant), `F = (2 − |·|)⁺` (mean `1` on the
  unit sphere, `0` on the annuli `2 < |·|_∞ ≤ 3`), `x = 0`, `ρ_k = 2 + 1/(k+1)`, `Kg = univ`,
  `U k` = the annuli, `ε = 0`, `s = 1`, `Y = 0`, `n = 1`, `P` the unit-speed coordinate segment
  `t ↦ (t − 4) e₀` on `[0, 8]`: the cores of the discrete metric are `0` (its Lipschitz codes are
  constant and cannot cross a strict annulus), but the Euclidean geodesic has visit span `≥ 1` in
  `cbox 0 ρ₁`, while the conclusion says `≤ 0`.
* No definition of QAUDIT-9 §I2–§I6 is used by O8, so there is no bridge to R8-F4Final's names.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 HigherDimLFPP.DGZ

/-! ## O8 with the good-field hypothesis (proved) -/

set_option linter.unusedVariables false in
/-- **O8 (QAUDIT-9 §I10) with the good-field hypothesis.** The annular nested recurrence at a
discounted geodesic: if `F = 0` on the annular working sets `U k` (`annulusBox x ρ_{k+1} ρ_k ∩ Kg ⊆
U k ⊆ Kg`) and the annular intrinsic cores of the survivor metric `D h` there are at most `Y k`,
then every unit-speed constrained time geodesic `P` of `D (h − F)` in `Kg` with endpoints outside
every `obox x ρ_k` satisfies
`span(cbox x ρ_n) ≤ q^n span(cbox x ρ_0) + Σ_{j<n} q^{n-1-j} s_j Y_j`, `q = ε/(1+ε)`.
Word for word §I10's O8 plus `hg : h ∈ s18GoodField p D` (the Weyl identity at `h` and
continuity of `D h`), without which the statement is false (`t18o8_asTyped_false`). -/
theorem t18o8_discountedGeodesic_coreSpan_ann (p : Parameters) (D : Rule p) (hD : Canonical p D)
    (h : Distribution p.d) (hg : h ∈ s18GoodField p D)
    (F : C(Space p.d, ℝ)) (Kg : Set (Space p.d)) (hKg : IsClosed Kg)
    (x : Space p.d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k) (hρ0 : ∀ k, 0 < ρ k)
    (U : ℕ → Set (Space p.d)) (hUK : ∀ k, U k ⊆ Kg)
    (hKU : ∀ k, S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k)
    (hF0 : ∀ k, ∀ w ∈ U k, F w = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k)
    (hcore : ∀ k, localCoreExcess (localRho (D h).toExtMetric (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
      (cbox x (ρ (k + 1))) (obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    {P : ℝ → Space p.d} {L : ℝ}
    (hP : (D (addFun h (-F))).toExtMetric.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hspd : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      (D (addFun h (-F))).toExtMetric.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic (D (addFun h (-F))).toExtMetric Kg P L)
    (hPK : MapsTo P (Icc 0 L) Kg)
    (hend : ∀ k, P 0 ∉ obox x (ρ k) ∧ P L ∉ obox x (ρ k)) (n : ℕ) :
    S15.visitSpan P L (cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * S15.visitSpan P L (cbox x (ρ 0)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) := by
  set wt : Space p.d → ℝ := fun z => Real.exp (-p.ξ.1 * F z) with hwt
  have hw : Continuous (wt ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2
  have hpos : ∀ v, 0 < wt v := fun _ => Real.exp_pos _
  have hDg : (D (addFun h (-F))).toExtMetric = (D h).toExtMetric.weighted wt hw hpos :=
    s18_baseField_eq_weighted p D hg F
  have hval : Continuous (D (addFun h (-F))).toExtMetric.val := by
    rw [hDg]
    exact hg.2.2.comp ((D h).toExtMetric.continuous_from_weighted wt hw hpos)
  have hU1 : ∀ k, ∀ v ∈ U k, wt v = 1 := by
    intro k v hv
    simp only [hwt, hF0 k v hv, mul_zero, Real.exp_zero]
  have hcore' : ∀ k < n, localCoreExcess (localRho (D (addFun h (-F))).toExtMetric (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
      (cbox x (ρ (k + 1))) (obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k) := by
    intro k _
    rw [hDg, t18sd_localCoreExcess_weighted_eq (D h).toExtMetric wt hw hpos (U k) (hU1 k)
      (hKU k)]
    exact hcore k
  exact t18sa_core_nested_ann hval U x ρ hε sU Y n (fun k _ => hUK k) (fun k _ => hρ k)
    (fun k _ => hsU k) (fun k _ => hY k) (fun k _ => hKU k) hcore' hP hambient hspd hgeo hPK
    (fun k _ => hend k)

/-- **O8 at the survivor's good set** (the form the C4/C5 survivor lemmas carry:
`ω ∈ s18GoodSet p D E C`, `S18/AssemblyRecordCoreR.lean`). -/
theorem t18o8_discountedGeodesic_coreSpan_ann_goodSet (p : Parameters) (D E : Rule p)
    (hD : Canonical p D) {C : ℝ} (h : Distribution p.d) (hgs : h ∈ s18GoodSet p D E C)
    (F : C(Space p.d, ℝ)) (Kg : Set (Space p.d)) (hKg : IsClosed Kg)
    (x : Space p.d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k) (hρ0 : ∀ k, 0 < ρ k)
    (U : ℕ → Set (Space p.d)) (hUK : ∀ k, U k ⊆ Kg)
    (hKU : ∀ k, S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k)
    (hF0 : ∀ k, ∀ w ∈ U k, F w = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k)
    (hcore : ∀ k, localCoreExcess (localRho (D h).toExtMetric (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
      (cbox x (ρ (k + 1))) (obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    {P : ℝ → Space p.d} {L : ℝ}
    (hP : (D (addFun h (-F))).toExtMetric.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L))
    (hspd : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      (D (addFun h (-F))).toExtMetric.len P u v = ENNReal.ofReal (v - u))
    (hgeo : ConstrainedTimeGeodesic (D (addFun h (-F))).toExtMetric Kg P L)
    (hPK : MapsTo P (Icc 0 L) Kg)
    (hend : ∀ k, P 0 ∉ obox x (ρ k) ∧ P L ∉ obox x (ρ k)) (n : ℕ) :
    S15.visitSpan P L (cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * S15.visitSpan P L (cbox x (ρ 0)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j) :=
  t18o8_discountedGeodesic_coreSpan_ann p D hD h hgs.1.1 F Kg hKg x ρ hρ hρ0 U hUK hKU hF0 hε
    sU Y hsU hY hcore hP hambient hspd hgeo hPK hend n

/-! ## O8 as typed is false: a null-set modification of a canonical rule -/

/-- The discrete extended metric on `Space d` (`⊤` off the diagonal). -/
def t18o8DiscreteMetric (d : ℕ) : LSCMetric (Space d) :=
  ⟨fun q => if q.1 = q.2 then 0 else ⊤,
    ⟨fun x => by simp, fun x y h => by
        by_contra hxy
        simp [hxy] at h,
      fun x y => by simp [eq_comm],
      fun x y z => by
        by_cases hxz : x = z
        · simp [hxz]
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · simp [hxy, hxz]⟩,
    by
      intro q y hy
      by_cases hq : q.1 = q.2
      · simp [hq] at hy
      · have hopen : IsOpen (Set.diagonal (Space d))ᶜ := isClosed_diagonal.isOpen_compl
        filter_upwards [hopen.mem_nhds (show q ∈ (Set.diagonal (Space d))ᶜ from hq)] with q' hq'
        have hq'' : q'.1 ≠ q'.2 := hq'
        have hval : (if q'.1 = q'.2 then (0 : ℝ≥0∞) else ⊤) = ⊤ := by simp [hq'']
        rw [hval]
        exact lt_of_lt_of_le hy le_top⟩

/-- The Euclidean metric on `Space d`, as a lower-semicontinuous metric. -/
def t18o8EuclidMetric (d : ℕ) : LSCMetric (Space d) :=
  ⟨fun q => edist q.1 q.2,
    ⟨fun x => edist_self x, fun _ _ h => edist_eq_zero.mp h, fun x y => edist_comm x y,
      fun x y z => edist_triangle x y z⟩,
    continuous_edist.lowerSemicontinuous⟩

theorem t18o8Discrete_apply {d : ℕ} (x y : Space d) :
    (t18o8DiscreteMetric d).toExtMetric (x, y) = if x = y then 0 else ⊤ := rfl

theorem t18o8Euclid_apply {d : ℕ} (x y : Space d) :
    (t18o8EuclidMetric d).toExtMetric (x, y) = edist x y := rfl

/-- The modification of a rule on the two level sets `h₁(0) = 5` and `h₁(0) = 4` of the unit
sphere average (null for the normalized field, which has `h₁(0) = 0` a.s.). -/
def t18o8Modify {p : Parameters} (D : Rule p) : Rule p := fun h =>
  if sphereAvg h 1 0 = 5 then t18o8DiscreteMetric p.d
  else if sphereAvg h 1 0 = 4 then t18o8EuclidMetric p.d else D h

theorem t18o8Modify_borel {p : Parameters} {D : Rule p} (hD : BorelRule D) :
    BorelRule (t18o8Modify D) := by
  unfold BorelRule at hD ⊢
  have hs1 : MeasurableSet {h : Distribution p.d | sphereAvg h 1 0 = 5} :=
    measurableSet_eq_fun (measurable_sphereAvg_left 1 0) measurable_const
  have hs2 : MeasurableSet {h : Distribution p.d | sphereAvg h 1 0 = 4} :=
    measurableSet_eq_fun (measurable_sphereAvg_left 1 0) measurable_const
  have heq : (fun h => epi (t18o8Modify D h)) = fun h =>
      if sphereAvg h 1 0 = 5 then epi (t18o8DiscreteMetric p.d)
      else if sphereAvg h 1 0 = 4 then epi (t18o8EuclidMetric p.d) else epi (D h) := by
    funext h
    unfold t18o8Modify
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const hD)

theorem t18o8Modify_canonical {p : Parameters} {D : Rule p} (hD : Canonical p D) :
    Canonical p (t18o8Modify D) := by
  refine i10_canonical_of_ae_eq hD (t18o8Modify_borel hD.1) ?_
  filter_upwards [(i11_isNormalizedLGF_id p).2] with h hh
  have hh' : sphereAvg h 1 0 = 0 := hh
  unfold t18o8Modify
  simp [hh']

/-- **O8 exactly as typed in QAUDIT-9 §I10** (as a proposition; the theorem
`t18_discountedGeodesic_coreSpan_ann` of §I10 is `∀ p, T18O8AsTyped p`, the implicit binders
`{ε} {P} {L}` made explicit). -/
def T18O8AsTyped (p : Parameters) : Prop :=
  ∀ (D : Rule p) (_hD : Canonical p D)
    (h : Distribution p.d) (F : C(Space p.d, ℝ)) (Kg : Set (Space p.d)) (_hKg : IsClosed Kg)
    (x : Space p.d) (ρ : ℕ → ℝ) (_hρ : ∀ k, ρ (k + 1) ≤ ρ k) (_hρ0 : ∀ k, 0 < ρ k)
    (U : ℕ → Set (Space p.d)) (_hUK : ∀ k, U k ⊆ Kg)
    (_hKU : ∀ k, S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k)
    (_hF0 : ∀ k, ∀ w ∈ U k, F w = 0)
    (ε : ℝ) (_hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (_hsU : ∀ k, 0 < sU k) (_hY : ∀ k, 0 ≤ Y k)
    (_hcore : ∀ k, localCoreExcess (localRho (D h).toExtMetric (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
      (cbox x (ρ (k + 1))) (obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k))
    (P : ℝ → Space p.d) (L : ℝ)
    (_hP : (D (addFun h (-F))).toExtMetric.IsCurve P 0 L) (_hambient : ContinuousOn P (Icc 0 L))
    (_hspd : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      (D (addFun h (-F))).toExtMetric.len P u v = ENNReal.ofReal (v - u))
    (_hgeo : ConstrainedTimeGeodesic (D (addFun h (-F))).toExtMetric Kg P L)
    (_hPK : MapsTo P (Icc 0 L) Kg)
    (_hend : ∀ k, P 0 ∉ obox x (ρ k) ∧ P L ∉ obox x (ρ k)) (n : ℕ),
    S15.visitSpan P L (cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * S15.visitSpan P L (cbox x (ρ 0)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j)

/-- **O8 as typed is false** at every `p` that has a canonical rule. Modify a canonical `D` on
the null level sets `h₁(0) = 5`, `h₁(0) = 4` (`t18o8Modify`, still canonical): at the constant
field `h = 5` the rule is the discrete metric, whose annular cores are `0` (its Lipschitz codes are
constant, and a constant code cannot cross a strict annulus), while at `h − F` (`F = (2 − |·|)⁺`,
mean `1` on the unit sphere, `0` on the annuli `2 < |·|_∞ ≤ 3`) it is the Euclidean metric, whose
unit-speed segment through the centre has visit span `≥ 1` in `cbox 0 ρ₁`. With `ε = 0`, `Y = 0`,
`n = 1` the conclusion says that span is `≤ 0`. -/
theorem t18o8_asTyped_false (p : Parameters) {D : Rule p} (hD : Canonical p D) :
    ¬ T18O8AsTyped p := by
  intro H
  have hd3 := p.dimension
  set i₀ : Fin p.d := ⟨0, by omega⟩ with hi₀
  set D' := t18o8Modify D with hD'
  have hD'can : Canonical p D' := t18o8Modify_canonical hD
  -- the shift and the two fields
  let F : C(Space p.d, ℝ) := ⟨fun w => max 0 (2 - ‖w‖), by fun_prop⟩
  have hFapp : ∀ w, F w = max 0 (2 - ‖w‖) := fun _ => rfl
  set h₀ : Distribution p.d := ofCont (ContinuousMap.const (Space p.d) 5) with hh₀
  have hs₀ : sphereAvg h₀ 1 0 = 5 := sphereAvg_const (by omega) 5 1 0
  have hprob := isProbabilityMeasure_unitSphereProb (d := p.d) (by omega)
  have hmean : ∫ u, (-F) (0 + (1 : ℝ) • u) ∂(unitSphereProb p.d) = -1 := by
    calc ∫ u, (-F) (0 + (1 : ℝ) • u) ∂(unitSphereProb p.d)
        = ∫ _u, (-1 : ℝ) ∂(unitSphereProb p.d) := by
          apply integral_congr_ae
          filter_upwards [ae_unitSphereProb_norm_eq_one p.d] with u hu
          simp only [ContinuousMap.neg_apply, hFapp, zero_add, one_smul, hu]
          norm_num
      _ = -1 := by simp
  have hs₁ : sphereAvg (addFun h₀ (-F)) 1 0 = 4 := by
    rw [sphereAvg_addFun_of_tendsto (tendsto_sphereAvgSeq_ofCont _ 1 0) (-F), hs₀, hmean]
    norm_num
  have hD1 : D' h₀ = t18o8DiscreteMetric p.d := by
    simp only [hD', t18o8Modify, hs₀]
    norm_num
  have hD2 : D' (addFun h₀ (-F)) = t18o8EuclidMetric p.d := by
    simp only [hD', t18o8Modify, hs₁]
    norm_num
  -- the radii
  set ρ : ℕ → ℝ := fun k => 2 + 1 / ((k : ℝ) + 1) with hρdef
  have hρlt : ∀ k, ρ (k + 1) < ρ k := by
    intro k
    simp only [hρdef]
    push_cast
    have : 1 / ((k : ℝ) + 1 + 1) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hρ2 : ∀ k, 2 < ρ k := fun k => by
    simp only [hρdef]
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hρ3 : ∀ k, ρ k ≤ 3 := fun k => by
    simp only [hρdef]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    linarith
  set U : ℕ → Set (Space p.d) := fun k => S15.annulusBox 0 (ρ (k + 1)) (ρ k) with hUdef
  have hF0 : ∀ k, ∀ w ∈ U k, F w = 0 := by
    intro k w hw
    have hw2 : ¬ ∀ i, |w i - (0 : Space p.d) i| < ρ (k + 1) := hw.2
    push Not at hw2
    obtain ⟨i, hi⟩ := hw2
    have hni : ‖w.ofLp i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
    have hwi : |w i - (0 : Space p.d) i| = ‖w.ofLp i‖ := by
      simp [Real.norm_eq_abs]
    rw [hFapp]
    apply max_eq_left
    linarith [hρ2 (k + 1)]
  -- the cores of the discrete metric vanish
  have hcore : ∀ k, localCoreExcess (localRho (D' h₀).toExtMetric (U k))
      (S15.annulusBox 0 (ρ (k + 1)) (ρ k) ∩ univ)
      (cbox 0 (ρ (k + 1))) (obox 0 (ρ k)) 0 ((fun _ => (1 : ℝ)) k) ≤
        ENNReal.ofReal ((fun _ => (0 : ℝ)) k) := by
    intro k
    rw [hD1]
    unfold localCoreExcess
    apply iSup₂_le
    rintro ⟨⟨c₁, c₂⟩, M⟩ ⟨hA1, -, hL1, -⟩
    exfalso
    have hlip := hL1 code0 code1
    have hfin : (M : ℝ≥0∞) * edist code0 code1 < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) (edist_lt_top _ _)
    have hle := le_localRho (t18o8DiscreteMetric p.d).toExtMetric (U k) (c₁ code0) (c₁ code1)
    have hconst : c₁ code0 = c₁ code1 := by
      by_contra hne
      rw [t18o8Discrete_apply] at hle
      simp only [hne, ite_false] at hle
      exact absurd (lt_of_le_of_lt (hle.trans hlip) hfin) (lt_irrefl _)
    have h0 : c₁ code0 ∈ cbox 0 (ρ (k + 1)) := hA1.2.1
    have h1 : c₁ code1 ∉ obox 0 (ρ k) := hA1.2.2
    rw [← hconst] at h1
    exact h1 fun i => lt_of_le_of_lt (h0 i) (hρlt k)
  -- the Euclidean unit-speed segment through the centre
  set P : ℝ → Space p.d := fun t => EuclideanSpace.single i₀ (t - 4) with hPdef
  have hPedist : ∀ s t, edist (P s) (P t) = edist s t := by
    intro s t
    simp only [hPdef, EuclideanSpace.single, PiLp.edist_single_same]
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    ring_nf
  have hPiso : Isometry P := hPedist
  have hEiso : Isometry ((t18o8EuclidMetric p.d).toExtMetric.pt ∘ P) := by
    intro s t
    rw [Function.comp_apply, Function.comp_apply, ExtMetric.edist_pt, t18o8Euclid_apply,
      hPedist]
  have hreal : ∀ u v : ℝ, u ≤ v → edist u v = ENNReal.ofReal (v - u) := by
    intro u v huv
    rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hlen : ∀ u v : ℝ, u ≤ v →
      (t18o8EuclidMetric p.d).toExtMetric.len P u v = ENNReal.ofReal (v - u) := by
    intro u v huv
    apply le_antisymm
    · have hlip : LipschitzOnWith 1 ((t18o8EuclidMetric p.d).toExtMetric.pt ∘ P) (Icc u v) :=
        hEiso.lipschitzWith.lipschitzOnWith
      have h := hlip.comp_eVariationOn_le (g := id) (s := Icc u v) (fun _ h => h)
      simpa only [Function.comp_id, ExtMetric.len, LQGMetric.MetricGeometry.curveLength,
        eVariationOn_id_Icc, ENNReal.coe_one, one_mul] using h
    · have h := ExtMetric.le_len (t18o8EuclidMetric p.d).toExtMetric P huv
      rwa [t18o8Euclid_apply, hPedist, hreal u v huv] at h
  have hP : (D' (addFun h₀ (-F))).toExtMetric.IsCurve P 0 8 := by
    rw [hD2]
    exact ⟨by norm_num, hEiso.continuous.continuousOn⟩
  have hspd : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 8 →
      (D' (addFun h₀ (-F))).toExtMetric.len P u v = ENNReal.ofReal (v - u) := by
    intro u v _ huv _
    rw [hD2]
    exact hlen u v huv
  have hgeo : ConstrainedTimeGeodesic (D' (addFun h₀ (-F))).toExtMetric univ P 8 := by
    rw [hD2]
    intro u v _ huv _ γ e f hγ _ hγe hγf
    have h := ExtMetric.le_len (t18o8EuclidMetric p.d).toExtMetric γ hγ.1
    rwa [hγe, hγf, t18o8Euclid_apply, hPedist, hreal u v huv] at h
  have hcoord : ∀ t : ℝ, ∀ i, (P t) i = if i = i₀ then t - 4 else 0 := by
    intro t i
    simp [hPdef]
  have hend : ∀ k, P 0 ∉ obox 0 (ρ k) ∧ P 8 ∉ obox 0 (ρ k) := by
    intro k
    constructor
    · intro hm
      have h := hm i₀
      rw [hcoord] at h
      norm_num at h
      linarith [hρ3 k]
    · intro hm
      have h := hm i₀
      rw [hcoord] at h
      norm_num at h
      linarith [hρ3 k]
  have hvisit : ∀ t : ℝ, 0 ≤ t → t ≤ 8 → |t - 4| ≤ 1 →
      t ∈ S15.visitTimes P 8 (cbox 0 (ρ 1)) := by
    intro t ht0 ht8 ht
    refine ⟨⟨ht0, ht8⟩, ?_⟩
    intro i
    rw [hcoord]
    by_cases hi : i = i₀
    · simp only [hi, ite_true, PiLp.zero_apply, sub_zero]
      linarith [hρ2 1]
    · simp only [hi, ite_false, PiLp.zero_apply, sub_zero, abs_zero]
      linarith [hρ2 1]
  have hspan : (1 : ℝ) ≤ S15.visitSpan P 8 (cbox 0 (ρ 1)) := by
    have h := S15.sub_le_visitSpan (hvisit 4 (by norm_num) (by norm_num) (by norm_num))
      (hvisit 5 (by norm_num) (by norm_num) (by norm_num))
    linarith
  have hmain := H D' hD'can h₀ F univ isClosed_univ 0 ρ (fun k => (hρlt k).le)
    (fun k => by linarith [hρ2 k]) U (fun _ => subset_univ _) (fun k => by
      simp only [hUdef, inter_univ]; exact subset_rfl) hF0 0 le_rfl (fun _ => 1) (fun _ => 0)
    (fun _ => one_pos) (fun _ => le_rfl) hcore P 8 hP hPiso.continuous.continuousOn
    hspd hgeo (mapsTo_univ _ _) hend 1
  norm_num at hmain hspan
  linarith

end PositiveQMetric

end

#print axioms PositiveQMetric.t18o8_discountedGeodesic_coreSpan_ann
#print axioms PositiveQMetric.t18o8_discountedGeodesic_coreSpan_ann_goodSet
#print axioms PositiveQMetric.t18o8Modify_canonical
#print axioms PositiveQMetric.t18o8_asTyped_false
