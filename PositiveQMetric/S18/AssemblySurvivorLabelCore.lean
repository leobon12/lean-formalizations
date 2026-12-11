import PositiveQMetric.S18.AssemblyGoodFacts

/-!
# The survivor side's label data without the a.s. and near-maximal facts

`S18SurvivorLabelCore` is `S18SurvivorLabelData` without the sixteen fields that follow from the
realization's a.s. facts (`s18GoodField`) or from the near-maximal inequality at the menu pair:
- the pinned-field scaling and the pinned base-field metrics for every allowed subset, with their
  finiteness;
- the Weyl identities at the base fields;
- the length property;
- continuity and lower bounds of the discount weights;
- finiteness of the constrained distance;
- the two near-maximal bounds.

In their place: the discount exponent is `ξ = p.ξ`, the profiles are bounded (`|f i| ≤ fb`), and
the scene constants are the record's (`C = C'`, `δ = δ'`). `S18SurvivorLabelCore.data` rebuilds
`S18SurvivorLabelData` from a good field, the near-maximal inequality and finiteness of
the constrained distance.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor side's label-level data proper.** -/
structure S18SurvivorLabelCore (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (R : ℝ) (k r : ℕ) (q : ℝ) (f : α → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ C' δ' : ℝ) where
S0 : Finset α
ξ : ℝ
hξ : 0 ≤ ξ
hk : 1 ≤ k
hNk : 2 * k ≤ S0.card
z : α → Space p.d
rad : α → ℝ
m : α → ℝ
hrad : ∀ i ∈ S0, 0 < rad i
gm : ℝ
wm : ℝ
hgm : 2 ≤ gm
hgw : gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hyfar : ∀ i ∈ S0, max (gm * rad i) (3 * rad i) < cubicalRadius ((y : Space p.d) - z i)
hlo : ∀ i ∈ S0, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
hhi : ∀ i ∈ S0, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
τ₀ : α → ℝ
hτ₀ : ∀ i ∈ S0, τ₀ i ∈ Icc 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h)
hvisit : ∀ i ∈ S0, cubicalRadius ((s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R)
    x y h) (τ₀ i) - z i) < rad i / 2
hlow : ∀ i ∈ S0, MiddleShellLowerCrossing (Dr h).toExtMetric (z i) (rad i) (m i)
aI : α → ℝ
haI : ∀ i ∈ S0, 0 ≤ aI i
hinsΓ : ∀ i ∈ S0, ∀ x ∈ s18CBall (z i) (gm * rad i), ∀ y ∈ s18CBall (z i) (gm * rad i), (Dr
    h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z')) (s18CBall (z i) (wm * rad
    i)) (x, y) < ENNReal.ofReal (aI i / 2)
a : ℝ
S : ℝ
hq : 0 < q
hS : 0 < S
ha : 0 < a
hmcharge : ∀ i ∈ S0, aI i ≤ m i
hmLB : ∀ i ∈ S0, a * q * S ≤ m i
Hsep : ℝ
Λ : ℝ
radM : ℝ
hradM : ∀ i ∈ S0, rad i ≤ radM
hspanF : ∀ i ∈ S0, ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ - t₁ ≤ Λ ∧ ∀ τ ∈ Icc 0 (s18CommonLength Dr
    (cappedConstraint (0 : Space p.d) R) x y h), cubicalRadius ((s18CommonUnitPath Dr Sel
    (cappedConstraint (0 : Space p.d) R) x y h) τ - z i) ≤ Hsep + gm * radM → τ ∈ Icc t₁ t₂
hN : 2 * ⌊Λ / (a * q * S)⌋₊ * (k * (k - 1)) + 1 ≤ S0.card
hFof : ∀ Z z, Fof Z z = ∑ i ∈ Z, f i z
C : ℝ
Arest : ℝ
inactive : ℝ
δ : ℝ
H : ℝ
hC : 0 < C
hH : 1 ≤ H
hArest0 : 0 ≤ Arest
hrest : Arest ≤ H
hinact0 : 0 ≤ inactive
hinactH : inactive ≤ H
hinactive : inactive < C * (a / 2) / 16
herror : δ / q ≤ C * (a / 2) / 4
hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Er h).toExtMetric.internal
    (cappedConstraint (0 : Space p.d) R) (x, y) ≤ ENNReal.ofReal C * (Dr
    h).toExtMetric.weightedDistOn (discountWeight f ξ Z) (cappedConstraint (0 : Space p.d) R)
    (x, y) + ENNReal.ofReal (2 * Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R
    0 g) b c1 Fof h Z * q * S + 2 * inactive * ((Z.card : ℝ) - s18EvActCount p Dr Er Sel U (fun
    g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * S)
hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h
hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h
hθ : θ = a / 2 * k * q
hSu : S = i11RawUnit p c R 0 h
hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))
hξeq : ξ = p.ξ.1
fb : ℝ
hfb : ∀ i z, |f i z| ≤ fb
hCeq : C = C'
hδeq : δ = δ'

/-- The pinned field's metric at a good field. -/
theorem s18_pin_eq (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) :
    (D (s18Pin h)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * -(sphereAvg h 1 0))) (Real.exp_pos _) := by
  ext ⟨x, y⟩
  rw [ExtMetric.scale_apply]
  have hpin : s18Pin h = addFun h (ContinuousMap.const (Space p.d) (-(sphereAvg h 1 0))) := rfl
  rw [hpin]
  change D (addFun h _) (x, y) = _
  rw [hg.1 _ x y]
  simp only [ContinuousMap.const_apply]
  have h2 := (D h).toExtMetric.weightedDistOn_const univ (Real.exp_pos (p.ξ.1 * -(sphereAvg h 1 0)))
    ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  rw [(D h).toExtMetric.internal_univ hg.2.1] at h2
  exact h2

open Classical in
/-- **The survivor label data from the core**, a good field and the near-maximal inequality. -/
theorem S18SurvivorLabelCore.data {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCore p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hg : h ∈ s18GoodField p Dr)
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hC' : 0 ≤ C') (hδ'S : 0 ≤ δ' * i11RawUnit p c R 0 h)
    (hnm : ENNReal.ofReal C' * (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (δ' * i11RawUnit p c R 0 h)) :
    ∃ L' : S18SurvivorLabelData p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 := by
  have hpin := s18_pin_eq p Dr hg
  have hcF : ∀ Z, Continuous fun z => ∑ i ∈ Z, f i z := fun Z => continuous_finsetSum _ fun i _ => hf i
  have hw : ∀ Z, Continuous (discountWeight f L.ξ Z ∘ (Dr h).toExtMetric.val) := by
    intro Z
    unfold discountWeight
    exact (Real.continuous_exp.comp (continuous_const.mul (hcF Z))).comp hg.2.2
  have hsum : ∀ (Z : Finset α) z, |∑ i ∈ Z, f i z| ≤ (Z.card : ℝ) * L.fb := by
    intro Z z
    calc |∑ i ∈ Z, f i z| ≤ ∑ i ∈ Z, |f i z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Z, L.fb := Finset.sum_le_sum fun i _ => L.hfb i z
      _ = (Z.card : ℝ) * L.fb := by rw [Finset.sum_const, nsmul_eq_mul]
  have hξ0 : 0 ≤ L.ξ := L.hξ
  have hwm : ∀ Z z, Real.exp (-L.ξ * ((Z.card : ℝ) * L.fb)) ≤ discountWeight f L.ξ Z z := by
    intro Z z
    unfold discountWeight
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hsum Z z)).2
    nlinarith
  have hweq : ∀ Z, (fun z => Real.exp (-p.ξ.1 * Fof Z z)) = discountWeight f L.ξ Z := by
    intro Z
    funext z
    unfold discountWeight
    rw [L.hFof Z z, L.hξeq]
  have hM : ∀ Z, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric =
      ((Dr h).toExtMetric.weighted (discountWeight f L.ξ Z) (hw Z)
        (fun _ => Real.exp_pos _)).scale (Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-Fof Z)) 1 0)))
        (Real.exp_pos _) := by
    intro Z
    rw [s18_pinBase_eq p Dr hg (Fof Z)]
    ext ⟨u, v⟩
    simp only [ExtMetric.scale_apply, ExtMetric.weighted_apply]
    rw [hweq Z]
    rfl
  have hWeyl : ∀ Z, (Dr (addFun h (-Fof Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
      (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-L.ξ * Fof Z z')) (cappedConstraint (0 : Space p.d) R) (x, y) := by
    intro Z
    rw [s18_baseField_eq_weighted p Dr hg (Fof Z), ExtMetric.internal_weighted, L.hξeq]
  have hfin : ∀ Z, (Dr (s18Pin (addFun h (-Fof Z)))).toExtMetric.internal
      (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤ := by
    intro Z
    rw [s18_pinBase_eq p Dr hg (Fof Z), ExtMetric.internal_scale, ExtMetric.internal_weighted]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hwmax : ∀ z ∈ cappedConstraint (0 : Space p.d) R,
        Real.exp (-p.ξ.1 * Fof Z z) ≤ Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb)) := by
      intro z _
      apply Real.exp_le_exp.mpr
      have h1 := (abs_le.mp (hsum Z z)).1
      rw [← L.hFof Z z] at h1
      have hξp : 0 ≤ p.ξ.1 := L.hξeq ▸ hξ0
      nlinarith
    calc (Dr h).toExtMetric.weightedDistOn (fun z => Real.exp (-p.ξ.1 * Fof Z z))
          (cappedConstraint (0 : Space p.d) R) (x, y)
        ≤ (Dr h).toExtMetric.weightedDistOn (fun _ => Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb)))
            (cappedConstraint (0 : Space p.d) R) (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_mono_weight _ hwmax _
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * ((Z.card : ℝ) * L.fb))) *
            (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) :=
          (Dr h).toExtMetric.weightedDistOn_const _ (Real.exp_pos _) x y
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin
  have hLint : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) =
      ENNReal.ofReal (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) := by
    rw [s18CommonLength, ENNReal.ofReal_toReal hDfin.ne]
  have hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - δ' * L.S) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [L.hSu]
    exact hnear_of_nearMax (Dr h).toExtMetric (Er h).toExtMetric (cappedConstraint (0 : Space p.d) R) x y hC' hδ'S hnm hLint
  have hnear : ENNReal.ofReal (L.C * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - L.δ * L.S) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) := by
    rw [L.hCeq, L.hδeq]
    exact hnear'
  exact ⟨{
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
    lam0 := Real.exp (p.ξ.1 * -(sphereAvg h 1 0))
    hlam0 := Real.exp_pos _
    hM0 := hpin
    hfin0 := hDfin
    hk := L.hk
    hNk := L.hNk
    z := L.z
    rad := L.rad
    m := L.m
    hrad := L.hrad
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hyfar := L.hyfar
    hlo := L.hlo
    hhi := L.hhi
    τ₀ := L.τ₀
    hτ₀ := L.hτ₀
    hvisit := L.hvisit
    hlow := L.hlow
    aI := L.aI
    haI := L.haI
    hinsΓ := L.hinsΓ
    a := L.a
    S := L.S
    hq := L.hq
    hS := L.hS
    ha := L.ha
    hmcharge := L.hmcharge
    hmLB := L.hmLB
    Hsep := L.Hsep
    Λ := L.Λ
    radM := L.radM
    hradM := L.hradM
    hspanF := L.hspanF
    hN := L.hN
    hFof := L.hFof
    hlenD := hg.2.1
    hw := hw
    mw := fun Z => Real.exp (-L.ξ * ((Z.card : ℝ) * L.fb))
    hmw := fun Z => Real.exp_pos _
    hwm := hwm
    lam := fun Z => Real.exp (p.ξ.1 * -(sphereAvg (addFun h (-Fof Z)) 1 0))
    hlam := fun Z => Real.exp_pos _
    hM := fun Z _ => hM Z
    hfin := fun Z _ => hfin Z
    C := L.C
    Arest := L.Arest
    inactive := L.inactive
    δ := L.δ
    H := L.H
    hC := L.hC
    hH := L.hH
    hArest0 := L.hArest0
    hrest := L.hrest
    hinact0 := L.hinact0
    hinactH := L.hinactH
    hinactive := L.hinactive
    herror := L.herror
    hrestore := L.hrestore
    hnear := hnear
    hr := L.hr
    hWeyl := fun Z _ => hWeyl Z
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hnear' := hnear' }, rfl⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18_pin_eq
#print axioms PositiveQMetric.S18SurvivorLabelCore.data
