import PositiveQMetric.S18.AssemblyLabelSurvivor

/-!
# The survivor side's per-realization label data

`S18SurvivorLabelData` bundles the label-level inputs of `i11_survivorSceneA2_of_labels` for one
realization, one radius and one menu pair. Its fields are what the label system (Lemma 2.9's cover
and lower crossings, the bin's color separation, Proposition 13.19 / S17's insertion and
restoration obligations, Lemma 13.14's spans) and the a.s. metric identities provide. The
labels' geometry and the forbidden-partner count are derived, not fields.
`S18SurvivorLabelData.scene` turns the data into the allowed-subset survivor scene for the
record's output event.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor side's label-level data at one realization.** -/
structure S18SurvivorLabelData (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
    (h : Distribution p.d) (R : ℝ) (k r : ℕ) (q : ℝ) (f : α → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θ : ℝ) (U : α → Set (Space p.d)) (b c1 κ C' δ' : ℝ) where
S0 : Finset α
ξ : ℝ
hξ : 0 ≤ ξ
lam0 : ℝ
hlam0 : 0 < lam0
hM0 : (Dr (s18Pin h)).toExtMetric = (Dr h).toExtMetric.scale lam0 hlam0
hfin0 : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤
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
hlenD : (Dr h).toExtMetric.IsLength
hw : ∀ Z, Continuous (discountWeight f ξ Z ∘ (Dr h).toExtMetric.val)
mw : Finset α → ℝ
hmw : ∀ Z, 0 < mw Z
hwm : ∀ Z z, mw Z ≤ discountWeight f ξ Z z
lam : Finset α → ℝ
hlam : ∀ Z, 0 < lam Z
hM : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Dr (s18Pin (addFun h (-Fof
    Z)))).toExtMetric = ((Dr h).toExtMetric.weighted (discountWeight f ξ Z) (hw Z) (fun _ =>
    Real.exp_pos _)).scale (lam Z) (hlam Z)
hfin : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Dr (s18Pin (addFun h (-Fof
    Z)))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤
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
hnear : ENNReal.ofReal (C * (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) - δ
    * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)
hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H)) * k
hWeyl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → (Dr (addFun h (-Fof
    Z))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) = (Dr
    h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * Fof Z z')) (cappedConstraint (0 :
    Space p.d) R) (x, y)
hθL : θ * i11RawUnit p c R 0 h ≤ s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h
hθu0 : 0 ≤ θ * i11RawUnit p c R 0 h
hθ : θ = a / 2 * k * q
hSu : S = i11RawUnit p c R 0 h
hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H))
hnear' : ENNReal.ofReal (C' * s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h - δ'
    * S) ≤ (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)

open Classical in
/-- **The survivor scene from the label data.** -/
theorem S18SurvivorLabelData.scene {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelData p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hC' : 0 ≤ C') :
    Nonempty (S18SurvivorSceneA (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) L.S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) :=
  i11_survivorSceneA2_of_labels (p := p) (Dr := Dr) (Er := Er) (α := α) (h := h) (R := R) (S0 := L.S0) (k := k) (r := r) (q :=
    q) (f := f) (ξ := L.ξ) (hξ := L.hξ) (Sel := Sel) (x := x) (y := y) (hxy := hxy) (hSelRel :=
    hSelRel) (lam0 := L.lam0) (hlam0 := L.hlam0) (hM0 := L.hM0) (hfin0 := L.hfin0) (hk := L.hk)
    (hNk := L.hNk) (z := L.z) (rad := L.rad) (m := L.m) (hrad := L.hrad) (gm := L.gm) (wm :=
    L.wm) (hgm := L.hgm) (hgw := L.hgw) (hsuppf := L.hsuppf) (hcolor := L.hcolor) (hxfar :=
    L.hxfar) (hyfar := L.hyfar) (hlo := L.hlo) (hhi := L.hhi) (τ₀ := L.τ₀) (hτ₀ := L.hτ₀)
    (hvisit := L.hvisit) (hlow := L.hlow) (aI := L.aI) (haI := L.haI) (hinsΓ := L.hinsΓ) (a :=
    L.a) (S := L.S) (hq := L.hq) (hS := L.hS) (ha := L.ha) (hmcharge := L.hmcharge) (hmLB :=
    L.hmLB) (Hsep := L.Hsep) (Λ := L.Λ) (radM := L.radM) (hradM := L.hradM) (hspanF := L.hspanF)
    (hN := L.hN) (Fof := Fof) (hFof := L.hFof) (hlenD := L.hlenD) (hw := L.hw) (mw := L.mw) (hmw
    := L.hmw) (hwm := L.hwm) (lam := L.lam) (hlam := L.hlam) (hM := L.hM) (hfin := L.hfin) (c :=
    c) (θ := θ) (U := U) (b := b) (c1 := c1) (κ := κ) (C := L.C) (Arest := L.Arest) (inactive :=
    L.inactive) (δ := L.δ) (H := L.H) (hC := L.hC) (hH := L.hH) (hArest0 := L.hArest0) (hrest :=
    L.hrest) (hinact0 := L.hinact0) (hinactH := L.hinactH) (hinactive := L.hinactive) (herror :=
    L.herror) (hrestore := L.hrestore) (hnear := L.hnear) (hr := L.hr) (hWeyl := L.hWeyl) (hθL
    := L.hθL) (hθu0 := L.hθu0) (hθ := L.hθ) (hSu := L.hSu) (hκ := L.hκ) (C' := C') (δ' := δ')
    (hC' := hC') (hnear' := L.hnear')

end PositiveQMetric

#print axioms PositiveQMetric.S18SurvivorLabelData.scene
