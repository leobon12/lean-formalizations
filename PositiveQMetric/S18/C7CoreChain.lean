import PositiveQMetric.S18.C7CoreWin

/-!
# C7-Core (2/5): the survivor label data and cores with far-gap insertion

Copies of `PathInsertCoresD.lean`'s `S18SurvivorLabelDataVisPd` (+ `.scene`),
`S18SurvivorLabelCoreVisPd` (+ `.data`) and `S18SurvivorLabelCoreRWPd` (+ `f_eq_zero`, `.core`), with
exactly three changes (suffix `F`):

* `hinsΓ` is asked only at **far gaps** (`2·gm·rad i ≤ ρ(P σ − z i)`, QAUDIT-9 §J2's `heligD`);
* two new fields `hgw2 : 2·gm ≤ wm` and `hxfar2 : 2·gm·rad i < ρ(x − z i)` (§J2's `hgw`, `hxfar`; the
  old `hgw`, `hxfar` are kept because the label geometry lemmas read them);
* `.scene` goes through `i11_survivorSceneAVisE2_of_labelsPdF` (`C7CoreWin.lean`), which still produces
  the **existing** scene `S18SurvivorSceneAVisE`, so nothing downstream of the scene changes.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor side's label-level data at one realization.** -/
structure S18SurvivorLabelDataVisPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
hgw2 : 2 * gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hxfar2 : ∀ i ∈ S0, 2 * gm * rad i < cubicalRadius ((x : Space p.d) - z i)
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
hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) → ∀ σ, 0 ≤ σ → σ < τ → 2 * gm * rad i ≤ cubicalRadius (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h σ - z i) →
    (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h s ∉ s18CBall (z i) (gm * rad i)) →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
        (s18pdLastVisit (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) (s18CBall (z i) (gm * rad i)))) < ENNReal.ofReal (aI i / 2)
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
hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    (Er h).toExtMetric.internal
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
theorem S18SurvivorLabelDataVisPdF.scene {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelDataVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hC' : 0 ≤ C') :
    Nonempty (S18SurvivorSceneAVisE (Dr h).toExtMetric (Er h).toExtMetric
      (cappedConstraint (0 : Space p.d) R) L.S0 k r q
      (fun Z => h ∈ i11FullOutputEvent2 p Dr Er Sel f U Z (Fof Z)
        (cappedConstraint (0 : Space p.d) R) x y c R θ b c1 ⌈κ * (Z.card : ℝ)⌉₊ C' δ')) :=
  i11_survivorSceneAVisE2_of_labelsPdF (p := p) (Dr := Dr) (Er := Er) (α := α) (h := h) (R := R) (S0 := L.S0) (k := k) (r := r) (q :=
    q) (f := f) (ξ := L.ξ) (hξ := L.hξ) (Sel := Sel) (x := x) (y := y) (hxy := hxy) (hSelRel :=
    hSelRel) (lam0 := L.lam0) (hlam0 := L.hlam0) (hM0 := L.hM0) (hfin0 := L.hfin0) (hk := L.hk)
    (hNk := L.hNk) (z := L.z) (rad := L.rad) (m := L.m) (hrad := L.hrad) (gm := L.gm) (wm :=
    L.wm) (hgm := L.hgm) (hgw := L.hgw) (hgw2 := L.hgw2) (hsuppf := L.hsuppf) (hcolor := L.hcolor) (hxfar :=
    L.hxfar) (hxfar2 := L.hxfar2) (hyfar := L.hyfar) (hlo := L.hlo) (hhi := L.hhi) (τ₀ := L.τ₀) (hτ₀ := L.hτ₀)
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


open Classical in
/-- **The survivor side's label-level data proper.** -/
structure S18SurvivorLabelCoreVisPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
hgw2 : 2 * gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hxfar2 : ∀ i ∈ S0, 2 * gm * rad i < cubicalRadius ((x : Space p.d) - z i)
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
hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) → ∀ σ, 0 ≤ σ → σ < τ → 2 * gm * rad i ≤ cubicalRadius (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h σ - z i) →
    (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h s ∉ s18CBall (z i) (gm * rad i)) →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
        (s18pdLastVisit (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) (s18CBall (z i) (gm * rad i)))) < ENNReal.ofReal (aI i / 2)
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
hrestore : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    (Er h).toExtMetric.internal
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

open Classical in
/-- **The survivor label data from the core**, a good field and the near-maximal inequality. -/
theorem S18SurvivorLabelCoreVisPdF.data {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hg : h ∈ s18GoodField p Dr)
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hC' : 0 ≤ C') (hδ'S : 0 ≤ δ' * i11RawUnit p c R 0 h)
    (hnm : ENNReal.ofReal C' * (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (δ' * i11RawUnit p c R 0 h)) :
    ∃ L' : S18SurvivorLabelDataVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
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
    hgw2 := L.hgw2
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hxfar2 := L.hxfar2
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


open Classical in
/-- **The survivor side's label-level data with constructed restoration windows.** -/
structure S18SurvivorLabelCoreRWPdF (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
hgw2 : 2 * gm ≤ wm
hsuppf : ∀ i ∈ S0, tsupport (f i) ⊆ {x | cubicalRadius (x - z i) < gm * rad i}
hcolor : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
hxfar : ∀ i ∈ S0, gm * rad i < cubicalRadius ((x : Space p.d) - z i)
hxfar2 : ∀ i ∈ S0, 2 * gm * rad i < cubicalRadius ((x : Space p.d) - z i)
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
hinsΓ : ∀ i ∈ S0, ∀ τ ∈ Ioo 0 (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈ s18CBall (z i) (gm * rad i) → ∀ σ, 0 ≤ σ → σ < τ → 2 * gm * rad i ≤ cubicalRadius (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h σ - z i) →
    (∀ s ∈ Ico σ τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h s ∉ s18CBall (z i) (gm * rad i)) →
    (Dr h).toExtMetric.weightedDistOn (fun z' => Real.exp (-ξ * f i z'))
      (s18CBall (z i) (wm * rad i)) (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h τ, s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h
        (s18pdLastVisit (s18CommonUnitPath Dr Sel (cappedConstraint (0 : Space p.d) R) x y h) (s18CommonLength Dr (cappedConstraint (0 : Space p.d) R) x y h) (s18CBall (z i) (gm * rad i)))) < ENNReal.ofReal (aI i / 2)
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
hUsub : ∀ i ∈ S0, U i ⊆ s18CBall (z i) (wm * rad i)
buffers : α → ℕ → Set (Space p.d)
hbufK : ∀ i ∈ S0, ∀ k, buffers i k ⊆ cappedConstraint (0 : Space p.d) R
wS : α → Space p.d → ℝ
hwS : ∀ i ∈ S0, ∀ w ∈ U i, wS i w = Real.exp (-p.ξ.1 * f i w)
thr : Finset α → α → ℝ
hthr : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z,
    b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr Z i
-- S17's working regions and the windows' data (first and last visits are constructed)
W : α → Set (Space p.d)
hWopen : ∀ i ∈ S0, IsOpen (W i)
hposW : ∀ i ∈ S0, ∀ w, 0 < f i w → w ∈ W i
hxW : ∀ i ∈ S0, (x : Space p.d) ∉ W i
hyW : ∀ i ∈ S0, (y : Space p.d) ∉ W i
hinter : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₃ ∈ Icc (0 : ℝ) 1 →
    τ₁ ≤ τ₂ → τ₂ ≤ τ₃ → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i') → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₃ ∈ closure (W i) → False
hobl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) u ∈ closure (W i) \ W i → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) v ∈ closure (W i) \ W i →
    (∀ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ ∈ closure (W i) → τ ∈ Icc u v) →
    (S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i) (thr Z i) c1
      (IccExtend zero_le_one (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) ∨
    S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i) (ENNReal.ofReal (2 * inactive * q * S))
      (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)) ∧
    S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i) (ENNReal.ofReal (2 * Arest * q * S))
      (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)

/-- `f_j` vanishes on the activity region of another label `i` (color separation). -/
theorem S18SurvivorLabelCoreRWPdF.f_eq_zero {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    {i j : α} (hi : i ∈ L.S0) (hj : j ∈ L.S0) (hij : i ≠ j) {w : Space p.d} (hw : w ∈ U i) :
    f j w = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hsup
  have h1 : cubicalRadius (w - L.z j) < L.gm * L.rad j := L.hsuppf j hj hsup
  have h2 : cubicalRadius (w - L.z i) ≤ L.wm * L.rad i := L.hUsub i hi hw
  have hdisj : Disjoint (s18CBall (L.z i) (L.wm * L.rad i)) (s18CBall (L.z j) (L.wm * L.rad j)) := by
    refine s18CBall_disjoint ?_
    have := L.hcolor i hi j hj hij
    linarith
  have h3 : L.gm * L.rad j ≤ L.wm * L.rad j :=
    mul_le_mul_of_nonneg_right L.hgw (L.hrad j hj).le
  exact Set.disjoint_left.mp hdisj h2 (show cubicalRadius (w - L.z j) ≤ L.wm * L.rad j by linarith)

open Classical in
/-- **The survivor label core (visiting form) with constructed windows**, at a good realization. -/
theorem S18SurvivorLabelCoreRWPdF.core {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hf : ∀ i, Continuous (f i)) (hgD : h ∈ s18GoodField p Dr) (hgE : h ∈ s18GoodField p Er)
    (hcomp : ∀ a a', (Er h).toExtMetric (a, a') ≤ ENNReal.ofReal C' * (Dr h).toExtMetric (a, a'))
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel Dr (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed Dr (cappedConstraint (0 : Space p.d) R) x y))
    (hDfin : (Dr h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤) :
    ∃ L' : S18SurvivorLabelCoreVisPdF p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 := by
  have hcompC : ∀ a a', (Er h).toExtMetric (a, a') ≤
      ENNReal.ofReal L.C * (Dr h).toExtMetric (a, a') := by
    rw [L.hCeq]; exact hcomp
  have hrestore : ∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
      (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal L.C * (Dr h).toExtMetric.weightedDistOn (discountWeight f L.ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (2 * L.Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g)
            b c1 Fof h Z * q * L.S + 2 * L.inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * L.S) := by
    intro Z hZ hvis
    have hZS : Z ⊆ L.S0 := hZ.1
    have hvw : ∀ i ∈ Z, ∀ w ∈ U i, discountWeight f p.ξ.1 Z w = L.wS i w := by
      intro i hi w hw
      rw [L.hwS i (hZS hi) w hw]
      unfold discountWeight
      congr 1
      rw [Finset.sum_eq_single i (fun j hj hji => L.f_eq_zero (hZS hi) (hZS hj) (Ne.symm hji) hw)
        (fun hi' => absurd hi hi')]
    rw [L.hξeq]
    exact s18_hrestore_of_firstLast p Dr Er h hgD hgE (isCompact_cappedConstraint _ _) x y hxy Sel
      hSelRel hDfin L.hC.le hcompC f hf L.hfb Z Fof (L.hFof Z) U c R b c1 L.hArest0 L.hinact0
      L.hq.le L.hS.le L.W (fun i hi => L.hWopen i (hZS hi)) (fun i hi => L.hposW i (hZS hi))
      (fun i hi => L.hxW i (hZS hi)) (fun i hi => L.hyW i (hZS hi)) hvis (L.hinter Z hZ hvis)
      L.buffers (fun i hi => L.hbufK i (hZS hi)) L.wS (L.thr Z) hvw (L.hthr Z hZ) (L.hobl Z hZ hvis)
  exact ⟨{
    S0 := L.S0
    ξ := L.ξ
    hξ := L.hξ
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
    hgw2 := L.hgw2
    hsuppf := L.hsuppf
    hcolor := L.hcolor
    hxfar := L.hxfar
    hxfar2 := L.hxfar2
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
    hr := L.hr
    hθL := L.hθL
    hθu0 := L.hθu0
    hθ := L.hθ
    hSu := L.hSu
    hκ := L.hκ
    hξeq := L.hξeq
    fb := L.fb
    hfb := L.hfb
    hCeq := L.hCeq
    hδeq := L.hδeq
    hrestore := hrestore }, rfl⟩


end PositiveQMetric

#print axioms PositiveQMetric.S18SurvivorLabelDataVisPdF.scene
#print axioms PositiveQMetric.S18SurvivorLabelCoreVisPdF.data
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWPdF.core
