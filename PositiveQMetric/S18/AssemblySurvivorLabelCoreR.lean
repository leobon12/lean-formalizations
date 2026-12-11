import PositiveQMetric.S18.AssemblySurvivorRestore

/-!
# The survivor label core with restoration from S17's path obligations

`S18SurvivorLabelCoreR` is `S18SurvivorLabelCore` with its restoration field `hrestore` replaced by
the restoration windows `[u Z i, v Z i]` on the base path of each allowed output (disjoint, `f_i ≤ 0`
off its window), the buffers in `K`, S17's weight on the activity region (`e^{−ξ f_i}`), the
threshold and S17's path obligation on each window code. The activity regions lie in the
insertion regions (`hUsub`), so the discount weight equals S17's weight there (`f_j = 0` on `U i`
for `j ≠ i`, by color separation and the supports). `S18SurvivorLabelCoreR.core` rebuilds the core
at a realization where both rules are good, `E ≤ C·D`, the selector chooses constrained geodesics
and `D_h[K](x,y) < ∞` (`s18_hrestore_of_windows`).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

open Classical in
/-- **The survivor side's label-level data with S17's path obligations.** -/
structure S18SurvivorLabelCoreR (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
u : Finset α → α → ℝ
v : Finset α → α → ℝ
hu0 : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z, 0 ≤ u Z i
huv : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z, u Z i < v Z i
hv1 : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z, v Z i ≤ 1
hdisjV : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j →
    Disjoint (Ioo (u Z i) (v Z i)) (Ioo (u Z j) (v Z j))
hoff : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z, ∀ τ ∈ Icc (0 : ℝ) 1,
    τ ∉ Ioo (u Z i) (v Z i) → f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ) ≤ 0
buffers : α → ℕ → Set (Space p.d)
hbufK : ∀ i ∈ S0, ∀ k, buffers i k ⊆ cappedConstraint (0 : Space p.d) R
wS : α → Space p.d → ℝ
hwS : ∀ i ∈ S0, ∀ w ∈ U i, wS i w = Real.exp (-p.ξ.1 * f i w)
thr : Finset α → α → ℝ
hthr : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z,
    b * i11RawUnit p c R 0 (addFun h (-Fof Z)) ≤ thr Z i
hobl : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z → ∀ i ∈ Z,
    (S17.ActiveInterval (Dr h).toExtMetric (Er h).toExtMetric (wS i) (U i) (thr Z i) c1
      (IccExtend zero_le_one (s18WindowCode (s18BasePath Sel (Fof Z) h) (u Z i) (v Z i))) ∨
    S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i) (ENNReal.ofReal (2 * inactive * q * S))
      (s18WindowCode (s18BasePath Sel (Fof Z) h) (u Z i) (v Z i))) ∧
    S17.StrictRestoration (Er h).toExtMetric (f i) (buffers i) (ENNReal.ofReal (2 * Arest * q * S))
      (s18WindowCode (s18BasePath Sel (Fof Z) h) (u Z i) (v Z i))

/-- `f_j` vanishes on the activity region of another label `i` (color separation). -/
theorem S18SurvivorLabelCoreR.f_eq_zero {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreR p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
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
/-- **The survivor label core from windows and S17's path obligations**, at a good realization. -/
theorem S18SurvivorLabelCoreR.core {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreR p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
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
    ∃ L' : S18SurvivorLabelCore p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ',
      L'.S0 = L.S0 := by
  have hcompC : ∀ a a', (Er h).toExtMetric (a, a') ≤
      ENNReal.ofReal L.C * (Dr h).toExtMetric (a, a') := by
    rw [L.hCeq]; exact hcomp
  have hrestore : ∀ Z, S18AllowedSubset L.S0 (s18Forbidden L.S0 L.z L.Hsep) Z →
      (Er h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
        ENNReal.ofReal L.C * (Dr h).toExtMetric.weightedDistOn (discountWeight f L.ξ Z)
          (cappedConstraint (0 : Space p.d) R) (x, y) +
        ENNReal.ofReal (2 * L.Arest * s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g)
            b c1 Fof h Z * q * L.S + 2 * L.inactive * ((Z.card : ℝ) -
            s18EvActCount p Dr Er Sel U (fun g => i11RawUnit p c R 0 g) b c1 Fof h Z) * q * L.S) := by
    intro Z hZ
    have hZS : Z ⊆ L.S0 := hZ.1
    have hvw : ∀ i ∈ Z, ∀ w ∈ U i, discountWeight f p.ξ.1 Z w = L.wS i w := by
      intro i hi w hw
      rw [L.hwS i (hZS hi) w hw]
      unfold discountWeight
      congr 1
      rw [Finset.sum_eq_single i (fun j hj hji => L.f_eq_zero (hZS hi) (hZS hj) (Ne.symm hji) hw)
        (fun hi' => absurd hi hi')]
    rw [L.hξeq]
    exact s18_hrestore_of_windows p Dr Er h hgD hgE (isCompact_cappedConstraint _ _) x y hxy Sel
      hSelRel hDfin L.hC.le hcompC f hf L.hfb Z Fof (L.hFof Z) U c R b c1 L.hArest0 L.hinact0
      L.hq.le L.hS.le (L.u Z) (L.v Z) (L.hu0 Z hZ) (L.huv Z hZ) (L.hv1 Z hZ) (L.hdisjV Z hZ)
      (L.hoff Z hZ) L.buffers (fun i hi => L.hbufK i (hZS hi)) L.wS (L.thr Z) hvw (L.hthr Z hZ)
      (L.hobl Z hZ)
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

#print axioms PositiveQMetric.S18SurvivorLabelCoreR.f_eq_zero
#print axioms PositiveQMetric.S18SurvivorLabelCoreR.core
