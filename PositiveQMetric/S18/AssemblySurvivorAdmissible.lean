import PositiveQMetric.S18.AssemblyRecordCoresFL
import PositiveQMetric.S18.AssemblyAdmissible

/-!
# S17's working-event path clause on the survivor side

`S18SurvivorLabelCoreRWS` is `S18SurvivorLabelCoreRW` with its per-window obligation `hobl` replaced
by S17's local working event's path clause (`S17.localAdmissibleCodes → S17.localPathObligation`,
for every code) and a span bound: on the base path of each visiting allowed output, the `D_h`-length
between two visits of `closure (W i)` is `≤ Λw i`, with S17's weight `≤ W₀ i` and `W₀ i Λw i ≤ A i`.
`s18_admissible_windowCode` proves the constructed window code locally admissible, so
`S18SurvivorLabelCoreRWS.toRW` recovers `hobl`; `s18_hlab_of_coreRWS` is the record's survivor clause.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Admissibility of a window code with a length bound**: the code `σ ↦ γ(u + σ(v − u))` of a
window `[u, v] ⊆ [0, 1]` of a curve `γ` whose `D`-length on `[u, v]` is `≤ Λ`, with weight
`≤ W₀`, `W₀ Λ ≤ A`, `E ≤ C·D` and endpoints outside `W`. -/
theorem s18_admissible_windowCode {S X : Type*} [MeasurableSpace S] [MetricSpace X]
    (D E : S → LSCMetric X) (w : X → ℝ) (B W : Set X) (A : ℝ) (s : S) (γ : C(unitInterval, X))
    {C : ℝ} (hcomp : ∀ x y, (E s).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D s).toExtMetric (x, y))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {Λ W₀ : ℝ} (hW₀ : 0 ≤ W₀)
    (hlen : (D s).toExtMetric.len (IccExtend zero_le_one γ) u v ≤ ENNReal.ofReal Λ)
    (hw : ∀ z, w z ≤ W₀) (hA : W₀ * Λ ≤ A)
    (hend0 : IccExtend zero_le_one γ u ∉ W) (hend1 : IccExtend zero_le_one γ v ∉ W) :
    (s, s18WindowCode γ u v) ∈ S17.localAdmissibleCodes D E w B W A := by
  set P : ℝ → X := IccExtend zero_le_one γ with hP
  set code : C(unitInterval, X) := s18WindowCode γ u v with hcodedef
  have hcode : ∀ σ : unitInterval, code σ = P (u + (σ : ℝ) * (v - u)) := fun σ => rfl
  set g : ℝ → X := IccExtend zero_le_one code with hg
  set φ : ℝ → ℝ := fun σ => u + σ * (v - u) with hφ
  have hext : EqOn g (P ∘ φ) (Icc 0 1) := by
    intro σ hσ
    simp only [hg, Function.comp_apply]
    rw [IccExtend_of_mem zero_le_one _ hσ, hcode]
  have hmono : MonotoneOn φ (Icc 0 1) := by
    intro a _ c _ hac; simp only [hφ]; nlinarith
  have hφc : ContinuousOn φ (Icc 0 1) := by fun_prop
  have hlenD : (D s).toExtMetric.len g 0 1 = (D s).toExtMetric.len P u v := by
    unfold ExtMetric.len
    rw [LQGMetric.MetricGeometry.curveLength_congr (fun σ hσ => by
      simp only [Function.comp_apply]; rw [hext hσ])]
    change LQGMetric.MetricGeometry.curveLength (((D s).toExtMetric.pt ∘ P) ∘ φ) 0 1 = _
    rw [LQGMetric.MetricGeometry.curveLength_comp_of_continuousOn_monotoneOn _ zero_le_one hφc
      hmono]
    simp only [hφ, zero_mul, add_zero, one_mul, add_sub_cancel]
  have hDfin : (D s).toExtMetric.len g 0 1 < ∞ := by
    rw [hlenD]; exact hlen.trans_lt ENNReal.ofReal_lt_top
  have hEfin : (E s).toExtMetric.len g 0 1 < ∞ :=
    (s18_len_le_of_comparison _ _ hcomp g 0 1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin)
  have hwγ : ∀ σ ∈ Icc (0 : ℝ) 1, w ((D s).toExtMetric.val (((D s).toExtMetric.pt ∘ g) σ)) ≤ W₀ :=
    fun σ _ => hw _
  have hbudget : (D s).toExtMetric.weightedLen w g 0 1 ≤ ENNReal.ofReal A := by
    unfold ExtMetric.weightedLen
    calc HigherDimLQGMetric.weightedLength (w ∘ (D s).toExtMetric.val)
          ((D s).toExtMetric.pt ∘ g) 0 1
        ≤ ENNReal.ofReal W₀ * LQGMetric.MetricGeometry.curveLength
            ((D s).toExtMetric.pt ∘ g) 0 1 :=
          HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength hwγ
      _ ≤ ENNReal.ofReal W₀ * ENNReal.ofReal Λ := by
          rw [show LQGMetric.MetricGeometry.curveLength ((D s).toExtMetric.pt ∘ g) 0 1 =
            (D s).toExtMetric.len g 0 1 from rfl, hlenD]
          exact mul_le_mul' le_rfl hlen
      _ = ENNReal.ofReal (W₀ * Λ) := (ENNReal.ofReal_mul hW₀).symm
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal hA
  have hc0 : code 0 = P u := by rw [hcode]; simp
  have hc1 : code 1 = P v := by rw [hcode]; simp
  exact s18_admissible_code D E w B W A s code hDfin hEfin hbudget (hc0 ▸ hend0) (hc1 ▸ hend1)

open Classical in
/-- **The survivor side's label-level data with constructed windows and S17's working-event path clause.** -/
structure S18SurvivorLabelCoreRWS (p : Parameters) (Dr Er : Rule p) {α : Type*} [DecidableEq α]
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
-- S17's local working event (path clause) and the span of the working regions' visits
B : α → Set (Space p.d)
A : α → ℝ
W₀ : α → ℝ
hW₀ : ∀ i ∈ S0, 0 ≤ W₀ i
hwSb : ∀ i ∈ S0, ∀ w, wS i w ≤ W₀ i
Λw : α → ℝ
hspanS : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Icc (0 : ℝ) 1 → τ₂ ∈ Icc (0 : ℝ) 1 → τ₁ ≤ τ₂ →
    IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₁ ∈ closure (W i) → IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) τ₂ ∈ closure (W i) →
    (Dr h).toExtMetric.len (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h)) τ₁ τ₂ ≤ ENNReal.ofReal (Λw i)
hAΛ : ∀ i ∈ S0, W₀ i * Λw i ≤ A i
hpath : ∀ Z, S18AllowedSubset S0 (s18Forbidden S0 z Hsep) Z →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) 1, 0 < f i (IccExtend zero_le_one (s18BasePath Sel (Fof Z) h) t)) →
    ∀ i ∈ Z, ∀ P : C(unitInterval, Space p.d),
    (h, P) ∈ S17.localAdmissibleCodes Dr Er (wS i) (B i) (W i) (A i) →
    (h, P) ∈ S17.localPathObligation Dr Er (wS i) (U i) (thr Z i) c1 (f i) (buffers i)
      (ENNReal.ofReal (2 * inactive * q * S)) (ENNReal.ofReal (2 * Arest * q * S))

open Classical in
/-- **S17's working-event path clause gives the obligation on the constructed windows**: the window
code of a first-to-last visit of `closure (W i)` is locally admissible (its `D_h`-length is the base
path's between two visits, `≤ Λw i`; weight `≤ W₀ i`; `W₀ i Λw i ≤ A i`; endpoints outside `W i`;
`E ≤ C'·D` for the `E`-length). -/
def S18SurvivorLabelCoreRWS.toRW {p : Parameters} {Dr Er : Rule p} {α : Type*} [DecidableEq α]
    {h : Distribution p.d} {R : ℝ} {k r : ℕ} {q : ℝ} {f : α → Space p.d → ℝ}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)}
    {x y : cappedConstraint (0 : Space p.d) R} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    {θ : ℝ} {U : α → Set (Space p.d)} {b c1 κ C' δ' : ℝ}
    (L : S18SurvivorLabelCoreRWS p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ')
    (hcomp : ∀ a a', (Er h).toExtMetric (a, a') ≤ ENNReal.ofReal C' * (Dr h).toExtMetric (a, a')) :
    S18SurvivorLabelCoreRW p Dr Er h R k r q f Sel x y Fof c θ U b c1 κ C' δ' where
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
    hUsub := L.hUsub
    buffers := L.buffers
    hbufK := L.hbufK
    wS := L.wS
    hwS := L.hwS
    thr := L.thr
    hthr := L.hthr
    W := L.W
    hWopen := L.hWopen
    hposW := L.hposW
    hxW := L.hxW
    hyW := L.hyW
    hinter := L.hinter
    hobl := fun Z hZ hvis i hi u v hu huv hv hu' hv' _ =>
      L.hpath Z hZ hvis i hi (s18WindowCode (s18BasePath Sel (Fof Z) h) u v)
        (s18_admissible_windowCode Dr Er (L.wS i) (L.B i) (L.W i) (L.A i) h
          (s18BasePath Sel (Fof Z) h) hcomp hu huv.le hv (L.hW₀ i (hZ.1 hi))
          (L.hspanS Z hZ hvis i hi u v ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le hu'.1 hv'.1)
          (L.hwSb i (hZ.1 hi)) (L.hAΛ i (hZ.1 hi)) hu'.2 hv'.2)

open Classical in
/-- **The record's survivor clause from survivor cores with S17's working-event path clause.** -/
theorem s18_hlab_of_coreRWS (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C AUp : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWS p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodSet p D E C) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelDataVis p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b :=
  s18_hlab_of_coreRW p c hc hC pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r k θ v₀ κ θb bA c₁ εMax₀ badL hxy
    (fun Sel hSel ε hε R hR hdens ω hω hbad hgood e he hnm => by
      obtain ⟨b, hb, L, h1, h2⟩ := hlabCR Sel hSel ε hε R hR hdens ω hω hbad hgood e he hnm
      exact ⟨b, hb, L.toRW hgood.2, h1, h2⟩)

end PositiveQMetric

#print axioms PositiveQMetric.s18_admissible_windowCode
#print axioms PositiveQMetric.S18SurvivorLabelCoreRWS.toRW
#print axioms PositiveQMetric.s18_hlab_of_coreRWS
